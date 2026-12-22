import logging
import os
import re
import sys
import asyncio
import signal
import html
import traceback
import hashlib
import time
from collections import deque
import tempfile

try:
    import fcntl  # Linux production hosts
except ImportError:  # pragma: no cover - Windows development fallback
    fcntl = None
from datetime import datetime, timedelta, timezone
from types import SimpleNamespace
from functools import wraps
from typing import Dict, List, Optional, Tuple, Any, Callable, TypeVar

# Import Telegram Bot API types and helpers
from telegram import (
    Update,
    ChatMember,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
    ChatPermissions,
    ChatMemberAdministrator,
    ChatMemberOwner,
)

from telegram import __version__ as ptb_version

from telegram.constants import (
    ParseMode,
    ChatMemberStatus,
    ChatType,
    MessageLimit,
)
from telegram.ext import (
    Application,
    CommandHandler,
    MessageHandler,
    CallbackQueryHandler,
    ChatMemberHandler,
    ContextTypes,
    filters,
    JobQueue,
    Job,
    ApplicationHandlerStop,
    TypeHandler,
    BaseUpdateProcessor,
)
from telegram.request import HTTPXRequest
import httpx
from telegram.error import TelegramError, BadRequest, Forbidden, RetryAfter, InvalidToken
from sqlalchemy import (
    create_engine,
    Column,
    Integer,
    String,
    Boolean,
    DateTime,
    BigInteger,
    Text,
    ForeignKey,
    and_,
    func,
    event,
    inspect,
    UniqueConstraint
)

from sqlalchemy.orm import sessionmaker, declarative_base, Mapped, mapped_column, relationship
from sqlalchemy.exc import SQLAlchemyError
from sqlalchemy.pool import NullPool
from dotenv import load_dotenv

def utcnow() -> datetime:
    """Naive UTC, matching the database columns and PTB's handling of naive datetimes."""
    return datetime.now(timezone.utc).replace(tzinfo=None)

# --- [ 0. Configuration and Environment Setup ] ---

# Load environment variables from .env file for secure configuration.
# This helps keep sensitive data like BOT_TOKEN out of the main codebase.
load_dotenv()
# دیتابیس نسبی همیشه کنار bot.py ساخته شود، حتی اگر هاست از پوشه‌ی دیگری اجرا کند
os.chdir(os.path.dirname(os.path.abspath(__file__)))

# Retrieve bot token from environment variables.
# If BOT_TOKEN is not set, a critical error is logged, and the bot exits.
# Replace os.getenv("BOT_TOKEN", "") with your actual bot token string if you prefer
# not to use a .env file (e.g., BOT_TOKEN = "YOUR_TELEGRAM_BOT_TOKEN_HERE").
# Read secrets only from environment variables. Never put a real token in source code.
BOT_TOKEN: str = (os.getenv("VIBE_BOT_TOKEN") or os.getenv("BOT_TOKEN", "")).strip()

# آیدی عددی مالک‌های ربات (برای پنل مالک و اعلان گروه جدید)؛ چند مالک با ویرگول جدا شوند.
OWNER_IDS: List[int] = []
for _owner_raw in os.getenv("VIBE_OWNER_USER_ID", "").replace("،", ",").split(","):
    if not _owner_raw.strip():
        continue
    try:
        OWNER_IDS.append(int(_owner_raw.strip()))
    except ValueError:
        logging.warning("VIBE_OWNER_USER_ID باید فقط عدد باشد؛ مقدار نامعتبر نادیده گرفته شد.")

DATABASE_URL: str = os.getenv("DATABASE_URL", "sqlite:///bot_data.db").strip()

# Log to stdout so Gerdoo's log viewer captures startup errors and tracebacks.
logging.basicConfig(
    format="%(asctime)s | %(levelname)s | %(name)s | %(message)s",
    level=os.getenv("LOG_LEVEL", "INFO").upper(),
    handlers=[logging.StreamHandler(sys.stdout)],
    force=True,
)
if not BOT_TOKEN:
    logging.critical("CONFIG ERROR: VIBE_BOT_TOKEN is missing. Add it in Gerdoo > Environment Variables.")
    sys.exit(2)

# Suppress excessive logging from the httpx library (used by python-telegram-bot)
logging.getLogger("httpx").setLevel(logging.WARNING)

# Create a logger instance for this module.
logger = logging.getLogger(__name__)

# Keep a non-blocking OS lock for this token. This prevents accidental duplicate
# workers when a host starts the same app twice on a shared filesystem. It cannot
# coordinate separate machines/containers with isolated filesystems; those must
# still be reduced to one replica in the hosting panel.
_INSTANCE_LOCK_HANDLE = None

def acquire_single_instance_lock() -> None:
    global _INSTANCE_LOCK_HANDLE
    token_fingerprint = hashlib.sha256(BOT_TOKEN.encode("utf-8")).hexdigest()[:20]
    lock_path = os.getenv(
        "BOT_LOCK_FILE",
        os.path.join(tempfile.gettempdir(), f"digi_anti_{token_fingerprint}.lock"),
    )
    os.makedirs(os.path.dirname(os.path.abspath(lock_path)), exist_ok=True)
    handle = open(lock_path, "a+", encoding="utf-8")
    if fcntl is None:
        # On non-Linux development systems, retain the handle and rely on the
        # hosting platform's single-replica setting.
        _INSTANCE_LOCK_HANDLE = handle
        return
    try:
        fcntl.flock(handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        handle.close()
        raise RuntimeError(
            "Another DIGI ANTI process using this bot token is already running "
            "on this host. Stop the old process and keep only one instance."
        )
    handle.seek(0)
    handle.truncate()
    handle.write(f"pid={os.getpid()}\n")
    handle.flush()
    _INSTANCE_LOCK_HANDLE = handle

def release_single_instance_lock() -> None:
    global _INSTANCE_LOCK_HANDLE
    if _INSTANCE_LOCK_HANDLE is None:
        return
    try:
        if fcntl is not None:
            fcntl.flock(_INSTANCE_LOCK_HANDLE.fileno(), fcntl.LOCK_UN)
        _INSTANCE_LOCK_HANDLE.close()
    finally:
        _INSTANCE_LOCK_HANDLE = None

# --- [ 1. Database Setup with SQLAlchemy Models ] ---
# SQLAlchemy is an Object Relational Mapper (ORM) that simplifies database interactions
# by mapping Python objects to database tables.

Base = declarative_base() # Base class for our declarative models

class Group(Base):
    """
    Represents a Telegram group chat managed by the bot.
    Stores various settings specific to each group.
    """
    __tablename__ = "groups" # Name of the database table

    id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False,
                                    comment="Telegram chat ID of the group")
    title: Mapped[str] = mapped_column(String(255), nullable=False,
                                       comment="Current title of the group chat")
    welcome_message: Mapped[Optional[str]] = mapped_column(Text, default=None,
                                                          comment="Custom welcome message for new members")
    rules_message: Mapped[Optional[str]] = mapped_column(Text, default=None,
                                                         comment="Custom rules message for the group")
    anti_flood_enabled: Mapped[bool] = mapped_column(Boolean, default=True,
                                                     comment="Boolean flag: Is anti-flood system enabled?")
    anti_flood_limit: Mapped[int] = mapped_column(Integer, default=5,
                                                  comment="Max messages allowed in anti_flood_time interval")
    anti_flood_time: Mapped[int] = mapped_column(Integer, default=10,
                                                 comment="Time interval in seconds for anti-flood limit")
    welcome_enabled: Mapped[bool] = mapped_column(Boolean, default=True,
                                                  comment="Boolean flag: Is welcome message enabled?")
    rules_enabled: Mapped[bool] = mapped_column(Boolean, default=True,
                                                comment="Boolean flag: Are rules message enabled?")
    mute_on_warn_count: Mapped[int] = mapped_column(Integer, default=3,
                                                    comment="Number of warns before a user is automatically muted")
    ban_on_warn_count: Mapped[int] = mapped_column(Integer, default=5,
                                                   comment="Number of warns before a user is automatically banned")
    last_updated: Mapped[datetime] = mapped_column(DateTime, default=lambda: utcnow(), onupdate=lambda: utcnow(),
                                                   comment="Timestamp of the last update to group settings")
    
    # Media lock settings (new features)
    lock_photos: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock photo messages")
    lock_videos: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock video messages")
    lock_links: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock messages with links")
    lock_forwards: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock forwarded messages")
    lock_stickers: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock sticker messages")
    lock_gifs: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock GIF messages")
    lock_voice: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock voice messages")
    lock_documents: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock document messages")
    lock_videonotes: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock video note messages")
    lock_polls: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock poll messages")
    lock_games: Mapped[bool] = mapped_column(Boolean, default=False, comment="Lock game messages")

    # Anti-spam for new members (new feature)
    restrict_new_members: Mapped[bool] = mapped_column(Boolean, default=False,
                                                       comment="New members can only send text for a duration")
    restrict_duration_minutes: Mapped[int] = mapped_column(Integer, default=5,
                                                          comment="Duration in minutes for new member restriction")

    def __repr__(self):
        return f"<Group(id={self.id}, title='{self.title}')>"

class GroupOwner(Base):
    """Known owner-to-group relation, learned when the bot is added to a group."""
    __tablename__ = "group_owners"
    id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    group_id: Mapped[int] = mapped_column(BigInteger, ForeignKey("groups.id"), nullable=False, index=True)
    owner_id: Mapped[int] = mapped_column(BigInteger, nullable=False, index=True)
    __table_args__ = (UniqueConstraint("group_id", "owner_id", name="uq_group_owner"),)

class User(Base):
    """
    Represents a Telegram user known to the bot.
    Stores basic user information.
    """
    __tablename__ = "users"

    id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False,
                                    comment="Telegram user ID")
    first_name: Mapped[str] = mapped_column(String(255), nullable=False,
                                           comment="User's first name")
    last_name: Mapped[Optional[str]] = mapped_column(String(255), default=None,
                                                     comment="User's last name (optional)")
    username: Mapped[Optional[str]] = mapped_column(String(255), default=None,
                                                   comment="User's username (optional)")
    is_bot: Mapped[bool] = mapped_column(Boolean, default=False,
                                         comment="True if the user is a bot")
    reputation: Mapped[int] = mapped_column(Integer, default=0,
                                            comment="User's reputation score (new feature)")
    last_activity: Mapped[datetime] = mapped_column(DateTime, default=lambda: utcnow(), onupdate=lambda: utcnow(),
                                                    comment="Timestamp of the user's last activity")

    def __repr__(self):
        return f"<User(id={self.id}, username='{self.username or self.first_name}')>"

class GroupUser(Base):
    """
    Associates a user with a specific group and stores group-specific data
    for that user, such as warn counts, mute status, and anti-flood counters.
    """
    __tablename__ = "group_users"

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    group_id: Mapped[int] = mapped_column(BigInteger, ForeignKey("groups.id"), nullable=False, index=True,
                                          comment="Foreign key to the Group table")
    user_id: Mapped[int] = mapped_column(BigInteger, ForeignKey("users.id"), nullable=False, index=True,
                                         comment="Foreign key to the User table")
    warns: Mapped[int] = mapped_column(Integer, default=0,
                                       comment="Number of warns for the user in this group")
    is_muted: Mapped[bool] = mapped_column(Boolean, default=False,
                                           comment="Boolean flag: Is the user currently muted in this group?")
    mute_until: Mapped[Optional[datetime]] = mapped_column(DateTime, default=None,
                                                           comment="Timestamp until which the user is muted")
    last_message_time: Mapped[Optional[datetime]] = mapped_column(DateTime, default=None,
                                                                  comment="Timestamp of the user's last message for anti-flood")
    message_count_in_interval: Mapped[int] = mapped_column(Integer, default=0,
                                                          comment="Message count for anti-flood in the current interval")
    
    # Relationships for easier access
    group: Mapped["Group"] = relationship("Group", backref="group_users")
    user: Mapped["User"] = relationship("User", backref="group_users")

    def __repr__(self):
        return f"<GroupUser(group_id={self.group_id}, user_id={self.user_id}, warns={self.warns}, is_muted={self.is_muted})>"

class ForbiddenWord(Base):
    """
    Stores words that are forbidden in a specific group.
    Messages containing these words will be deleted.
    """
    __tablename__ = "forbidden_words"

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    group_id: Mapped[int] = mapped_column(BigInteger, ForeignKey("groups.id"), nullable=False, index=True,
                                          comment="Foreign key to the Group table")
    word: Mapped[str] = mapped_column(String(255), nullable=False,
                                      comment="The forbidden word (stored in lowercase)")
    
    # Ensure a word is unique per group
    __table_args__ = (
        UniqueConstraint('group_id', 'word', name='_group_word_uc'),
    )

    def __repr__(self):
        return f"<ForbiddenWord(group_id={self.group_id}, word='{self.word}')>"

class AdminLog(Base):
    """
    Records moderation actions performed by administrators in groups.
    (New feature for accountability and history tracking).
    """
    __tablename__ = "admin_logs"

    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    group_id: Mapped[int] = mapped_column(BigInteger, ForeignKey("groups.id"), nullable=False, index=True,
                                          comment="ID of the group where the action occurred")
    admin_id: Mapped[int] = mapped_column(BigInteger, ForeignKey("users.id"), nullable=False,
                                          comment="ID of the admin who performed the action")
    target_user_id: Mapped[int] = mapped_column(BigInteger, ForeignKey("users.id"), nullable=True,
                                                 comment="ID of the user affected by the action (if any)")
    action: Mapped[str] = mapped_column(String(50), nullable=False,
                                        comment="Type of action (e.g., 'warn', 'mute', 'ban', 'kick', 'add_filter')")
    reason: Mapped[Optional[str]] = mapped_column(Text, default=None,
                                                  comment="Reason for the moderation action")
    timestamp: Mapped[datetime] = mapped_column(DateTime, default=lambda: utcnow(),
                                                comment="Time when the action was performed")

    # Relationships for easier access to admin and target user details
    admin: Mapped["User"] = relationship("User", foreign_keys=[admin_id], backref="performed_actions")
    target_user: Mapped["User"] = relationship("User", foreign_keys=[target_user_id], backref="received_actions")
    group: Mapped["Group"] = relationship("Group", backref="admin_logs")

    def __repr__(self):
        return f"<AdminLog(group_id={self.group_id}, admin_id={self.admin_id}, action='{self.action}')>"

# Initialize the SQLAlchemy engine for connecting to the database.
# پردازش هم‌زمان: محدودیت کوچک استخر اتصال نباید کل ربات را قفل کند
_pool_options = ({"poolclass": NullPool} if DATABASE_URL.startswith("sqlite")
                 else {"pool_size": 20, "max_overflow": -1, "pool_pre_ping": True})
engine = create_engine(DATABASE_URL, **_pool_options)
if DATABASE_URL.startswith("sqlite"):
    @event.listens_for(engine, "connect")
    def _sqlite_fast_mode(dbapi_connection, _record):
        cursor = dbapi_connection.cursor()
        try:
            mode = cursor.execute("PRAGMA journal_mode=WAL").fetchone()
            if mode and str(mode[0]).lower() == "wal":
                cursor.execute("PRAGMA synchronous=NORMAL")  # با WAL امن و چند برابر سریع‌تر
            cursor.execute("PRAGMA busy_timeout=5000")
        except Exception as exc:  # برخی هاست‌ها WAL را پشتیبانی نمی‌کنند؛ حالت عادی ادامه می‌یابد
            logger.warning("SQLite fast mode unavailable: %s", exc)
        finally:
            cursor.close()
# Create all defined tables in the database if they do not already exist.
class OwnerNotice(Base):
    """کدام مالک ربات از کدام گروه باخبر شده است (owner_id=0 یعنی گروه قدیمی)."""
    __tablename__ = "owner_notices"
    group_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)
    owner_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)


_first_notice_run = not inspect(engine).has_table("owner_notices")
Base.metadata.create_all(engine)
if _first_notice_run:  # گروه‌هایی که از قبل ثبت شده‌اند دوباره اعلان نشوند
    with engine.begin() as _conn:
        _conn.exec_driver_sql("INSERT INTO owner_notices (group_id, owner_id) SELECT id, 0 FROM groups")

# Create a session factory for creating new database session objects.
# autoflush=False تا قفل نوشتن دیتابیس هنگام انتظار برای API باز نماند
Session = sessionmaker(bind=engine, autoflush=False)

# --- [ 2. Database Helper Functions ] ---
# These functions abstract common database operations, making the handlers cleaner.

def get_session():
    """
    Provides a new SQLAlchemy session object.
    It's crucial to close the session after use using `session.close()`.
    """
    return Session()

async def get_or_create_group(session, chat_id: int, chat_title: str) -> Group:
    """
    Retrieves an existing Group object by its Telegram chat ID or creates a new one
    if it doesn't exist. Commits the session if a new group is created.
    """
    group = session.query(Group).filter_by(id=chat_id).first()
    if not group:
        group = Group(id=chat_id, title=chat_title or "گروه")
        session.add(group)
        try:
            session.commit()
            logger.info(f"New group added to DB: {group.title} ({group.id})")
        except SQLAlchemyError as e:
            session.rollback()
            logger.error(f"Error creating new group {chat_id}: {e}")
            raise
    elif chat_title and group.title != chat_title:
        group.title = chat_title
        session.commit()
    return group

async def get_or_create_user(session, user_data: Dict[str, Any]) -> User:
    """
    Retrieves an existing User object by its Telegram user ID or creates a new one.
    Also updates user details (first_name, last_name, username) and last_activity timestamp.
    Commits the session if a new user is created or an existing one is updated.
    """
    user = session.query(User).filter_by(id=user_data['id']).first()
    if not user:
        user = User(
            id=user_data['id'],
            first_name=user_data.get('first_name'),
            last_name=user_data.get('last_name'),
            username=user_data.get('username'),
            is_bot=user_data.get('is_bot', False)
        )
        session.add(user)
        try:
            session.commit()
            logger.info(f"New user added to DB: {user.username or user.first_name} ({user.id})")
        except SQLAlchemyError as e:
            session.rollback()
            logger.error(f"Error creating new user {user_data['id']}: {e}")
            raise
    else:
        # Update user info in case it changed (e.g., username, name change)
        updated = False
        if user.first_name != user_data.get('first_name'):
            user.first_name = user_data.get('first_name')
            updated = True
        if user.last_name != user_data.get('last_name'):
            user.last_name = user_data.get('last_name')
            updated = True
        if user.username != user_data.get('username'):
            user.username = user_data.get('username')
            updated = True
        if user.is_bot != user_data.get('is_bot', False):
            user.is_bot = user_data.get('is_bot', False)
            updated = True
        
        user.last_activity = utcnow() # Always update last activity

        try:
            session.commit()
            if updated:
                logger.debug(f"User {user.id} information updated.")
        except SQLAlchemyError as e:
            session.rollback()
            logger.error(f"Error updating user {user.id}: {e}")
            raise
    return user

async def get_or_create_group_user(session, group_id: int, user_id: int) -> GroupUser:
    """
    Retrieves an existing GroupUser association or creates a new one.
    Commits the session if a new association is created.
    """
    group_user = session.query(GroupUser).filter_by(group_id=group_id, user_id=user_id).first()
    if not group_user:
        group_user = GroupUser(group_id=group_id, user_id=user_id)
        session.add(group_user)
        try:
            session.commit()
            logger.info(f"New GroupUser association created for group {group_id} and user {user_id}")
        except SQLAlchemyError as e:
            session.rollback()
            logger.error(f"Error creating new GroupUser for {group_id}/{user_id}: {e}")
            raise
    return group_user

async def update_group_settings(session, group_id: int, **kwargs) -> Optional[Group]:
    """
    Updates specific settings for a given group.
    Uses keyword arguments to update multiple fields dynamically.
    Commits the session if updates are made.
    """
    group = session.query(Group).filter_by(id=group_id).first()
    if group:
        for key, value in kwargs.items():
            if hasattr(group, key):
                setattr(group, key, value)
        try:
            session.commit()
            logger.info(f"Group {group_id} settings updated: {kwargs}")
        except SQLAlchemyError as e:
            session.rollback()
            logger.error(f"Error updating group {group_id} settings: {e}")
            raise
    return group

async def add_forbidden_word(session, group_id: int, word: str) -> bool:
    """
    Adds a forbidden word to a group's filter list.
    Returns True if added, False if it already exists.
    Commits the session if a new word is added.
    """
    existing_word = session.query(ForbiddenWord).filter_by(group_id=group_id, word=word.lower()).first()
    if existing_word:
        return False
    new_word = ForbiddenWord(group_id=group_id, word=word.lower())
    session.add(new_word)
    try:
        session.commit()
        logger.info(f"Forbidden word '{word}' added for group {group_id}")
        return True
    except SQLAlchemyError as e:
        session.rollback()
        logger.error(f"Error adding forbidden word '{word}' to group {group_id}: {e}")
        raise

async def remove_forbidden_word(session, group_id: int, word: str) -> bool:
    """
    Removes a forbidden word from a group's filter list.
    Returns True if removed, False if not found.
    Commits the session if a word is removed.
    """
    forbidden_word = session.query(ForbiddenWord).filter_by(group_id=group_id, word=word.lower()).first()
    if forbidden_word:
        session.delete(forbidden_word)
        try:
            session.commit()
            logger.info(f"Forbidden word '{word}' removed for group {group_id}")
            return True
        except SQLAlchemyError as e:
            session.rollback()
            logger.error(f"Error removing forbidden word '{word}' from group {group_id}: {e}")
            raise
    return False

async def get_forbidden_words(session, group_id: int) -> List[str]:
    """
    Retrieves all forbidden words for a specific group.
    """
    words = session.query(ForbiddenWord).filter_by(group_id=group_id).all()
    return [fw.word for fw in words]

async def log_admin_action(session, group_id: int, admin_id: int, action: str,
                           target_user_id: Optional[int] = None, reason: Optional[str] = None) -> None:
    """
    Logs an administrative action to the AdminLog table.
    Commits the session after logging the action.
    """
    for uid in {admin_id, target_user_id} - {None}:
        if session.get(User, uid) is None:
            session.add(User(id=uid, first_name="کاربر"))
    if session.get(Group, group_id) is None:
        session.add(Group(id=group_id, title="گروه"))
    session.flush()
    admin_log_entry = AdminLog(
        group_id=group_id,
        admin_id=admin_id,
        target_user_id=target_user_id,
        action=action,
        reason=reason,
        timestamp=utcnow()
    )
    session.add(admin_log_entry)
    try:
        session.commit()
        logger.info(f"Admin action logged: Group={group_id}, Admin={admin_id}, Action={action}, Target={target_user_id}")
    except SQLAlchemyError as e:
        session.rollback()
        logger.error(f"Error logging admin action: {e}")
        raise

# --- [ 3. Utility Functions and Decorators ] ---
# Helper functions and decorators to simplify handler logic and manage permissions.

T = TypeVar('T') # Type variable for decorator typing

def get_user_mention(user: Any) -> str:
    """
    Generates an HTML-formatted mention string for a Telegram user.
    Handles different user object types (database User model, or dict from Update.effective_user).
    """
    if isinstance(user, User):
        if user.username:
            return f"@{user.username}"
        return f"<a href='tg://user?id={user.id}'>{html.escape(user.first_name or 'کاربر')}</a>"
    elif isinstance(user, dict): # For Update.effective_user.to_dict()
        if user.get('username'):
            return f"@{user['username']}"
        return f"<a href='tg://user?id={user['id']}'>{html.escape(user.get('first_name') or 'کاربر')}</a>"
    elif hasattr(user, 'id') and hasattr(user, 'first_name'): # For telegram.User object directly
        if hasattr(user, 'username') and user.username:
            return f"@{user.username}"
        return f"<a href='tg://user?id={user.id}'>{html.escape(user.first_name or 'کاربر')}</a>"
    return "کاربر ناشناس" # Fallback

def parse_time_duration(duration_str: str) -> Optional[timedelta]:
    """Parse "30m", "1h", "7d" or a plain number of minutes."""
    text = (duration_str or "").lower().strip()
    units = {"m": "minutes", "h": "hours", "d": "days"}
    try:
        if text and text[-1] in units:
            result = timedelta(**{units[text[-1]]: int(text[:-1])})
        else:
            result = timedelta(minutes=int(text))
    except (ValueError, OverflowError):
        return None
    return result if timedelta(0) < result <= timedelta(days=366) else None

_STATUS_CACHE: Dict[Tuple[int, int], Tuple[float, ChatMember]] = {}
STATUS_CACHE_TTL = 30.0


def invalidate_status_cache(chat_id: int) -> None:
    for key in [k for k in _STATUS_CACHE if k[0] == chat_id]:
        _STATUS_CACHE.pop(key, None)


async def get_member_cached(chat_id: int, user_id: int, context: ContextTypes.DEFAULT_TYPE,
                            fresh: bool = False) -> ChatMember:
    """عضویت کاربر را ۳۰ ثانیه نگه می‌دارد تا هر دستور چند بار از سرور سؤال نکند."""
    key = (chat_id, user_id)
    hit = _STATUS_CACHE.get(key)
    now = time.monotonic()
    if not fresh and hit and now - hit[0] < STATUS_CACHE_TTL:
        return hit[1]
    member = await context.bot.get_chat_member(chat_id, user_id)
    if len(_STATUS_CACHE) > 5000:
        _STATUS_CACHE.clear()
    _STATUS_CACHE[key] = (now, member)
    return member


def member_allows(member: ChatMember, permission: str) -> bool:
    return member.status == ChatMemberStatus.OWNER or (
        member.status == ChatMemberStatus.ADMINISTRATOR and bool(getattr(member, permission, False)))


async def get_member_for_permission(chat_id: int, user_id: int, permission: str,
                                    context: ContextTypes.DEFAULT_TYPE) -> ChatMember:
    member = await get_member_cached(chat_id, user_id, context)
    if not member_allows(member, permission):  # شاید همین الان دسترسی داده شده باشد
        member = await get_member_cached(chat_id, user_id, context, fresh=True)
    return member


async def _is_admin_cached(chat_id: int, user_id: int, context: ContextTypes.DEFAULT_TYPE, quiet: bool) -> bool:
    try:
        member = await get_member_cached(chat_id, user_id, context)
    except TelegramError as e:
        (logger.info if quiet else logger.warning)(f"Could not get chat member status for {user_id} in chat {chat_id}: {e}")
        return False
    return member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)


async def safe_answer(query, *args, **kwargs) -> None:
    """خطای پاسخ دکمه (مثلاً دکمه‌ی قدیمی) نباید کار خود دکمه را متوقف کند."""
    try:
        await query.answer(*args, **kwargs)
    except TelegramError as e:
        logger.info("Could not answer callback: %s", e)


async def on_member_changed(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    if update.effective_chat:
        invalidate_status_cache(update.effective_chat.id)


class PerChatProcessor(BaseUpdateProcessor):
    """گروه‌های مختلف هم‌زمان پردازش می‌شوند؛ پیام‌های یک گروه به ترتیب."""

    def __init__(self, max_concurrent_updates: int = 256) -> None:
        super().__init__(max_concurrent_updates)
        self._locks: Dict[int, asyncio.Lock] = {}

    async def do_process_update(self, update, coroutine) -> None:
        chat = getattr(update, "effective_chat", None)
        if chat is None:
            await coroutine
            return
        async with self._locks.setdefault(chat.id, asyncio.Lock()):
            await coroutine

    async def initialize(self) -> None:
        pass

    async def shutdown(self) -> None:
        pass


async def is_user_admin_or_owner(chat_id: int, user_id: int, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """آیا کاربر ادمین/مالک گروه است؟ (نتیجه ۳۰ ثانیه کش می‌شود تا برای هر پیام تماس API نباشد)"""
    return await _is_admin_cached(chat_id, user_id, context, quiet=False)


async def is_bot_admin(chat_id: int, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """آیا ربات در گروه ادمین است؟ (کش‌شده)"""
    return await _is_admin_cached(chat_id, context.bot.id, context, quiet=False)

async def get_bot_admin_permissions(chat_id: int, context: ContextTypes.DEFAULT_TYPE) -> Optional[ChatMemberAdministrator]:
    """
    Retrieves the bot's administrative permissions in the given chat.
    Returns ChatMemberAdministrator object if bot is admin, None otherwise.
    """
    try:
        bot_member: ChatMember = await get_member_cached(chat_id, context.bot.id, context)
        if isinstance(bot_member, ChatMemberAdministrator):
            return bot_member
        elif isinstance(bot_member, ChatMemberOwner):
            return SimpleNamespace(can_change_info=True, can_delete_messages=True,
                                   can_restrict_members=True, can_pin_messages=True)
        return None
    except TelegramError as e:
        logger.error(f"Could not get bot admin permissions in chat {chat_id}: {e}")
        return None

def require_admin_permission(permission: str):
    """
    Decorator to restrict command usage to group administrators with specific permissions.
    E.g., @require_admin_permission("can_restrict_members") for /ban, /mute.
    """
    def decorator(func: Callable[[Update, ContextTypes.DEFAULT_TYPE, Any], Any]) -> Callable[[Update, ContextTypes.DEFAULT_TYPE, Any], Any]:
        @wraps(func)
        async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE, *args, **kwargs):
            if not update.effective_chat or not update.effective_user:
                return

            chat_id = update.effective_chat.id
            user_id = update.effective_user.id

            if update.effective_chat.type == ChatType.PRIVATE:
                await update.message.reply_text("این دستور فقط در گروه‌ها قابل استفاده است.")
                return

            # دسترسی ربات و کاربر هم‌زمان و از کش خوانده می‌شود
            try:
                bot_member, member = await asyncio.gather(
                    get_member_for_permission(chat_id, context.bot.id, permission, context),
                    get_member_for_permission(chat_id, user_id, permission, context),
                )
            except TelegramError as e:
                logger.warning("Permission check failed in %s: %s", chat_id, e)
                await update.message.reply_text("❗️ بررسی دسترسی انجام نشد؛ دوباره امتحان کنید.")
                return

            if not member_allows(bot_member, permission):
                await update.message.reply_text(
                    f"من برای انجام این کار به دسترسی ادمین <b>«{PERMISSION_NAMES.get(permission, permission)}»</b> نیاز دارم. لطفاً مطمئن شوید که به من این دسترسی را داده‌اید.",
                    parse_mode=ParseMode.HTML
                )
                return
            if member_allows(member, permission):
                return await func(update, context, *args, **kwargs)
            await update.message.reply_text("شما اجازه استفاده از این دستور را ندارید. فقط ادمین‌ها با دسترسی کافی می‌توانند.")
        return wrapper
    return decorator

async def extract_target_user_id(update: Update, context: ContextTypes.DEFAULT_TYPE, args: List[str]) -> Optional[int]:
    """Target from a reply, a numeric ID, or the @username of a user the bot has seen."""
    reply = update.message.reply_to_message
    if reply and reply.from_user:
        return reply.from_user.id
    if args:
        arg = args[0]
        try:
            return int(arg)
        except ValueError:
            pass
        if arg.startswith("@"):
            session = get_session()
            try:
                user = session.query(User).filter(User.username.ilike(arg[1:].replace("_", "\\_"), escape="\\")).order_by(User.last_activity.desc()).first()
                if user:
                    return user.id
            finally:
                session.close()
    await update.message.reply_text("لطفاً به پیام کاربر ریپلای کنید، یا شناسه عددی / نام کاربری او را وارد کنید.")
    return None

async def get_user_info_from_telegram(context: ContextTypes.DEFAULT_TYPE, chat_id: int, user_id: int) -> Optional[Dict[str, Any]]:
    """Fetch a user's details through their membership in this chat."""
    try:
        member = await context.bot.get_chat_member(chat_id, user_id)
        return member.user.to_dict()
    except TelegramError as e:
        logger.warning(f"Could not get info for user {user_id} in chat {chat_id}: {e}")
        return None

def command_args_after_target(update: Update, context: ContextTypes.DEFAULT_TYPE) -> List[str]:
    """When replying, no argument is used up by the target."""
    reply = update.message.reply_to_message
    return list(context.args) if reply and reply.from_user else list(context.args[1:])

_FLOOD: Dict[Tuple[int, int], Dict[str, Any]] = {}


def register_flood_message(chat_id: int, user_id: int, limit: int, window: int) -> int:
    """0 = عادی، 1 = فلود تازه شروع شد (اخطار بده)، 2 = ادامه‌ی همان فلود (فقط حذف کن)."""
    now = time.monotonic()
    state = _FLOOD.get((chat_id, user_id))
    if state is None:
        if len(_FLOOD) > 5000:
            for key in [k for k, v in _FLOOD.items() if now - v["last"] > 120]:
                _FLOOD.pop(key, None)
        state = {"times": deque(), "blocked_until": 0.0, "last": now}
        _FLOOD[(chat_id, user_id)] = state
    state["last"] = now
    if now < state["blocked_until"]:
        return 2
    times = state["times"]
    while times and now - times[0] > window:
        times.popleft()
    times.append(now)
    if len(times) > limit:
        times.clear()
        state["blocked_until"] = now + window
        return 1
    return 0


async def delete_message_later(message: Any, seconds: float) -> None:
    await asyncio.sleep(seconds)
    try:
        await message.delete()
    except TelegramError:
        pass


def full_permissions() -> ChatPermissions:
    return ChatPermissions(
        can_send_messages=True, can_send_audios=True, can_send_documents=True,
        can_send_photos=True, can_send_videos=True, can_send_video_notes=True,
        can_send_voice_notes=True, can_send_polls=True, can_send_other_messages=True,
        can_add_web_page_previews=True, can_invite_users=True,
    )

def set_mute_state(chat_id: int, user_id: int, muted: bool, until: Optional[datetime] = None) -> None:
    session = get_session()
    try:
        row = session.query(GroupUser).filter_by(group_id=chat_id, user_id=user_id).first()
        if row:
            row.is_muted, row.mute_until = muted, until
            session.commit()
    finally:
        session.close()

def delete_group_data(session, chat_id: int) -> None:
    for model in (GroupOwner, GroupUser, ForbiddenWord, AdminLog, OwnerNotice):
        session.query(model).filter_by(group_id=chat_id).delete()
    session.query(Group).filter_by(id=chat_id).delete()
    session.commit()

async def delete_one(context: ContextTypes.DEFAULT_TYPE, chat_id: int, message_id: int) -> bool:
    for _ in range(3):
        try:
            await context.bot.delete_message(chat_id, message_id)
            return True
        except RetryAfter as e:
            wait = e.retry_after
            await asyncio.sleep(wait.total_seconds() if isinstance(wait, timedelta) else wait)
        except TelegramError:
            return False
    return False

async def purge_all_messages(context: ContextTypes.DEFAULT_TYPE, chat_id: int, admin_id: int, last_id: int) -> None:
    """از آخرین پیام به عقب، دسته‌های ۱۰۰تایی حذف می‌شوند."""
    deleted_any, empty_batches, high = False, 0, last_id
    try:
        # بعد از ۱۰ دسته‌ی پشت‌سرهم بدون حذف (پیام‌های قدیمی/ناموجود) متوقف می‌شود
        while high > 0 and empty_batches < 10:
            ids = list(range(max(1, high - 99), high + 1))
            try:
                await context.bot.delete_messages(chat_id, ids)
                ok = True
            except TelegramError:
                ok = False
                for i in range(0, len(ids), 10):
                    results = await asyncio.gather(*(delete_one(context, chat_id, m) for m in ids[i:i + 10]))
                    ok = ok or any(results)
            deleted_any = deleted_any or ok
            empty_batches = 0 if ok else empty_batches + 1
            high -= 100

        text = "🗑️ پاکسازی پیام‌های گروه انجام شد." if deleted_any else "⚠️ هیچ پیامی حذف نشد."
        temp_msg = await context.bot.send_message(chat_id, text)
        context.application.create_task(delete_message_later(temp_msg, 5))
        session = get_session()
        try:
            await log_admin_action(session, chat_id, admin_id, "purge_messages", reason="Purged whole chat")
        finally:
            session.close()
    except TelegramError as e:
        logger.warning("Purge failed in chat %s: %s", chat_id, e)
    finally:
        context.bot_data.get("purging", set()).discard(chat_id)

async def delete_many(context: ContextTypes.DEFAULT_TYPE, chat_id: int, ids: List[int]) -> None:
    """Bulk delete, falling back to one-by-one if the server lacks deleteMessages."""
    try:
        await context.bot.delete_messages(chat_id, ids)
    except TelegramError:
        deleted, error = 0, None
        for message_id in ids:
            try:
                await context.bot.delete_message(chat_id, message_id)
                deleted += 1
            except TelegramError as e:
                error = e
        if not deleted and error:
            raise error

# --- [ 4. Command Handlers (Core Bot Functionality) ] ---
# These functions respond to specific commands issued by users.

SUPPORT_GROUP_URL = os.getenv("VIBE_SUPPORT_GROUP_URL", "").strip()
if not SUPPORT_GROUP_URL.startswith(("https://", "http://")):
    SUPPORT_GROUP_URL = "https://vibegram.chat/DigiantiGrup"


def home_screen(first_name: str = ""):
    safe_name = html.escape(first_name or "دوست عزیز")
    text = (
        f"🌹 سلام <b>{safe_name}</b> عزیز!\n"
        "به بهترین ربات مدیریت گروه DIGI ANTI خوش آمدید!\n"
        "🟩 دستیار قدرتمند برای نظم و امنیت گروه‌ها\n"
        "🟩 ابزارهای حرفه‌ای مدیریت در دسترس شماست\n\n"
        "<b>ویژگی‌های کلیدی:</b>\n"
        "✅ پاسخ‌دهی سریع به دستورات\n"
        "✅ مدیریت کاربران و کنترل دسترسی اعضا\n"
        "✅ ضداسپم و کنترل پیام‌های مزاحم\n"
        "✅ فیلتر کلمات و مدیریت رسانه‌ها\n"
        "✅ قفل لینک، فایل، فوروارد و سایر محتواها\n"
        "✅ سیستم اخطار، سکوت و مسدودسازی\n"
        "✅ تنظیمات اختصاصی برای هر گروه\n\n"
        "<b>نصب و راه‌اندازی:</b>\n"
        "۱. ربات را به گروه خود اضافه کنید.\n"
        "۲. دسترسی ادمین موردنیاز را به ربات بدهید.\n"
        "۳. روی «🔵 کلیک کنید | انتخاب گروه» بزنید.\n\n"
        "در صورت بروز مشکل، از بخش پشتیبانی کمک بگیرید.\n"
        "<b>—— DOGI ——</b>"
    )
    keyboard = [
        [InlineKeyboardButton("❤️ گروه پشتیبانی", callback_data="ui_support")],
        [InlineKeyboardButton("⚙️ تنظیمات گروه", callback_data="ui_groups"), InlineKeyboardButton("➕ افزودن ربات به گروه", callback_data="ui_add")],
        [InlineKeyboardButton("🇮🇷 language", callback_data="ui_language"), InlineKeyboardButton("📚 راهنمای ربات", callback_data="ui_help")],
        [InlineKeyboardButton("🔵 کلیک کنید | انتخاب گروه", callback_data="ui_groups")],
    ]
    return text, InlineKeyboardMarkup(keyboard)


async def start_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """Display the same home screen for every /start request."""
    if not update.effective_user or not update.effective_chat or not update.message:
        return
    if update.effective_chat.type != ChatType.PRIVATE:
        session = get_session()
        try:
            await get_or_create_group(session, update.effective_chat.id, update.effective_chat.title or "گروه")
            await update.message.reply_text(
                "سلام! برای مدیریت این گروه، ربات باید ادمین باشد.\n"
                "برای مشاهده راهنما در گفتگوی خصوصی ربات /start را بزنید."
            )
        finally:
            session.close()
        return
    text, markup = home_screen(update.effective_user.first_name)
    markup = with_owner_button(markup, update.effective_user.id)
    await update.message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)


async def start_command_from_callback(q) -> None:
    """Return to exactly the same home content and buttons as /start."""
    first_name = q.from_user.first_name if q.from_user else ""
    text, markup = home_screen(first_name)
    markup = with_owner_button(markup, q.from_user.id if q.from_user else None)
    await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)


async def show_owned_groups(q, user_id: int, context: ContextTypes.DEFAULT_TYPE) -> None:
    """Find known groups where Telegram currently confirms this user is the creator."""
    session = get_session()
    try:
        known_groups = session.query(Group).order_by(Group.title.asc()).all()
        owned = []
        limit = asyncio.Semaphore(10)

        async def check_owner(group_id: int) -> bool:
            async with limit:
                try:
                    member = await context.bot.get_chat_member(group_id, user_id)
                    return member.status == ChatMemberStatus.OWNER
                except TelegramError as exc:
                    logger.info("Could not verify user %s in known group %s: %s", user_id, group_id, exc)
                    return False

        results = await asyncio.gather(*(check_owner(g.id) for g in known_groups))
        for group, is_owner in zip(known_groups, results):
            if is_owner:
                if not session.query(GroupOwner).filter_by(group_id=group.id, owner_id=user_id).first():
                    session.add(GroupOwner(group_id=group.id, owner_id=user_id))
                    session.commit()
                owned.append(group)
            else:
                # Remove stale cached ownership so a transferred group is not shown.
                session.query(GroupOwner).filter_by(group_id=group.id, owner_id=user_id).delete()
                session.commit()

        if not owned:
            text = (
                "هنوز گروهی که مالک آن باشید و ربات نیز در آن عضو باشد پیدا نشد.\n\n"
                "ربات را به گروه اضافه کنید و سپس دوباره این بخش را باز کنید.\n"
                "فقط گروه‌هایی نمایش داده می‌شوند که مالکیت شما از طریق API تلگرام تأیید شود."
            )
            await q.edit_message_text(text, reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_home")]
            ]))
            return
        rows = [[InlineKeyboardButton(f"👥 {g.title[:45]}", callback_data=f"ui_group:{g.id}")] for g in owned]
        rows.append([InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_home")])
        await q.edit_message_text(
            "گروه‌هایی که مالک آن‌ها هستید:",
            reply_markup=InlineKeyboardMarkup(rows),
        )
    finally:
        session.close()


async def ui_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """Private menu navigation."""
    q = update.callback_query
    if not q or not q.from_user:
        return
    if not q.message or q.message.chat.type != ChatType.PRIVATE:
        await safe_answer(q, "این منو فقط در گفتگوی خصوصی ربات قابل استفاده است.", show_alert=True)
        return
    await safe_answer(q)
    data = q.data or ""
    user_id = q.from_user.id

    if data.startswith(("ui_locks:", "ui_lists:", "ui_advanced:", "ui_toggle:")):
        try:
            member = await context.bot.get_chat_member(int(data.split(":")[1]), user_id)
        except (ValueError, TelegramError):
            return
        if member.status != ChatMemberStatus.OWNER:
            return

    if data == "ui_home":
        await start_command_from_callback(q)
        return
    if data == "ui_groups":
        await show_owned_groups(q, user_id, context)
        return
    if data == "ui_add":
        me = await context.bot.get_me()
        base = (os.getenv("VIBE_BOT_LINK_BASE") or "https://vibegram.chat").rstrip("/")
        add_url = f"{base}/{me.username}?startgroup=true" if me.username else base
        await q.edit_message_text(
            "برای افزودن DIGI ANTI به گروه، دکمهٔ زیر را بزنید و گروه موردنظر را انتخاب کنید.",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("➕ افزودن ربات به گروه", url=add_url)],
                [InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_home")],
            ]),
        )
        return
    if data.startswith("ui_group:"):
        try:
            group_id = int(data.split(":", 1)[1])
        except ValueError:
            await q.edit_message_text("شناسه گروه نامعتبر است.", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_groups")]]))
            return
        session = get_session()
        try:
            group = session.query(Group).filter_by(id=group_id).first()
            relation = session.query(GroupOwner).filter_by(group_id=group_id, owner_id=user_id).first()
            verified_owner = False
            if group:
                try:
                    member = await context.bot.get_chat_member(group_id, user_id)
                    verified_owner = member.status == ChatMemberStatus.OWNER
                except TelegramError as exc:
                    logger.warning("Owner verification failed for user %s in group %s: %s", user_id, group_id, exc)
            if not verified_owner:
                if relation:
                    session.delete(relation)
                    session.commit()
                await q.edit_message_text("⛔️ دسترسی به این گروه برای شما تأیید نشده است.", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_groups")]]))
                return
            context.user_data["ui_selected_group_id"] = group_id
            keyboard = [
                [InlineKeyboardButton("🔒 قفل‌ها", callback_data=f"ui_locks:{group_id}"), InlineKeyboardButton("📋 لیست‌ها", callback_data=f"ui_lists:{group_id}")],
                [InlineKeyboardButton("⚙️ تنظیمات پیشرفته", callback_data=f"ui_advanced:{group_id}"), InlineKeyboardButton("📚 راهنما", callback_data="ui_help")],
                [InlineKeyboardButton("⬅️ انتخاب گروه", callback_data="ui_groups")],
            ]
            await q.edit_message_text(f"⚙️ <b>پنل مدیریت گروه:</b> {html.escape(group.title)}\n\nبخش موردنظر را انتخاب کنید.", parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(keyboard))
        finally:
            session.close()
        return
    if data.startswith(("ui_locks:", "ui_lists:", "ui_advanced:")):
        try:
            group_id = int(data.split(":", 1)[1])
        except ValueError:
            return
        session = get_session()
        try:
            relation = session.query(GroupOwner).filter_by(group_id=group_id, owner_id=user_id).first()
            group = session.query(Group).filter_by(id=group_id).first()
            if not relation or not group:
                await q.edit_message_text("دسترسی تأیید نشد.", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_groups")]]))
                return
            if data.startswith("ui_locks:"):
                labels = [("لینک", "lock_links"), ("فایل", "lock_documents"), ("فوروارد", "lock_forwards"), ("استیکر", "lock_stickers"), ("گیف", "lock_gifs"), ("عکس", "lock_photos"), ("فیلم", "lock_videos"), ("ویس", "lock_voice"), ("نظرسنجی", "lock_polls")]
                rows = [[InlineKeyboardButton(("✅ " if bool(getattr(group, f)) else "▫️ ") + label, callback_data=f"ui_toggle:{group_id}:{f}")] for label, f in labels]
                rows.append([InlineKeyboardButton("⬅️ بازگشت", callback_data=f"ui_group:{group_id}")])
                await q.edit_message_text("🔒 <b>قفل‌های گروه</b>\nبا انتخاب هر مورد، وضعیت آن تغییر می‌کند.", parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows))
            elif data.startswith("ui_lists:"):
                words = await get_forbidden_words(session, group_id)
                content = "\n".join("• " + html.escape(w) for w in words[:60]) if words else "فهرست کلمات ممنوعه خالی است."
                await q.edit_message_text("📋 <b>لیست کلمات ممنوعه</b>\n" + content + "\n\nبرای ویرایش از دستورهای «افزودن فیلتر» و «حذف فیلتر» در گروه استفاده کنید.", parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data=f"ui_group:{group_id}")]]))
            else:
                await q.edit_message_text("⚙️ <b>تنظیمات پیشرفته</b>\nبرای تنظیم خوشامدگویی، قوانین، ضدفلود و اخطارها در خود گروه از دستور «تنظیمات» استفاده کنید.", parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data=f"ui_group:{group_id}")]]))
        finally:
            session.close()
        return
    if data.startswith("ui_toggle:"):
        try:
            _, gid, field = data.split(":", 2)
            group_id = int(gid)
        except ValueError:
            return
        allowed_fields = {"lock_links", "lock_documents", "lock_forwards", "lock_stickers", "lock_gifs", "lock_photos", "lock_videos", "lock_voice", "lock_polls"}
        session = get_session()
        try:
            relation = session.query(GroupOwner).filter_by(group_id=group_id, owner_id=user_id).first()
            group = session.query(Group).filter_by(id=group_id).first()
            if not relation or not group or field not in allowed_fields:
                return
            value = not bool(getattr(group, field))
            await update_group_settings(session, group_id, **{field: value})
            labels = [("لینک", "lock_links"), ("فایل", "lock_documents"), ("فوروارد", "lock_forwards"), ("استیکر", "lock_stickers"), ("گیف", "lock_gifs"), ("عکس", "lock_photos"), ("فیلم", "lock_videos"), ("ویس", "lock_voice"), ("نظرسنجی", "lock_polls")]
            rows = [[InlineKeyboardButton(("✅ " if bool(getattr(group, f)) else "▫️ ") + label, callback_data=f"ui_toggle:{group_id}:{f}")] for label, f in labels]
            rows.append([InlineKeyboardButton("⬅️ بازگشت", callback_data=f"ui_group:{group_id}")])
            await q.edit_message_reply_markup(reply_markup=InlineKeyboardMarkup(rows))
        finally:
            session.close()
        return
    if data == "ui_help":
        await q.edit_message_text("📚 <b>راهنمای DIGI ANTI</b>\nربات را به گروه اضافه و ادمین کنید. برای مدیریت اعضا از دستور «راهنما» و برای تنظیمات گروه از دستور «تنظیمات» در خود گروه استفاده کنید.", parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_home")]]))
    elif data == "ui_language":
        await q.edit_message_text("🌐 زبان فعلی: فارسی\nتغییر زبان‌های دیگر در این نسخه هنوز فعال نشده است.", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_home")]]))
    elif data == "ui_support":
        support_text = (
            "این گروه متعلق به ربات <b>DIGI ANTI</b> می‌باشد! 🌹\n"
            "پشتیبانی و پاسخ به سوالات برخی از کاربران ربات در این گروه انجام می‌شود.\n\n"
            "در گروه پشتیبانی قوانین زیر را رعایت کنید:\n\n"
            "① چت ممنوع و از ارسال سوالات نامرتبط خودداری کنید!\n"
            "② فحش و فحاشی به اعضای گروه، اکیداً ممنوع می‌باشد و در صورت مشاهده برخورد جدی خواهد شد!\n"
            "③ ارسال تبلیغات به هر شکل در این گروه ممنوع است از جمله تبلیغات: ربات، کانال، گروه، وب‌سایت و ...\n"
            "④ در صورت مشاهده از گروه مسدود و در صورت لزوم از تمامی گروه‌های ربات digianti محروم خواهید شد!\n"
            "⑤ راهنمایی و پاسخ به پرسش‌ها برای عموم آزاد می‌باشد.\n\n"
            "لطفاً به نکات بالا توجه فرمایید تا محیطی دوستانه و صمیمی را در کنار یکدیگر داشته باشیم 🌹\n\n"
            f'<a href="{SUPPORT_GROUP_URL}">{SUPPORT_GROUP_URL}</a>'
        )
        await q.edit_message_text(support_text, parse_mode=ParseMode.HTML, disable_web_page_preview=True, reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("◀ بازگشت", callback_data="ui_home")]]))
    else:
        # The callback was already acknowledged near the top of this handler.
        # Answering it a second time triggers Telegram's "query is too old/already answered" error.
        await q.edit_message_text(
            "این گزینه در نسخه فعلی فعال نیست.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_home")]]),
        )


async def remember_member(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """هر کسی که پیام می‌دهد (حتی ادمین) برای دستور «تگ» ثبت می‌شود."""
    chat, user = update.effective_chat, update.effective_user
    known = context.bot_data.setdefault("known_members", set())
    if user.is_bot or (chat.id, user.id) in known:
        return
    session = get_session()
    try:
        await get_or_create_group(session, chat.id, chat.title)
        await get_or_create_user(session, user.to_dict())
        await get_or_create_group_user(session, chat.id, user.id)
        known.add((chat.id, user.id))
    except SQLAlchemyError as e:
        session.rollback()
        logger.error("Could not remember member %s in %s: %s", user.id, chat.id, e)
    finally:
        session.close()


async def tag_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """همه‌ی اعضای شناخته‌شده‌ی گروه را در یک پیام تگ می‌کند."""
    chat_id = update.effective_chat.id
    session = get_session()
    try:
        rows = session.query(User).join(GroupUser, GroupUser.user_id == User.id).filter(
            GroupUser.group_id == chat_id).all()
        members = {u.id: (u.username, u.first_name) for u in rows if not u.is_bot}
    finally:
        session.close()
    try:
        for admin in await context.bot.get_chat_administrators(chat_id):
            if not admin.user.is_bot:
                members[admin.user.id] = (admin.user.username, admin.user.first_name)
    except TelegramError as e:
        logger.warning("Could not get admins for tag in %s: %s", chat_id, e)

    if not members:
        await update.message.reply_text("هنوز عضوی برای تگ کردن شناخته نشده است.")
        return

    # اگر در یک پیام جا نشود (سقف طول پیام)، ادامه در پیام بعدی می‌آید
    text, size = "", 0
    for user_id, (username, first_name) in members.items():
        label = f"@{username}" if username else (first_name or str(user_id))
        mention = html.escape(label) if username else f'<a href="tg://user?id={user_id}">{html.escape(label)}</a>'
        if text and size + len(label) + 1 > 4000:
            await update.message.reply_text(text, parse_mode=ParseMode.HTML)
            text, size = "", 0
        text += mention + " "
        size += len(label) + 1
    await update.message.reply_text(text, parse_mode=ParseMode.HTML)


async def help_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /help command. Sends a comprehensive list of commands and their usage.
    Commands are categorized for better readability.
    """
    if not update.message:
        return
    
    help_text = (
        "<b>📚 راهنمای دستورات Digi Anti</b>\n\n"
        "✨ <b>عمومی:</b>\n"
        "• راهنما\n• قوانین\n• آیدی\n• اطلاعات (ریپلای)\n• اطلاعات گروه\n• نمایش اعتبار\n\n"
        "👮 <b>مدیریت اعضا</b> (ریپلای، یا @نام‌کاربری بعد از دستور):\n"
        "• اخطار [دلیل]\n• حذف اخطار\n• اخطارها\n"
        "• سکوت [۳۰ دقیقه / ۲ ساعت / ۱ روز]\n• رفع سکوت\n"
        "• بن (دائم) یا بن ۱ روز (موقت)\n• رفع بن\n• اخراج\n• اعتبار مثبت / اعتبار منفی\n\n"
        "🧹 <b>پیام‌ها:</b>\n"
        "• حذف (ریپلای)\n• پاکسازی (پاک کردن کل پیام های گروه)\n• پاکسازی ۱۰\n• تگ (تگ کردن اعضای گروه)\n• سنجاق (ریپلای)\n• برداشتن سنجاق\n\n"
        "⚙️ <b>تنظیمات گروه:</b>\n"
        "• تنظیمات\n• تنظیم خوشامد [متن]\n• حذف خوشامد\n• تنظیم قوانین [متن]\n• حذف قوانین\n"
        "• افزودن فیلتر [کلمه]\n• حذف فیلتر [کلمه]\n• لیست فیلتر\n"
        "• قفل عکس\n• باز کردن عکس\n\n"
        "🔒 انواع قفل: عکس، فیلم، لینک، فوروارد، استیکر، گیف، ویس، فایل، ویدیو مسیج، نظرسنجی، بازی\n\n"
        "در متن خوشامد و قوانین می‌توانید از <code>{group}</code> و در خوشامد از <code>{user}</code> استفاده کنید."
    )
    await update.message.reply_text(help_text, parse_mode=ParseMode.HTML)


@require_admin_permission("can_change_info") # Admin permission required for general settings management
async def settings_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /settings command. Sends an interactive settings panel to the group
    with inline keyboard buttons for toggling and configuring various features.
    """
    if not update.message:
        return

    session = get_session()
    try:
        db_group = await get_or_create_group(session, update.effective_chat.id, update.effective_chat.title)
        
        # Main settings keyboard
        keyboard = [
            [
                InlineKeyboardButton(
                    f"👋 خوش‌آمدگویی: {'✅ فعال' if db_group.welcome_enabled else '❌ غیرفعال'}",
                    callback_data="settings_toggle_welcome"
                ),
                InlineKeyboardButton(
                    f"📜 قوانین: {'✅ فعال' if db_group.rules_enabled else '❌ غیرفعال'}",
                    callback_data="settings_toggle_rules"
                )
            ],
            [
                InlineKeyboardButton(
                    f"🚫 ضد فلود: {'✅ فعال' if db_group.anti_flood_enabled else '❌ غیرفعال'}",
                    callback_data="settings_toggle_anti_flood"
                ),
                InlineKeyboardButton(
                    "⚙️ تنظیمات ضد فلود",
                    callback_data="settings_anti_flood_options"
                )
            ],
            [
                InlineKeyboardButton(
                    f"⚠️ اخطار تا میوت ({db_group.mute_on_warn_count})",
                    callback_data="settings_mute_warn_count"
                ),
                InlineKeyboardButton(
                    f"🚨 اخطار تا بن ({db_group.ban_on_warn_count})",
                    callback_data="settings_ban_warn_count"
                )
            ],
            [
                InlineKeyboardButton("🔠 نمایش کلمات ممنوعه", callback_data="settings_show_forbidden_words")
            ],
            [
                InlineKeyboardButton("🔒 قفل رسانه‌ها", callback_data="settings_media_locks")
            ],
            [
                InlineKeyboardButton(f"👶 محدودیت عضو جدید: {'✅ فعال' if db_group.restrict_new_members else '❌ غیرفعال'}",
                                   callback_data="settings_toggle_restrict_new_members"),
                InlineKeyboardButton("⏱️ مدت محدودیت عضو", callback_data="settings_restrict_duration")
            ],
            [
                InlineKeyboardButton("❌ بستن پنل", callback_data="settings_close")
            ]
        ]
        reply_markup = InlineKeyboardMarkup(keyboard)

        # Settings message
        settings_text = (
            f"<b>تنظیمات گروه {html.escape(db_group.title)}:</b>\n\n"
            f"  • 👋 پیام خوش‌آمدگویی: {'✅ فعال' if db_group.welcome_enabled else '❌ غیرفعال'}\n"
            f"  • 📜 پیام قوانین: {'✅ فعال' if db_group.rules_enabled else '❌ غیرفعال'}\n"
            f"  • 🚫 ضد فلود: {'✅ فعال' if db_group.anti_flood_enabled else '❌ غیرفعال'} "
            f"({db_group.anti_flood_limit} پیام در {db_group.anti_flood_time} ثانیه)\n"
            f"  • ⚠️ تعداد اخطار تا میوت: {db_group.mute_on_warn_count}\n"
            f"  • 🚨 تعداد اخطار تا بن: {db_group.ban_on_warn_count}\n"
            f"  • 👶 محدودیت عضو جدید: {'✅ فعال' if db_group.restrict_new_members else '❌ غیرفعال'} ({db_group.restrict_duration_minutes} دقیقه)\n"
            "\n"
            "برای تغییر تنظیمات از دکمه‌های زیر استفاده کنید."
        )
        await update.message.reply_text(settings_text, reply_markup=reply_markup, parse_mode=ParseMode.HTML)

    except SQLAlchemyError as e:
        logger.error(f"Database error in settings_command for chat {update.effective_chat.id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()


@require_admin_permission("can_change_info")
async def set_welcome_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /setwelcome command. Allows administrators to set a custom welcome message for the group.
    Supports placeholders {user} for user mention and {group} for group title.
    """
    if not update.message or not update.effective_chat:
        return
    
    if not context.args:
        await update.message.reply_text(
            "لطفاً متن پیام خوش‌آمدگویی را پس از دستور وارد کنید.\n"
            "می‌توانید از <code>{user}</code> برای منشن کاربر و از <code>{group}</code> برای نام گروه استفاده کنید.",
            parse_mode=ParseMode.HTML
        )
        return

    welcome_text = context.payload
    chat_id = update.effective_chat.id
    chat_title = update.effective_chat.title

    session = get_session()
    try:
        await get_or_create_group(session, chat_id, chat_title)
        await update_group_settings(session, chat_id, welcome_message=welcome_text, welcome_enabled=True)
        await update.message.reply_text("✅ پیام خوش‌آمدگویی با موفقیت تنظیم و فعال شد.")
        await log_admin_action(session, chat_id, update.effective_user.id, "set_welcome_message", reason=welcome_text)
    except SQLAlchemyError as e:
        logger.error(f"Database error in set_welcome_message for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_change_info")
async def del_welcome_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /delwelcome command. Deletes the custom welcome message for the group
    and disables the welcome message feature.
    """
    if not update.message or not update.effective_chat:
        return

    chat_id = update.effective_chat.id

    session = get_session()
    try:
        db_group = await get_or_create_group(session, chat_id, update.effective_chat.title)
        if db_group.welcome_message:
            await update_group_settings(session, chat_id, welcome_message=None, welcome_enabled=False)
            await update.message.reply_text("❌ پیام خوش‌آمدگویی با موفقیت حذف و غیرفعال شد.")
            await log_admin_action(session, chat_id, update.effective_user.id, "del_welcome_message")
        else:
            await update.message.reply_text("⚠️ پیام خوش‌آمدگویی برای این گروه تنظیم نشده است.")
    except SQLAlchemyError as e:
        logger.error(f"Database error in del_welcome_message for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_change_info")
async def set_rules_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /setrules command. Allows administrators to set a custom rules message for the group.
    Supports placeholder {group} for group title.
    """
    if not update.message or not update.effective_chat:
        return

    if not context.args:
        await update.message.reply_text(
            "لطفاً متن قوانین گروه را پس از دستور وارد کنید.\n"
            "می‌توانید از <code>{group}</code> برای نام گروه استفاده کنید.",
            parse_mode=ParseMode.HTML
        )
        return

    rules_text = context.payload
    chat_id = update.effective_chat.id
    chat_title = update.effective_chat.title

    session = get_session()
    try:
        await get_or_create_group(session, chat_id, chat_title)
        await update_group_settings(session, chat_id, rules_message=rules_text, rules_enabled=True)
        await update.message.reply_text("✅ پیام قوانین با موفقیت تنظیم و فعال شد.")
        await log_admin_action(session, chat_id, update.effective_user.id, "set_rules_message", reason=rules_text)
    except SQLAlchemyError as e:
        logger.error(f"Database error in set_rules_message for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_change_info")
async def del_rules_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /delrules command. Deletes the custom rules message for the group
    and disables the rules message feature.
    """
    if not update.message or not update.effective_chat:
        return

    chat_id = update.effective_chat.id

    session = get_session()
    try:
        db_group = await get_or_create_group(session, chat_id, update.effective_chat.title)
        if db_group.rules_message:
            await update_group_settings(session, chat_id, rules_message=None, rules_enabled=False)
            await update.message.reply_text("❌ پیام قوانین با موفقیت حذف و غیرفعال شد.")
            await log_admin_action(session, chat_id, update.effective_user.id, "del_rules_message")
        else:
            await update.message.reply_text("⚠️ پیام قوانینی برای این گروه تنظیم نشده است.")
    except SQLAlchemyError as e:
        logger.error(f"Database error in del_rules_message for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

async def rules_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /rules command. Displays the group rules message if it is set and enabled.
    Can only be used in group chats.
    """
    if not update.message or not update.effective_chat:
        return

    if update.effective_chat.type == ChatType.PRIVATE:
        await update.message.reply_text("این دستور فقط در گروه‌ها قابل استفاده است.")
        return

    session = get_session()
    try:
        db_group = await get_or_create_group(session, update.effective_chat.id, update.effective_chat.title)
        if db_group.rules_enabled and db_group.rules_message:
            rules_text = db_group.rules_message.replace("{group}", html.escape(db_group.title))
            await update.message.reply_text(f"<b>📜 قوانین گروه {html.escape(db_group.title)}:</b>\n\n{rules_text}", parse_mode=ParseMode.HTML)
        else:
            await update.message.reply_text("⚠️ پیام قوانینی برای این گروه تنظیم نشده یا غیرفعال است.")
    except SQLAlchemyError as e:
        logger.error(f"Database error in rules_command for chat {update.effective_chat.id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_delete_messages") # Admin permission to delete messages
async def add_filter_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the «افزودن فیلتر» command. Adds a word to the group's forbidden words list.
    Messages containing these words will be deleted.
    """
    if not update.message or not update.effective_chat:
        return

    if not context.args:
        await update.message.reply_text("لطفاً کلمه ممنوعه را پس از دستور وارد کنید.")
        return

    word = context.args[0].lower()
    chat_id = update.effective_chat.id

    session = get_session()
    try:
        if await add_forbidden_word(session, chat_id, word):
            await update.message.reply_text(f"✅ کلمه <code>{html.escape(word)}</code> با موفقیت به لیست کلمات ممنوعه اضافه شد.", parse_mode=ParseMode.HTML)
            await log_admin_action(session, chat_id, update.effective_user.id, "add_filter_word", reason=word)
        else:
            await update.message.reply_text(f"⚠️ کلمه <code>{html.escape(word)}</code> از قبل در لیست کلمات ممنوعه وجود داشت.", parse_mode=ParseMode.HTML)
    except SQLAlchemyError as e:
        logger.error(f"Database error in add_filter_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_delete_messages")
async def del_filter_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /delfilter command. Removes a word from the group's forbidden words list.
    """
    if not update.message or not update.effective_chat:
        return

    if not context.args:
        await update.message.reply_text("لطفاً کلمه ممنوعه مورد نظر برای حذف را پس از دستور وارد کنید.")
        return

    word = context.args[0].lower()
    chat_id = update.effective_chat.id

    session = get_session()
    try:
        if await remove_forbidden_word(session, chat_id, word):
            await update.message.reply_text(f"✅ کلمه <code>{html.escape(word)}</code> با موفقیت از لیست کلمات ممنوعه حذف شد.", parse_mode=ParseMode.HTML)
            await log_admin_action(session, chat_id, update.effective_user.id, "del_filter_word", reason=word)
        else:
            await update.message.reply_text(f"⚠️ کلمه <code>{html.escape(word)}</code> در لیست کلمات ممنوعه یافت نشد.", parse_mode=ParseMode.HTML)
    except SQLAlchemyError as e:
        logger.error(f"Database error in del_filter_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_delete_messages")
async def filters_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /filters command. Displays the current list of forbidden words for the group.
    """
    if not update.message or not update.effective_chat:
        return

    chat_id = update.effective_chat.id

    session = get_session()
    try:
        forbidden_words = await get_forbidden_words(session, chat_id)
        if forbidden_words:
            words_list = "\n".join([f"- <code>{html.escape(word)}</code>" for word in forbidden_words])
            await update.message.reply_text(
                f"<b>🔠 لیست کلمات ممنوعه در این گروه:</b>\n{words_list}",
                parse_mode=ParseMode.HTML
            )
        else:
            await update.message.reply_text("ℹ️ لیست کلمات ممنوعه برای این گروه خالی است.")
    except SQLAlchemyError as e:
        logger.error(f"Database error in filters_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_restrict_members")
async def warn_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /warn command. Increases a user's warn count. If the warn count reaches
    the configured thresholds, the user is automatically muted or banned.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id
    admin_mention = get_user_mention(update.effective_user)

    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    if target_user_id == admin_id:
        await update.message.reply_text("شما نمی‌توانید به خودتان اخطار بدهید! 🤦‍♂️")
        return
    if target_user_id == context.bot.id:
        await update.message.reply_text("شما نمی‌توانید به من اخطار بدهید! 🤖")
        return
    if await is_user_admin_or_owner(chat_id, target_user_id, context):
        await update.message.reply_text("نمی‌توان به ادمین‌ها یا مالک گروه اخطار داد.")
        return

    session = get_session()
    try:
        # Fetch target user info from Telegram and ensure they are in DB
        target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id)
        if not target_user_info:
            await update.message.reply_text("🚫 اطلاعات کاربر مورد نظر یافت نشد. شاید از گروه خارج شده باشد.")
            return
        db_target_user = await get_or_create_user(session, target_user_info)
        target_mention = get_user_mention(db_target_user)
        
        # Get or create group-user association
        group_user = await get_or_create_group_user(session, chat_id, target_user_id)
        group_user.warns += 1
        
        # Fetch group settings for warn thresholds
        db_group = session.query(Group).filter_by(id=chat_id).first()
        mute_on_warn = db_group.mute_on_warn_count if db_group else 3
        ban_on_warn = db_group.ban_on_warn_count if db_group else 5

        reason = html.escape(" ".join(command_args_after_target(update, context))) or "بدون دلیل"
        session.commit() # Commit warn count increase

        response_message = (
            f"⚠️ {target_mention} یک اخطار دریافت کرد.\n"
            f"تعداد اخطارهای فعلی: <b>{group_user.warns}</b>\n"
            f"دلیل: <i>{reason}</i>\n"
            f"توسط: {admin_mention}"
        )
        await log_admin_action(session, chat_id, admin_id, "warn", target_user_id, reason)

        # Check for automatic moderation actions
        if group_user.warns >= ban_on_warn:
            try:
                await context.bot.ban_chat_member(chat_id, target_user_id)
                session.delete(group_user) # Remove user's group data after ban
                session.commit()
                response_message += (
                    f"\n\n🚨 کاربر {target_mention} به دلیل رسیدن به <b>{ban_on_warn}</b> اخطار، از گروه <b>بن شد!</b>"
                )
                await log_admin_action(session, chat_id, admin_id, "auto_ban_on_warn", target_user_id, f"Reached {ban_on_warn} warns")
            except TelegramError as e:
                logger.error(f"Failed to auto-ban user {target_user_id} in chat {chat_id}: {e}")
                response_message += (
                    f"\n\n❌ ربات نتوانست کاربر را بن کند. (خطا: {e})"
                )
        elif group_user.warns >= mute_on_warn:
            try:
                mute_duration = timedelta(minutes=60) # Default mute for 60 minutes
                until_date = utcnow() + mute_duration
                await context.bot.restrict_chat_member(
                    chat_id,
                    target_user_id,
                    permissions=ChatPermissions(can_send_messages=False),
                    until_date=until_date
                )
                group_user.is_muted = True
                group_user.mute_until = until_date
                session.commit()
                response_message += (
                    f"\n\n🔇 کاربر {target_mention} به دلیل رسیدن به <b>{mute_on_warn}</b> اخطار، به مدت 60 دقیقه میوت شد."
                )
                await log_admin_action(session, chat_id, admin_id, "auto_mute_on_warn", target_user_id, f"Reached {mute_on_warn} warns")
            except TelegramError as e:
                logger.error(f"Failed to auto-mute user {target_user_id} in chat {chat_id}: {e}")
                response_message += (
                    f"\n\n❌ ربات نتوانست کاربر را میوت کند. (خطا: {e})"
                )
        
        await update.message.reply_text(response_message, parse_mode=ParseMode.HTML)

    except SQLAlchemyError as e:
        logger.error(f"Database error in warn_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_restrict_members")
async def unwarn_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /unwarn command. Decreases a user's warn count by one.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id

    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    session = get_session()
    try:
        target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id)
        if not target_user_info:
            await update.message.reply_text("🚫 اطلاعات کاربر مورد نظر یافت نشد. شاید از گروه خارج شده باشد.")
            return
        db_target_user = await get_or_create_user(session, target_user_info)
        target_mention = get_user_mention(db_target_user)
        
        group_user = session.query(GroupUser).filter_by(group_id=chat_id, user_id=target_user_id).first()
        if group_user and group_user.warns > 0:
            group_user.warns -= 1
            session.commit()
            await update.message.reply_text(
                f"✅ یک اخطار از {target_mention} حذف شد. اخطارهای فعلی: <b>{group_user.warns}</b>",
                parse_mode=ParseMode.HTML
            )
            await log_admin_action(session, chat_id, admin_id, "unwarn", target_user_id)
        elif group_user:
            await update.message.reply_text(f"⚠️ {target_mention} هیچ اخطاری ندارد.", parse_mode=ParseMode.HTML)
        else:
            await update.message.reply_text(f"⚠️ {target_mention} در دیتابیس گروه یافت نشد.", parse_mode=ParseMode.HTML)

    except SQLAlchemyError as e:
        logger.error(f"Database error in unwarn_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_restrict_members") # Admins can check warns for restriction purposes
async def warns_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /warns command. Displays a user's current warn count in the group.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    session = get_session()
    try:
        target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id)
        if not target_user_info:
            await update.message.reply_text("🚫 اطلاعات کاربر مورد نظر یافت نشد. شاید از گروه خارج شده باشد.")
            return
        db_target_user = await get_or_create_user(session, target_user_info)
        target_mention = get_user_mention(db_target_user)
        
        group_user = session.query(GroupUser).filter_by(group_id=chat_id, user_id=target_user_id).first()
        if group_user:
            await update.message.reply_text(
                f"ℹ️ کاربر {target_mention} در حال حاضر <b>{group_user.warns}</b> اخطار دارد.",
                parse_mode=ParseMode.HTML
            )
        else:
            await update.message.reply_text(
                f"✅ کاربر {target_mention} هیچ اخطاری در این گروه ندارد.",
                parse_mode=ParseMode.HTML
            )
    except SQLAlchemyError as e:
        logger.error(f"Database error in warns_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

@require_admin_permission("can_restrict_members")
async def mute_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /mute command. Mutes a user for a specified duration or indefinitely.
    Syntax: /mute [reply or ID] [duration (e.g., 30m, 1h, 7d)]
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id
    admin_mention = get_user_mention(update.effective_user)

    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    if target_user_id == admin_id:
        await update.message.reply_text("شما نمی‌توانید خودتان را میوت کنید! 🤫")
        return
    if target_user_id == context.bot.id:
        await update.message.reply_text("شما نمی‌توانید من را میوت کنید! 🔇")
        return
    if await is_user_admin_or_owner(chat_id, target_user_id, context):
        await update.message.reply_text("نمی‌توان ادمین‌ها یا مالک گروه را میوت کرد.")
        return

    try:
        duration_str: Optional[str] = None
        rest = command_args_after_target(update, context)
        if rest:
            duration_str = rest[0]
        
        until_date: Optional[datetime] = None
        duration_text = "<b>برای همیشه</b>"
        reason = html.escape(" ".join(rest[1:])) or "بدون دلیل"
        
        if duration_str:
            parsed_duration = parse_time_duration(duration_str)
            if parsed_duration:
                until_date = utcnow() + parsed_duration
                duration_text = f"به مدت <b>{persian_duration(duration_str)}</b>"
            else:
                reason = html.escape(" ".join(rest)) # If duration is invalid, assume it's part of the reason
                await update.message.reply_text(
                    "⚠️ فرمت زمان نامعتبر است. مثال‌ها: ۳۰ دقیقه، ۱ ساعت، ۷ روز.\n"
                    "کاربر به صورت دائم میوت می‌شود اگر زمان معتبری وارد نشود."
                )

        await context.bot.restrict_chat_member(
            chat_id,
            target_user_id,
            permissions=ChatPermissions.no_permissions(),
            until_date=until_date
        )

        session = get_session()
        try:
            target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id) or {"id": target_user_id, "first_name": "کاربر"}
            db_target_user = await get_or_create_user(session, target_user_info)
            target_mention = get_user_mention(db_target_user)

            group_user = await get_or_create_group_user(session, chat_id, target_user_id)
            group_user.is_muted = True
            group_user.mute_until = until_date
            session.commit()

            await update.message.reply_text(
                f"🔇 {target_mention} {duration_text} میوت شد.\n"
                f"دلیل: <i>{reason}</i>\n"
                f"توسط: {admin_mention}",
                parse_mode=ParseMode.HTML
            )
            await log_admin_action(session, chat_id, admin_id, "mute", target_user_id, reason)

        except SQLAlchemyError as e:
            logger.error(f"Database error during mute_command update for chat {chat_id}: {e}")
            await update.message.reply_text("❗️ کاربر میوت شد، اما خطایی در ثبت دیتابیس رخ داد.")
        finally:
            session.close()

    except BadRequest as e:
        if "Can't remove chat owner" in str(e) or "Chat_admin_required" in str(e):
            await update.message.reply_text("🚫 من اجازه میوت کردن این کاربر را ندارم (شاید ادمین است یا خودم ادمین نیستم).")
        else:
            logger.error(f"Error muting user {target_user_id} in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در میوت کردن کاربر رخ داد: {e}")
    except TelegramError as e:
        logger.error(f"Telegram error in mute_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {e}")

@require_admin_permission("can_restrict_members")
async def unmute_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /unmute command. Unmutes a previously muted user, restoring their full permissions.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id
    admin_mention = get_user_mention(update.effective_user)

    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    try:
        # Restore full permissions to send messages and other media
        # It's important to set all permissions to True, not just can_send_messages
        await context.bot.restrict_chat_member(
            chat_id,
            target_user_id,
            permissions=full_permissions()
        )

        session = get_session()
        try:
            target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id) or {"id": target_user_id, "first_name": "کاربر"}
            db_target_user = await get_or_create_user(session, target_user_info)
            target_mention = get_user_mention(db_target_user)

            group_user = session.query(GroupUser).filter_by(group_id=chat_id, user_id=target_user_id).first()
            if group_user:
                group_user.is_muted = False
                group_user.mute_until = None
                session.commit()

            await update.message.reply_text(
                f"🔊 {target_mention} با موفقیت از حالت میوت خارج شد.\n"
                f"توسط: {admin_mention}",
                parse_mode=ParseMode.HTML
            )
            await log_admin_action(session, chat_id, admin_id, "unmute", target_user_id)

        except SQLAlchemyError as e:
            logger.error(f"Database error during unmute_command update for chat {chat_id}: {e}")
            await update.message.reply_text("❗️ کاربر آن‌میوت شد، اما خطایی در ثبت دیتابیس رخ داد.")
        finally:
            session.close()

    except BadRequest as e:
        if "Chat_admin_required" in str(e):
            await update.message.reply_text("🚫 من اجازه آن‌میوت کردن این کاربر را ندارم (شاید خودم ادمین نیستم).")
        else:
            logger.error(f"Error unmuting user {target_user_id} in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در آن‌میوت کردن کاربر رخ داد: {e}")
    except TelegramError as e:
        logger.error(f"Telegram error in unmute_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {e}")

@require_admin_permission("can_restrict_members")
async def ban_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /ban command. Permanently bans a user from the group.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id
    admin_mention = get_user_mention(update.effective_user)

    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    if target_user_id == admin_id:
        await update.message.reply_text("شما نمی‌توانید خودتان را بن کنید! 🤦‍♂️")
        return
    if target_user_id == context.bot.id:
        await update.message.reply_text("شما نمی‌توانید من را بن کنید! 🤖")
        return
    if await is_user_admin_or_owner(chat_id, target_user_id, context):
        await update.message.reply_text("نمی‌توان ادمین‌ها یا مالک گروه را بن کرد.")
        return
    
    reason = html.escape(" ".join(command_args_after_target(update, context))) or "بدون دلیل"

    try:
        await context.bot.ban_chat_member(chat_id, target_user_id)

        session = get_session()
        try:
            target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id) or {"id": target_user_id, "first_name": "کاربر"}
            db_target_user = await get_or_create_user(session, target_user_info)
            target_mention = get_user_mention(db_target_user)

            # Optional: remove GroupUser entry on ban for a clean slate if they rejoin (which they shouldn't if permanently banned)
            group_user = session.query(GroupUser).filter_by(group_id=chat_id, user_id=target_user_id).first()
            if group_user:
                session.delete(group_user)
                session.commit()

            await update.message.reply_text(
                f"⛔️ {target_mention} با موفقیت از گروه بن شد.\n"
                f"دلیل: <i>{reason}</i>\n"
                f"توسط: {admin_mention}",
                parse_mode=ParseMode.HTML
            )
            await log_admin_action(session, chat_id, admin_id, "ban", target_user_id, reason)

        except SQLAlchemyError as e:
            logger.error(f"Database error during ban_command update for chat {chat_id}: {e}")
            await update.message.reply_text("❗️ کاربر بن شد، اما خطایی در ثبت دیتابیس رخ داد.")
        finally:
            session.close()

    except BadRequest as e:
        if "Can't remove chat owner" in str(e) or "Chat_admin_required" in str(e):
            await update.message.reply_text("🚫 من اجازه بن کردن این کاربر را ندارم (شاید ادمین است یا خودم ادمین نیستم).")
        else:
            logger.error(f"Error banning user {target_user_id} in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در بن کردن کاربر رخ داد: {e}")
    except TelegramError as e:
        logger.error(f"Telegram error in ban_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {e}")

@require_admin_permission("can_restrict_members")
async def tempban_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /tempban command. Temporarily bans a user from the group for a specified duration.
    Syntax: /tempban [reply or ID] [duration (e.g., 30m, 1h, 7d)]
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id
    admin_mention = get_user_mention(update.effective_user)

    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    if target_user_id == admin_id:
        await update.message.reply_text("شما نمی‌توانید خودتان را بن موقت کنید! 😅")
        return
    if target_user_id == context.bot.id:
        await update.message.reply_text("شما نمی‌توانید من را بن موقت کنید! 🤖")
        return
    if await is_user_admin_or_owner(chat_id, target_user_id, context):
        await update.message.reply_text("نمی‌توان ادمین‌ها یا مالک گروه را بن موقت کرد.")
        return

    rest = command_args_after_target(update, context)
    if not rest:
        await update.message.reply_text(
            "لطفاً مدت زمان بن موقت را وارد کنید. مثال: «بن @user ۱ ساعت» یا «بن ۳ روز» (با ریپلای).",
            parse_mode=ParseMode.HTML
        )
        return
    
    duration_str = rest[0]
    parsed_duration = parse_time_duration(duration_str)

    if not parsed_duration:
        await update.message.reply_text(
            "⚠️ فرمت زمان نامعتبر است. مثال‌ها: ۳۰ دقیقه، ۱ ساعت، ۷ روز."
        )
        return
    
    until_date = utcnow() + parsed_duration
    reason = html.escape(" ".join(rest[1:])) or "بدون دلیل"

    try:
        # Ban user until a specific date/time
        await context.bot.ban_chat_member(chat_id, target_user_id, until_date=until_date)

        session = get_session()
        try:
            target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id) or {"id": target_user_id, "first_name": "کاربر"}
            db_target_user = await get_or_create_user(session, target_user_info)
            target_mention = get_user_mention(db_target_user)

            # Update group_user info or delete if already banned and track temp ban
            group_user = session.query(GroupUser).filter_by(group_id=chat_id, user_id=target_user_id).first()
            if group_user:
                session.delete(group_user) # Remove for clean slate, let Telegram handle unban
            session.commit() # Commit deletion

            await update.message.reply_text(
                f"🚫 {target_mention} به مدت <b>{persian_duration(duration_str)}</b> از گروه بن شد.\n"
                f"دلیل: <i>{reason}</i>\n"
                f"توسط: {admin_mention}",
                parse_mode=ParseMode.HTML
            )
            await log_admin_action(session, chat_id, admin_id, "temp_ban", target_user_id, reason)

        except SQLAlchemyError as e:
            logger.error(f"Database error during tempban_command update for chat {chat_id}: {e}")
            await update.message.reply_text("❗️ کاربر بن موقت شد، اما خطایی در ثبت دیتابیس رخ داد.")
        finally:
            session.close()

    except BadRequest as e:
        if "Can't remove chat owner" in str(e) or "Chat_admin_required" in str(e):
            await update.message.reply_text("🚫 من اجازه بن کردن این کاربر را ندارم (شاید ادمین است یا خودم ادمین نیستم).")
        else:
            logger.error(f"Error temp-banning user {target_user_id} in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در بن موقت کاربر رخ داد: {e}")
    except TelegramError as e:
        logger.error(f"Telegram error in tempban_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {e}")


@require_admin_permission("can_restrict_members")
async def unban_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """رفع بن کاربر (با ریپلای، آیدی عددی یا @نام‌کاربری)."""
    if not update.message or not update.effective_chat or not update.effective_user:
        return
    chat_id = update.effective_chat.id
    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return
    try:
        await context.bot.unban_chat_member(chat_id, target_user_id, only_if_banned=True)
    except BadRequest as e:
        await update.message.reply_text(f"❗️ رفع بن انجام نشد: {html.escape(str(e))}")
        return
    except TelegramError as e:
        logger.error(f"Telegram error in unban_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {html.escape(str(e))}")
        return
    session = get_session()
    try:
        info = await get_user_info_from_telegram(context, chat_id, target_user_id) or {"id": target_user_id, "first_name": "کاربر"}
        db_user = await get_or_create_user(session, info)
        await update.message.reply_text(
            f"✅ بن {get_user_mention(db_user)} برداشته شد. حالا می‌تواند دوباره عضو گروه شود.",
            parse_mode=ParseMode.HTML)
        await log_admin_action(session, chat_id, update.effective_user.id, "unban", target_user_id)
    except SQLAlchemyError as e:
        logger.error(f"Database error in unban_command for chat {chat_id}: {e}")
    finally:
        session.close()

@require_admin_permission("can_restrict_members")
async def kick_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /kick command. Kicks a user from the group by temporarily banning them for a very short period,
    after which they can rejoin.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id
    admin_mention = get_user_mention(update.effective_user)

    target_user_id = await extract_target_user_id(update, context, context.args)
    if not target_user_id:
        return

    if target_user_id == admin_id:
        await update.message.reply_text("شما نمی‌توانید خودتان را کیک کنید! 😅")
        return
    if target_user_id == context.bot.id:
        await update.message.reply_text("شما نمی‌توانید من را کیک کنید! 🤖")
        return
    if await is_user_admin_or_owner(chat_id, target_user_id, context):
        await update.message.reply_text("نمی‌توان ادمین‌ها یا مالک گروه را کیک کرد.")
        return

    reason = html.escape(" ".join(command_args_after_target(update, context))) or "بدون دلیل"

    try:
        # Ban user for a very short period (e.g., 30 seconds) to simulate a kick.
        # Telegram automatically unbans after this period.
        await context.bot.ban_chat_member(chat_id, target_user_id)
        await context.bot.unban_chat_member(chat_id, target_user_id, only_if_banned=True)
        
        target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id) or {"id": target_user_id, "first_name": "کاربر"}
        session = get_session()
        db_target_user = await get_or_create_user(session, target_user_info)
        target_mention = get_user_mention(db_target_user)
        
        await update.message.reply_text(
      
