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
import json
import random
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
    ReplyKeyboardMarkup,
    ReplyKeyboardRemove,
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
def parse_owner_ids(*values: str) -> List[int]:
    """همه‌ی آیدی‌ها را جدا می‌کند؛ با هر جداکننده (ویرگول، فاصله، خط جدید) و حتی کاراکترهای نامرئی."""
    ids: List[int] = []
    for value in values:
        clean = re.sub(r"[\u200b-\u200f\u202a-\u202e\u2066-\u2069\ufeff]", "", value)
        for number in re.findall(r"\d+", clean):
            if int(number) not in ids:
                ids.append(int(number))
    return ids


OWNER_IDS: List[int] = parse_owner_ids(*(os.getenv(name, "") for name in (
    "VIBE_OWNER_USER_ID", "VIBE_OWNER_USER_ID_2", "VIBE_OWNER_USER_IDS")))

# کانال اطلاع‌رسانی برای عضویت اجباری (مثل @mychannel)؛ خالی یعنی غیرفعال.
REQUIRED_CHANNEL: str = os.getenv("VIBE_REQUIRED_CHANNEL", "").strip().rstrip("/").split("/")[-1].lstrip("@")
# آیدی عددی کانال؛ وایب آیدی @ را در بررسی عضویت قبول نمی‌کند (CHAT_ID_INVALID).
REQUIRED_CHANNEL_ID: str = os.getenv("VIBE_REQUIRED_CHANNEL_ID", "").strip()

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


class NightLock(Base):
    __tablename__ = "night_locks"
    group_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)
    start_minute: Mapped[int] = mapped_column(Integer, default=0)
    end_minute: Mapped[int] = mapped_column(Integer, default=420)
    active: Mapped[bool] = mapped_column(Boolean, default=False)


class NightPin(Base):
    __tablename__ = "night_pins"
    group_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)
    message_id: Mapped[int] = mapped_column(BigInteger)


class ExtraLock(Base):
    """قفل‌هایی که ستون جدا در جدول groups ندارند."""
    __tablename__ = "extra_locks"
    group_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)
    key: Mapped[str] = mapped_column(String(32), primary_key=True)


class GroupData(Base):
    """پاسخ خودکار، اعضای ویژه و تنظیمات اضافه‌ی هر گروه."""
    __tablename__ = "group_data"
    group_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)
    kind: Mapped[str] = mapped_column(String(16), primary_key=True)
    key: Mapped[str] = mapped_column(String(200), primary_key=True)
    value: Mapped[str] = mapped_column(String(1000), default="")


class ChannelExempt(Base):
    """کسانی که مالک ربات از عضویت اجباری معافشان کرده است."""
    __tablename__ = "channel_exempts"
    user_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)


class JoinPrompt(Base):
    """پیام عضویت اجباری مربوط به کدام کاربر است (برای ریپلای «معاف»)."""
    __tablename__ = "join_prompts"
    group_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)
    message_id: Mapped[int] = mapped_column(BigInteger, primary_key=True, autoincrement=False)
    user_id: Mapped[int] = mapped_column(BigInteger)


class Report(Base):
    __tablename__ = "reports"
    id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    group_id: Mapped[int] = mapped_column(BigInteger, index=True)
    message_id: Mapped[int] = mapped_column(BigInteger)
    target_id: Mapped[int] = mapped_column(BigInteger)
    target_name: Mapped[str] = mapped_column(String(128))
    reporter_name: Mapped[str] = mapped_column(String(128))
    excerpt: Mapped[str] = mapped_column(String(128))
    status: Mapped[str] = mapped_column(String(16), default="open")
    created_at: Mapped[datetime] = mapped_column(DateTime)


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
    if is_bot_owner(user_id):
        return True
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
            if is_bot_owner(user_id) or member_allows(member, permission):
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
    for model in (GroupOwner, GroupUser, ForbiddenWord, AdminLog, OwnerNotice, NightLock, NightPin, Report, JoinPrompt):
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

        text = f"{pe('1482583844550040901', '🗑')} پاکسازی پیام‌های گروه انجام شد." if deleted_any else "⚠️ هیچ پیامی حذف نشد."
        temp_msg = await send_premium(lambda t, **kw: context.bot.send_message(chat_id, t, **kw), text)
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


# آیدی ایموجی پریمیوم دکمه‌ها، بر اساس متن دکمه
BUTTON_ICONS = {
    "گروه پشتیبانی": "4082565922852450639",
    "افزودن ربات به گروه": "2485867048682567098",
    "تنظیمات گروه": "74352191716099650",
    "راهنمای ربات": "3208282127753301365",
    "language": "8559426814237654437",
    "پنل مالک": "406454024133382803",
    "بازگشت": "6498562849009217506",
    "راهنما": "6098314863389718514",
    "قفل ها": "354326534859198186",
    "لیست ها": "6806705929894197260",
    "تنظیمات پیشرفته": "74352191716099650",
    "مشاهده در پنل": "2848054880850644000",
    "تگ فعال‌های اخیر": "340344843262724366",
    "تگ مدیران": "8366898127518475539",
    "تگ کل اعضا": "9202817762117872045",
    "خروج ربات از این گروه": "1246542281378412204",
    "لیست گروه‌ها": "6498562849009217506",
    "گروه‌ها": "9202817762117872045",
    "آمار": "6567987896033082183",
    "پیام همگانی": "2926656243359534664",
    "عضویت در کانال": "4082565922852450639",
}
_PlainButton = InlineKeyboardButton


def InlineKeyboardButton(text: str, *args: Any, **kwargs: Any) -> Any:
    """مثل دکمه‌ی معمولی؛ برای متن‌های بالا آیکون پریمیوم جای ایموجی قبلی می‌نشیند."""
    label = re.sub(r"^[^A-Za-z\u0621-\u06CC]+|[^A-Za-z\u0621-\u06CC]+$", "", text)
    if label in BUTTON_ICONS:
        text = label
        kwargs["api_kwargs"] = {**(kwargs.get("api_kwargs") or {}), "icon_custom_emoji_id": BUTTON_ICONS[label]}
        if label == "لیست گروه‌ها":  # قرمز، مثل بازگشت
            kwargs["api_kwargs"]["style"] = "danger"
    return _PlainButton(text, *args, **kwargs)


def pe(emoji_id: str, fallback: str) -> str:
    """ایموجی پریمیوم؛ fallback ایموجی معمولی است وقتی پریمیوم نمایش داده نشود."""
    return f'<tg-emoji emoji-id="{emoji_id}">{fallback}</tg-emoji>'


async def send_premium(method: Callable, text: str, **kwargs) -> Any:
    """اگر سرور ایموجی پریمیوم را رد کند، همان متن با ایموجی معمولی فرستاده می‌شود."""
    try:
        return await method(text, parse_mode=ParseMode.HTML, **kwargs)
    except BadRequest as e:
        if "not modified" in str(e).lower():
            raise
        logger.warning("Premium emoji message rejected, sending plain: %s", e)
        plain = re.sub(r"</?tg-emoji[^>]*>", "", text)
        return await method(plain, parse_mode=ParseMode.HTML, **kwargs)


def action_message(user: Any, action: str, reason: str = "") -> str:
    """قالب مشترک پیام دستورها؛ اسم کاربر آبی و قابل کلیک است."""
    name = f"{user.first_name or ''} {getattr(user, 'last_name', None) or ''}".strip() or "کاربر"
    text = (f"{pe('9202817762117872045', '👤')} کاربر ( <a href=\"tg://user?id={user.id}\">{html.escape(name)}</a> )\n\n"
            f"{pe('7311890648470376875', '🔇')} {action}")
    if reason and reason != "بدون دلیل":
        text += f"\nدلیل: <i>{reason}</i>"
    return text


def shamsi(moment: datetime) -> str:
    """تاریخ و ساعت شمسی به وقت ایران؛ ورودی UTC است."""
    local = moment + timedelta(hours=3, minutes=30)
    day, month = jalali_day_month(local)
    year = local.year - (621 if local.month > 3 or (local.month == 3 and month == 1) else 622)
    digits = str.maketrans("0123456789", "۰۱۲۳۴۵۶۷۸۹")
    return f"{year}/{month:02d}/{day:02d} - {local:%H:%M}".translate(digits)


def install_locks_text() -> str:
    ok = pe("1482583844550040901", "✅")
    names = ["لینک", "فایل", "فوروارد", "استیکر", "گیف", "عکس و فیلم", "ویس", "نظرسنجی"]
    head = f'{pe("7043670365435145030", "🛠")} قفل‌های پیش‌فرض فعال شدند:'
    return "\n".join([head] + [f"قفل {name} {ok}" for name in names])


def install_footer_text() -> str:
    return (
        f'{pe("3208282127753301365", "📚")} برای مشاهده راهنما از دستور «راهنما» استفاده نمایید.\n'
        f'{pe("74352191716099650", "⚙️")} برای دریافت پنل تنظیمات دستور «تنظیمات» را ارسال نمایید.\n'
        f'{pe("2711406809763320553", "🔄")} برای تنظیم زبان، از منوی ربات استفاده کنید.\n\n'
        f'{pe("3097090645120615055", "🆘")} درصورت وجود هرگونه مشکل به گروه پشتیبانی مراجعه کنید.'
    )


def home_screen(first_name: str = ""):
    safe_name = html.escape(first_name or "دوست عزیز")
    text = (
        f'{pe("7043670365435145030", "🌹")} سلام <b>{safe_name}</b> عزیز!\n'
        "به بهترین ربات مدیریت گروه DIGI ANTI خوش آمدید!\n"
        f'{pe("5857659969059819408", "🟩")} دستیار قدرتمند برای نظم و امنیت گروه‌ها\n'
        f'{pe("5857659969059819408", "🟩")} ابزارهای حرفه‌ای مدیریت در دسترس شماست\n\n'
        "<b>ویژگی‌های کلیدی:</b>\n"
        f'{pe("1482583844550040901", "✅")} پاسخ‌دهی سریع به دستورات مدیریت کاربران و کنترل دسترسی اعضا\n'
        f'{pe("1482583844550040901", "✅")} ضداسپم و کنترل پیام‌های مزاحم\n'
        f'{pe("1482583844550040901", "✅")} فیلتر کلمات و مدیریت رسانه‌ها\n'
        f'{pe("1482583844550040901", "✅")} قفل لینک، فایل، فوروارد و سایر محتواها\n'
        f'{pe("1482583844550040901", "✅")} سیستم اخطار، سکوت و مسدودسازی\n'
        f'{pe("1482583844550040901", "✅")} تنظیمات اختصاصی برای هر گروه\n'
        "\n<b>نصب و راه‌اندازی:</b>\n"
        "۱. ربات را به گروه خود اضافه کنید.\n"
        "۲. دسترسی ادمین موردنیاز را به ربات بدهید.\n"
        f'۳. روی «{pe("2485867048682567098", "➕")}افزودن ربات به گروه» بزنید.\n\n'
        "در صورت بروز مشکل، از بخش گروه پشتیبانی کمک بگیرید.\n"
        "<b>—— DIGI ANTI ——</b>"
    )
    keyboard = [
        [InlineKeyboardButton("❤️ گروه پشتیبانی", callback_data="ui_support")],
        [InlineKeyboardButton("⚙️ تنظیمات گروه", callback_data="ui_groups"), InlineKeyboardButton("➕ افزودن ربات به گروه", callback_data="ui_add")],
        [InlineKeyboardButton("🇮🇷 language", callback_data="ui_language"), InlineKeyboardButton("📚 راهنمای ربات", callback_data="ui_help")],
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
    logger.info("START received from %s: %r", update.effective_user.id, update.message.text)
    edit = re.search(r"^/start(?:@\w+)?[\s=_]*w-?(\d{5,20})\s*$", update.message.text or "")
    if edit:
        await welcome_start_edit(update, context, -int(edit[1]))
        return
    if context.user_data.pop("wl", None):
        await update.message.reply_text("پنل خوش آمد بسته شد.", reply_markup=ReplyKeyboardRemove())
    payload = re.search(r"^/start(?:@\w+)?[\s=_]*-?(\d{5,20})\s*$", update.message.text or "")
    if payload:  # شناسه‌ی گروه همیشه منفی است
        await start_gate(update, context, -int(payload[1]))
        return
    text, markup = home_screen(update.effective_user.first_name)
    markup = with_owner_button(markup, update.effective_user.id)
    await send_premium(update.message.reply_text, text, reply_markup=markup)


async def start_command_from_callback(q) -> None:
    """Return to exactly the same home content and buttons as /start."""
    first_name = q.from_user.first_name if q.from_user else ""
    text, markup = home_screen(first_name)
    markup = with_owner_button(markup, q.from_user.id if q.from_user else None)
    await send_premium(q.edit_message_text, text, reply_markup=markup)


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
        await send_premium(q.edit_message_text, f'{pe("8559426814237654437", "🌐")} زبان فعلی: فارسی\nتغییر زبان‌های دیگر در این نسخه هنوز فعال نشده است.', reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ بازگشت", callback_data="ui_home")]]))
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


TAG_RECENT_MINUTES = 15  # وایب آنلاین بودن را به ربات نمی‌گوید؛ فعالیت اخیر جایش را می‌گیرد
TAG_EMOJI = {"recent": "340344843262724366", "admins": "8366898127518475539", "all": "9202817762117872045"}
TAG_TITLES = {"recent": "فعال‌های اخیر", "admins": "مدیران", "all": "کل اعضا"}


async def tag_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """منوی تگ؛ تگ‌ها روی پیامی که ریپلای شده فرستاده می‌شوند."""
    msg = update.message
    target_id = (msg.reply_to_message or msg).message_id

    def button(text: str, kind: str) -> InlineKeyboardButton:
        return InlineKeyboardButton(text, callback_data=f"tag_{kind}_{target_id}")

    await send_premium(msg.reply_text, f'{pe("463589733801883009", "🏷")} چه کسانی تگ شوند؟', reply_markup=InlineKeyboardMarkup([
        [button("تگ فعال‌های اخیر", "recent")],
        [button("تگ مدیران", "admins")],
        [button("تگ کل اعضا", "all")],
        [InlineKeyboardButton("بستن", callback_data=f"tag_close_{target_id}", api_kwargs={
            "style": "danger", "icon_custom_emoji_id": "1930687451992860838"})],
    ]))


async def collect_tag_members(context: ContextTypes.DEFAULT_TYPE, chat_id: int, kind: str) -> Dict[int, str]:
    """آیدی و اسم کسانی که باید تگ شوند."""
    admins: Dict[int, str] = {}
    try:
        for admin in await context.bot.get_chat_administrators(chat_id):
            if admin.user.is_bot:
                continue
            try:
                member = await context.bot.get_chat_member(chat_id, admin.user.id)
            except TelegramError as e:
                logger.warning("Could not verify admin %s in %s: %s", admin.user.id, chat_id, e)
                continue
            if member.status in (ChatMemberStatus.OWNER, ChatMemberStatus.ADMINISTRATOR):
                admins[admin.user.id] = admin.user.first_name or "مدیر"
            else:
                logger.info("Tag: %s is listed as admin but has status %s", admin.user.id, member.status)
    except TelegramError as e:
        logger.warning("Could not get admins for tag in %s: %s", chat_id, e)
    if kind == "admins":
        return admins

    session = get_session()
    try:
        query = session.query(User).join(GroupUser, GroupUser.user_id == User.id).filter(
            GroupUser.group_id == chat_id)
        members = {u.id: u.first_name or "کاربر" for u in query.all() if not u.is_bot}
        if kind == "all":
            return {**members, **admins}
        since = (utcnow() - timedelta(minutes=TAG_RECENT_MINUTES)).isoformat()
        seen = session.query(GroupData).filter(
            GroupData.group_id == chat_id, GroupData.kind == "seen", GroupData.value >= since).all()
        recent = {int(row.key) for row in seen}
        return {uid: name for uid, name in {**members, **admins}.items() if uid in recent}
    finally:
        session.close()


async def tag_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    _, kind, target = query.data.split("_")
    chat_id, user_id = query.message.chat.id, query.from_user.id
    if not is_bot_owner(user_id):
        member = await context.bot.get_chat_member(chat_id, user_id)
        if not member_allows(member, "can_delete_messages"):
            await query.answer("فقط مدیران گروه می‌توانند تگ کنند.", show_alert=True)
            return
    await query.answer()
    try:
        await query.message.delete()
    except TelegramError as e:
        logger.warning("Could not delete tag menu in %s: %s", chat_id, e)
    if kind not in TAG_TITLES:
        return

    members = await collect_tag_members(context, chat_id, kind)
    target_id = int(target)
    # هر دو شکل ریپلای فرستاده می‌شود تا تگ روی پیام انتخاب‌شده بنشیند
    reply = {"api_kwargs": {"reply_to_message_id": target_id, "allow_sending_without_reply": True,
                            "reply_parameters": {"message_id": target_id, "allow_sending_without_reply": True}}}

    async def send(text: str) -> None:
        await send_premium(lambda t, **kw: context.bot.send_message(chat_id, t, **kw), text, **reply)

    if not members:
        await send("کسی برای تگ کردن پیدا نشد.")
        return
    head = f"{pe(TAG_EMOJI[kind], '🏷')} تگ {TAG_TITLES[kind]} ({len(members)} نفر)\n\n"
    text, size = head, 60
    for uid, name in members.items():
        name = name[:30]
        if size + len(name) + 1 > 4000:  # ادامه در پیام بعدی
            await send(text)
            text, size = "", 0
        text += f'<a href="tg://user?id={uid}">{html.escape(name)}</a> '
        size += len(name) + 1
    await send(text)


# --- [ راهنما و دستورهای قفل‌ها ] ---

# (عنوان دکمه، [(نام دستور، کلید قفل‌ها)]، توضیح آنچه حذف می‌شود)
def _lock(title, what, keys, command=None):
    return (title, [(command or title, keys)], what)


LOCK_HELP = {
    "link": _lock("لینک", "تمام پیام‌های دارای لینک", ["link", "hyperlink"]),
    "username": _lock("یوزرنیم", "تمام پیام‌های دارای یوزرنیم (@)", ["username"]),
    "hashtag": _lock("هشتگ", "تمام پیام‌های دارای هشتگ", ["hashtag"]),
    "text": _lock("متن", "تمام پیام‌های متنی", ["text"]),
    "farsi": _lock("فارسی", "تمام پیام‌های دارای حروف فارسی", ["farsi"]),
    "english": _lock("انگلیسی", "تمام پیام‌های دارای حروف انگلیسی", ["english"]),
    "game": _lock("بازی", "تمام بازی‌های ارسالی", ["game"]),
    "swear": _lock("فحش", "تمام پیام‌های دارای فحش", ["swear"]),
    "service": _lock("سرویس تلگرام", "تمام پیام‌های سرویس (ورود، خروج، تغییرات گروه و...)", ["service"]),
    "inline": _lock("دکمه شیشه ای", "تمام پیام‌های دارای دکمه شیشه‌ای", ["inline"]),
    "bots": ("ربات و اضافه کننده ربات", [("ربات", ["bot"]), ("اد ربات", ["addbot"])], ""),
    "edit": _lock("ویرایش", "تمام پیام‌ها و رسانه‌های ویرایش‌شده", ["editmsg", "editmedia"]),
    "emoji": _lock("ایموجی", "تمام پیام‌های دارای ایموجی", ["emoji"]),
    "forward": _lock("فوروارد", "تمام پیام‌های فورواردشده", ["forward"]),
    "gif": _lock("گیف", "تمام گیف‌های ارسالی", ["gif"]),
    "sticker": ("استیکر", [("استیکر", ["sticker"]), ("استیکر متحرک", ["animsticker"])], "تمام استیکرهای ارسالی"),
    "photo": _lock("عکس", "تمام عکس‌های ارسالی", ["photo"]),
    "document": _lock("فایل", "تمام فایل‌های ارسالی", ["document"]),
    "contact": _lock("مخاطب", "تمام مخاطب‌های ارسالی", ["contact"]),
    "location": _lock("مکان", "تمام موقعیت‌های مکانی ارسالی", ["location"]),
    "spoiler": _lock("اسپویلر", "تمام پیام‌های دارای اسپویلر", ["spoiler"]),
    "slash": _lock("کامند", "تمام پیام‌های دارای کامند (/)", ["slash"]),
    "pin": _lock("سنجاق", "", ["pin"]),
    "video": ("فیلم و فیلم سلفی", [("فیلم", ["video"]), ("فیلم سلفی", ["videonote"])], "تمام فیلم‌ها و فیلم‌های سلفی ارسالی"),
    "sound": ("صدا و ویس", [("آهنگ", ["audio"]), ("ویس", ["voice"])], "تمام آهنگ‌ها و ویس‌های ارسالی"),
    "commands": _lock("دستورات عمومی", "دستورات عمومی ربات که ارسال می‌شوند", ["commands"], "دستورات"),
}

LOCK_COMMANDS = {name: keys for _, commands, _ in LOCK_HELP.values() for name, keys in commands}
LOCK_COMMANDS.update({
    "هایپر لینک": ["hyperlink"], "هویت مخفی": ["anonymous"], "منشن": ["mention"],
    "عضو جدید": ["newmember"], "ریپلای": ["reply"], "ریپلای خارجی": ["extreply"],
    "استوری": ["story"], "نظرسنجی": ["poll"], "نوشتار": ["text"], "اد کردن ربات": ["addbot"],
    "ویدیو": ["video"], "ویدیو مسیج": ["videonote"], "ویرایش پیام": ["editmsg"], "ویرایش رسانه": ["editmedia"],
})

LOCK_HELP_LAYOUT = [["link", "username", "hashtag"], ["english", "farsi", "text"], ["swear", "game"],
                    ["service"], ["inline"], ["bots"], ["forward", "emoji", "edit"],
                    ["photo", "sticker", "gif"], ["location", "contact", "document"],
                    ["pin", "slash", "spoiler"], ["video"], ["sound"], ["commands"]]


def lock_help_text(key: str) -> str:
    title, commands, what = LOCK_HELP[key]
    if key == "pin":
        body = "با فعالسازی این قفل، پیامی که کاربران بدون مقام سنجاق کنند، بلافاصله توسط ربات از سنجاق برداشته می‌شود."
    elif key == "bots":
        body = ("قفل ربات: پیام ربات‌ها و پیام‌هایی که با ربات ارسال شده‌اند حذف می‌شوند.\n"
                "قفل اد ربات: رباتی که کاربران بدون مقام اضافه کنند از گروه بن می‌شود.")
    else:
        body = f"با فعالسازی این قفل، {what} توسط کاربران بدون مقام، بلافاصله توسط ربات حذف می‌شوند."
    lines = "\n".join(f"\u200e❯ قفل {name}\n\u200e❯ بازکردن {name}" for name, _ in commands)
    return f"◄ قفل {title}\n\n{body}\n\n❯❯ دستورات فارسی:\n{lines}"


def lock_help_menu() -> Tuple[str, InlineKeyboardMarkup]:
    rows = [[InlineKeyboardButton(f"• {LOCK_HELP[k][0]}", callback_data=f"help_l_{k}") for k in row]
            for row in LOCK_HELP_LAYOUT]
    rows.append([InlineKeyboardButton("بازگشت ◄", callback_data="help_home", api_kwargs={"style": "danger"})])
    return f'{pe("354326534859198186", "🔒")} راهنمای ربات بخش قفل‌ها :', InlineKeyboardMarkup(rows)


async def set_lock_command(update: Update, context: ContextTypes.DEFAULT_TYPE, locked: bool) -> None:
    if not update.message or not update.effective_chat or not update.effective_user:
        return
    name = " ".join(context.args or ())
    if name not in LOCK_COMMANDS:
        await update.message.reply_text("نوع قفل را درست بنویسید؛ مثال: «قفل عکس». فهرست قفل‌ها در «راهنما» است.")
        return
    chat_id = update.effective_chat.id
    session = get_session()
    try:
        group = await get_or_create_group(session, chat_id, update.effective_chat.title)
        changed = [k for k in LOCK_COMMANDS[name] if (k in active_locks(session, group)) != locked]
        for key in changed:
            toggle_lock(session, group, key)
        if changed:
            await log_admin_action(session, chat_id, update.effective_user.id,
                                   "lock_media" if locked else "unlock_media", reason=name)
            reply = f"✅ قفل {name} {'فعال' if locked else 'غیرفعال'} شد."
        else:
            reply = f"ℹ️ قفل {name} از قبل {'فعال' if locked else 'غیرفعال'} بود."
        await update.message.reply_text(reply)
    except SQLAlchemyError as e:
        logger.error("Lock command failed in %s: %s", chat_id, e)
        await update.message.reply_text("❗️ خطایی در دیتابیس رخ داد. دوباره امتحان کنید.")
    finally:
        session.close()


# --- [ راهنمای دکمه‌ای ] ---

HELP_HOME_TEXT = f'{pe("3208282127753301365", "📚")} راهنمای ربات صفحه اصلی :'
HELP_SOON = "این قابلیت در نسخه‌های بعدی فعال می‌شود."

# کلید: (عنوان دکمه، متن صفحه)
HELP_PAGES = {
    "locks": ("مدیریت قفل‌ها", "قفل عکس ← قفل کردن\nباز کردن عکس ← باز کردن\n\nانواع: عکس، فیلم، لینک، فوروارد، استیکر، گیف، ویس، فایل، ویدیو مسیج، نظرسنجی، بازی\n\nقفل شبانه ← از ۰۰:۰۰ تا ۰۷:۰۰\nقفل شبانه ۲۳ ۱۱ ← ساعت دلخواه\nقفل شبانه خاموش"),
    "settings": ("تنظیمی", "پنل\nتنظیمات\nتنظیم قوانین [متن]\nحذف قوانین\nقوانین"),
    "tabchi": ("تبچی ها", "ضد تبچی روشن\nضد تبچی خاموش"),
    "user": ("پنل کاربر", "آیدی\nاطلاعات (ریپلای)\nنمایش اعتبار\nقوانین"),
    "punish": ("مجازات کاربران", "روی پیام کاربر ریپلای کنید یا @نام‌کاربری بنویسید:\n\nاخطار [دلیل] / حذف اخطار / اخطارها\nسکوت ۳۰ دقیقه / رفع سکوت\nبن / بن ۱ روز / رفع بن\nاخراج"),
    "admins": ("ارتقا و عزل کاربران", "روی پیام کاربر ریپلای کنید:\n\nادمین ← حذف پیام، بن، سنجاق\nادمین فول ← همه‌ی دسترسی‌ها (فقط مالک گروه)\nبرکناری ادمین (فقط مالک گروه)"),
    "filter": ("فیلتر کلمات", "افزودن فیلتر [کلمه]\nحذف فیلتر [کلمه]\nلیست فیلتر"),
    "purge": ("پاکسازی", "حذف (ریپلای)\nپاکسازی ۱۰\nپاکسازی ← ⚠️ کل پیام‌های گروه را پاک می‌کند"),
    "add": ("اد اجباری", "اد اجباری ۳\nاد اجباری خاموش"),
    "welcome": ("خوش آمدگویی", "تنظیم خوشامد [متن]\nحذف خوشامد\n\nدر متن می‌توانید {user} و {group} بنویسید."),
    "join": ("عضویت اجباری", "عضویت اجباری کانال را سازنده‌ی ربات تنظیم می‌کند.\n\nمعاف (ریپلای)\nلغو معاف (ریپلای)"),
    "stats": ("آمار فعالیت‌ها", "اطلاعات گروه ← تعداد اعضا و وضعیت تنظیمات"),
    "replies": ("پاسخ خودکار", "افزودن پاسخ سلام = درود\nحذف پاسخ سلام"),
    "fun": ("سرگرمی و کاربردی", "تگ\nاعتبار مثبت / اعتبار منفی\nنمایش اعتبار\nسنجاق (ریپلای) / برداشتن سنجاق\nگزارش (ریپلای)\nگزارش ها"),
    "adv": ("تنظیمات پیشرفته", "یک بخش را انتخاب کنید:"),
    "original": ("دیجی آنتی اصلی کدومه؟", "ما ربات اصلی و رسمی «دیجی آنتی» در وایب هستیم.\nهر رباتی غیر از ما که خودش را دیجی آنتی معرفی کند، فیک است.\n\n"
                 "مراقب نسخه‌های تقلبی باشید و امنیت گروهتان را فقط به دیجی آنتی اصلی بسپارید. 🛡"),
}


# آیدی ایموجی پریمیوم بالای هر صفحه‌ی راهنما
HELP_EMOJI = {
    "settings": ("74352191716099650", "⚙️"), "user": ("5049112590345130593", "👤"),
    "punish": ("1930687451992860838", "⛔️"), "admins": ("1393076460234256005", "👮"),
    "filter": ("3454283915651750655", "🔤"), "purge": ("8845516221557061181", "🗑"),
    "welcome": ("8136482191394080031", "👋"), "join": ("6325722351760768280", "📢"),
    "stats": ("33220572805952859", "📊"), "replies": ("6098314863389718514", "💬"),
    "fun": ("8136482191394080031", "🎮"), "original": ("4082565922852450639", "✅"),
}


def help_menu_markup(private: bool) -> InlineKeyboardMarkup:
    def b(key):
        return InlineKeyboardButton(f"• {HELP_PAGES[key][0]}", callback_data=f"help_{key}")
    # در هر ردیف، اولین دکمه سمت چپ نمایش داده می‌شود
    layout = [["locks"], ["adv"], ["tabchi", "settings"], ["punish", "user"], ["admins"], ["purge", "filter"],
              ["welcome", "add"], ["stats", "join"], ["replies"], ["fun"], ["original"]]
    rows = [[b(k) for k in row] for row in layout]
    rows.append([InlineKeyboardButton("بازگشت ◄", callback_data="ui_home" if private else "settings_home",
                                      api_kwargs={"style": "danger"})])
    return InlineKeyboardMarkup(rows)


async def help_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    if not query or not query.message:
        return
    await safe_answer(query)
    private = query.message.chat.type == ChatType.PRIVATE
    name = query.data[len("help_"):]
    page = HELP_PAGES.get(name)
    if name == "locks":
        text, markup = lock_help_menu()
    elif name == "adv":
        text, markup = "⚙️ تنظیمات پیشرفته :\n\nیک بخش را انتخاب کنید:", adv_help_menu()
    elif name.startswith("a_") and name[2:] in ADV_HELP:
        title, body = ADV_HELP[name[2:]]
        text = f"{title} :\n\n{html.escape(body, quote=False)}"
        markup = InlineKeyboardMarkup([[InlineKeyboardButton(
            "بازگشت ◄", callback_data="help_adv", api_kwargs={"style": "danger"})]])
    elif name.startswith("l_") and name[2:] in LOCK_HELP:
        text = html.escape(lock_help_text(name[2:]), quote=False)
        markup = InlineKeyboardMarkup([[InlineKeyboardButton(
            "بازگشت ◄", callback_data="help_locks", api_kwargs={"style": "danger"})]])
    elif page:
        icon = pe(*HELP_EMOJI[name]) if name in HELP_EMOJI else "📚"
        text = f"{icon} {page[0]} :\n\n{html.escape(page[1], quote=False)}"
        markup = InlineKeyboardMarkup([[InlineKeyboardButton(
            "بازگشت ◄", callback_data="help_home", api_kwargs={"style": "danger"})]])
    else:
        text, markup = HELP_HOME_TEXT, help_menu_markup(private)
    try:
        await send_premium(query.edit_message_text, text, reply_markup=markup)
    except BadRequest as e:
        if "Message is not modified" not in str(e):
            logger.warning("Help menu edit failed: %s", e)


# --- [ پاسخ خودکار، ویژه، خداحافظی، طول متن، تکراری ] ---

def group_data(session, chat_id: int, kind: str) -> Dict[str, str]:
    return {r.key: r.value for r in session.query(GroupData).filter_by(group_id=chat_id, kind=kind)}


def set_group_data(session, chat_id: int, kind: str, key: str, value: Optional[str]) -> None:
    """value=None یعنی حذف."""
    row = session.query(GroupData).filter_by(group_id=chat_id, kind=kind, key=key).first()
    if value is None:
        if row:
            session.delete(row)
    elif row:
        row.value = value
    else:
        session.add(GroupData(group_id=chat_id, kind=kind, key=key, value=value))
    session.commit()


async def handle_extra_commands(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    message = update.message
    if not message or not message.text:
        return False
    text = message.text.strip()
    target = message.reply_to_message.from_user if message.reply_to_message else None
    change = None  # (kind, key, value, پیام تایید)
    if text in ("حالت تست روشن", "حالت تست خاموش"):
        if not await is_user_admin_or_owner(message.chat_id, update.effective_user.id, context):
            return False
        on = text.endswith("روشن")
        session = get_session()
        try:
            set_group_data(session, message.chat_id, "setting", "test", "1" if on else None)
        finally:
            session.close()
        perms = await get_bot_admin_permissions(message.chat_id, context)
        if not perms:
            note = "❗️ ربات مدیر گروه نیست؛ هیچ قفلی کار نمی‌کند."
        elif not perms.can_delete_messages:
            note = "❗️ ربات دسترسی «حذف پیام» ندارد؛ قفل‌ها کار نمی‌کنند."
        else:
            note = "✅ ربات دسترسی حذف پیام دارد."
        state = "روشن شد؛ قفل‌ها روی مدیرها هم اعمال می‌شوند" if on else "خاموش شد"
        await message.reply_text(f"🧪 حالت تست {state}.\n{note}")
        return True
    if m := re.fullmatch(r"افزودن پاسخ\s+([^=]{1,100}?)\s*=\s*(.{1,900})", text, re.S):
        change = ("reply", m[1].strip(), m[2], "✅ پاسخ خودکار ثبت شد.")
    elif m := re.fullmatch(r"حذف پاسخ\s+(.{1,100})", text):
        change = ("reply", m[1].strip(), None, "✅ پاسخ خودکار حذف شد.")
    elif text in ("ویژه", "حذف ویژه") and target:
        adding = text == "ویژه"
        change = ("vip", str(target.id), "" if adding else None,
                  "✅ کاربر ویژه شد." if adding else "✅ کاربر از ویژه‌ها حذف شد.")
    elif m := re.fullmatch(r"تنظیم خداحافظی\s+(.{1,900})", text, re.S):
        change = ("setting", "goodbye", m[1], "✅ متن خداحافظی ثبت شد.")
    elif text == "حذف خداحافظی":
        change = ("setting", "goodbye", None, "✅ خداحافظی خاموش شد.")
    elif m := re.fullmatch(r"قفل طول متن\s+(\d{1,4})", text):
        change = ("setting", "maxlen", m[1], f"✅ پیام‌های بیشتر از {m[1]} کاراکتر حذف می‌شوند.")
    elif text in ("بازکردن طول متن", "باز کردن طول متن"):
        change = ("setting", "maxlen", None, "✅ قفل طول متن خاموش شد.")
    elif text == "قفل تکراری":
        change = ("setting", "duplicate", "1", "✅ قفل پیام تکراری فعال شد.")
    elif text in ("بازکردن تکراری", "باز کردن تکراری"):
        change = ("setting", "duplicate", None, "✅ قفل پیام تکراری غیرفعال شد.")
    if not change or not await is_user_admin_or_owner(message.chat_id, update.effective_user.id, context):
        return False
    limit_key = "vip" if change[0] == "vip" else "settings"
    if await adm_blocked(message.chat_id, update.effective_user.id, limit_key, context):
        await message.reply_text(adm_notice(limit_key))
        return True
    session = get_session()
    try:
        set_group_data(session, message.chat_id, *change[:3])
        if change[1] == "goodbye":
            set_group_data(session, message.chat_id, "byecfg", "on", "1" if change[2] else "0")
            set_group_data(session, message.chat_id, "byecfg", "text", change[2])
    finally:
        session.close()
    await message.reply_text(change[3])
    return True


async def send_auto_reply(update: Update) -> None:
    message = update.message
    if not message or not message.text:
        return
    session = get_session()
    try:
        answer = group_data(session, message.chat_id, "reply").get(message.text.strip())
    finally:
        session.close()
    if answer:
        await message.reply_text(answer)


# --- [ قفل‌ها ] ---

# در هر ردیف، اولین دکمه سمت چپ نمایش داده می‌شود
LOCK_PAGES = [
    [[("link", "لینک"), ("hyperlink", "هایپر لینک")], [("username", "یوزرنیم"), ("hashtag", "هشتگ")],
     [("text", "نوشتار"), ("service", "سرویس تلگرام")], [("emoji", "ایموجی"), ("swear", "فحش")],
     [("forward", "فوروارد"), ("inline", "دکمه شیشه‌ای")], [("game", "بازی"), ("anonymous", "هویت مخفی")],
     [("addbot", "اد کردن ربات"), ("bot", "ربات")], [("editmsg", "ویرایش پیام"), ("editmedia", "ویرایش رسانه")]],
    [[("photo", "عکس"), ("video", "فیلم")], [("audio", "آهنگ"), ("document", "فایل")],
     [("gif", "گیف"), ("sticker", "استیکر")], [("location", "مکان"), ("contact", "مخاطب")],
     [("commands", "دستورات"), ("animsticker", "استیکر متحرک")], [("videonote", "فیلم سلفی"), ("voice", "ویس")]],
    [[("slash", "کامند")], [("newmember", "عضوجدید"), ("mention", "منشن")],
     [("reply", "ریپلای"), ("spoiler", "اسپویلر")], [("extreply", "ریپلای خارجی")],
     [("poll", "نظرسنجی"), ("story", "استوری")]],
]
LOCK_COLUMNS = {
    "link": "lock_links", "forward": "lock_forwards", "game": "lock_games", "photo": "lock_photos",
    "video": "lock_videos", "document": "lock_documents", "gif": "lock_gifs", "sticker": "lock_stickers",
    "videonote": "lock_videonotes", "voice": "lock_voice", "poll": "lock_polls",
}
SWEAR_WORDS = {"کیر", "کص", "کون", "کونی", "جنده", "کسکش", "کصکش", "جاکش", "قحبه", "لاشی",
               "حرومزاده", "حرامزاده", "مادرجنده", "کیری", "گایید", "گاییدم", "دیوث"}
EMOJI_RE = re.compile("[\U0001F000-\U0001FAFF\u2600-\u27BF\u2B00-\u2BFF\u231A-\u23FA]")


def active_locks(session, group) -> set:
    keys = {k for k, column in LOCK_COLUMNS.items() if getattr(group, column)}
    return keys | {r.key for r in session.query(ExtraLock).filter_by(group_id=group.id)}


def message_lock_keys(message, edited: bool) -> set:
    """همه‌ی قفل‌هایی که این پیام را شامل می‌شوند."""
    text = message.text or message.caption or ""
    entities = tuple(message.entities or ()) + tuple(message.caption_entities or ())
    types = {e.type for e in entities}
    has = lambda name: bool(getattr(message, name, None) or message.api_kwargs.get(name))
    found = {name for name in ("photo", "video", "audio", "voice", "game", "contact", "poll", "story") if has(name)}
    if has("video_note"):
        found.add("videonote")
    if has("animation"):
        found.add("gif")
    elif has("document"):
        found.add("document")
    if message.sticker:
        moving = message.sticker.is_animated or message.sticker.is_video
        found.add("animsticker" if moving else "sticker")
    if has("location") or has("venue"):
        found.add("location")
    for entity_type, key in (("url", "link"), ("text_link", "hyperlink"), ("hashtag", "hashtag"),
                             ("mention", "username"), ("text_mention", "mention"),
                             ("spoiler", "spoiler"), ("bot_command", "slash")):
        if entity_type in types:
            found.add(key)
    if re.search(r"(t\.me/|https?://|www\.)", text, re.I):
        found.add("link")
    if re.search(r"(?<!\w)@\w{4,}", text):
        found.add("username")
    if re.search(r"(?<!\w)#\w+", text):
        found.add("hashtag")
    if text.startswith("/"):
        found.add("slash")
    if message.text:
        found.add("text")
        words = normalize_fa(message.text).split()
        if words and any(" ".join(words[:n]) in {a for k in persian_commands() for a in k.split("|")} for n in (1, 2, 3)):
            found.add("commands")
    if set(re.findall(r"[آ-ی]+", text.replace("ي", "ی").replace("ك", "ک"))) & SWEAR_WORDS:
        found.add("swear")
    if re.search(r"[\u0621-\u064a\u067e\u0686\u0698\u06a9\u06af\u06cc]", text):
        found.add("farsi")
    if re.search(r"[A-Za-z]", text):
        found.add("english")
    if EMOJI_RE.search(text) or "custom_emoji" in types:
        found.add("emoji")
    if has("forward_origin") or has("forward_date"):
        found.add("forward")
    if message.reply_markup:
        found.add("inline")
    if message.sender_chat:
        found.add("anonymous")
    sender = message.from_user
    if message.via_bot or (sender and sender.is_bot and not message.sender_chat):
        found.add("bot")
    if has("has_media_spoiler"):
        found.add("spoiler")
    reply = message.reply_to_message
    if reply and not reply.forum_topic_created:
        found.add("reply")
    if has("external_reply"):
        found.add("extreply")
    if has("reply_to_story"):
        found.add("story")
    if edited:
        media = message.effective_attachment
        found.add("editmedia" if media else "editmsg")
    return found


async def enforce_locks(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """اگر پیام عضو عادی قفل باشد حذفش می‌کند."""
    message = update.effective_message
    chat_id, user_id = update.effective_chat.id, update.effective_user.id
    if user_id == context.bot.id:
        return False
    is_admin = await is_user_admin_or_owner(chat_id, user_id, context)
    session = get_session()
    try:
        group = await get_or_create_group(session, chat_id, update.effective_chat.title)
        testing = "test" in group_data(session, chat_id, "setting")
        if not testing and (is_admin or str(user_id) in group_data(session, chat_id, "vip")):
            return False
        # دستورهای مدیریتی در حالت تست حذف نشوند تا بشود قفل را باز کرد
        if is_admin and (message.text or "").startswith(("قفل", "بازکردن", "باز کردن", "حالت تست", "پنل")):
            return False
        hit = active_locks(session, group) & message_lock_keys(message, bool(update.edited_message))
        extra = group_data(session, chat_id, "setting")
        text = message.text or message.caption
        if text and "maxlen" in extra and len(text) > int(extra["maxlen"]):
            hit.add("maxlen")
        # حداقل فقط برای پیام متنی است تا عکس با توضیح کوتاه حذف نشود
        if message.text and "minlen" in extra and len(message.text.strip()) < int(extra["minlen"]):
            hit.add("minlen")
        # فقط پیامی که قفل دیگری حذفش نکرده به حافظه‌ی تکراری‌ها می‌رود
        if not hit and text and "duplicate" in extra and not update.edited_message \
                and dp_is_repeat(chat_id, text, context):
            hit.add("duplicate")
    finally:
        session.close()
    if not hit:
        return False
    try:
        await message.delete()
    except TelegramError as e:
        logger.warning("Lock %s could not delete in %s: %s", hit, chat_id, e)
        return False
    await dr_notify(update, context, hit)
    return True


async def enforce_service_locks(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    message, chat = update.message, update.effective_chat
    if not message or not chat:
        return
    session = get_session()
    try:
        group = await get_or_create_group(session, chat.id, chat.title)
        locks, minutes = active_locks(session, group), group.restrict_duration_minutes
    finally:
        session.close()
    adder = message.from_user
    by_admin = bool(adder) and await is_user_admin_or_owner(chat.id, adder.id, context)
    await tabchi_on_join(update, context, by_admin)
    await advanced_on_join(update, context, by_admin)
    for member in message.new_chat_members or ():
        if member.id == context.bot.id or by_admin:
            continue
        try:
            if member.is_bot and "addbot" in locks:
                await context.bot.ban_chat_member(chat.id, member.id)
            elif not member.is_bot and "newmember" in locks:
                await context.bot.restrict_chat_member(
                    chat.id, member.id, permissions=ChatPermissions(can_send_messages=False),
                    until_date=utcnow() + timedelta(minutes=max(minutes, 1)))
        except TelegramError as e:
            logger.warning("Join lock failed in %s: %s", chat.id, e)
    pinned = message.pinned_message
    if pinned and "pin" in locks and not by_admin:
        try:
            await context.bot.unpin_chat_message(chat.id, message_id=pinned.message_id)
        except TelegramError as e:
            logger.warning("Pin lock failed in %s: %s", chat.id, e)
    if "service" in locks:
        try:
            await message.delete()
        except TelegramError as e:
            logger.warning("Service lock could not delete in %s: %s", chat.id, e)


async def show_locks(query, session, group, page: int) -> None:
    locks = active_locks(session, group)

    def button(key, title):
        on = key in locks
        return InlineKeyboardButton(f"{title} ✓" if on else title, callback_data=f"settings_tl_{page}_{key}",
                                    api_kwargs={"style": "success"} if on else None)

    def nav(title, target):
        return InlineKeyboardButton(title, callback_data=target, api_kwargs={"style": "danger"})

    rows = [[button(*item) for item in row] for row in LOCK_PAGES[page]]
    arrows = []
    if page > 0:
        arrows.append(nav("صفحه قبل ◄", f"settings_lockp_{page - 1}"))
    if page < len(LOCK_PAGES) - 1:
        arrows.append(nav("► صفحه بعد", f"settings_lockp_{page + 1}"))
    rows += [arrows, [nav("بازگشت ◄", "settings_home")]]
    part = ("اول", "دوم", "سوم")[page]
    await query.edit_message_text(f"پنل تنظیمات گروه :\nپنل اصلی ← قفلها ← بخش {part}",
                                  reply_markup=InlineKeyboardMarkup(rows))


def toggle_lock(session, group, key: str) -> None:
    if key in LOCK_COLUMNS:
        setattr(group, LOCK_COLUMNS[key], not getattr(group, LOCK_COLUMNS[key]))
    else:
        row = session.query(ExtraLock).filter_by(group_id=group.id, key=key).first()
        session.delete(row) if row else session.add(ExtraLock(group_id=group.id, key=key))
    session.commit()


# --- [ تنظیمات پیشرفته ] ---

# در هر ردیف، اولین دکمه سمت چپ نمایش داده می‌شود
ADVANCED_PAGES = [
    [["⏱ رسانه موقت"], ["🔰 ضد خیانت", "🔎 تایید هویت"], ["🔮 اد اجباری", "📮 عضویت اجباری"],
     ["⚠️ تنظیم اخطار", "💬 خوش آمد"], ["✂️ سختگیرانه", "📚 ضد تبچی"], ["🔏 پیام رگباری", "✅ قفل خودکار"],
     ["⚙️ اختیارات گروه", "♻️ قفل لیمیت"], ["🔒 قفل امکانات", "🎚 پاکسازی گروه"],
     ["🧭 Time Zone", "📬 گزارشات"]],
    [["👋 خداحافظی"], ["🔠 قفل طول متن (کاراکتر)"], ["🔁 پیام تکراری", "🚨 گزارش تخلف"],
     ["🔍 کانال رویداد"], ["پیام کانال 📢"]],
]


async def show_advanced(query, group, page: int) -> None:
    def button(title, data, style="primary"):
        return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style})

    ids = {title: key for key, (title, _) in ADVANCED_INFO.items()}
    ids.update({title: key for key, (title, _) in ADV_HELP.items() if title not in ids})
    rows = [[button(title, "nv_soon" if title in NEXT_VERSION else {"temp": "tm_open", "betray": "bt_open", "verify": "vr_open", "addforce": "fa_open", "warn": "wn_open", "welcome": "wl_open", "strict": "st_open", "tabchi": "tb_open", "flood": "rp_open", "night": "al_open", "rights": "gp_open", "limit": "lm_open", "nofun": "am_open", "purgeall": "ap_open", "summary": "dr_open", "bye": "by_open", "len": "ln_open", "report": "rt_open", "dup": "dp_open"}.get(ids.get(title), f"adv_{ids.get(title, 'soon')}"))
             for title in row] for row in ADVANCED_PAGES[page]]
    if page == 0:
        welcome = "فعال" if group.welcome_enabled else "غیرفعال"
        head = "〽️ تنظیمات پیشرفته :"
        tabchi = "فعال" if "tabchi" in adv_settings(group.id) else "غیرفعال"
        status = f"├ خوش آمدگویی : {welcome}\n├ ضد تبچی : {tabchi}"
        rows.append([button("بازگشت ◄", "settings_home", "danger"),
                     button("► صفحه بعد", "settings_advp_1", "danger")])
    else:
        head = "〽️ تنظیمات پیشرفته بخش دوم:"
        status = f"├ گزارش تخلف : {'فعال' if rt_config(query.message.chat.id)['on'] else 'غیرفعال'}"
        rows.append([button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(f"{head}\n\n{status}\n~ ~ ~ ~ ~ ~ ~ ~ ~ ~",
                                  reply_markup=InlineKeyboardMarkup(rows))


ADVANCED_INFO = {
    "bye": ("👋 خداحافظی", "تنظیم خداحافظی [متن]\nحذف خداحافظی\nدر متن: {user} و {group}"),
    "len": ("🔠 قفل طول متن (کاراکتر)", "قفل طول متن 200\nبازکردن طول متن"),
    "dup": ("🔁 پیام تکراری", "قفل تکراری\nبازکردن تکراری"),
    "welcome": ("💬 خوش آمد", "تنظیم خوشامد [متن]\nحذف خوشامد"),
    "warn": ("⚠️ تنظیم اخطار", "بنویسید «تنظیمات کامل» تا حداکثر اخطار را تنظیم کنید."),
    "flood": ("🔏 پیام رگباری", "از پنل، بخش «پیام رگباری» را باز کنید."),
}


async def advanced_soon_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    key = update.callback_query.data[len("adv_"):]
    info = ADVANCED_INFO.get(key) or ADV_HELP.get(key)
    await safe_answer(update.callback_query, info[1][:200] if info else "این قابلیت در نسخه بعدی فعال می‌شود.",
                      show_alert=True)


@require_admin_permission("can_change_info")
async def status_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """خلاصه‌ی وضعیت گروه برای دستور «تنظیمات»."""
    if not update.message:
        return
    chat_id = update.effective_chat.id
    session = get_session()
    try:
        group = await get_or_create_group(session, chat_id, update.effective_chat.title)
        locks = active_locks(session, group)
        titles = {key: title for page in LOCK_PAGES for row in page for key, title in row}
        titles.update({"farsi": "فارسی", "english": "انگلیسی", "pin": "سنجاق", "commands": "دستورات عمومی"})
        on = pe("1584370806034726032", "✅")    # چیزی فعال یا ثبت شده است
        off = pe("1930687451992860838", "▫️")   # چیزی ثبت نشده است
        lines = [f"{on} {title}" for key, title in titles.items() if key in locks]
        welcome = "فعال" if group.welcome_enabled else "غیرفعال"
        limit, words = warn_config(chat_id)["limit"], len(await get_forbidden_words(session, chat_id))
    finally:
        session.close()
    sep = "~ ~ ~ ~ ~ ~ ~ ~ ~ ~"
    welcome_icon = on if welcome == "فعال" else off
    await send_premium(
        update.message.reply_text,
        f"{on} قفل های فعال گروه :\n\n" + ("\n".join(lines) or f"{off} هیچ قفلی فعال نیست")
        + f"\n{sep}\n\n{pe('6325722351760768280', '📢')} تنظیمات ورود کاربر :\n\n"
        + f"{welcome_icon} خوش‌ آمدگویی {welcome}\n{sep}\n\n"
        + f"{pe('74352191716099650', '⚙️')} تنظیمات گروه :\n\n"
        + f"{on} حالت اخطار بن ⇜ حداکثر اخطار ( {limit} )\n"
        + f"{on} تعداد کلمات فیلتر ⇜ ( {words} )\n"
        + f"{pe('7419217294578380724', '🆔')} آیدی عددی گروه ( {chat_id} )\n\n━━ 🅳🅸🅶🅸 ━━")


# --- [ بخش لیست‌ها ] ---

BAN_ACTIONS = {"ban", "temp_ban", "auto_ban_on_warn", "auto_ban_flood", "auto_ban_forbidden_word", "report_ban"}
LIST_TITLES = {
    "owners": "مالکین", "admins": "مدیران", "vip": "اعضای ویژه", "filter": "کلمات فیلتر",
    "muted": "سکوت شده‌ها", "banned": "بن شده‌ها", "exempt": "لیست معاف", "warned": "لیست اخطار",
    "replies": "پاسخ‌های خودکار", "usernames": "یوزرنیم مجاز", "forwards": "فوروارد مجاز",
    "scheduled": "پست زمانبندی شده",
}


def list_button(key: str) -> InlineKeyboardButton:
    return InlineKeyboardButton(f"• {LIST_TITLES[key]}", callback_data=f"settings_list_{key}",
                                api_kwargs={"style": "primary"})


MUTE_ACTIONS = {"mute", "auto_mute_on_warn", "auto_mute_flood", "auto_mute_forbidden_word", "report_mute"}
JALALI_MONTHS = ["فروردین", "اردیبهشت", "خرداد", "تیر", "مرداد", "شهریور",
                 "مهر", "آبان", "آذر", "دی", "بهمن", "اسفند"]
LINE = "~ ~ ~ ~"


def jalali_day_month(d: datetime) -> Tuple[int, int]:
    """روز و ماه شمسی یک تاریخ میلادی."""
    offsets = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    y2 = d.year + 1 if d.month > 2 else d.year
    days = (355666 + 365 * d.year + (y2 + 3) // 4 - (y2 + 99) // 100
            + (y2 + 399) // 400 + d.day + offsets[d.month - 1])
    days %= 12053
    days %= 1461
    if days > 365:
        days = (days - 1) % 365
    if days < 186:
        return days % 31 + 1, days // 31 + 1
    return (days - 186) % 30 + 1, (days - 186) // 30 + 7


def iran_time_line(moment: datetime) -> str:
    local = moment + timedelta(hours=3, minutes=30)  # زمان دیتابیس UTC است
    day, month = jalali_day_month(local)
    digits = str.maketrans("0123456789", "۰۱۲۳۴۵۶۷۸۹")
    return f"{local:%H:%M}  ( {day:02d} {JALALI_MONTHS[month - 1]} )".translate(digits)


async def collect_lists(context, session, chat_id: int) -> Dict[str, list]:
    """داده‌های لیست‌ها؛ لیست‌های نسخه‌ی بعدی اینجا نیستند."""
    data: Dict[str, list] = {"owners": [], "admins": []}
    try:
        for admin in await context.bot.get_chat_administrators(chat_id):
            if admin.user.is_bot:
                continue
            key = "owners" if admin.status == ChatMemberStatus.OWNER else "admins"
            data[key].append((admin.user.id, admin.user.first_name))
    except TelegramError as e:
        logger.warning("Could not list admins of %s: %s", chat_id, e)

    members = session.query(GroupUser).filter_by(group_id=chat_id).all()
    data["warned"] = [(m.user_id, m.warns) for m in members if (m.warns or 0) > 0]
    data["filter"] = await get_forbidden_words(session, chat_id)
    data["vip"] = list(group_data(session, chat_id, "vip"))
    data["replies"] = list(group_data(session, chat_id, "reply").items())

    mutes: Dict[int, AdminLog] = {}
    bans: Dict[int, AdminLog] = {}
    logs = session.query(AdminLog).filter(
        AdminLog.group_id == chat_id, AdminLog.action.in_(MUTE_ACTIONS | BAN_ACTIONS | {"unban"})
    ).order_by(AdminLog.id).all()
    for log in logs:
        if log.action in MUTE_ACTIONS:
            mutes[log.target_user_id] = log
        elif log.action == "unban":
            bans.pop(log.target_user_id, None)
        else:
            bans[log.target_user_id] = log

    now = utcnow()
    muted = [(m.user_id, mutes.get(m.user_id)) for m in members
             if m.is_muted and (m.mute_until is None or m.mute_until > now)]
    banned = []
    for user_id, log in bans.items():
        if log.action == "temp_ban":  # شاید مدت بن تمام شده باشد
            try:
                member = await context.bot.get_chat_member(chat_id, user_id)
                if member.status != ChatMemberStatus.BANNED:
                    continue
            except TelegramError:
                pass
        banned.append((user_id, log))
    newest = lambda item: item[1].timestamp if item[1] else datetime.min
    data["muted"] = sorted(muted, key=newest, reverse=True)
    data["banned"] = sorted(banned, key=newest, reverse=True)
    return data


def format_list(key: str, items: list) -> str:
    if key in ("owners", "admins"):
        head = "🥇 لیست مالکین ربات :" if key == "owners" else "🥈 لیست مدیران ربات :"
        rows = [f"©️ شناسه : <code>{uid}</code>\n👤 نام : {html.escape(name)}\n{LINE}" for uid, name in items[:30]]
        empty = "• لیست خالی است."
    elif key == "filter":
        head = "• لیست عبارات فیلتر شده :"
        rows = [f"› <code>{html.escape(word)}</code>" for word in items[:50]]
        empty = "• لیست عبارات فیلتر شده خالی است."
    elif key == "vip":
        head = "• لیست اعضای ویژه :"
        rows = [f"©️ شناسه : <code>{uid}</code>" for uid in items[:50]]
        empty = "• لیست اعضای ویژه خالی است."
    elif key == "replies":
        head = "• پاسخ‌های خودکار :"
        rows = [f"› {html.escape(k)} ← {html.escape(v[:40])}" for k, v in items[:30]]
        empty = "• لیست پاسخ خودکار خالی است."
    elif key in ("muted", "banned"):
        word = "سکوت" if key == "muted" else "بن"
        mark = "•" if key == "muted" else "››"
        head = f"{mark} لیست {len(items)} فرد {word} شده اخیر :"
        rows = []
        for uid, log in items[:30]:
            by = f"<code>{log.admin_id}</code>" if log else "نامشخص"
            when = iran_time_line(log.timestamp) if log else "نامشخص"
            rows.append(f"› {word} : <code>{uid}</code>\n› توسط : {by}\n› زمان ›› {when}\n{LINE}")
        empty = f"• لیست افراد {word} شده خالی است."
    else:  # اخطار: ردیف - تعداد اخطار - آیدی
        head = "• لیست اخطار :"
        rows = [f"{n} - {warns} - ( <code>{uid}</code> )" for n, (uid, warns) in enumerate(items[:50], 1)]
        empty = "• لیست اخطار خالی است."
    if not items:
        return empty
    more = f"\nو {len(items) - len(rows)} مورد دیگر" if len(items) > len(rows) else ""
    return f"{head}\n\n" + "\n".join(rows) + more


async def show_lists(query, context, session, key: str = "") -> None:
    chat_id = query.message.chat_id
    back = lambda target: InlineKeyboardButton("بازگشت ◄", callback_data=target, api_kwargs={"style": "danger"})

    if key:
        data = await collect_lists(context, session, chat_id)
        if key in data:
            body = format_list(key, data[key])
        else:
            body = f"• {LIST_TITLES.get(key, 'این بخش')} در نسخه‌های بعدی فعال می‌شود."
        await query.edit_message_text(
            body, parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup([[back("settings_lists")]]))
        return

    data = await collect_lists(context, session, chat_id)
    rows = [("مالکین", "owners"), ("مدیران", "admins"), ("ویژه ها", "vip"), ("سکوت شدگان", "muted"),
            ("بن شدگان", "banned"), ("اخطار گرفتگان", "warned"), ("معاف شدگان", "exempt"),
            ("کلمات فیلتر", "filter"), ("کانال ویژه", "channel"), ("لیست پاسخ", "replies")]
    text = "〽️ <b>بخش لیست ها :</b>\n\n" + "\n".join(
        f"├ {title} : {len(data.get(k, []))}" for title, k in rows) + "\n~ ~ ~ ~ ~ ~ ~ ~ ~ ~"
    keyboard = [
        [list_button("admins"), list_button("owners")],
        [list_button("filter"), list_button("vip")],
        [list_button("banned"), list_button("muted")],
        [list_button("warned"), list_button("exempt")],
        [list_button("replies")],
        [list_button("forwards"), list_button("usernames")],
        [list_button("scheduled")],
        [back("settings_home")],
    ]
    await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(keyboard))


# --- [ پنل کوتاه گروه (دستور «پنل») ] ---

COMPACT_PANEL_TEXT = "• لطفا بخش مورد نظر را انتخاب کنید :"


def compact_panel_markup() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("لیست ها", callback_data="settings_lists"),
         InlineKeyboardButton("قفل ها", callback_data="settings_media_locks")],
        [InlineKeyboardButton("تنظیمات پیشرفته", callback_data="settings_advanced"),
         InlineKeyboardButton("راهنما", callback_data="settings_help")],
        [InlineKeyboardButton("• بستن", callback_data="settings_close", api_kwargs={"style": "danger"})],
    ])


@require_admin_permission("can_change_info")
async def panel_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    if not update.message:
        return
    session = get_session()
    try:
        # دکمه‌های پنل به رکورد گروه نیاز دارند
        await get_or_create_group(session, update.effective_chat.id, update.effective_chat.title)
    finally:
        session.close()
    await update.message.reply_text(COMPACT_PANEL_TEXT, reply_markup=compact_panel_markup())


async def help_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /help command. Sends a comprehensive list of commands and their usage.
    Commands are categorized for better readability.
    """
    if not update.message:
        return
    
    await send_premium(
        update.message.reply_text, HELP_HOME_TEXT,
        reply_markup=help_menu_markup(update.effective_chat.type == ChatType.PRIVATE))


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
                InlineKeyboardButton("🔏 پیام رگباری", callback_data="rp_open")
            ],
            [
                InlineKeyboardButton("⚠️ تنظیم اخطار", callback_data="wn_open")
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
            f"({repeat_config(db_group.id)['count']} پیام در {REPEAT_WINDOW} ثانیه)\n"
            f"  • ⚠️ تعداد اخطار: {warn_config(db_group.id)['limit']}\n"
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
        
        limit = warn_config(chat_id)["limit"]
        reason = html.escape(" ".join(command_args_after_target(update, context))) or "بدون دلیل"
        session.commit() # Commit warn count increase

        response_message = action_message(
            db_target_user, f"یک اخطار دریافت کرد ({group_user.warns} از {limit}).",
            "" if reason == "بدون دلیل" else reason)
        await log_admin_action(session, chat_id, admin_id, "warn", target_user_id, reason)

        note = await warn_penalty(context, session, chat_id, group_user, target_mention)
        if note:
            response_message += "\n" + note

        await send_premium(update.message.reply_text, response_message)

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
            await send_premium(update.message.reply_text, action_message(
                db_target_user, f"یک اخطارش حذف شد. اخطارهای فعلی: {group_user.warns}"))
            await log_admin_action(session, chat_id, admin_id, "unwarn", target_user_id)
        elif group_user:
            await send_premium(update.message.reply_text, action_message(db_target_user, "هیچ اخطاری ندارد."))
        else:
            await send_premium(update.message.reply_text, action_message(db_target_user, "هیچ اخطاری ندارد."))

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

            await send_premium(update.message.reply_text, action_message(
                db_target_user, (f"{duration_text} " if until_date else "") + "در حالت سکوت قرار گرفت.", reason))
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

            await send_premium(update.message.reply_text, action_message(db_target_user, "از حالت سکوت خارج شد."))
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

            await send_premium(update.message.reply_text, action_message(db_target_user, "از گروه بن شد.", reason))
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

            await send_premium(update.message.reply_text, action_message(
                db_target_user, f"به مدت <b>{persian_duration(duration_str)}</b> از گروه بن شد.", reason))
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
        await send_premium(update.message.reply_text, action_message(db_user, "از حالت بن خارج شد."))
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
        
        await send_premium(update.message.reply_text, action_message(db_target_user, "از گروه اخراج شد.", reason))
        await log_admin_action(session, chat_id, admin_id, "kick", target_user_id, reason)
        session.close()

    except BadRequest as e:
        if "Can't remove chat owner" in str(e) or "Chat_admin_required" in str(e):
            await update.message.reply_text("🚫 من اجازه کیک کردن این کاربر را ندارم (شاید ادمین است یا خودم ادمین نیستم).")
        else:
            logger.error(f"Error kicking user {target_user_id} in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در کیک کردن کاربر رخ داد: {e}")
    except TelegramError as e:
        logger.error(f"Telegram error in kick_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {e}")

@require_admin_permission("can_delete_messages")
async def purge_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /purge command. Deletes a specified number of recent messages from the group.
    Syntax: /purge [number]
    If replied to a message, deletes messages from the replied message up to the purge command message.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    session = get_session()
    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id

    if not update.message.reply_to_message and not context.args:
        session.close()
        running = context.bot_data.setdefault("purging", set())
        if chat_id not in running:
            running.add(chat_id)
            # در پس‌زمینه، تا ربات هنگام پاکسازی به پیام‌های دیگر هم برسد
            context.application.create_task(
                purge_all_messages(context, chat_id, admin_id, update.message.message_id))
        return
    
    # Determine the range of messages to delete
    message_ids_to_delete: List[int] = []
    
    if update.message.reply_to_message:
        start_message_id = update.message.reply_to_message.message_id
        end_message_id = update.message.message_id # Inclusive of the purge command message
        
        # Max 100 messages for purge to avoid excessive deletion
        if (end_message_id - start_message_id + 1) > 100:
            await update.message.reply_text("⚠️ شما می‌توانید حداکثر 100 پیام را با یک دستور «پاکسازی» حذف کنید. پیام‌های زیادی انتخاب شده‌اند.")
            return

        for i in range(start_message_id, end_message_id + 1):
            message_ids_to_delete.append(i)
    elif context.args:
        try:
            count = int(context.args[0])
            if not (1 <= count <= 100):
                await update.message.reply_text("لطفاً عددی بین 1 تا 100 برای تعداد پیام‌های قابل حذف وارد کنید.")
                return
            
            # Delete `count` messages including the purge command itself
            for i in range(update.message.message_id - count + 1, update.message.message_id + 1):
                message_ids_to_delete.append(i)
        except ValueError:
            await update.message.reply_text("لطفاً یک عدد معتبر برای تعداد پیام‌ها وارد کنید.")
            return

    if not message_ids_to_delete:
        await update.message.reply_text("خطایی در تعیین پیام‌های قابل حذف رخ داد.")
        return

    try:
        await delete_many(context, chat_id, message_ids_to_delete)
        # We can't reply to a deleted message, so send a new message
        temp_msg = await send_premium(
            update.effective_chat.send_message,
            f"{pe('1482583844550040901', '🗑')} تعداد <b>{len(message_ids_to_delete)}</b> پیام حذف شد."
        )
        context.application.create_task(delete_message_later(temp_msg, 3))
        await log_admin_action(session, chat_id, admin_id, "purge_messages", reason=f"Deleted {len(message_ids_to_delete)} messages")

    except BadRequest as e:
        if "message can't be deleted" in str(e).lower() or "message to delete not found" in str(e).lower():
            await update.message.reply_text("⚠️ برخی از پیام‌ها بسیار قدیمی هستند یا ربات اجازه حذف آن‌ها را ندارد.")
        elif "Chat_admin_required" in str(e):
            await update.message.reply_text("🚫 من برای حذف پیام‌ها به دسترسی ادمین 'Delete messages' نیاز دارم.")
        else:
            logger.error(f"Error purging messages in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در حذف پیام‌ها رخ داد: {e}")
    except Exception as e:
        logger.error(f"Unexpected error purging messages in chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی غیرمنتظره در حذف پیام‌ها رخ داد: {e}")
    finally:
        session.close()

@require_admin_permission("can_delete_messages")
async def delete_message_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /del command. Deletes the message to which the command is replied.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return
    
    session = get_session()
    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id

    if not update.message.reply_to_message:
        await update.message.reply_text("لطفاً به پیامی که می‌خواهید حذف کنید، ریپلای کنید.")
        return
    
    message_to_delete_id = update.message.reply_to_message.message_id
    command_message_id = update.message.message_id

    try:
        # Delete the replied message and the command message itself
        await delete_many(context, chat_id, [message_to_delete_id, command_message_id])
        await log_admin_action(session, chat_id, admin_id, "delete_message", reason=f"Deleted message_id {message_to_delete_id}")

    except BadRequest as e:
        if "message can't be deleted" in str(e).lower() or "message to delete not found" in str(e).lower():
            await update.message.reply_text("⚠️ پیام مورد نظر بسیار قدیمی است یا ربات اجازه حذف آن را ندارد.")
        elif "Chat_admin_required" in str(e):
            await update.message.reply_text("🚫 من برای حذف پیام‌ها به دسترسی ادمین 'Delete messages' نیاز دارم.")
        else:
            logger.error(f"Error deleting message in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در حذف پیام رخ داد: {e}")
    except Exception as e:
        logger.error(f"Unexpected error deleting message in chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی غیرمنتظره در حذف پیام رخ داد: {e}")
    finally:
        session.close()

@require_admin_permission("can_pin_messages")
async def pin_message_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /pin command. Pins the message to which the command is replied.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return
    
    session = get_session()
    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id

    if not update.message.reply_to_message:
        await update.message.reply_text("لطفاً به پیامی که می‌خواهید سنجاق کنید، ریپلای کنید.")
        return
    
    message_to_pin_id = update.message.reply_to_message.message_id

    try:
        await context.bot.pin_chat_message(chat_id, message_to_pin_id)
        await send_premium(update.message.reply_text, f'{pe("1482583844550040901", "📌")} پیام با موفقیت سنجاق شد.')
        await log_admin_action(session, chat_id, admin_id, "pin_message", reason=f"Pinned message_id {message_to_pin_id}")

    except BadRequest as e:
        if "Chat_admin_required" in str(e) or "not enough rights to pin a message" in str(e):
            await update.message.reply_text("🚫 من برای سنجاق کردن پیام‌ها به دسترسی ادمین 'Pin messages' نیاز دارم.")
        else:
            logger.error(f"Error pinning message in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در سنجاق کردن پیام رخ داد: {e}")
    except TelegramError as e:
        logger.error(f"Telegram error in pin_message_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {e}")
    finally:
        session.close()


@require_admin_permission("can_pin_messages")
async def unpin_message_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /unpin command. Unpins the last pinned message in the group.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return
    
    session = get_session()
    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id

    try:
        await context.bot.unpin_all_chat_messages(chat_id) # Unpins all messages, can modify to unpin specific
        await send_premium(update.message.reply_text, f'{pe("1482583844550040901", "🗑")} تمامی پیام‌های سنجاق شده برداشته شدند.')
        await log_admin_action(session, chat_id, admin_id, "unpin_all_messages")

    except BadRequest as e:
        if "Chat_admin_required" in str(e) or "not enough rights to pin a message" in str(e):
            await update.message.reply_text("🚫 من برای برداشتن سنجاق پیام‌ها به دسترسی ادمین 'Pin messages' نیاز دارم.")
        else:
            logger.error(f"Error unpinning message in chat {chat_id}: {e}")
            await update.message.reply_text(f"❗️ خطایی در برداشتن سنجاق پیام‌ها رخ داد: {e}")
    except TelegramError as e:
        logger.error(f"Telegram error in unpin_message_command for chat {chat_id}: {e}")
        await update.message.reply_text(f"❗️ خطایی در تلگرام رخ داد: {e}")
    finally:
        session.close()

@require_admin_permission("can_delete_messages") # Deleting locked media requires this permission
async def lock_media_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await set_lock_command(update, context, True)


@require_admin_permission("can_delete_messages") # Unlocking doesn't require delete, but locking does, so keep consistent
async def unlock_media_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await set_lock_command(update, context, False)


@require_admin_permission("can_change_info") # Changing reputation is an admin-level action
async def reputation_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /reputation command. Allows admins to adjust a user's reputation score.
    Syntax: /reputation [reply or ID] [+ / -]
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    admin_id = update.effective_user.id
    admin_mention = get_user_mention(update.effective_user)

    reply = update.message.reply_to_message
    if len(context.args) < (1 if reply else 2):
        await update.message.reply_text("لطفاً مشخص کنید که آیا اعتبار کاربر را افزایش یا کاهش می‌دهید. مثال (با ریپلای): «اعتبار مثبت» یا «اعتبار منفی»")
        return

    target_user_id = await extract_target_user_id(update, context, context.args[:-1]) # last arg is +/-
    if not target_user_id:
        return

    if target_user_id == admin_id:
        await update.message.reply_text("شما نمی‌توانید اعتبار خودتان را تغییر دهید.")
        return
    if target_user_id == context.bot.id:
        await update.message.reply_text("شما نمی‌توانید اعتبار من را تغییر دهید. من یک رباتم!")
        return
    if await is_user_admin_or_owner(chat_id, target_user_id, context):
        await update.message.reply_text("نمی‌توان اعتبار ادمین‌ها یا مالک گروه را تغییر داد.")
        return

    action_symbol = context.args[-1]
    
    session = get_session()
    try:
        target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id)
        if not target_user_info:
            await update.message.reply_text("🚫 اطلاعات کاربر مورد نظر یافت نشد. شاید از گروه خارج شده باشد.")
            return
        db_target_user = await get_or_create_user(session, target_user_info)
        target_mention = get_user_mention(db_target_user)

        if action_symbol == "+":
            db_target_user.reputation += 1
            action_type = "rep_up"
            change_text = "افزایش یافت"
        elif action_symbol == "-":
            db_target_user.reputation -= 1
            action_type = "rep_down"
            change_text = "کاهش یافت"
        else:
            await update.message.reply_text("⚠️ عملگر نامعتبر است. لطفاً از '+' برای افزایش یا '-' برای کاهش استفاده کنید.")
            return
        
        session.commit()
        await update.message.reply_text(
            f"📈 اعتبار {target_mention} به <b>{db_target_user.reputation}</b> {change_text}.\n"
            f"توسط: {admin_mention}",
            parse_mode=ParseMode.HTML
        )
        await log_admin_action(session, chat_id, admin_id, action_type, target_user_id)

    except SQLAlchemyError as e:
        logger.error(f"Database error in reputation_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

async def check_reputation_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /checkrep command. Displays a user's current reputation score.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    if update.message.reply_to_message or context.args:
        target_user_id = await extract_target_user_id(update, context, context.args)
        if not target_user_id:
            return
    else:
        target_user_id = None
    
    session = get_session()
    try:
        if not target_user_id:
            # If no target, check own reputation
            target_user_id = update.effective_user.id
            is_self_check = True
        else:
            is_self_check = False

        target_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id)
        if not target_user_info:
            await update.message.reply_text("🚫 اطلاعات کاربر مورد نظر یافت نشد. شاید از گروه خارج شده باشد.")
            return
        db_target_user = await get_or_create_user(session, target_user_info)
        target_mention = get_user_mention(db_target_user)
        
        await update.message.reply_text(
            f"📊 اعتبار {target_mention} در حال حاضر: <b>{db_target_user.reputation}</b>",
            parse_mode=ParseMode.HTML
        )
    except SQLAlchemyError as e:
        logger.error(f"Database error in check_reputation_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

async def id_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /id command. Responds with the user's ID and, if replied to a message, the replied user's ID
    and the chat ID.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    user_id = update.effective_user.id
    chat_id = update.effective_chat.id
    
    response_text = f"{pe('7419217294578380724', '👤')} <b>آیدی شما:</b> <code>{user_id}</code>\n"
    response_text += f"{pe('1354011963356363466', '💬')} <b>آیدی این چت:</b> <code>{chat_id}</code>\n"

    if update.message.reply_to_message:
        replied_user = update.message.reply_to_message.from_user
        if replied_user:
            response_text += f"{pe('9202817762117872045', '↩️')} <b>آیدی کاربر ریپلای شده:</b> <code>{replied_user.id}</code>\n"
        forwarded_user = getattr(update.message.reply_to_message.forward_origin, "sender_user", None)
        if forwarded_user:
            response_text += f"➡️ <b>آیدی فرستنده اصلی (فوروارد):</b> <code>{forwarded_user.id}</code>\n"
        response_text += f"{pe('6558387847411736346', '✉️')} <b>آیدی پیام ریپلای شده:</b> <code>{update.message.reply_to_message.message_id}</code>"
    
    await send_premium(update.message.reply_text, response_text)

async def info_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles the /info command. Provides detailed information about a target user.
    """
    if not update.message or not update.effective_chat or not update.effective_user:
        return

    chat_id = update.effective_chat.id
    if update.message.reply_to_message or context.args:
        target_user_id = await extract_target_user_id(update, context, context.args)
        if not target_user_id:
            return
    else:
        target_user_id = update.effective_user.id

    session = get_session()
    try:
        telegram_user_info = await get_user_info_from_telegram(context, chat_id, target_user_id)
        if not telegram_user_info:
            await update.message.reply_text("🚫 اطلاعات کاربر مورد نظر یافت نشد. شاید از گروه خارج شده باشد.")
            return

        db_user = await get_or_create_user(session, telegram_user_info)
        db_group_user = session.query(GroupUser).filter_by(group_id=chat_id, user_id=target_user_id).first()

        member_status: str = "عضو"
        try:
            chat_member: ChatMember = await context.bot.get_chat_member(chat_id, target_user_id)
            member_status = chat_member.status
            if member_status == ChatMemberStatus.ADMINISTRATOR:
                member_status = "مدیر"
            elif member_status == ChatMemberStatus.OWNER:
                member_status = "مالک"
            elif member_status == ChatMemberStatus.BANNED:
                member_status = "بن شده"
            elif member_status == ChatMemberStatus.LEFT:
                member_status = "ترک کرده"
            elif member_status == ChatMemberStatus.RESTRICTED:
                member_status = "محدود شده"
        except TelegramError:
            member_status = "ناشناخته/خارج شده"

        username = f"@{html.escape(db_user.username)}" if db_user.username else "ندارد"
        full_name = html.escape(f"{db_user.first_name or ''} {db_user.last_name or ''}".strip())
        muted = bool(db_group_user and db_group_user.is_muted)
        info_text = (
            f"{pe('7419217294578380724', '👤')} اطلاعات کاربر: {get_user_mention(db_user)}\n"
            f"{pe('5200691160128264790', '🆔')} شناسه (ID): <code>{db_user.id}</code>\n"
            f"{pe('7653802097247122906', '📝')} نام: {full_name}\n"
            f"{pe('5361047458026808983', '🔗')} نام کاربری: {username}\n"
            f"{pe('7311890648470376875', '👑')} وضعیت در گروه: {member_status}\n"
            f"{pe('406454024133382803', '🤖')} ربات: {'✅ بله' if db_user.is_bot else '❌ خیر'}\n"
            f"{pe('1930687451992860838', '⚠️')} اخطارها: {db_group_user.warns if db_group_user else 0}\n"
            f"{pe('4448134220335786303', '🔇')} میوت شده: {'✅ بله' if muted else '❌ خیر'}"
        )
        if muted and db_group_user.mute_until:
            info_text += f"\nتا: {shamsi(db_group_user.mute_until)}"

        await send_premium(update.message.reply_text, info_text)

    except SQLAlchemyError as e:
        logger.error(f"Database error in info_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

async def group_info_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """خلاصه‌ی آمار گروه برای دستور «اطلاعات گروه»."""
    if not update.message or not update.effective_chat:
        return
    if update.effective_chat.type == ChatType.PRIVATE:
        await update.message.reply_text("این دستور فقط در گروه‌ها قابل استفاده است.")
        return

    chat_id = update.effective_chat.id
    session = get_session()
    try:
        await get_or_create_group(session, chat_id, update.effective_chat.title)
        members = await context.bot.get_chat_member_count(chat_id)
        admins = await context.bot.get_chat_administrators(chat_id)
        lists = await collect_lists(context, session, chat_id)
        counter = session.query(GroupData).filter_by(group_id=chat_id, kind="stats", key="messages").first()
        recent = session.query(GroupData).filter(
            GroupData.group_id == chat_id, GroupData.kind == "seen",
            GroupData.value >= (utcnow() - timedelta(minutes=5)).isoformat()).count()
        await update.message.reply_text(
            f"» شناسه گروه : [ <code>{chat_id}</code> ]\n"
            f"» اعضا : [ {members} ]\n"
            f"» پیام ها : [ {counter.value if counter else 0} ]\n"
            f"» ادمین ها : [ {sum(1 for a in admins if not a.user.is_bot)} ]\n"
            f"» افراد مسدود شده : [ {len(lists.get('banned', []))} ]\n"
            f"» افراد محدود شده : [ {len(lists.get('muted', []))} ]\n"
            f"» افراد فعال (۵ دقیقه اخیر) : [ {recent} ]",
            parse_mode=ParseMode.HTML)
    except SQLAlchemyError as e:
        logger.error(f"Database error in group_info_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    except TelegramError as e:
        logger.error(f"Telegram API error in group_info_command for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطا در دریافت اطلاعات گروه. آیا ربات ادمین است؟")
    finally:
        session.close()

# --- [ 5. Callback Query Handlers (for Inline Keyboards) ] ---
# These functions respond to button presses from inline keyboards, primarily for the /settings panel.

async def settings_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles callbacks generated by inline keyboard buttons from the /settings command.
    Manages various group settings based on the button pressed.
    """
    query = update.callback_query
    if not query or not query.message or not query.from_user:
        return

    await safe_answer(query) # Acknowledge the query to prevent "Loading" state on the button
    
    chat_id = query.message.chat_id
    user_id = query.from_user.id
    data = query.data

    session = get_session()
    try:
        db_group = session.query(Group).filter_by(id=chat_id).first()
        if not db_group and query.message.chat.type != ChatType.PRIVATE:
            # رکورد گروه نیست (مثلاً دیتابیس تازه شده): ساخته می‌شود
            db_group = await get_or_create_group(session, chat_id, query.message.chat.title)
        if not db_group:
            await query.edit_message_text("❗️ خطا: تنظیمات گروه یافت نشد. لطفاً ربات را دوباره اضافه کنید.")
            return
        
        # Security check: ensure the user interacting with settings is an admin
        member = await context.bot.get_chat_member(chat_id, user_id)
        if not is_bot_owner(user_id) and member.status != ChatMemberStatus.OWNER \
                and not getattr(member, "can_change_info", False):
            return

        # Handle different callback data
        if data == "settings_toggle_welcome":
            db_group.welcome_enabled = not db_group.welcome_enabled
            await update_group_settings(session, chat_id, welcome_enabled=db_group.welcome_enabled)
            await log_admin_action(session, chat_id, user_id, "toggle_welcome", reason=f"Set to {db_group.welcome_enabled}")
            await refresh_settings_panel(query, context, session)
        
        elif data == "settings_toggle_rules":
            db_group.rules_enabled = not db_group.rules_enabled
            await update_group_settings(session, chat_id, rules_enabled=db_group.rules_enabled)
            await log_admin_action(session, chat_id, user_id, "toggle_rules", reason=f"Set to {db_group.rules_enabled}")
            await refresh_settings_panel(query, context, session)

        elif data == "settings_toggle_anti_flood":
            db_group.anti_flood_enabled = not db_group.anti_flood_enabled
            await update_group_settings(session, chat_id, anti_flood_enabled=db_group.anti_flood_enabled)
            await log_admin_action(session, chat_id, user_id, "toggle_anti_flood", reason=f"Set to {db_group.anti_flood_enabled}")
            await refresh_settings_panel(query, context, session)

        elif data == "settings_anti_flood_options":
            # Sub-menu for anti-flood settings
            keyboard = [
                [InlineKeyboardButton("کمتر (3 پیام / 5 ثانیه)", callback_data="set_flood_3_5")],
                [InlineKeyboardButton("متوسط (5 پیام / 10 ثانیه)", callback_data="set_flood_5_10")],
                [InlineKeyboardButton("زیاد (7 پیام / 15 ثانیه)", callback_data="set_flood_7_15")],
                [InlineKeyboardButton("بازگشت ⬅️", callback_data="settings_back")]
            ]
            reply_markup = InlineKeyboardMarkup(keyboard)
            await query.edit_message_text(
                "لطفاً سطح حساسیت ضد فلود را انتخاب کنید:",
                reply_markup=reply_markup,
                parse_mode=ParseMode.HTML
            )
        
        elif data.startswith("set_flood_"):
            parts = data.split('_')
            if len(parts) == 4:
                limit = int(parts[2])
                time = int(parts[3])
                await update_group_settings(session, chat_id, anti_flood_limit=limit, anti_flood_time=time)
                await log_admin_action(session, chat_id, user_id, "set_anti_flood", reason=f"{limit} msg/{time}s")
                await refresh_settings_panel(query, context, session)

        elif data == "settings_mute_warn_count":
            # Sub-menu for mute-on-warn count
            keyboard = [
                [InlineKeyboardButton("2 اخطار", callback_data="set_mute_warn_2"), InlineKeyboardButton("3 اخطار", callback_data="set_mute_warn_3")],
                [InlineKeyboardButton("4 اخطار", callback_data="set_mute_warn_4"), InlineKeyboardButton("5 اخطار", callback_data="set_mute_warn_5")],
                [InlineKeyboardButton("بازگشت ⬅️", callback_data="settings_back")]
            ]
            reply_markup = InlineKeyboardMarkup(keyboard)
            await query.edit_message_text(
                "تعداد اخطار لازم برای میوت شدن را انتخاب کنید:",
                reply_markup=reply_markup,
                parse_mode=ParseMode.HTML
            )
        
        elif data.startswith("set_mute_warn_"):
            count = int(data.split('_')[-1])
            await update_group_settings(session, chat_id, mute_on_warn_count=count)
            await log_admin_action(session, chat_id, user_id, "set_mute_warn_count", reason=f"{count} warns")
            await refresh_settings_panel(query, context, session)

        elif data == "settings_ban_warn_count":
            # Sub-menu for ban-on-warn count
            keyboard = [
                [InlineKeyboardButton("3 اخطار", callback_data="set_ban_warn_3"), InlineKeyboardButton("5 اخطار", callback_data="set_ban_warn_5")],
                [InlineKeyboardButton("7 اخطار", callback_data="set_ban_warn_7"), InlineKeyboardButton("10 اخطار", callback_data="set_ban_warn_10")],
                [InlineKeyboardButton("بازگشت ⬅️", callback_data="settings_back")]
            ]
            reply_markup = InlineKeyboardMarkup(keyboard)
            await query.edit_message_text(
                "تعداد اخطار لازم برای بن شدن را انتخاب کنید:",
                reply_markup=reply_markup,
                parse_mode=ParseMode.HTML
            )

        elif data.startswith("set_ban_warn_"):
            count = int(data.split('_')[-1])
            await update_group_settings(session, chat_id, ban_on_warn_count=count)
            await log_admin_action(session, chat_id, user_id, "set_ban_warn_count", reason=f"{count} warns")
            await refresh_settings_panel(query, context, session)

        elif data == "settings_show_forbidden_words":
            # Display forbidden words
            forbidden_words = await get_forbidden_words(session, chat_id)
            if forbidden_words:
                words_list = "\n".join([f"- <code>{html.escape(word)}</code>" for word in forbidden_words])
                await query.edit_message_text(
                    f"<b>🔠 لیست کلمات ممنوعه در این گروه:</b>\n{words_list}\n\n"
                    "برای اضافه یا حذف کردن از دستورات «افزودن فیلتر» و «حذف فیلتر» استفاده کنید.",
                    parse_mode=ParseMode.HTML,
                    reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("بازگشت ⬅️", callback_data="settings_home")]])
                )
            else:
                await query.edit_message_text(
                    "ℹ️ لیست کلمات ممنوعه برای این گروه خالی است.\n\n"
                    "برای اضافه کردن از دستور «افزودن فیلتر» استفاده کنید.",
                    parse_mode=ParseMode.HTML,
                    reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("بازگشت ⬅️", callback_data="settings_home")]])
                )
        
        elif data == "settings_media_locks":
            await show_locks(query, session, db_group, 0)

        elif data.startswith("settings_lockp_"):
            await show_locks(query, session, db_group, int(data.rsplit("_", 1)[1]))

        elif data.startswith("settings_tl_"):
            page, key = data[len("settings_tl_"):].split("_", 1)
            toggle_lock(session, db_group, key)
            await log_admin_action(session, chat_id, user_id, "toggle_media_lock", reason=key)
            await show_locks(query, session, db_group, int(page))
        
        elif data == "settings_toggle_restrict_new_members":
            db_group.restrict_new_members = not db_group.restrict_new_members
            await update_group_settings(session, chat_id, restrict_new_members=db_group.restrict_new_members)
            await log_admin_action(session, chat_id, user_id, "toggle_restrict_new_members", reason=f"Set to {db_group.restrict_new_members}")
            await refresh_settings_panel(query, context, session)

        elif data == "settings_restrict_duration":
            # Sub-menu for new member restriction duration
            keyboard = [
                [InlineKeyboardButton("1 دقیقه", callback_data="set_restrict_duration_1"), InlineKeyboardButton("5 دقیقه", callback_data="set_restrict_duration_5")],
                [InlineKeyboardButton("10 دقیقه", callback_data="set_restrict_duration_10"), InlineKeyboardButton("30 دقیقه", callback_data="set_restrict_duration_30")],
                [InlineKeyboardButton("بازگشت ⬅️", callback_data="settings_back")]
            ]
            reply_markup = InlineKeyboardMarkup(keyboard)
            await query.edit_message_text(
                "مدت زمان محدودیت برای اعضای جدید را انتخاب کنید (فقط متن می‌توانند بفرستند):",
                reply_markup=reply_markup,
                parse_mode=ParseMode.HTML
            )

        elif data.startswith("set_restrict_duration_"):
            duration = int(data.split('_')[-1])
            await update_group_settings(session, chat_id, restrict_duration_minutes=duration)
            await log_admin_action(session, chat_id, user_id, "set_restrict_duration", reason=f"{duration} minutes")
            await refresh_settings_panel(query, context, session)

        elif data == "settings_lists":
            await show_lists(query, context, session)

        elif data.startswith("settings_list_"):
            await show_lists(query, context, session, data[len("settings_list_"):])

        elif data == "settings_home":
            await query.edit_message_text(COMPACT_PANEL_TEXT, reply_markup=compact_panel_markup())

        elif data == "settings_advanced":
            await show_advanced(query, db_group, 0)

        elif data == "settings_advp_1":
            await show_advanced(query, db_group, 1)

        elif data == "settings_help":
            await send_premium(query.edit_message_text, HELP_HOME_TEXT, reply_markup=help_menu_markup(False))

        elif data == "settings_back":
            # Go back to main settings panel (refresh it)
            await refresh_settings_panel(query, context, session)

        elif data == "settings_close":
            # لیست خالی دکمه‌ها صریح فرستاده می‌شود تا کلیدهای شیشه‌ای حذف شوند
            await query.edit_message_text("پنل بسته شد.", api_kwargs={"reply_markup": {"inline_keyboard": []}})
    
    except BadRequest as e:
        if "Message is not modified" in str(e):
            logger.debug(f"Callback query for chat {chat_id}, user {user_id}: Message not modified, no need to update.")
        else:
            logger.error(f"BadRequest in settings_callback_handler for chat {chat_id}: {e}")
            await query.edit_message_text("❗️ خطایی در به‌روزرسانی پیام رخ داد.")
    except SQLAlchemyError as e:
        logger.error(f"Database error in settings_callback_handler for chat {chat_id}: {e}")
        await query.edit_message_text("❗️ خطایی در ارتباط با دیتابیس رخ داد. لطفاً بعداً امتحان کنید.")
    finally:
        session.close()

async def refresh_settings_panel(query: Update.callback_query, context: ContextTypes.DEFAULT_TYPE, session) -> None:
    """Helper function to refresh the main settings panel message."""
    chat_id = query.message.chat_id
    db_group = session.query(Group).filter_by(id=chat_id).first()
    if not db_group:
        return # Should not happen if called after initial checks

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
            InlineKeyboardButton("🔏 پیام رگباری", callback_data="rp_open")
        ],
        [
            InlineKeyboardButton("⚠️ تنظیم اخطار", callback_data="wn_open")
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
            InlineKeyboardButton("بازگشت ⬅️", callback_data="settings_home"),
            InlineKeyboardButton("❌ بستن پنل", callback_data="settings_close")
        ]
    ]
    reply_markup = InlineKeyboardMarkup(keyboard)

    settings_text = (
        f"<b>تنظیمات گروه {html.escape(db_group.title)}:</b>\n\n"
        f"  • 👋 پیام خوش‌آمدگویی: {'✅ فعال' if db_group.welcome_enabled else '❌ غیرفعال'}\n"
        f"  • 📜 پیام قوانین: {'✅ فعال' if db_group.rules_enabled else '❌ غیرفعال'}\n"
        f"  • 🚫 ضد فلود: {'✅ فعال' if db_group.anti_flood_enabled else '❌ غیرفعال'} "
        f"({repeat_config(db_group.id)['count']} پیام در {REPEAT_WINDOW} ثانیه)\n"
        f"  • ⚠️ تعداد اخطار: {warn_config(db_group.id)['limit']}\n"
        f"  • 👶 محدودیت عضو جدید: {'✅ فعال' if db_group.restrict_new_members else '❌ غیرفعال'} ({db_group.restrict_duration_minutes} دقیقه)\n"
        "\n"
        "برای تغییر تنظیمات از دکمه‌های زیر استفاده کنید."
    )
    await query.edit_message_text(settings_text, reply_markup=reply_markup, parse_mode=ParseMode.HTML)

# --- [ 6. Message Handlers (General Message Processing) ] ---
# These functions process different types of messages, including new member joins,
# left members, and all other text/media messages for moderation.

async def handle_new_chat_members(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles new members joining the group. Sends a welcome message if enabled,
    registers the user and group in the database, and applies new member restrictions.
    """
    if not update.message or not update.message.new_chat_members or not update.effective_chat:
        return

    chat_id = update.effective_chat.id
    chat_title = update.effective_chat.title
    
    session = get_session()
    try:
        db_group = await get_or_create_group(session, chat_id, chat_title)

        for member in update.message.new_chat_members:
            if member.id == context.bot.id:
                await notify_owner_new_group(context, update.effective_chat, update.message.from_user)
                # Bot itself was added: try to identify the actual group owner.
                owner_id = None
                owner_display = None
                admin_ok = False
                try:
                    bot_member = await context.bot.get_chat_member(chat_id, context.bot.id)
                    admin_ok = bot_member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)
                except Exception as api_error:
                    logger.warning("Could not verify bot admin status in %s: %s", chat_id, api_error)
                try:
                    admins = await context.bot.get_chat_administrators(chat_id)
                    for admin in admins:
                        if admin.status == ChatMemberStatus.OWNER:
                            owner_id = admin.user.id
                            owner_display = ("@" + admin.user.username) if admin.user.username else (getattr(admin.user, "full_name", None) or admin.user.first_name)
                            break
                except Exception as api_error:
                    logger.warning("Could not identify group owner in %s: %s", chat_id, api_error)
                if owner_id:
                    existing = session.query(GroupOwner).filter_by(group_id=chat_id, owner_id=owner_id).first()
                    if not existing:
                        session.add(GroupOwner(group_id=chat_id, owner_id=owner_id))
                        session.commit()
                report_key = f"install_reported_{chat_id}"
                if admin_ok and context.bot_data.get(report_key):
                    continue
                if admin_ok:
                    # Enable the implemented safe-by-default content locks only after admin status is verified.
                    defaults = {
                        "lock_links": True, "lock_documents": True, "lock_forwards": True,
                        "lock_stickers": True, "lock_gifs": True, "lock_photos": True,
                        "lock_videos": True, "lock_voice": True, "lock_polls": True,
                    }
                    try:
                        await update_group_settings(session, chat_id, **defaults)
                    except Exception as settings_error:
                        logger.warning("Could not apply default locks in %s: %s", chat_id, settings_error)
                owner_label = f'<a href="tg://user?id={owner_id}">{html.escape(str(owner_display or owner_id))}</a>' if owner_id else ""
                owner_text = f"{pe('2926656243359534664', '👑')} <b>مالک گروه:</b> {owner_label}" if owner_id else f"{pe('2926656243359534664', '👑')} مالک گروه از API قابل شناسایی نبود."
                if admin_ok:
                    lock_lines = install_locks_text()
                    status_text = f"{pe('5049112590345130593', '🟩')} ربات با موفقیت در گروه نصب شد!"
                else:
                    lock_lines = "⚠️ تا زمانی که ربات ادمین نشود، قفل‌های مدیریتی فعال نخواهند شد."
                    status_text = "⚠️ ادمینی ربات در گروه تأیید نشد؛ لطفاً ربات را ادمین کنید. پس از ارتقا، پیام تأیید نصب ارسال می‌شود."
                await send_premium(
                    update.message.reply_text,
                    status_text + "\n\n" + owner_text + "\n\n" + lock_lines + "\n\n" + install_footer_text(),
                    reply_markup=InlineKeyboardMarkup([
                        [InlineKeyboardButton("🗣 گروه پشتیبانی", url=SUPPORT_GROUP_URL)],
                    ])
                )
                if admin_ok:
                    context.bot_data[report_key] = True
                continue

            user_data = member.to_dict()
            db_user = await get_or_create_user(session, user_data)
            await get_or_create_group_user(session, chat_id, member.id)

            # Send welcome message
            await send_welcome(context, update.message, db_group, member)
            
            # Apply new member restrictions if enabled
            if db_group.restrict_new_members and await is_bot_admin(chat_id, context):
                try:
                    # Restrict to only sending text messages for a defined duration
                    restrict_until = utcnow() + timedelta(minutes=db_group.restrict_duration_minutes)
                    await context.bot.restrict_chat_member(
                        chat_id,
                        member.id,
                        permissions=ChatPermissions(can_send_messages=True), # Only text messages allowed
                        until_date=restrict_until
                    )
                    await update.message.reply_text(
                        f"🔒 {get_user_mention(member)} شما به مدت <b>{db_group.restrict_duration_minutes} دقیقه</b> فقط می‌توانید پیام متنی ارسال کنید. لطفاً قوانین گروه را مطالعه کنید.",
                        parse_mode=ParseMode.HTML
                    )
                    logger.info(f"New member {member.id} restricted in chat {chat_id}.")
                except Exception as e:
                    logger.error(f"Failed to restrict new member {member.id} in chat {chat_id}: {e}")
                    # Bot might not have permissions, or user is already restricted/admin.
    except SQLAlchemyError as e:
        logger.error(f"Database error in handle_new_chat_members for chat {chat_id}: {e}")
        await update.message.reply_text("❗️ خطایی در ارتباط با دیتابیس رخ داد هنگام خوش‌آمدگویی.")
    except TelegramError as e:
        logger.error(f"Telegram API error in handle_new_chat_members for chat {chat_id}: {e}")
        # Log, but don't stop the bot.
    finally:
        session.close()


async def handle_my_chat_member(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """Re-check installation when the bot is promoted after being added."""
    change = update.my_chat_member
    if not change or not update.effective_chat or update.effective_chat.type in (ChatType.PRIVATE, ChatType.CHANNEL):
        return
    new_status = change.new_chat_member.status
    old_status = change.old_chat_member.status
    invalidate_status_cache(update.effective_chat.id)
    if new_status in (ChatMemberStatus.LEFT, ChatMemberStatus.BANNED):
        db_remove_group(update.effective_chat.id)  # با اضافه شدن دوباره، باز اعلان می‌آید
        return
    if old_status in (ChatMemberStatus.LEFT, ChatMemberStatus.BANNED) and new_status in (
            ChatMemberStatus.MEMBER, ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER):
        reg_session = get_session()
        try:
            await get_or_create_group(reg_session, update.effective_chat.id, update.effective_chat.title or "گروه")
        except SQLAlchemyError as exc:
            logger.error("Could not register group %s: %s", update.effective_chat.id, exc)
        finally:
            reg_session.close()
        await notify_owner_new_group(context, update.effective_chat, change.from_user)
    if new_status not in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER) or old_status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER):
        return
    chat = update.effective_chat
    report_key = f"install_reported_{chat.id}"
    if context.bot_data.get(report_key):
        return
    session = get_session()
    try:
        await get_or_create_group(session, chat.id, chat.title or "گروه")
        owner_id = None
        owner_display = None
        try:
            admins = await context.bot.get_chat_administrators(chat.id)
            owner = next((a for a in admins if a.status == ChatMemberStatus.OWNER), None)
            if owner:
                owner_id = owner.user.id
                owner_display = ("@" + owner.user.username) if owner.user.username else (getattr(owner.user, "full_name", None) or owner.user.first_name)
                if not session.query(GroupOwner).filter_by(group_id=chat.id, owner_id=owner_id).first():
                    session.add(GroupOwner(group_id=chat.id, owner_id=owner_id))
                    session.commit()
        except Exception as exc:
            logger.warning("Could not identify owner after bot promotion in %s: %s", chat.id, exc)
        try:
            defaults = {"lock_links": True, "lock_documents": True, "lock_forwards": True,
                        "lock_stickers": True, "lock_gifs": True, "lock_photos": True,
                        "lock_videos": True, "lock_voice": True, "lock_polls": True}
            await update_group_settings(session, chat.id, **defaults)
        except Exception as exc:
            logger.warning("Could not enable default locks after promotion in %s: %s", chat.id, exc)
        owner_text = f"{pe('2926656243359534664', '👑')} <b>مالک گروه:</b> <a href=\"tg://user?id={owner_id}\">{html.escape(str(owner_display or owner_id))}</a>" if owner_id else f"{pe('2926656243359534664', '👑')} مالک گروه از API قابل شناسایی نبود."
        await send_premium(
            lambda t, **kw: context.bot.send_message(chat.id, t, **kw),
            f"{pe('5049112590345130593', '🟩')} <b>ربات با موفقیت در گروه نصب شد!</b>\n\n"
            + owner_text + "\n\n" + install_locks_text() + "\n\n" + install_footer_text(),
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🗣 گروه پشتیبانی", url=SUPPORT_GROUP_URL)],
            ])
        )
        context.bot_data[report_key] = True
    finally:
        session.close()


async def handle_left_chat_members(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Handles members leaving the group. Optionally removes their group-specific data from the database.
    Sends a farewell message.
    """
    if not update.message or not update.message.left_chat_member or not update.effective_chat:
        return

    left_member = update.message.left_chat_member
    chat_id = update.effective_chat.id
    
    session = get_session()
    try:
        # If the bot itself leaves, remove all group data
        if left_member.id == context.bot.id:
            delete_group_data(session, chat_id)
            return

        # Remove group_user data for the leaving member
        group_user = session.query(GroupUser).filter_by(group_id=chat_id, user_id=left_member.id).first()
        if group_user:
            session.delete(group_user)
            session.commit()
            logger.info(f"Removed GroupUser entry for {left_member.id} from group {chat_id} as they left.")
        
        await bye_on_left(update, context)
    except SQLAlchemyError as e:
        logger.error(f"Database error in handle_left_chat_members for chat {chat_id}: {e}")
    finally:
        session.close()

# --- [ پنل مالک ربات ] ---
# فقط کاربری که آیدی او در VIBE_OWNER_USER_ID ثبت شده به این بخش دسترسی دارد.
OWNER_PANEL_TRIGGERS = {"پنل مالک", "پنل مدیریت", "پنل ربات"}
GROUPS_PER_PAGE = 8
BOT_START_TIME = utcnow()


def is_bot_owner(user_id: Optional[int]) -> bool:
    return user_id in OWNER_IDS


def with_owner_button(markup: InlineKeyboardMarkup, user_id: Optional[int]) -> InlineKeyboardMarkup:
    """فقط برای مالک ربات، دکمه‌ی پنل مالک را به صفحه‌ی /start اضافه می‌کند."""
    if not is_bot_owner(user_id):
        return markup
    rows = [list(row) for row in markup.inline_keyboard]
    rows.append([InlineKeyboardButton("👑 پنل مالک", callback_data="own_home")])
    return InlineKeyboardMarkup(rows)


async def drop_duplicate_updates(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """اگر سرور یک پیام/دکمه را دوباره تحویل بدهد، فقط بار اول پردازش می‌شود و تکراری‌ها لاگ می‌شوند."""
    if update.callback_query:
        key: Tuple[Any, ...] = ("cb", update.callback_query.id)
    elif update.message and update.effective_chat:
        key = ("msg", update.effective_chat.id, update.message.message_id)
    else:
        key = ("upd", update.update_id)
    seen: Dict[Tuple[Any, ...], datetime] = context.bot_data.setdefault("seen_updates", {})
    if key in seen:
        # اگر سرور مدام همان‌ها را بفرستد، لاگ را پر نکند: هر دقیقه یک هشدار
        now = time.monotonic()
        if now - context.bot_data.get("dup_warned", -60.0) >= 60:
            context.bot_data["dup_warned"] = now
            logger.warning("DUPLICATE updates from server (offset not honoured?): update_id=%s", update.update_id)
        raise ApplicationHandlerStop
    seen[key] = utcnow()
    if len(seen) > 2000:
        for old in sorted(seen, key=seen.get)[:1000]:
            seen.pop(old, None)


def owner_main_menu() -> Tuple[str, InlineKeyboardMarkup]:
    text = f"{pe('4082565922852450639', '👑')} <b>پنل مالک ربات</b>\n\nیکی از بخش‌ها را انتخاب کنید:"
    keyboard = InlineKeyboardMarkup([
        [InlineKeyboardButton("📊 آمار", callback_data="own_stats"),
         InlineKeyboardButton("🏘 گروه‌ها", callback_data="own_groups:0")],
        [InlineKeyboardButton("📢 پیام همگانی", callback_data="own_bc")],
    ])
    return text, keyboard


def format_uptime(delta: timedelta) -> str:
    total = int(delta.total_seconds())
    days, rest = divmod(total, 86400)
    hours, rest = divmod(rest, 3600)
    minutes = rest // 60
    parts = []
    if days:
        parts.append(f"{days} روز")
    if hours:
        parts.append(f"{hours} ساعت")
    parts.append(f"{minutes} دقیقه")
    return " و ".join(parts)


def db_owner_overview() -> Dict[str, Any]:
    session = get_session()
    try:
        top = (session.query(GroupUser.group_id, func.count(GroupUser.id))
               .group_by(GroupUser.group_id)
               .order_by(func.count(GroupUser.id).desc())
               .limit(5).all())
        titles = {}
        if top:
            for g in session.query(Group).filter(Group.id.in_([row[0] for row in top])).all():
                titles[g.id] = g.title
        return {
            "groups": session.query(Group).count(),
            "users": session.query(User).count(),
            "actions": session.query(AdminLog).count(),
            "top": [(titles.get(gid, str(gid)), count) for gid, count in top],
        }
    finally:
        session.close()


def db_groups_page(page: int) -> Tuple[List[Tuple[int, str]], int, int]:
    """(گروه‌های این صفحه، شماره صفحه‌ی اصلاح‌شده، تعداد صفحه‌ها)"""
    session = get_session()
    try:
        total = session.query(Group).count()
        pages = max(1, -(-total // GROUPS_PER_PAGE))
        page = min(max(page, 0), pages - 1)
        rows = (session.query(Group).order_by(Group.title.asc(), Group.id.asc())
                .offset(page * GROUPS_PER_PAGE).limit(GROUPS_PER_PAGE).all())
        return [(g.id, g.title or "گروه") for g in rows], page, pages
    finally:
        session.close()


def db_all_groups() -> List[Tuple[int, str]]:
    session = get_session()
    try:
        return [(g.id, g.title or "گروه") for g in session.query(Group).order_by(Group.id.asc()).all()]
    finally:
        session.close()


def db_remove_group(chat_id: int) -> None:
    session = get_session()
    try:
        delete_group_data(session, chat_id)
    except SQLAlchemyError as exc:
        session.rollback()
        logger.error("Could not delete group %s: %s", chat_id, exc)
    finally:
        session.close()


async def owner_edit(q, text: str, markup: Optional[InlineKeyboardMarkup] = None) -> None:
    try:
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
    except BadRequest as exc:
        if "not modified" not in str(exc).lower():
            raise


async def resend_message_fallback(bot, chat_id: int, msg: Message) -> bool:
    """اگر copyMessage در وایب پشتیبانی نشود، پیام را با همان قالب‌بندی دوباره می‌سازد."""
    if msg.text:
        await bot.send_message(chat_id=chat_id, text=msg.text, entities=msg.entities or None)
        return True
    caption = {"caption": msg.caption, "caption_entities": msg.caption_entities or None}
    if msg.photo:
        await bot.send_photo(chat_id=chat_id, photo=msg.photo[-1].file_id, **caption)
    elif msg.video:
        await bot.send_video(chat_id=chat_id, video=msg.video.file_id, **caption)
    elif msg.animation:
        await bot.send_animation(chat_id=chat_id, animation=msg.animation.file_id, **caption)
    elif msg.document:
        await bot.send_document(chat_id=chat_id, document=msg.document.file_id, **caption)
    elif msg.audio:
        await bot.send_audio(chat_id=chat_id, audio=msg.audio.file_id, **caption)
    elif msg.voice:
        await bot.send_voice(chat_id=chat_id, voice=msg.voice.file_id, **caption)
    elif msg.sticker:
        await bot.send_sticker(chat_id=chat_id, sticker=msg.sticker.file_id)
    elif msg.video_note:
        await bot.send_video_note(chat_id=chat_id, video_note=msg.video_note.file_id)
    else:
        return False
    return True


async def send_exact_copy(bot, chat_id: int, msg: Message) -> None:
    """پیام را دقیقاً مثل اصلش (بولد، ایموجی پریمیوم، رسانه، دکمه و...) بدون برچسب «فوروارد» می‌فرستد."""
    for attempt in range(2):
        try:
            try:
                await bot.copy_message(chat_id=chat_id, from_chat_id=msg.chat_id, message_id=msg.message_id)
            except (Forbidden, RetryAfter):
                raise
            except TelegramError as copy_error:
                logger.info("copyMessage failed for %s (%s); using fallback", chat_id, copy_error)
                if not await resend_message_fallback(bot, chat_id, msg):
                    raise copy_error
            return
        except RetryAfter as exc:
            wait = getattr(exc, "retry_after", 1)
            wait = wait.total_seconds() if hasattr(wait, "total_seconds") else float(wait)
            if attempt == 1:
                raise
            await asyncio.sleep(min(wait, 30) + 0.5)


async def run_broadcast(bot, owner_chat_id: int, status_message_id: int, msg: Message) -> None:
    groups = db_all_groups()
    sent = 0
    failed: List[Tuple[str, str]] = []
    for chat_id, title in groups:
        try:
            await send_exact_copy(bot, chat_id, msg)
            sent += 1
        except Exception as exc:  # یک گروه خراب نباید ارسال بقیه را متوقف کند
            failed.append((title, str(exc)[:80]))
        await asyncio.sleep(0.1)
    lines = [f"📢 <b>ارسال پیام همگانی تمام شد</b>\n", f"✅ موفق: <b>{sent}</b>", f"❌ ناموفق: <b>{len(failed)}</b>"]
    if failed:
        lines.append("\nگروه‌های ناموفق:")
        for title, reason in failed[:10]:
            lines.append(f"• {html.escape(title[:40])} — <code>{html.escape(reason)}</code>")
        if len(failed) > 10:
            lines.append(f"و {len(failed) - 10} مورد دیگر")
    markup = InlineKeyboardMarkup([[InlineKeyboardButton("⬅️ پنل مالک", callback_data="own_home")]])
    try:
        await bot.edit_message_text(chat_id=owner_chat_id, message_id=status_message_id,
                                    text="\n".join(lines), parse_mode=ParseMode.HTML, reply_markup=markup)
    except TelegramError:
        await bot.send_message(chat_id=owner_chat_id, text="\n".join(lines),
                               parse_mode=ParseMode.HTML, reply_markup=markup)


_NOTICE_LOCK = asyncio.Lock()


async def notify_owner_new_group(context: ContextTypes.DEFAULT_TYPE, chat: Any, added_by: Any = None) -> None:
    """خبر گروه جدید به مالک‌ها؛ تا وقتی ارسال موفق نشود دوباره تلاش می‌شود."""
    if not OWNER_IDS or chat is None:
        return
    async with _NOTICE_LOCK:
        session = get_session()
        try:
            done = {row.owner_id for row in session.query(OwnerNotice).filter_by(group_id=chat.id)}
            pending = [o for o in OWNER_IDS if o not in done]
            if 0 in done or not pending:
                return
            await send_new_group_notice(context, session, chat, added_by, pending)
        except SQLAlchemyError as exc:
            session.rollback()
            logger.error("Could not save owner notice for %s: %s", chat.id, exc)
        finally:
            session.close()


async def get_group_link(context: ContextTypes.DEFAULT_TYPE, session, chat: Any) -> str:
    """لینک گروه را می‌گیرد و ذخیره می‌کند؛ خالی یعنی فعلاً در دسترس نیست."""
    row = session.query(GroupData).filter_by(group_id=chat.id, kind="link", key="url").first()
    if row and row.value:
        return row.value
    link = ""
    try:
        info = await context.bot.get_chat(chat.id)
        if info.username:
            link = f"https://vibegram.chat/{info.username}"
        else:
            link = info.invite_link or (await context.bot.create_chat_invite_link(chat.id)).invite_link
    except TelegramError as e:
        logger.info("No link yet for group %s: %s", chat.id, e)
    session.merge(GroupData(group_id=chat.id, kind="link", key="url", value=link))
    session.commit()
    return link


async def send_pending_links(context: ContextTypes.DEFAULT_TYPE) -> None:
    """گروه‌هایی که موقع اعلان لینک نداشتند؛ بعد از ادمین شدن ربات لینک فرستاده می‌شود."""
    session = get_session()
    try:
        for row in session.query(GroupData).filter_by(kind="link", key="url", value="").all():
            chat_id = row.group_id
            if not await is_bot_admin(chat_id, context):
                continue
            link = await get_group_link(context, session, SimpleNamespace(id=chat_id))
            if not link:
                continue
            title = dict(db_all_groups()).get(chat_id) or "گروه"
            text = (f"{pe('2631539752033957402', '🔗')} لینک گروه: {html.escape(link)}\n"
                    f"{pe('3964083034225839755', '📛')} نام: {html.escape(title)}")
            for owner_id in OWNER_IDS:
                try:
                    await send_premium(
                        lambda t, **kw: context.bot.send_message(chat_id=owner_id, text=t, **kw), text)
                except TelegramError as e:
                    logger.warning("Could not send group link to owner %s: %s", owner_id, e)
    finally:
        session.close()


async def send_new_group_notice(context: ContextTypes.DEFAULT_TYPE, session, chat: Any,
                                added_by: Any, pending: List[int]) -> None:
    try:
        try:
            members = await context.bot.get_chat_member_count(chat.id)
        except TelegramError:
            members = None
        link = await get_group_link(context, session, chat)
        lines = [f"{pe('2926656243359534664', '🆕')} <b>گروه جدید ثبت شد</b>\n",
                 f"{pe('3964083034225839755', '📛')} نام: <b>{html.escape(chat.title or 'بدون نام')}</b>",
                 f"{pe('5200691160128264790', '🆔')} شناسه: <code>{chat.id}</code>"]
        if members is not None:
            lines.append(f"{pe('9202817762117872045', '👥')} تعداد اعضا: {members}")
        lines.append(f"{pe('2631539752033957402', '🔗')} لینک گروه: " +
                     (html.escape(link) if link else "بعد از ادمین شدن ربات فرستاده می‌شود"))
        if added_by is not None and getattr(added_by, "id", None) != context.bot.id:
            lines.append(f"👤 اضافه‌کننده: {get_user_mention(added_by)} (<code>{added_by.id}</code>)")
        lines.append(f"🕒 {shamsi(utcnow())}")
        markup = InlineKeyboardMarkup([[InlineKeyboardButton("🏘 مشاهده در پنل", callback_data=f"own_g:{chat.id}")]])
        for owner_id in pending:
            try:
                await send_premium(
                    lambda t, **kw: context.bot.send_message(chat_id=owner_id, text=t, **kw),
                    "\n".join(lines), reply_markup=markup)
            except TelegramError as exc:
                logger.warning("Could not notify owner %s about group %s: %s (owner must press /start first)",
                               owner_id, chat.id, exc)
                continue
            session.add(OwnerNotice(group_id=chat.id, owner_id=owner_id))
            session.commit()
    except TelegramError as exc:
        logger.warning("Could not build new group notice for %s: %s", chat.id, exc)


async def announce_new_groups(context: ContextTypes.DEFAULT_TYPE) -> None:
    """گروه‌هایی که از هر مسیری ثبت شده‌اند ولی اعلانشان نرسیده، اعلام می‌شوند."""
    for chat_id, title in db_all_groups():
        await notify_owner_new_group(context, SimpleNamespace(id=chat_id, title=title, username=None))


async def owner_private_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """پیام‌های خصوصی مالک: باز کردن پنل و دریافت پیامِ همگانی."""
    msg = update.message
    user = update.effective_user
    if not msg or not user or not is_bot_owner(user.id) or not update.effective_chat \
            or update.effective_chat.type != ChatType.PRIVATE:
        return
    text = normalize_fa(msg.text or "").strip().lstrip("/!").strip()

    if text in OWNER_PANEL_TRIGGERS:
        context.user_data.pop("own_await", None)
        panel_text, markup = owner_main_menu()
        await msg.reply_text(panel_text, parse_mode=ParseMode.HTML, reply_markup=markup)
        raise ApplicationHandlerStop

    if not context.user_data.get("own_await"):
        return
    if (msg.text or "").startswith("/"):
        context.user_data.pop("own_await", None)  # مثلاً /start: وضعیت انتظار لغو و ادامه‌ی کار عادی
        return
    if text == "لغو":
        context.user_data.pop("own_await", None)
        await msg.reply_text("پیام همگانی لغو شد.")
        raise ApplicationHandlerStop

    context.user_data.pop("own_await", None)
    count = len(db_all_groups())
    if count == 0:
        await msg.reply_text("هنوز گروهی ثبت نشده که پیام برایش ارسال شود.")
        raise ApplicationHandlerStop
    try:
        await send_exact_copy(context.bot, msg.chat_id, msg)  # پیش‌نمایش دقیق
    except TelegramError as exc:
        await msg.reply_text(f"این نوع پیام قابل ارسال نیست: {html.escape(str(exc)[:100])}")
        raise ApplicationHandlerStop
    context.user_data["own_bc_msg"] = msg
    markup = InlineKeyboardMarkup([[
        InlineKeyboardButton("✅ ارسال", callback_data="own_bc_send"),
        InlineKeyboardButton("❌ لغو", callback_data="own_bc_cancel"),
    ]])
    await msg.reply_text(
        f"👆 این پیش‌نمایش پیام است.\nبه <b>{count}</b> گروه ارسال شود؟",
        parse_mode=ParseMode.HTML, reply_markup=markup)
    raise ApplicationHandlerStop


async def owner_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    q = update.callback_query
    if not q or not q.from_user:
        return
    try:
        await q.answer()
    except TelegramError:
        pass
    if not is_bot_owner(q.from_user.id):
        return
    data = q.data or ""
    back_home = [InlineKeyboardButton("⬅️ پنل مالک", callback_data="own_home")]

    if data == "own_home":
        context.user_data.pop("own_await", None)
        text, markup = owner_main_menu()
        await owner_edit(q, text, markup)

    elif data == "own_stats":
        info = db_owner_overview()
        lines = ["📊 <b>آمار ربات</b>\n",
                 f"🏘 گروه‌ها: <b>{info['groups']}</b>",
                 f"👥 کاربران ثبت‌شده: <b>{info['users']}</b>",
                 f"🛡 اقدام‌های مدیریتی ثبت‌شده: <b>{info['actions']}</b>",
                 f"⏱ مدت روشن بودن: {format_uptime(utcnow() - BOT_START_TIME)}"]
        if info["top"]:
            lines.append("\n🔝 گروه‌ها با بیشترین کاربر ثبت‌شده:")
            for i, (title, count) in enumerate(info["top"], 1):
                lines.append(f"{i}. {html.escape(title[:40])} — {count}")
        await owner_edit(q, "\n".join(lines), InlineKeyboardMarkup([back_home]))

    elif data.startswith("own_groups:"):
        try:
            page = int(data.split(":", 1)[1])
        except ValueError:
            page = 0
        rows, page, pages = db_groups_page(page)
        if not rows:
            await owner_edit(q, "هنوز گروهی ثبت نشده است.", InlineKeyboardMarkup([back_home]))
            return
        keyboard = [[InlineKeyboardButton(f"👥 {title[:40]}", callback_data=f"own_g:{gid}")] for gid, title in rows]
        nav = []
        if page > 0:
            nav.append(InlineKeyboardButton("◀️ قبلی", callback_data=f"own_groups:{page - 1}"))
        if page < pages - 1:
            nav.append(InlineKeyboardButton("بعدی ▶️", callback_data=f"own_groups:{page + 1}"))
        if nav:
            keyboard.append(nav)
        keyboard.append(back_home)
        await owner_edit(q, f"🏘 <b>گروه‌ها</b> (صفحه {page + 1} از {pages})\nیک گروه را انتخاب کنید:",
                         InlineKeyboardMarkup(keyboard))

    elif data.startswith("own_g:"):
        chat_id = int(data.split(":", 1)[1])
        title, members, bot_status = "گروه", None, "نامشخص"
        for gid, t in db_all_groups():
            if gid == chat_id:
                title = t
        try:
            chat = await context.bot.get_chat(chat_id)
            title = chat.title or title
            members = await context.bot.get_chat_member_count(chat_id)
            me = await context.bot.get_chat_member(chat_id, context.bot.id)
            bot_status = "ادمین ✅" if me.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER) else "عضو عادی ⚠️"
        except TelegramError as exc:
            bot_status = f"دسترسی ندارد ({html.escape(str(exc)[:60])})"
        lines = [f"👥 <b>{html.escape(title)}</b>\n", f"🆔 <code>{chat_id}</code>"]
        if members is not None:
            lines.append(f"👤 اعضا: {members}")
        lines.append(f"🤖 وضعیت ربات: {bot_status}")
        link_session = get_session()
        try:
            link = await get_group_link(context, link_session, SimpleNamespace(id=chat_id))
        finally:
            link_session.close()
        if link:
            lines.append(f"{pe('2631539752033957402', '🔗')} لینک گروه: {html.escape(link)}")
        keyboard = [[InlineKeyboardButton("🚪 خروج ربات از این گروه", callback_data=f"own_leave:{chat_id}")],
                    [InlineKeyboardButton("⬅️ لیست گروه‌ها", callback_data="own_groups:0")]]
        await owner_edit(q, "\n".join(lines), InlineKeyboardMarkup(keyboard))

    elif data.startswith("own_leave:"):
        chat_id = int(data.split(":", 1)[1])
        markup = InlineKeyboardMarkup([[
            InlineKeyboardButton("✅ بله، خارج شو", callback_data=f"own_leaveok:{chat_id}"),
            InlineKeyboardButton("❌ نه", callback_data=f"own_g:{chat_id}"),
        ]])
        await owner_edit(q, "مطمئنید ربات از این گروه خارج شود؟ تنظیمات گروه از دیتابیس پاک می‌شود.", markup)

    elif data.startswith("own_leaveok:"):
        chat_id = int(data.split(":", 1)[1])
        note = ""
        try:
            await context.bot.leave_chat(chat_id)
            db_remove_group(chat_id)
            result = "✅ ربات از گروه خارج شد."
        except (Forbidden, BadRequest) as exc:
            db_remove_group(chat_id)  # ربات دیگر در گروه نیست
            result = "ℹ️ ربات دیگر در این گروه نبود؛ از لیست حذف شد."
            note = f"\n<code>{html.escape(str(exc)[:80])}</code>"
        except TelegramError as exc:
            result = "❌ خروج انجام نشد؛ دوباره تلاش کنید."
            note = f"\n<code>{html.escape(str(exc)[:80])}</code>"
        await owner_edit(q, result + note, InlineKeyboardMarkup([
            [InlineKeyboardButton("⬅️ لیست گروه‌ها", callback_data="own_groups:0")]]))

    elif data == "own_bc":
        context.user_data["own_await"] = True
        context.user_data.pop("own_bc_msg", None)
        await owner_edit(
            q,
            "📢 <b>پیام همگانی</b>\n\nپیامی که می‌خواهید به همه‌ی گروه‌ها برسد را همین‌جا بفرستید.\n"
            "هر نوع پیامی (متن بولد، ایموجی پریمیوم، عکس، ویدیو و...) دقیقاً مثل خودش ارسال می‌شود.\n"
            "اول پیش‌نمایش می‌بینید و بعد تأیید می‌کنید.",
            InlineKeyboardMarkup([[InlineKeyboardButton("❌ لغو", callback_data="own_bc_cancel")]]))

    elif data == "own_bc_cancel":
        context.user_data.pop("own_await", None)
        context.user_data.pop("own_bc_msg", None)
        text, markup = owner_main_menu()
        await owner_edit(q, "پیام همگانی لغو شد.\n\n" + text, markup)

    elif data == "own_bc_send":
        msg = context.user_data.pop("own_bc_msg", None)
        if msg is None:
            await owner_edit(q, "پیامی برای ارسال نیست. از پنل دوباره شروع کنید.", InlineKeyboardMarkup([back_home]))
            return
        await owner_edit(q, "⏳ در حال ارسال به گروه‌ها...")
        context.application.create_task(
            run_broadcast(context.bot, q.message.chat_id, q.message.message_id, msg))


# --- دستورهای فارسی ---
PERMISSION_NAMES = {
    "can_change_info": "تغییر اطلاعات گروه", "can_delete_messages": "حذف پیام",
    "can_restrict_members": "محدود کردن اعضا", "can_pin_messages": "سنجاق پیام",
}
MEDIA_NAMES = {
    "photo": "عکس", "video": "فیلم", "link": "لینک", "forward": "فوروارد", "sticker": "استیکر",
    "gif": "گیف", "voice": "ویس", "document": "فایل", "videonote": "ویدیو مسیج",
    "poll": "نظرسنجی", "game": "بازی",
}
DIGITS = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")
TIME_UNITS = {"دقیقه": "m", "ساعت": "h", "روز": "d"}


def normalize_fa(text: str) -> str:
    text = text.replace("ي", "ی").replace("ك", "ک").replace("\u200c", " ")
    return text.replace("\u200f", "").replace("\u200e", "").translate(DIGITS)


def persian_duration(value: str) -> str:
    names = {"m": "دقیقه", "h": "ساعت", "d": "روز"}
    if value and value[-1].lower() in names:
        return f"{value[:-1]} {names[value[-1].lower()]}"
    return f"{value} دقیقه"


# ==================== قفل شبانه و گزارش ====================
_NIGHT_LOCK_GUARD = asyncio.Lock()  # تا یک اعلان دو بار ارسال نشود
IRAN_OFFSET = timedelta(hours=3, minutes=30)  # ساعت ایران


def in_night_window(start: int, end: int, now_minutes: int) -> bool:
    """زمان‌ها دقیقه از نیمه‌شب هستند؛ بازه می‌تواند از نیمه‌شب رد شود."""
    if start < end:
        return start <= now_minutes < end
    return now_minutes >= start or now_minutes < end


def iran_minutes(chat_id: int = 0) -> int:
    """دقیقه‌ی روز در منطقه‌ی زمانی گروه (پیش‌فرض ایران)."""
    offset = int(adv_get(chat_id, "adv", "tz") or 210) if chat_id else 210
    now = utcnow() + timedelta(minutes=offset)
    return now.hour * 60 + now.minute


def clock_text(minutes: int) -> str:
    return f"{minutes // 60:02d}:{minutes % 60:02d}"


def parse_night_times(words: List[str]) -> Optional[Tuple[int, int]]:
    times = []
    for hour, minute in re.findall(r"(\d{1,2})(?::(\d{2}))?", " ".join(words)):
        if int(hour) > 23 or int(minute or 0) > 59:
            return None
        times.append(int(hour) * 60 + int(minute or 0))
    if len(times) != 2 or times[0] == times[1]:
        return None
    return times[0], times[1]


def is_night_locked(chat_id: int) -> bool:
    session = get_session()
    try:
        row = session.query(NightLock).filter_by(group_id=chat_id).first()
        return bool(row) and in_night_window(row.start_minute, row.end_minute, iran_minutes(chat_id))
    finally:
        session.close()


@require_admin_permission("can_change_info")
async def night_lock_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    chat_id = update.effective_chat.id
    words = list(context.args or [])
    usage = ("روشن: «قفل شبانه» (۰۰:۰۰ تا ۰۷:۰۰)\n"
             "ساعت دلخواه: «قفل شبانه ۲۳ ۷» یا «قفل شبانه ۲۳:۳۰ ۰۶:۰۰»\n"
             "خاموش: «قفل شبانه خاموش»")
    session = get_session()
    try:
        row = session.query(NightLock).filter_by(group_id=chat_id).first()
        if words in (["خاموش"], ["غیرفعال"]):
            if row:
                was_active = row.active
                session.delete(row)
                session.commit()
                if was_active:
                    await end_night_notice(context, session, chat_id)
                    session.commit()
            await update.message.reply_text("☀️ قفل شبانه خاموش شد.")
            return
        if words in ([], ["روشن"], ["فعال"]):
            times = (row.start_minute, row.end_minute) if row else (0, 7 * 60)
        else:
            times = parse_night_times(words)
            if times is None:
                await update.message.reply_text(usage)
                return
        if not row:
            row = NightLock(group_id=chat_id, active=False)
            session.add(row)
        if row.active and (row.start_minute, row.end_minute) != times:
            pin = session.query(NightPin).filter_by(group_id=chat_id).first()
            if pin:  # اعلان ساعت قبلی برداشته می‌شود و اعلان جدید می‌آید
                try:
                    await context.bot.unpin_chat_message(chat_id, message_id=pin.message_id)
                except TelegramError as e:
                    logger.warning("Could not unpin old night lock notice in %s: %s", chat_id, e)
                session.delete(pin)
            row.active = False
        row.start_minute, row.end_minute = times
        session.commit()
        await update.message.reply_text(
            f"🌙 قفل شبانه روشن است: از {clock_text(times[0])} تا {clock_text(times[1])} (به وقت ایران)\n"
            "در این ساعت‌ها پیام اعضای عادی پاک می‌شود.\n\n" + usage)
    finally:
        session.close()
    await announce_night_lock(context)  # اگر الان داخل بازه است، همین حالا اعلام شود


async def start_night_notice(context: ContextTypes.DEFAULT_TYPE, session, row: Any) -> bool:
    text = (f"🌙 قفل شبانه فعال شد\n\n⏰ از ساعت {clock_text(row.start_minute)} تا {clock_text(row.end_minute)} "
            "(به وقت ایران)\nدر این مدت امکان ارسال پیام برای اعضا وجود ندارد.")
    try:
        sent = await context.bot.send_message(row.group_id, text)
    except TelegramError as e:
        logger.warning("Night lock notice failed in %s: %s", row.group_id, e)
        return False
    session.merge(NightPin(group_id=row.group_id, message_id=sent.message_id))
    for attempt in range(1, 4):  # سنجاق بلافاصله بعد از ارسال ممکن است نگیرد؛ با مکث دوباره امتحان می‌شود
        await asyncio.sleep(attempt)
        try:
            await context.bot.pin_chat_message(row.group_id, sent.message_id)
            logger.info("Night lock notice %s pinned in %s", sent.message_id, row.group_id)
            break
        except TelegramError as e:
            logger.warning("Could not pin night lock notice %s in %s (try %s): %s",
                           sent.message_id, row.group_id, attempt, e)
    return True


async def end_night_notice(context: ContextTypes.DEFAULT_TYPE, session, group_id: int) -> bool:
    pin = session.query(NightPin).filter_by(group_id=group_id).first()
    if pin:
        try:
            await context.bot.unpin_chat_message(group_id, message_id=pin.message_id)
        except TelegramError as e:
            logger.warning("Could not unpin night lock notice in %s: %s", group_id, e)
        session.delete(pin)
    try:
        await context.bot.send_message(
            group_id, "☀️ تایم قفل شبانه تمام شد.\nکاربران گرامی، حالا می‌توانید پیام ارسال کنید 🌹")
    except TelegramError as e:
        logger.warning("Night lock notice failed in %s: %s", group_id, e)
        return False
    return True


async def announce_night_lock(context: ContextTypes.DEFAULT_TYPE) -> None:
    """شروع و پایان قفل شبانه را اعلام، سنجاق و برداشت می‌کند."""
    async with _NIGHT_LOCK_GUARD:
        session = get_session()
        try:
            for row in session.query(NightLock).all():
                active = in_night_window(row.start_minute, row.end_minute, iran_minutes(row.group_id))
                if active == row.active:
                    continue
                if active:
                    if not await start_night_notice(context, session, row):
                        continue  # دقیقه‌ی بعد دوباره تلاش می‌شود
                else:
                    await end_night_notice(context, session, row.group_id)
                row.active = active
                session.commit()
        finally:
            session.close()


def report_keyboard(report_id: int, group_id: Optional[int] = None) -> InlineKeyboardMarkup:
    def button(text: str, action: str) -> InlineKeyboardButton:
        suffix = f"_{group_id}" if group_id else ""  # دکمه‌های پیوی باید گروه را بدانند
        return InlineKeyboardButton(text, callback_data=f"rep_{action}_{report_id}{suffix}")
    return InlineKeyboardMarkup([
        [button("🗑 حذف پیام", "del"), button("🔇 سکوت ۱ روز", "mute")],
        [button("⛔️ بن", "ban"), button("⚠️ اخطار", "warn")],
        [button("✅ رد گزارش", "ignore")],
    ])


def report_text(report: Any) -> str:
    when = (report.created_at + IRAN_OFFSET).strftime("%H:%M")
    return (f"🚨 گزارش #{report.id} (ساعت {when})\n"
            f"متخلف: <a href=\"tg://user?id={report.target_id}\">{html.escape(report.target_name)}</a>\n"
            f"گزارش‌دهنده: {html.escape(report.reporter_name)}\n"
            f"پیام: <i>{html.escape(report.excerpt)}</i>")


async def report_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """عضو: ریپلای + «گزارش». مدیر بدون ریپلای: لیست گزارش‌ها."""
    msg, chat_id, user = update.message, update.effective_chat.id, update.effective_user
    if update.effective_chat.type == ChatType.PRIVATE:
        return
    target_msg = msg.reply_to_message
    if not target_msg or not target_msg.from_user:
        if await is_user_admin_or_owner(chat_id, user.id, context):
            await reports_command(update, context)
        else:
            await msg.reply_text("برای گزارش، روی پیام متخلف ریپلای کنید و بنویسید «گزارش».")
        return
    if not rt_config(chat_id)["on"]:
        await msg.reply_text("گزارش تخلف در این گروه غیرفعال است.")
        return
    target = target_msg.from_user
    if target.id in (user.id, context.bot.id) or await is_user_admin_or_owner(chat_id, target.id, context):
        await msg.reply_text("این پیام قابل گزارش نیست.")
        return

    session = get_session()
    try:
        if session.query(Report).filter_by(group_id=chat_id, message_id=target_msg.message_id).first():
            await msg.reply_text("این پیام قبلاً گزارش شده است.")
            return
        report = Report(group_id=chat_id, message_id=target_msg.message_id, target_id=target.id,
                        target_name=target.first_name or str(target.id),
                        reporter_name=user.first_name or str(user.id),
                        excerpt=(target_msg.text or target_msg.caption or "[رسانه]")[:100],
                        status="open", created_at=utcnow())
        session.add(report)
        session.commit()
        text = report_text(report)
        tags = await rt_dispatch(context, update.effective_chat, report, text)
        if tags:
            text += "\n\n" + tags
        await msg.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=report_keyboard(report.id))
    finally:
        session.close()


async def reports_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    session = get_session()
    try:
        rows = session.query(Report).filter_by(group_id=update.effective_chat.id, status="open") \
            .order_by(Report.id.desc()).limit(5).all()
        if not rows:
            await update.message.reply_text("✅ گزارش باز وجود ندارد.")
        for report in rows:
            await update.message.reply_text(report_text(report), parse_mode=ParseMode.HTML,
                                            reply_markup=report_keyboard(report.id))
    finally:
        session.close()


async def report_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    _, action, report_id, *group = query.data.split("_")
    chat_id, user_id = int(group[0]) if group else query.message.chat.id, query.from_user.id
    permission = "can_delete_messages" if action in ("del", "ignore") else "can_restrict_members"
    session = get_session()
    try:
        report = session.query(Report).filter_by(id=int(report_id), group_id=chat_id).first()
        if not is_bot_owner(user_id):
            member = await context.bot.get_chat_member(chat_id, user_id)
            if not member_allows(member, permission):
                await query.answer("فقط مدیران دارای دسترسی لازم.", show_alert=True)
                return
        if not report or report.status != "open":
            await query.answer("این گزارش قبلاً رسیدگی شده است.", show_alert=True)
            return

        if action in ("mute", "ban", "warn") and await is_user_admin_or_owner(chat_id, report.target_id, context):
            await query.answer("مدیر را نمی‌توان سکوت یا بن کرد.", show_alert=True)
            return
        if action == "del":
            await context.bot.delete_message(chat_id, report.message_id)
            result = "پیام حذف شد"
        elif action == "mute":
            until = utcnow() + timedelta(days=1)
            await context.bot.restrict_chat_member(
                chat_id, report.target_id, permissions=ChatPermissions.no_permissions(), until_date=until)
            row = await get_or_create_group_user(session, chat_id, report.target_id)
            row.is_muted, row.mute_until = True, until
            result = "کاربر ۱ روز سکوت شد"
        elif action == "ban":
            await context.bot.ban_chat_member(chat_id, report.target_id)
            result = "کاربر بن شد"
        elif action == "warn":
            row = await get_or_create_group_user(session, chat_id, report.target_id)
            row.warns += 1
            session.commit()
            result = f"اخطار ثبت شد ({row.warns} از {warn_config(chat_id)['limit']})"
            mention = f'<a href="tg://user?id={report.target_id}">{html.escape(report.target_name)}</a>'
            await warn_penalty(context, session, chat_id, row, mention)
        else:
            result = "گزارش رد شد"
        if action in ("mute", "ban"):  # پیام متخلف هم پاک شود
            await delete_one(context, chat_id, report.message_id)

        report.status = action
        session.commit()
        await log_admin_action(session, chat_id, user_id, f"report_{action}", report.target_id, result)
        await query.answer(result)
        await query.edit_message_text(
            f"{report_text(report)}\n\n✔️ {result} توسط {html.escape(query.from_user.first_name or '')}",
            parse_mode=ParseMode.HTML)
    except TelegramError as e:
        logger.warning("Report action %s failed in %s: %s", action, chat_id, e)
        await query.answer("انجام نشد. دسترسی‌های ربات را بررسی کنید.", show_alert=True)
    finally:
        session.close()


# ==================== معافیت از عضویت و مدیریت ادمین ====================
def is_channel_exempt(user_id: int) -> bool:
    session = get_session()
    try:
        return session.query(ChannelExempt).filter_by(user_id=user_id).first() is not None
    finally:
        session.close()


def save_join_prompt(chat_id: int, message_id: int, user_id: int) -> None:
    session = get_session()
    try:
        session.merge(JoinPrompt(group_id=chat_id, message_id=message_id, user_id=user_id))
        session.commit()
    finally:
        session.close()


async def set_channel_exempt(update: Update, context: ContextTypes.DEFAULT_TYPE, exempt: bool) -> None:
    msg = update.message
    if not is_bot_owner(update.effective_user.id):
        await msg.reply_text("⛔️ این دستور فقط برای سازنده‌ی ربات است.")
        return
    reply = msg.reply_to_message
    session = get_session()
    try:
        prompt = session.query(JoinPrompt).filter_by(
            group_id=update.effective_chat.id, message_id=reply.message_id).first()
        user_id = prompt.user_id if prompt else (
            reply.from_user.id if reply.from_user and not reply.from_user.is_bot else None)
        if user_id is None:
            await msg.reply_text("روی پیام عضویت یا پیام خود شخص ریپلای کنید.")
            return
        row = session.query(ChannelExempt).filter_by(user_id=user_id).first()
        if exempt and not row:
            session.add(ChannelExempt(user_id=user_id))
        elif not exempt and row:
            session.delete(row)
        session.commit()
    finally:
        session.close()
    info = await get_user_info_from_telegram(context, update.effective_chat.id, user_id) or {}
    who = SimpleNamespace(id=user_id, first_name=info.get("first_name"), last_name=info.get("last_name"))
    await send_premium(msg.reply_text, action_message(
        who, "از عضویت اجباری معاف شد." if exempt else "معافیتش برداشته شد."))


async def exempt_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await set_channel_exempt(update, context, True)


async def unexempt_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await set_channel_exempt(update, context, False)


DEFAULT_ADMIN_RIGHTS = ("can_delete_messages", "can_restrict_members", "can_pin_messages")
FULL_ADMIN_RIGHTS = DEFAULT_ADMIN_RIGHTS + (
    "can_change_info", "can_invite_users", "can_promote_members", "can_manage_chat", "can_manage_video_chats")


async def is_group_boss(chat_id: int, user_id: int, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """سازنده‌ی ربات یا مالک گروه."""
    if is_bot_owner(user_id):
        return True
    member = await context.bot.get_chat_member(chat_id, user_id)
    return member.status == ChatMemberStatus.OWNER


async def change_admin(update: Update, context: ContextTypes.DEFAULT_TYPE, rights: Tuple[str, ...]) -> None:
    """rights خالی یعنی برکناری."""
    msg, chat_id = update.message, update.effective_chat.id
    target = msg.reply_to_message.from_user
    if not target or target.is_bot:
        await msg.reply_text("روی پیام خود کاربر ریپلای کنید.")
        return
    try:
        if (not rights or "can_promote_members" in rights) and \
                not await is_group_boss(chat_id, update.effective_user.id, context):
            await msg.reply_text("⛔️ این دستور فقط برای مالک گروه امکان‌پذیر است.")
            return
        if (await context.bot.get_chat_member(chat_id, target.id)).status == ChatMemberStatus.OWNER:
            await msg.reply_text("مالک گروه را نمی‌توان تغییر داد.")
            return
        if rights:  # ربات فقط دسترسی‌هایی را می‌تواند بدهد که خودش دارد
            me = await context.bot.get_chat_member(chat_id, context.bot.id)
            granted = {name: bool(getattr(me, name, False)) and name in rights for name in FULL_ADMIN_RIGHTS}
        else:
            granted = {name: False for name in FULL_ADMIN_RIGHTS}
        if rights and not any(granted.values()):
            await msg.reply_text("ربات دسترسی لازم برای این کار را ندارد.")
            return
        await context.bot.promote_chat_member(chat_id, target.id, **granted)
    except TelegramError as e:
        logger.warning("Admin change failed for %s in %s: %s", target.id, chat_id, e)
        await msg.reply_text("❌ انجام نشد. ربات باید دسترسی «افزودن ادمین» داشته باشد و فقط "
                             "ادمین‌هایی را می‌تواند تغییر دهد که خودش اضافه کرده است.")
        return
    invalidate_status_cache(chat_id)
    if not rights:
        action = "از ادمینی برکنار شد."
    else:
        action = "ادمین شد" + (" (دسترسی کامل)." if len(rights) > 3 else " (حذف پیام، بن، سنجاق).")
        if any(not granted[r] for r in rights):
            action += "\n⚠️ بعضی دسترسی‌ها داده نشد، چون ربات خودش آن‌ها را ندارد."
    await send_premium(msg.reply_text, action_message(target, action))


@require_admin_permission("can_promote_members")
async def promote_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await change_admin(update, context, DEFAULT_ADMIN_RIGHTS)


@require_admin_permission("can_promote_members")
async def promote_full_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await change_admin(update, context, FULL_ADMIN_RIGHTS)


@require_admin_permission("can_promote_members")
async def demote_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await change_admin(update, context, ())


async def emoji_test_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """مالک ربات: آیدی ایموجی پریمیوم را می‌دهد و امتحان می‌کند ربات می‌تواند آن را بفرستد یا نه."""
    msg = update.message
    if not is_bot_owner(update.effective_user.id):
        return
    found: Dict[str, str] = {}
    for source in (msg, msg.reply_to_message):
        if source and source.text:
            for entity, char in source.parse_entities(types=["custom_emoji"]).items():
                found[entity.custom_emoji_id] = char
    if not found:
        await msg.reply_text("بنویسید «تست ایموجی» و در همان پیام ایموجی پریمیوم بگذارید.")
        return
    for emoji_id, char in list(found.items())[:5]:
        code = f'<tg-emoji emoji-id="{emoji_id}">{char}</tg-emoji>'
        try:
            sent = await msg.reply_text(f"{code} آزمایش", parse_mode=ParseMode.HTML)
            ok = any(e.type == "custom_emoji" for e in (sent.entities or []))
            result = "✅ ارسال شد" if ok else "❌ به صورت ایموجی معمولی ارسال شد"
        except TelegramError as e:
            result = f"❌ خطا: {html.escape(str(e))}"
        await msg.reply_text(f"{result}\nآیدی: <code>{emoji_id}</code>", parse_mode=ParseMode.HTML)


# ==================== تنظیمات پیشرفته ====================
# کلید: (عنوان، راهنما)
ADV_HELP = {
    "temp": ("⏱ رسانه موقت", "رسانه موقت ۱۰ ← عکس، فیلم، استیکر و فایل بعد از ۱۰ دقیقه پاک می‌شود\nرسانه موقت خاموش"),
    "betray": ("🔰 ضد خیانت", "ضد خیانت ۵ ← مدیری که در بازه‌ی تعیین‌شده بیش از ۵ نفر را بن یا ساکت کند برکنار می‌شود\nتنظیم کامل: پنل ← تنظیمات پیشرفته ← ضد خیانت\nضد خیانت خاموش\n(فقط ادمین‌هایی که ربات اضافه کرده برکنار می‌شوند)"),
    "verify": ("🔎 تایید هویت", "تایید هویت روشن ← عضو جدید تا پاسخ درست به سؤال ساکت است\nتایید هویت خاموش"),
    "addforce": ("🔮 اد اجباری", "اد اجباری ۳ ← هر عضو باید ۳ نفر اضافه کند تا بتواند پیام بدهد\nاد اجباری خاموش"),
    "strict": ("✂️ سختگیرانه", "سختگیرانه روشن ← برای انواع انتخاب‌شده در پنل مجازات اعمال می‌شود\nسختگیرانه خاموش"),
    "tabchi": ("📚 ضد تبچی", "ضد تبچی روشن ← تبچی طبق تنظیمات پنل سکوت یا اخراج می‌شود\nضد تبچی خاموش"),
    "rights": ("⚙️ اختیارات گروه", "اختیارات گروه بسته ← کسی پیام ندهد\nاختیارات گروه متن ← فقط متن\nاختیارات گروه آزاد ← همه چیز"),
    "limit": ("♻️ قفل لیمیت", "قفل لیمیت ۵۰ ← هر عضو در بازه‌ی تنظیم‌شده در پنل حداکثر ۵۰ پیام\nقفل لیمیت خاموش"),
    "nofun": ("🔒 قفل امکانات", "قفل امکانات روشن ← دستورهای عمومی ربات برای اعضا غیرفعال (گزارش تخلف فعال می‌ماند)\nقفل امکانات خاموش"),
    "tz": ("🧭 Time Zone", "منطقه زمانی +۳:۳۰ ← ساعت گروه برای قفل شبانه و لیمیت روزانه (پیش‌فرض: ایران)"),
    "summary": ("📬 گزارشات", "گزارشات ← خلاصه‌ی کارهای مدیریتی ۲۴ ساعت اخیر"),
    "eventlog": ("🔍 کانال رویداد", "کانال رویداد -100... ← بن، سکوت و اخطارها در آن کانال ثبت می‌شود (ربات ادمین کانال باشد)\nکانال رویداد خاموش"),
    "chanmsg": ("پیام کانال 📢", "ضد پیام کانال روشن ← پیامی که به اسم کانال فرستاده شود پاک می‌شود\nضد پیام کانال خاموش"),
    # امکاناتی که از قبل بودند
    "force": ("📮 عضویت اجباری", "عضویت اجباری کانال را سازنده‌ی ربات تنظیم می‌کند."),
    "night": ("✅ قفل خودکار", "قفل شبانه ۲۳ ۷\nقفل شبانه خاموش"),
    "purgeall": ("🎚 پاکسازی گروه", "پاکسازی ← همه‌ی پیام‌ها\nپاکسازی ۱۰"),
    "report": ("🚨 گزارش تخلف", "ریپلای + گزارش\nگزارش ها (مدیران)"),
}
ADV_DEFAULTS = {"betray": "5", "verify": "1", "strict": "1", "tabchi": "1", "nofun": "1", "chanmsg": "1"}


def adv_settings(chat_id: int) -> Dict[str, str]:
    session = get_session()
    try:
        return dict(group_data(session, chat_id, "adv"))
    finally:
        session.close()


def adv_set(chat_id: int, key: str, value: Optional[str], kind: str = "adv") -> None:
    session = get_session()
    try:
        set_group_data(session, chat_id, kind, key, value)
    finally:
        session.close()


def adv_get(chat_id: int, kind: str, key: str) -> str:
    session = get_session()
    try:
        return group_data(session, chat_id, kind).get(key, "")
    finally:
        session.close()


def adv_setting_command(name: str):
    """دستور روشن/خاموش یا عددی برای هر امکان."""
    @require_admin_permission("can_change_info")
    async def command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
        chat_id = update.effective_chat.id
        words = list(context.args or [])
        value: Optional[str] = None
        if words == ["خاموش"]:
            adv_set(chat_id, name, None)
            await update.message.reply_text(f"✅ {ADV_HELP[name][0]} خاموش شد.")
            return
        if name in ADV_DEFAULTS and words in ([], ["روشن"]):
            value = ADV_DEFAULTS[name]
        elif name in ("temp", "addforce", "limit", "betray") and len(words) == 1 and words[0].isdigit():
            value = words[0] if 0 < int(words[0]) <= 1440 else None
        elif name == "eventlog" and len(words) == 1 and re.fullmatch(r"-?\d{5,}", words[0]):
            value = words[0]
            try:
                await context.bot.send_message(int(value), "✅ این کانال، کانال رویداد گروه شد.")
            except TelegramError:
                await update.message.reply_text("ربات نمی‌تواند در آن کانال پیام بفرستد؛ ادمینش کنید.")
                return
            session = get_session()
            try:  # رویدادهای قدیمی فرستاده نشوند
                last = session.query(AdminLog).order_by(AdminLog.id.desc()).first()
                set_group_data(session, chat_id, "advstate", "lastlog", str(last.id if last else 0))
            finally:
                session.close()
        elif name == "tz" and words:
            match = re.fullmatch(r"([+-]?)(\d{1,2})(?::(\d{2}))?", words[0])
            if match and int(match[2]) <= 14 and int(match[3] or 0) < 60:
                minutes = int(match[2]) * 60 + int(match[3] or 0)
                value = str(-minutes if match[1] == "-" else minutes)
        if value is None:
            await update.message.reply_text(ADV_HELP[name][1])
            return
        adv_set(chat_id, name, value)
        await update.message.reply_text(f"✅ {ADV_HELP[name][0]} تنظیم شد.\n\n{ADV_HELP[name][1]}")
    return command


@require_admin_permission("can_change_info")
async def group_rights_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    words = list(context.args or [])
    choices = {"بسته": lambda: ChatPermissions.no_permissions(),
               "متن": lambda: ChatPermissions(can_send_messages=True),
               "آزاد": full_permissions}
    if len(words) != 1 or words[0] not in choices:
        await update.message.reply_text(ADV_HELP["rights"][1])
        return
    try:
        await context.bot.set_chat_permissions(update.effective_chat.id, choices[words[0]]())
    except TelegramError as e:
        await update.message.reply_text(f"❌ انجام نشد: {e}")
        return
    await update.message.reply_text(f"✅ اختیارات گروه: {words[0]}")


@require_admin_permission("can_delete_messages")
async def summary_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    session = get_session()
    try:
        rows = session.query(AdminLog).filter(AdminLog.group_id == update.effective_chat.id,
                                              AdminLog.timestamp >= utcnow() - timedelta(days=1)).all()
    finally:
        session.close()
    count = lambda *words: sum(1 for r in rows if any(w in r.action for w in words))
    await update.message.reply_text(
        "📬 گزارشات ۲۴ ساعت اخیر\n\n"
        f"اخطار: {sum(1 for r in rows if r.action == 'warn')}\n"
        f"سکوت: {sum(1 for r in rows if r.action in MUTE_ACTIONS)}\n"
        f"بن: {sum(1 for r in rows if r.action in BAN_ACTIONS)}\n"
        f"حذف قفل و فیلتر: {count('delete_locked', 'delete_forbidden')}\n"
        f"همه‌ی رویدادها: {len(rows)}")


async def delete_later_job(context: ContextTypes.DEFAULT_TYPE) -> None:
    chat_id, message_id = context.job.data
    try:
        await context.bot.delete_message(chat_id, message_id)
    except TelegramError:
        pass


async def temp_notice(context: ContextTypes.DEFAULT_TYPE, chat_id: int, text: str) -> None:
    sent = await context.bot.send_message(chat_id, text, parse_mode=ParseMode.HTML)
    context.job_queue.run_once(delete_later_job, 20, data=(chat_id, sent.message_id))


# ==================== قفل لیمیت ====================
LM_UNITS = {"d": (86400, "روز", 30), "h": (3600, "ساعت", 23), "m": (60, "دقیقه", 59)}
LM_MODES = {"all": "همه پیام‌ها", "text": "فقط متن", "media": "فقط رسانه"}


def limit_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "lmcfg")
    enabled = adv_get(chat_id, "adv", "limit")
    unit = saved.get("unit", "h")
    amount = int(saved.get("amount", 1))
    return {
        "on": bool(enabled), "count": int(enabled or saved.get("count", 5)),
        "unit": unit, "amount": amount, "window": amount * LM_UNITS[unit][0],
        "mode": saved.get("mode", "all"), "report": int(saved.get("report", 1)),
        "since": float(saved.get("since", 0)),
    }


async def show_limit_page(query, chat_id: int) -> None:
    cfg = limit_config(chat_id)

    def button(title, data, style=None):
        return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)

    def arrows(prefix):
        return [button("«", f"{prefix}_-10"), button("‹", f"{prefix}_-1"),
                button("›", f"{prefix}_1"), button("»", f"{prefix}_10")]

    period = f"{cfg['amount']} {LM_UNITS[cfg['unit']][1]}"
    rows = [[button(f"• قفل لیمیت : {'✅' if cfg['on'] else '✘'}", "lm_toggle", "primary")]]
    if cfg["on"]:
        text = f"• قفل لیمیت فعال است:\n\n• ارسال <b>{cfg['count']}</b> پیام در هر <b>{period}</b>"
        report = f"{cfg['report']} دقیقه" if cfg["report"] else "غیرفعال"
        rows += [
            [button(f"• تعداد پست های مجاز {cfg['count']} عدد", "lm_noop", "primary")],
            arrows("lm_c"),
            [button(f"• بر مبنای زمان {period}", "lm_noop", "primary")],
            [button("d", "lm_u_d"), button("h", "lm_u_h"), button("m", "lm_u_m"), button("↻", "lm_u_reset")],
            [button(f"حالت لیمیت : {LM_MODES[cfg['mode']]}", "lm_mode", "primary")],
            [button(f"• ارسال گزارش در گروه: {report}", "lm_noop", "primary")],
            arrows("lm_r"),
        ]
    else:
        text = "• در این بخش شما قادر هستید\nبرای کاربران محدودیت ارسال پیام تعیین کنید!"
    rows.append([button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows))


async def limit_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    action, cfg = query.data[len("lm_"):], limit_config(chat_id)
    toast = None
    if action == "noop":
        await safe_answer(query)
        return
    if action == "toggle":
        adv_set(chat_id, "count", str(cfg["count"]), "lmcfg")
        adv_set(chat_id, "limit", None if cfg["on"] else str(cfg["count"]))
        adv_set(chat_id, "since", str(time.time()), "lmcfg")  # شمارش از نو
        toast = "• غیرفعال شد!" if cfg["on"] else "• فعال شد!"
    elif action.startswith("c_"):
        count = min(1000, max(1, cfg["count"] + int(action[2:])))
        adv_set(chat_id, "count", str(count), "lmcfg")
        if cfg["on"]:
            adv_set(chat_id, "limit", str(count))
    elif action.startswith("u_"):
        unit = action[2:]
        if unit == "reset":
            unit, amount = "h", 1
        elif unit == cfg["unit"]:  # هر بار زدن همان واحد، یکی اضافه می‌کند
            amount = cfg["amount"] % LM_UNITS[unit][2] + 1
        else:
            amount = 1
        adv_set(chat_id, "unit", unit, "lmcfg")
        adv_set(chat_id, "amount", str(amount), "lmcfg")
    elif action == "mode":
        keys = list(LM_MODES)
        adv_set(chat_id, "mode", keys[(keys.index(cfg["mode"]) + 1) % len(keys)], "lmcfg")
    elif action.startswith("r_"):
        adv_set(chat_id, "report", str(min(60, max(0, cfg["report"] + int(action[2:])))), "lmcfg")
    await safe_answer(query, toast)
    try:
        await show_limit_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def limit_enforce(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """True یعنی سقف پیام کاربر پر شده و پیام حذف شد."""
    message, user = update.message, update.effective_user
    chat_id = update.effective_chat.id
    cfg = limit_config(chat_id)
    if not cfg["on"] or str(user.id) in adv_settings_of(chat_id, "vip"):
        return False
    media = any((message.photo, message.video, message.animation, message.document,
                 message.audio, message.voice, message.video_note, message.sticker))
    if (cfg["mode"] == "text" and not message.text) or (cfg["mode"] == "media" and not media):
        return False
    now = time.time()
    start, count, album = (adv_get(chat_id, "lmuse", str(user.id)) or "0:0:").split(":", 2)
    start, count = float(start), int(count)
    if start < cfg["since"] or now - start >= cfg["window"]:
        start, count, album = now, 0, ""
    group = str(getattr(message, "media_group_id", None) or "")
    if not group or group != album:  # آلبوم یک پیام حساب می‌شود
        count += 1
    adv_set(chat_id, str(user.id), f"{start}:{count}:{group}", "lmuse")
    if count <= cfg["count"]:
        return False
    await message.delete()
    key = f"limit_notice_{user.id}"
    if cfg["report"] and context.chat_data.get(key) != start:  # در هر بازه یک گزارش
        context.chat_data[key] = start
        left = int((start + cfg["window"] - now) // 60) + 1
        sent = await context.bot.send_message(
            chat_id, f"♻️ {get_user_mention(user)} سقف {cfg['count']} پیام پر شد. "
                     f"حدود {left} دقیقه‌ی دیگر می‌توانید پیام بدهید.", parse_mode=ParseMode.HTML)
        context.job_queue.run_once(delete_later_job, cfg["report"] * 60, data=(chat_id, sent.message_id))
    return True


# ==================== اختیارات گروه ====================
GP_ITEMS = [
    ("can_send_messages", "ارسال پیام"), ("can_send_photos", "ارسال عکس"), ("can_send_videos", "ارسال ویدیو"),
    ("can_send_video_notes", "ارسال ویدیو سلفی"), ("can_send_audios", "ارسال آهنگ"),
    ("can_send_voice_notes", "ارسال ویس"), ("can_send_documents", "ارسال فایل"),
    ("can_send_other_messages", "ارسال استیکر و گیف"), ("can_send_polls", "ارسال نظرسنجی"),
    ("can_add_web_page_previews", "پیش نمایش لینک‌ها"), ("can_react_to_messages", "ری‌اکشن به پیام"),
    ("can_edit_tag", "ویرایش تگ شخصی"), ("can_change_info", "تغییر اطلاعات گروه"),
    ("can_invite_users", "دعوت کاربران"), ("can_pin_messages", "سنجاق کردن پیام"),
]


async def gp_read(context: ContextTypes.DEFAULT_TYPE, chat_id: int) -> Dict[str, bool]:
    permissions = (await context.bot.get_chat(chat_id)).permissions
    data = permissions.to_dict() if permissions else {}
    # ری‌اکشن اگر گزارش نشود، باز است
    return {key: bool(data.get(key, key == "can_react_to_messages")) for key, _ in GP_ITEMS}


async def show_gp_page(query, values: Dict[str, bool]) -> None:
    rows = [[InlineKeyboardButton(f"{title} : {'باز است' if values[key] else 'بسته است'}",
                                  callback_data=f"gp_{key}")] for key, title in GP_ITEMS]
    rows.append([InlineKeyboardButton("بازگشت ◄", callback_data="settings_advanced",
                                      api_kwargs={"style": "danger"})])
    await query.edit_message_text("تنظیمات پیشرفته بخش مجوزهای گروه", reply_markup=InlineKeyboardMarkup(rows))


async def gp_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    try:
        member = await context.bot.get_chat_member(chat_id, user_id)
        if not is_bot_owner(user_id) and member.status != ChatMemberStatus.OWNER \
                and not getattr(member, "can_restrict_members", False):
            await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
            return
        values = await gp_read(context, chat_id)
    except TelegramError as e:
        logger.warning("Could not read permissions of %s: %s", chat_id, e)
        await safe_answer(query, "خواندن مجوزهای گروه انجام نشد.", show_alert=True)
        return

    key, toast, alert = query.data[len("gp_"):], None, False
    if key in values:
        wanted = not values[key]
        try:
            await context.bot.set_chat_permissions(
                chat_id, ChatPermissions(api_kwargs={**values, key: wanted}),
                use_independent_chat_permissions=True)
            values = await gp_read(context, chat_id)
            if values[key] == wanted:
                toast = "• باز شد!" if wanted else "• بسته شد!"
            else:
                toast, alert = "این گزینه اعمال نشد؛ شاید وایب آن را پشتیبانی نمی‌کند.", True
        except TelegramError as e:
            logger.warning("Could not set permissions of %s: %s", chat_id, e)
            toast, alert = "انجام نشد؛ ربات باید ادمین با دسترسی محدود کردن اعضا باشد.", True
    await safe_answer(query, toast, show_alert=alert)
    try:
        await show_gp_page(query, values)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# ==================== قفل خودکار ====================
AL_PAGE_TEXT = (
    "• در این بخش شما قادر هستید\n\n"
    "⋆ زمان و حالت قفل خودکار را تنظیم نمایید\n"
    "⋆ گروه هر روز در ساعت تنظیمی قفل می‌شود"
)
AL_TEXTS_PAGE = (
    "• در این بخش شما می‌توانید\n\n"
    "⋆ برای هر یک از زمانهای قفل خودکار\n"
    "⋆ پیام دلخواه خود را تنظیم نمایید"
)
# کد: (عنوان دکمه‌ی انتخاب، نام در فهرست، حالت در پیام تأیید، توضیح تأیید)
AL_TYPES = {
    "d": ("• قفل گروه: حالت حذف پیام", "قفل همه", "حذف پیام", "تمامی پیام های ارسالی کاربران"),
    "s": ("• قفل گروه: حالت خاموشی مطلق", "خاموشی مطلق", "خاموشی مطلق", "امکان ارسال پیام کاربران"),
    "t": ("• قفل متن: حالت حذف چت", "قفل متن", "حذف چت", "پیام های متنی کاربران"),
    "m": ("• قفل رسانه: حالت حذف رسانه", "قفل رسانه", "حذف رسانه", "رسانه های ارسالی کاربران"),
}
AL_MESSAGES = {
    "pre": "⏳ تا ۳ دقیقه‌ی دیگر قفل خودکار شروع می‌شود.",
    "start": "🔐 قفل خودکار فعال شد ({start} تا {end}).",
    "end": "🔓 قفل خودکار به پایان رسید.",
}
AL_MAX = 5


def al_locks(chat_id: int) -> Dict[str, Dict[str, Any]]:
    return {key: json.loads(value) for key, value in adv_settings_of(chat_id, "allock").items()}


def al_on(chat_id: int) -> bool:
    return adv_get(chat_id, "alcfg", "on") == "1"


def al_now() -> datetime:
    return utcnow() + timedelta(hours=3, minutes=30)


def al_minutes(value: str) -> int:
    hour, minute = value.split(":")
    return int(hour) * 60 + int(minute)


def al_in_window(lock: Dict[str, Any], now: datetime) -> bool:
    start, end, current = al_minutes(lock["start"]), al_minutes(lock["end"]), now.hour * 60 + now.minute
    return start <= current < end if start < end else current >= start or current < end


def al_active(chat_id: int) -> Dict[str, Dict[str, Any]]:
    if not al_on(chat_id):
        return {}
    now = al_now()
    return {key: lock for key, lock in al_locks(chat_id).items() if al_in_window(lock, now)}


def al_button(title: str, data: str, style: Optional[str] = None) -> InlineKeyboardButton:
    return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)


async def show_al_page(query, chat_id: int) -> None:
    on = al_on(chat_id)
    rows = [[al_button(f"• قفل خودکار گروه : {'✅' if on else '✘'}", "al_toggle")]]
    if on:
        locks = al_locks(chat_id)
        for key, lock in sorted(locks.items(), key=lambda item: item[1]["start"]):
            rows.append([al_button(
                f"🔐 {AL_TYPES[lock['type']][1]} ››  {lock['start']} - الی - {lock['end']}", f"al_view_{key}")])
        if locks:
            rows.append([al_button("🏷 تنظیم متن قفل خودکار", "al_texts")])
        rows.append([al_button("✚ افزودن قفل خودکار جدید", "al_new")])
    rows.append([al_button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(AL_PAGE_TEXT, reply_markup=InlineKeyboardMarkup(rows))


async def show_al_clock(query, parts: List[str]) -> None:
    """parts = [نوع، ساعت شروع، دقیقه شروع، ساعت پایان] تا همین مرحله."""
    step = len(parts)  # 1: ساعت شروع، 2: دقیقه شروع، 3: ساعت پایان، 4: دقیقه پایان
    hour_step = step in (1, 3)
    start = "--:--" if step == 1 else f"{int(parts[1]):02d}:" + ("--" if step == 2 else f"{int(parts[2]):02d}")
    end = "--:--" if step < 4 else f"{int(parts[3]):02d}:--"
    text = (f"• <b>{'ساعت' if hour_step else 'دقیقه'}</b> {'شروع' if step < 3 else 'پایان'} "
            f"قفل خودکار را انتخاب نمایید\n\nشروع قفل <b>{start}</b> و پایان قفل <b>{end}</b>")
    count, width = (24, 4) if hour_step else (60, 5)
    base = "al_c_" + "_".join(parts)
    buttons = [al_button(str(n), f"{base}_{n}") for n in range(count)]
    rows = [buttons[i:i + width] for i in range(0, count, width)]
    back = "al_new" if step == 1 else ("al_type_" + parts[0] if step == 2 else "al_c_" + "_".join(parts[:-1]))
    rows.append([al_button("بازگشت ◄", back, "danger")])
    await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows))


async def show_al_texts(query, chat_id: int, key: str) -> None:
    lock = al_locks(chat_id)[key]
    custom = lock.get("msgs", {})
    rows = []
    for which, title in (("pre", "پیام ۳ دقیقه مانده به قفل"),
                         ("start", f"پیام شروع قفل {lock['start']}"),
                         ("end", f"پیام پایان قفل {lock['end']}")):
        rows.append([al_button(f"{title} : {'دلخواه' if which in custom else 'پیش‌فرض'}", f"al_msg_{key}_{which}")])
    rows.append([al_button("بازگشت ◄", "al_open", "danger")])
    await query.edit_message_text(AL_TEXTS_PAGE, reply_markup=InlineKeyboardMarkup(rows))


async def al_announce(context: ContextTypes.DEFAULT_TYPE, chat_id: int, lock: Dict[str, Any], which: str) -> None:
    custom = lock.get("msgs", {}).get(which)
    try:
        if custom:
            try:
                await context.bot.copy_message(chat_id, chat_id, custom)
                return
            except TelegramError as e:  # پیام اصلی حذف شده است
                logger.warning("Auto lock custom message failed in %s: %s", chat_id, e)
        await context.bot.send_message(
            chat_id, AL_MESSAGES[which].format(start=lock.get("start", ""), end=lock.get("end", "")))
    except TelegramError as e:
        logger.warning("Auto lock announcement failed in %s: %s", chat_id, e)


async def al_sync(context: ContextTypes.DEFAULT_TYPE, chat_id: int) -> None:
    """وضعیت واقعی گروه را با زمان‌بندی یکی می‌کند."""
    active = al_active(chat_id)
    states = {key: json.loads(value) for key, value in adv_settings_of(chat_id, "alstate").items()}
    for key, lock in active.items():
        if key in states:
            continue
        state: Dict[str, Any] = {"lock": {k: lock[k] for k in ("type", "start", "end")}}
        if lock.get("msgs"):
            state["lock"]["msgs"] = lock["msgs"]
        await al_announce(context, chat_id, lock, "start")
        if lock["type"] == "s":
            previous = next((v["perms"] for v in states.values() if "perms" in v), None)
            try:
                if previous is None:
                    current = (await context.bot.get_chat(chat_id)).permissions
                    previous = (current or full_permissions()).to_dict()
                await context.bot.set_chat_permissions(chat_id, ChatPermissions(can_send_messages=False))
                state["perms"] = previous
            except TelegramError as e:  # حذف پیام‌ها همچنان کار می‌کند
                logger.warning("Auto lock could not silence %s: %s", chat_id, e)
        states[key] = state
        adv_set(chat_id, key, json.dumps(state, ensure_ascii=False), "alstate")
    for key in [k for k in states if k not in active]:
        state = states.pop(key)
        if "perms" in state and not any("perms" in other for other in states.values()):
            try:
                await context.bot.set_chat_permissions(chat_id, ChatPermissions(**state["perms"]))
            except TelegramError as e:
                logger.warning("Auto lock could not reopen %s: %s", chat_id, e)
                states[key] = state
                continue  # دور بعد دوباره تلاش می‌شود
        adv_set(chat_id, key, None, "alstate")
        await al_announce(context, chat_id, state["lock"], "end")


async def al_job(context: ContextTypes.DEFAULT_TYPE) -> None:
    session = get_session()
    try:
        chats = {row.group_id for row in
                 session.query(GroupData).filter(GroupData.kind.in_(["allock", "alstate"]))}
    finally:
        session.close()
    now = al_now()
    for chat_id in chats:
        try:
            if al_on(chat_id):
                for key, lock in al_locks(chat_id).items():
                    left = (al_minutes(lock["start"]) - (now.hour * 60 + now.minute)) % 1440
                    today = now.date().isoformat()
                    if 0 < left <= 3 and not al_in_window(lock, now) and adv_get(chat_id, "alpre", key) != today:
                        adv_set(chat_id, key, today, "alpre")
                        await al_announce(context, chat_id, lock, "pre")
            await al_sync(context, chat_id)
        except Exception as e:  # خطای یک گروه بقیه را متوقف نکند
            logger.warning("Auto lock job failed in %s: %s", chat_id, e)


async def al_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    action, _, rest = query.data[len("al_"):].partition("_")
    parts, locks = rest.split("_") if rest else [], al_locks(chat_id)
    context.chat_data.pop("al_wait", None)
    if parts and action in ("view", "del", "texts", "msg") and parts[0] not in locks:
        await safe_answer(query, "این قفل دیگر وجود ندارد.", show_alert=True)
        await show_al_page(query, chat_id)
        return

    if action == "c" and len(parts) == 5:  # آخرین مرحله: ذخیره
        kind, start_h, start_m, end_h, end_m = parts
        start, end = f"{int(start_h):02d}:{int(start_m):02d}", f"{int(end_h):02d}:{int(end_m):02d}"
        if start == end:
            await safe_answer(query, "زمان شروع و پایان نباید یکی باشد.", show_alert=True)
            return
        if len(locks) >= AL_MAX:
            await safe_answer(query, f"حداکثر {AL_MAX} قفل خودکار می‌توانید داشته باشید.", show_alert=True)
            return
        key = str(int(time.time() * 1000))
        adv_set(chat_id, key, json.dumps({"type": kind, "start": start, "end": end}), "allock")
        _, _, mode, what = AL_TYPES[kind]
        verb = "بسته خواهد شد" if kind == "s" else "حذف خواهند شد"
        note = (f"⊙ ثبت زمان قفل خودکار انجام شد !\n\n• شروع : {start}\n• پایان : {end}\n\n"
                f"• حالت : {mode}\n\n{what} در زمان فعال بودن قفل {verb} !")
        await safe_answer(query, note[:200], show_alert=True)
        await show_al_page(query, chat_id)
        await al_sync(context, chat_id)
        return

    if action == "msg":
        key, which = parts
        context.chat_data["al_wait"] = (query.from_user.id, key, which, time.monotonic() + 300)
        lock = locks[key]
        moment = {"pre": f"قبل از شروع قفل در ساعت {lock['start']}",
                  "start": f"شروع قفل در ساعت {lock['start']}",
                  "end": f"پایان قفل در ساعت {lock['end']}"}[which]
        await safe_answer(query, f"🏷 لطفا متن، استیکر، گیف و یا هر نوع پست و پیامی که می‌خواهید به عنوان اعلان "
                                 f"{moment} نمایش داده شود را ارسال کنید."[:200], show_alert=True)
        return

    await safe_answer(query)
    if action == "toggle":
        adv_set(chat_id, "on", None if al_on(chat_id) else "1", "alcfg")
        await show_al_page(query, chat_id)
        await al_sync(context, chat_id)
    elif action == "new":
        rows = [[al_button(value[0], f"al_type_{kind}")] for kind, value in AL_TYPES.items()]
        rows.append([al_button("بازگشت ◄", "al_open", "danger")])
        await query.edit_message_text("• لطفا نوع قفل خودکار را انتخاب کنید !",
                                      reply_markup=InlineKeyboardMarkup(rows))
    elif action == "type":
        await show_al_clock(query, parts)
    elif action == "c":
        await show_al_clock(query, parts)
    elif action == "view":
        lock = locks[parts[0]]
        await query.edit_message_text(
            f"• {AL_TYPES[lock['type']][1]}\nشروع : {lock['start']}\nپایان : {lock['end']}",
            reply_markup=InlineKeyboardMarkup([
                [al_button("🗑 حذف این قفل", f"al_del_{parts[0]}", "danger")],
                [al_button("بازگشت ◄", "al_open")]]))
    elif action == "del":
        adv_set(chat_id, parts[0], None, "allock")
        await show_al_page(query, chat_id)
        await al_sync(context, chat_id)
    elif action == "texts":
        if parts:
            await show_al_texts(query, chat_id, parts[0])
        elif len(locks) == 1:
            await show_al_texts(query, chat_id, next(iter(locks)))
        else:
            rows = [[al_button(f"{v['start']} - {v['end']}", f"al_texts_{k}")] for k, v in locks.items()]
            rows.append([al_button("بازگشت ◄", "al_open", "danger")])
            await query.edit_message_text("• متن کدام قفل را تنظیم می‌کنید؟",
                                          reply_markup=InlineKeyboardMarkup(rows))
    else:
        await show_al_page(query, chat_id)


async def al_on_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    message, user = update.message, update.effective_user
    chat_id = update.effective_chat.id
    if not message or not user or message.sender_chat:
        return False
    waiting = context.chat_data.get("al_wait")
    if waiting and waiting[0] == user.id:
        context.chat_data.pop("al_wait", None)
        _, key, which, expires = waiting
        locks = al_locks(chat_id)
        if time.monotonic() <= expires and key in locks:
            lock = locks[key]
            msgs = lock.setdefault("msgs", {})
            if normalize_fa(message.text or "").strip() == normalize_fa("پیش‌فرض"):
                msgs.pop(which, None)
                done = "✅ متن پیش‌فرض شد."
            else:
                msgs[which] = message.message_id
                done = "✅ اعلان ثبت شد. این پیام را حذف نکنید."
            adv_set(chat_id, key, json.dumps(lock, ensure_ascii=False), "allock")
            await message.reply_text(done)
            return True
    active = al_active(chat_id)
    if not active or user.is_bot:
        return False
    kinds = {lock["type"] for lock in active.values()}
    media = any((message.photo, message.video, message.animation, message.document,
                 message.audio, message.voice, message.video_note, message.sticker))
    if not (kinds & {"d", "s"} or ("t" in kinds and message.text) or ("m" in kinds and media)):
        return False
    if await is_user_admin_or_owner(chat_id, user.id, context) or str(user.id) in adv_settings_of(chat_id, "vip"):
        return False
    try:
        await message.delete()
    except TelegramError as e:
        logger.warning("Auto lock could not delete in %s: %s", chat_id, e)
    return True


# ==================== پیام رگباری ====================
REPEAT_PAGE_TEXT = (
    "• با فعال کردن این قابلیت\n\n"
    "⋆ می‌توانید تعداد پیام مکرر را تنظیم کنید\n"
    "⋆ کاربرانی که تعداد پیام بیشتر از حد مجاز ارسال کنند\n"
    "⋆ به صورت تنظیم شده مجازات می‌شوند\n"
    "⋆ واحد زمانی پیام مکرر ۳ ثانیه است"
)
REPEAT_WINDOW = 3
REPEAT_MODES = {"ban": "حالت پیام مکرر بن", "mute": "حالت پیام مکرر سکوت",
                "warn": "حالت پیام مکرر اخطار", "tmute": "حالت پیام مکرر سکوت موقت"}


def repeat_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "rpcfg")
    session = get_session()
    try:
        group = session.query(Group).filter_by(id=chat_id).first()
        on = bool(group and group.anti_flood_enabled)
    finally:
        session.close()
    return {"on": on, "mode": saved.get("mode", "mute"), "count": int(saved.get("count", 7)),
            "minutes": int(saved.get("minutes", 60))}


async def show_repeat_page(query, chat_id: int) -> None:
    cfg = repeat_config(chat_id)

    def button(title, data, style=None):
        return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)

    rows = [[button(f"قفل پیام مکرر {'✅' if cfg['on'] else '✘'}", "rp_toggle", "primary")]]
    if cfg["on"]:
        for mode, title in REPEAT_MODES.items():
            on = cfg["mode"] == mode
            rows.append([button(f"{title} ✓" if on else title, f"rp_mode_{mode}", "success" if on else None)])
        rows.append([button(f"تعداد پیام مکرر {cfg['count']}", "rp_noop", "primary")])
        rows.append([button("➖", "rp_c_-1"), button("➕", "rp_c_1")])
        if cfg["mode"] == "tmute":
            rows.append([button("➖", "rp_m_down"), button(f"مدت سکوت: {cfg['minutes']} دقیقه", "rp_noop"),
                         button("➕", "rp_m_up")])
    rows.append([button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(REPEAT_PAGE_TEXT, reply_markup=InlineKeyboardMarkup(rows))


async def repeat_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    session = get_session()
    try:  # رکورد گروه باید باشد تا روشن/خاموش ذخیره شود
        await get_or_create_group(session, chat_id, query.message.chat.title)
    finally:
        session.close()
    action, cfg = query.data[len("rp_"):], repeat_config(chat_id)
    toast = None
    if action == "noop":
        await safe_answer(query)
        return
    if action == "toggle":
        await welcome_save(chat_id, anti_flood_enabled=not cfg["on"])
        toast = "• غیرفعال شد!" if cfg["on"] else "• فعال شد!"
    elif action.startswith("mode_") and action[5:] in REPEAT_MODES:
        adv_set(chat_id, "mode", action[5:], "rpcfg")
    elif action.startswith("c_"):
        adv_set(chat_id, "count", str(min(20, max(2, cfg["count"] + int(action[2:])))), "rpcfg")
    elif action in ("m_up", "m_down"):
        if action == "m_up":
            minutes = next((m for m in WARN_MUTE_STEPS if m > cfg["minutes"]), WARN_MUTE_STEPS[-1])
        else:
            minutes = next((m for m in reversed(WARN_MUTE_STEPS) if m < cfg["minutes"]), WARN_MUTE_STEPS[0])
        adv_set(chat_id, "minutes", str(minutes), "rpcfg")
    await safe_answer(query, toast)
    try:
        await show_repeat_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def repeat_enforce(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """بیشتر از حد مجاز پیام در ۳ ثانیه: حذف و مجازات."""
    message, user = update.message, update.effective_user
    chat_id = update.effective_chat.id
    if not message or not user or user.is_bot or message.sender_chat:
        return False
    cfg = repeat_config(chat_id)
    if not cfg["on"]:
        return False
    if await is_user_admin_or_owner(chat_id, user.id, context) or str(user.id) in adv_settings_of(chat_id, "vip"):
        return False
    album = getattr(message, "media_group_id", None)
    if album:  # آلبوم یک پیام حساب می‌شود
        if context.chat_data.get(f"album_{user.id}") == album:
            return False
        context.chat_data[f"album_{user.id}"] = album
    state = register_flood_message(chat_id, user.id, cfg["count"], REPEAT_WINDOW)
    if not state:
        return False
    try:
        await message.delete()
    except TelegramError as e:
        logger.warning("Repeat lock could not delete in %s: %s", chat_id, e)
    if state == 2:  # ادامه‌ی همان رگبار: مجازات دوباره نمی‌خواهد
        return True

    mention, mode = get_user_mention(user), cfg["mode"]
    text = f"🔏 {mention} به دلیل ارسال پیام مکرر "
    session = get_session()
    try:
        await get_or_create_user(session, user.to_dict())
        group_user = await get_or_create_group_user(session, chat_id, user.id)
        if mode == "warn":
            group_user.warns += 1
            session.commit()
            text += f"اخطار گرفت ({group_user.warns} از {warn_config(chat_id)['limit']})."
            note = await warn_penalty(context, session, chat_id, group_user, mention)
            text += f"\n{note}" if note else ""
        elif mode == "ban":
            await context.bot.ban_chat_member(chat_id, user.id)
            text += "از گروه مسدود شد."
        else:
            until = utcnow() + timedelta(minutes=cfg["minutes"]) if mode == "tmute" else None
            await context.bot.restrict_chat_member(
                chat_id, user.id, permissions=ChatPermissions(can_send_messages=False), until_date=until)
            group_user.is_muted = True
            group_user.mute_until = until
            session.commit()
            text += f"{cfg['minutes']} دقیقه ساکت شد." if until else "ساکت شد."
    except TelegramError as e:
        logger.warning("Repeat punishment failed in %s: %s", chat_id, e)
        text = f"🔏 {mention} پیام مکرر فرستاد؛ ❌ مجازات اجرا نشد. دسترسی ادمین ربات را بررسی کنید."
    finally:
        session.close()
    try:
        sent = await send_premium(lambda t, **kw: context.bot.send_message(chat_id, t, **kw), text)
        context.job_queue.run_once(delete_later_job, 60, data=(chat_id, sent.message_id))
    except TelegramError as e:
        logger.warning("Repeat report failed in %s: %s", chat_id, e)
    return True


# ==================== ضد تبچی ====================
TABCHI_PAGE_TEXT = (
    "• در این بخش شما قادر هستید\n\n"
    "⋆ حالت مقابله با تبچی {<b>بن یا سکوت</b>}\n"
    "⋆ زمان مقابله {<b>بمحض ورود یا بعد از ارسال پیام</b>}\n"
    "⋆ و پیام شناسایی تبچی در ربات را تنظیم کنید"
)
TABCHI_LINE = "——┅┅ ✦ ┅┅——"
TABCHI_LINK_RE = re.compile(r"(https?://|www\.|vibegram\.chat/|t\.me/|telegram\.me/|(?<!\w)@\w{4,})", re.I)
TABCHI_AD_WORDS = ("تبلیغ", "عضو شو", "عضو شید", "جوین", "فالوور", "فالور", "ممبر", "فروش", "فیلترشکن",
                   "فیلتر شکن", "vpn", "کسب درآمد", "درآمد", "تبچی", "رایگان")


def tabchi_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "tbcfg")
    return {
        "tabchi": "tabchi" in adv_settings(chat_id),
        "ads": saved.get("ads") == "1",
        "bio": saved.get("bio") == "1",
        "mode": saved.get("mode", "mute"),
        "when": saved.get("when", "message"),
        "report": int(saved.get("report", 0)),
    }


def tabchi_reason(cfg: Dict[str, Any], name: str, bio: str, text: str, forwarded: bool, is_new: bool) -> str:
    """نام قفلی که کاربر را گرفته، یا رشته‌ی خالی."""
    def has_ad(value: str) -> bool:
        return any(word in value.lower() for word in TABCHI_AD_WORDS)

    linked = bool(TABCHI_LINK_RE.search(text))
    if cfg["bio"] and TABCHI_LINK_RE.search(bio):
        return "لینک در بیو"
    if cfg["ads"] and (((linked or forwarded) and has_ad(text)) or (TABCHI_LINK_RE.search(bio) and has_ad(bio))):
        return "تبلیغ‌گر"
    if cfg["tabchi"] and (TABCHI_LINK_RE.search(name) or (is_new and (linked or forwarded))
                          or (TABCHI_LINK_RE.search(bio) and has_ad(bio))):
        return "تبچی"
    return ""


async def tabchi_bio(context: ContextTypes.DEFAULT_TYPE, user_id: int) -> str:
    cache = context.chat_data.setdefault("bios", {})
    saved = cache.get(user_id)
    if saved and saved[0] > time.monotonic():
        return saved[1]
    try:
        bio = (await context.bot.get_chat(user_id)).bio or ""
    except TelegramError as e:
        logger.info("Bio of %s is not available: %s", user_id, e)
        bio = ""
    cache[user_id] = (time.monotonic() + 600, bio)
    return bio


async def tabchi_punish(context: ContextTypes.DEFAULT_TYPE, chat_id: int, user: Any,
                        cfg: Dict[str, Any], reason: str) -> bool:
    try:
        if cfg["mode"] == "ban":
            await context.bot.ban_chat_member(chat_id, user.id)
            done = "از گروه اخراج شد."
        else:
            await context.bot.restrict_chat_member(
                chat_id, user.id, permissions=ChatPermissions(can_send_messages=False))
            done = "سکوت شد."
    except TelegramError as e:
        logger.warning("Anti-tabchi could not punish %s in %s: %s", user.id, chat_id, e)
        return False
    if cfg["report"]:
        try:
            sent = await context.bot.send_message(
                chat_id, f"📚 {get_user_mention(user)} ({reason}) شناسایی و {done}", parse_mode=ParseMode.HTML)
            context.job_queue.run_once(delete_later_job, cfg["report"], data=(chat_id, sent.message_id))
        except TelegramError as e:
            logger.warning("Anti-tabchi report failed in %s: %s", chat_id, e)
    return True


def tabchi_is_vip(chat_id: int, user_id: int) -> bool:
    return str(user_id) in adv_settings_of(chat_id, "vip")


async def tabchi_on_message(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    message, user = update.message, update.effective_user
    chat_id = update.effective_chat.id
    if not message or not user or user.is_bot or message.sender_chat:
        return False
    cfg = tabchi_config(chat_id)
    if not (cfg["tabchi"] or cfg["ads"] or cfg["bio"]):
        return False
    if await is_user_admin_or_owner(chat_id, user.id, context) or tabchi_is_vip(chat_id, user.id):
        return False
    text = message.text or message.caption or ""
    text += " " + " ".join(e.url for e in (message.entities or message.caption_entities or ()) if e.url)
    joined = adv_get(chat_id, "joined", str(user.id))
    is_new = bool(joined) and utcnow() - datetime.fromisoformat(joined) < timedelta(minutes=10)
    reason = tabchi_reason(cfg, user.full_name, await tabchi_bio(context, user.id), text,
                           bool(getattr(message, "forward_origin", None)), is_new)
    if not reason:
        return False
    try:
        await message.delete()
    except TelegramError as e:
        logger.warning("Anti-tabchi could not delete in %s: %s", chat_id, e)
    await tabchi_punish(context, chat_id, user, cfg, reason)
    return True


async def tabchi_on_join(update: Update, context: ContextTypes.DEFAULT_TYPE, by_admin: bool) -> None:
    chat_id = update.effective_chat.id
    cfg = tabchi_config(chat_id)
    active = cfg["tabchi"] or cfg["ads"] or cfg["bio"]
    for member in update.message.new_chat_members or ():
        if member.is_bot:
            continue
        adv_set(chat_id, str(member.id), None, "tbmarked")
        if not active:
            continue
        adv_set(chat_id, str(member.id), utcnow().isoformat(), "joined")
        if cfg["when"] != "join" or by_admin or tabchi_is_vip(chat_id, member.id):
            continue
        reason = tabchi_reason(cfg, member.full_name, await tabchi_bio(context, member.id), "", False, True)
        if reason and await tabchi_punish(context, chat_id, member, cfg, reason):
            adv_set(chat_id, str(member.id), "1", "tbmarked")  # کپچا نباید سکوتش را باز کند


def tabchi_duration(seconds: int) -> str:
    if not seconds:
        return "غیرفعال"
    minutes, rest = divmod(seconds, 60)
    parts = ([f"{minutes} دقیقه"] if minutes else []) + ([f"{rest} ثانیه"] if rest else [])
    return " و ".join(parts)


async def show_tabchi_page(query, chat_id: int) -> None:
    cfg = tabchi_config(chat_id)

    def button(title, data, style=None):
        return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)

    rows = []
    for key, title in (("tabchi", "قفل تبچی"), ("ads", "قفل تبلیغ گر"), ("bio", "قفل لینک در بیو")):
        rows.append([button(f"{title} ✓" if cfg[key] else title, f"tb_{key}", "success" if cfg[key] else None)])
    rows += [
        [button(f"حالت مقابله : {'بن' if cfg['mode'] == 'ban' else 'سکوت'}", "tb_mode", "primary")],
        [button(f"زمان مقابله : {'بمحض ورود' if cfg['when'] == 'join' else 'بعد از ارسال پیام'}",
                "tb_when", "primary")],
        [button(f"ارسال پیام شناسایی : {tabchi_duration(cfg['report'])}", "tb_report", "primary")],
    ]
    if cfg["report"]:
        rows.append([button("«", "tb_s_-60"), button("‹", "tb_s_-10"), button("›", "tb_s_10"), button("»", "tb_s_60")])
    rows.append([button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(TABCHI_PAGE_TEXT, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows))


async def tabchi_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    action, cfg = query.data[len("tb_"):], tabchi_config(chat_id)
    toast, alert = None, False
    if action == "tabchi":
        adv_set(chat_id, "tabchi", None if cfg["tabchi"] else "1")
        toast = "• غیرفعال شد!" if cfg["tabchi"] else "• فعال شد!"
    elif action in ("ads", "bio"):
        adv_set(chat_id, action, None if cfg[action] else "1", "tbcfg")
        toast = "• غیرفعال شد!" if cfg[action] else "• فعال شد!"
    elif action == "mode":
        mode = "mute" if cfg["mode"] == "ban" else "ban"
        adv_set(chat_id, "mode", mode, "tbcfg")
        word = "اخراج" if mode == "ban" else "سکوت"
        toast = f"• حالت مقابله {word}!\n{TABCHI_LINE}\n🏷 تبچی های وارد شده به گروه {word} می‌شوند"
        alert = True
    elif action == "when":
        adv_set(chat_id, "when", "message" if cfg["when"] == "join" else "join", "tbcfg")
    elif action == "report":
        adv_set(chat_id, "report", "0" if cfg["report"] else "150", "tbcfg")
        if cfg["report"]:
            toast = "• سیستم گزارش دهی غیرفعال شد"
        else:
            toast = (f"• سیستم گزارش دهی فعال شد\n{TABCHI_LINE}\n"
                     "🏷 از این پس بعد از شناسایی تبچی ربات پیامی مبنی بر مجازات تبچی را در گروه ارسال میکند.\n"
                     "گروههای شلوغ از فعال سازی این قابلیت خودداری کنند")
            alert = True
    elif action.startswith("s_") and cfg["report"]:
        adv_set(chat_id, "report", str(min(600, max(10, cfg["report"] + int(action[2:])))), "tbcfg")
    await safe_answer(query, toast[:200] if toast else None, show_alert=alert)
    try:
        await show_tabchi_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# ==================== قفل سختگیرانه ====================
STRICT_PAGE_TEXT = "• در این بخش شما قادر هستید\nبرای ارسال انواع پیام مجازات تعیین کنید!"
STRICT_ROWS = [["link", "forward"], ["username", "gif"], ["videonote", "sticker"], ["animsticker"],
               ["voice", "swear"], ["audio", "english"], ["photo", "document"]]
STRICT_NAMES = {
    "link": "لینک", "forward": "فوروارد", "username": "آیدی", "gif": "گیف", "videonote": "فیلم سلفی",
    "sticker": "استیکر", "animsticker": "استیکر متحرک", "voice": "ویس", "swear": "فحش",
    "audio": "اهنگ", "english": "انگلیسی", "photo": "عکس", "document": "فایل",
}
STRICT_MODES = {"warn": "اخطار", "mute": "سکوت", "kick": "اخراج", "ban": "مسدود"}


def strict_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "stcfg")
    return {
        "on": "strict" in adv_settings(chat_id),
        "types": set(saved.get("types", "link").split(",")) - {""},
        "mode": saved.get("mode", "warn"),
        "count": int(saved.get("count", 5)),
        "minutes": int(saved.get("minutes", 5)),
        "report": int(saved.get("report", 10)),
    }


async def show_strict_page(query, chat_id: int) -> None:
    cfg = strict_config(chat_id)

    def button(title, data, style=None):
        return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)

    rows = [[button(f"قفل سختگیرانه {'✅' if cfg['on'] else '✘'}", "st_toggle", "primary")]]
    if cfg["on"]:
        for keys in STRICT_ROWS:
            rows.append([button(f"{STRICT_NAMES[k]} ✓" if k in cfg["types"] else STRICT_NAMES[k],
                                f"st_t_{k}", "success" if k in cfg["types"] else None) for k in keys])
        rows.append([button(f"حالت مجازات : {STRICT_MODES[cfg['mode']]}", "st_mode", "primary")])
        if cfg["mode"] in ("warn", "mute"):  # تعداد اخطار یا دقیقه‌ی سکوت
            number = cfg["count"] if cfg["mode"] == "warn" else cfg["minutes"]
            rows.append([button("➖", "st_n_-1"), button(str(number), "st_noop"), button("➕", "st_n_1")])
        rows.append([button(f"زمان حذف پیام گزارش ربات : {cfg['report']} دقیقه", "st_noop", "primary")])
        rows.append([button("«", "st_r_-10"), button("‹", "st_r_-1"), button("›", "st_r_1"), button("»", "st_r_10")])
    rows.append([button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(STRICT_PAGE_TEXT, reply_markup=InlineKeyboardMarkup(rows))


async def strict_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    action, cfg = query.data[len("st_"):], strict_config(chat_id)
    toast = None
    if action == "noop":
        await safe_answer(query)
        return
    if action == "toggle":
        adv_set(chat_id, "strict", None if cfg["on"] else "1")
        toast = "• غیرفعال شد!" if cfg["on"] else "• فعال شد!"
    elif action.startswith("t_") and action[2:] in STRICT_NAMES:
        types = cfg["types"] ^ {action[2:]}
        adv_set(chat_id, "types", ",".join(sorted(types)) or ",", "stcfg")
    elif action == "mode":
        keys = list(STRICT_MODES)
        adv_set(chat_id, "mode", keys[(keys.index(cfg["mode"]) + 1) % len(keys)], "stcfg")
    elif action.startswith("n_"):
        key, top = ("count", 20) if cfg["mode"] == "warn" else ("minutes", 1440)
        adv_set(chat_id, key, str(min(top, max(1, cfg[key] + int(action[2:])))), "stcfg")
    elif action.startswith("r_"):
        adv_set(chat_id, "report", str(min(60, max(1, cfg["report"] + int(action[2:])))), "stcfg")
    await safe_answer(query, toast)
    try:
        await show_strict_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def strict_enforce(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """پیام نوع ممنوع را حذف و فرستنده را مجازات می‌کند."""
    message, user = update.effective_message, update.effective_user
    chat_id = update.effective_chat.id
    if not message or not user or user.is_bot or message.sender_chat:
        return False
    cfg = strict_config(chat_id)
    if not cfg["on"]:
        return False
    keys = message_lock_keys(message, bool(update.edited_message))
    if "hyperlink" in keys:
        keys.add("link")
    hit = [k for k in STRICT_NAMES if k in keys and k in cfg["types"]]
    if not hit or await is_user_admin_or_owner(chat_id, user.id, context):
        return False
    if adv_get(chat_id, "vip", str(user.id)) or str(user.id) in adv_settings_of(chat_id, "vip"):
        return False
    try:
        await message.delete()
    except TelegramError as e:
        logger.warning("Strict lock could not delete in %s: %s", chat_id, e)
        return False
    album = getattr(message, "media_group_id", None)
    if album:  # یک آلبوم فقط یک مجازات دارد
        if context.chat_data.get("strict_album") == album:
            return True
        context.chat_data["strict_album"] = album

    mention = get_user_mention(user)
    text = f"✂️ {mention} ارسال «{STRICT_NAMES[hit[0]]}» در این گروه مجاز نیست."
    try:
        if cfg["mode"] == "warn":
            session = get_session()
            try:
                await get_or_create_user(session, user.to_dict())
                group_user = await get_or_create_group_user(session, chat_id, user.id)
                group_user.warns += 1
                session.commit()
                text += f"\nاخطار {group_user.warns} از {cfg['count']}"
                note = await warn_penalty(context, session, chat_id, group_user, mention, limit=cfg["count"])
                text += f"\n{note}" if note else ""
            finally:
                session.close()
        elif cfg["mode"] == "mute":
            await context.bot.restrict_chat_member(
                chat_id, user.id, permissions=ChatPermissions(can_send_messages=False),
                until_date=utcnow() + timedelta(minutes=cfg["minutes"]))
            text += f"\n{cfg['minutes']} دقیقه ساکت شدید."
        else:
            await context.bot.ban_chat_member(chat_id, user.id)
            if cfg["mode"] == "kick":
                await context.bot.unban_chat_member(chat_id, user.id, only_if_banned=True)
            text += "\nاز گروه اخراج شد." if cfg["mode"] == "kick" else "\nاز گروه مسدود شد."
    except TelegramError as e:
        logger.warning("Strict punishment failed in %s: %s", chat_id, e)
        text += "\n❌ مجازات اجرا نشد؛ دسترسی ادمین ربات را بررسی کنید."
    try:
        sent = await send_premium(lambda t, **kw: context.bot.send_message(chat_id, t, **kw), text)
        context.job_queue.run_once(delete_later_job, cfg["report"] * 60, data=(chat_id, sent.message_id))
    except TelegramError as e:
        logger.warning("Strict report failed in %s: %s", chat_id, e)
    return True


# ==================== پیام خوش‌آمدگویی ====================
WELCOME_DEFAULT = (
    "{emoji} سلام {user} عزیز\n"
    "به گروه {group} خوش آمدی\n\n"
    "{clock} ساعت: ( {time} )\n"
    "{calendar} تاریخ: ( {date} )"
)
WELCOME_TARGETS = {"link": "عضویت با لینک", "all": "همه اعضا", "added": "اعضای اد شده"}
WELCOME_DELETE_STEPS = [0, 1, 5, 10, 30, 60]
WEEKDAYS_FA = ["دوشنبه", "سه‌شنبه", "چهارشنبه", "پنجشنبه", "جمعه", "شنبه", "یکشنبه"]
MONTHS_FA = ["فروردین", "اردیبهشت", "خرداد", "تیر", "مرداد", "شهریور",
             "مهر", "آبان", "آذر", "دی", "بهمن", "اسفند"]


def welcome_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "welcfg")
    return {"to": saved.get("to", "link"), "delete": int(saved.get("delete", 0)),
            "hidden": saved.get("mode") == "hidden"}


def welcome_render(template: Optional[str], title: str, user: Any, now: Optional[datetime] = None) -> str:
    local = (now or utcnow()) + timedelta(hours=3, minutes=30)
    day, month = jalali_day_month(local)
    year = local.year - (621 if local.month > 3 or (local.month == 3 and month == 1) else 622)
    digits = str.maketrans("0123456789", "۰۱۲۳۴۵۶۷۸۹")
    values = {
        "{emoji}": pe("3213468374049735417", "👋"),
        "{clock}": pe("4405277661601259417", "⏰"),
        "{calendar}": pe("4693155593985544993", "📅"),
        "{time}": f"{local:%H:%M}".translate(digits),
        "{date}": f"{WEEKDAYS_FA[local.weekday()]} {day:02d} {MONTHS_FA[month - 1]} {year}".translate(digits),
        "{group}": html.escape(title or "گروه"),
        "{user}": get_user_mention(user),  # آخر از همه تا نام کاربر دوباره جایگزین نشود
    }
    text = template or WELCOME_DEFAULT
    for key, value in values.items():
        text = text.replace(key, value)
    return text


def welcome_extras(chat_id: int) -> Tuple[str, str, List[List[str]]]:
    """(نوع رسانه، file_id، دکمه‌ها)"""
    saved = adv_settings_of(chat_id, "welcfg")
    kind, _, file_id = saved.get("media", "").partition(":")
    return kind, file_id, json.loads(saved.get("buttons") or "[]")


async def welcome_post(context: ContextTypes.DEFAULT_TYPE, target: int, group, user: Any, **extra) -> Any:
    """پیام خوش‌آمد کامل (متن، رسانه، دکمه‌ها) را به target می‌فرستد."""
    kind, file_id, buttons = welcome_extras(group.id)
    markup = InlineKeyboardMarkup(
        [[InlineKeyboardButton(name, url=url)] for name, url in buttons]) if buttons else None
    methods = {"photo": context.bot.send_photo, "video": context.bot.send_video,
               "animation": context.bot.send_animation}

    async def send(text, **kwargs):
        if kind in methods:
            return await methods[kind](target, file_id, caption=text, reply_markup=markup, **kwargs, **extra)
        return await context.bot.send_message(target, text, reply_markup=markup, **kwargs, **extra)

    try:
        return await send_premium(send, welcome_render(group.welcome_message, group.title, user))
    except BadRequest as e:  # متن، رسانه یا دکمه‌ی خراب: پیام ساده‌ی پیش‌فرض
        logger.warning("Custom welcome failed in %s: %s", group.id, e)
        return await send_premium(
            lambda t, **kw: context.bot.send_message(target, t, **kw, **extra),
            welcome_render(None, group.title, user))


async def send_welcome(context: ContextTypes.DEFAULT_TYPE, message: Any, group, member: Any) -> None:
    if not group.welcome_enabled or member.is_bot:
        return
    cfg = welcome_config(group.id)
    by_link = not message.from_user or message.from_user.id == member.id
    if (cfg["to"] == "link" and not by_link) or (cfg["to"] == "added" and by_link):
        return
    extra = {"api_kwargs": {"ephemeral_message_parameters": {"receiver_user_id": member.id}}} if cfg["hidden"] else {}

    try:
        sent = await welcome_post(context, group.id, group, member, **extra)
    except TelegramError as e:
        logger.warning("Welcome failed in %s: %s", group.id, e)
        return
    if not cfg["delete"] or not sent:
        return
    ephemeral_id = (getattr(sent, "api_kwargs", None) or {}).get("ephemeral_message_id") \
        or getattr(sent, "ephemeral_message_id", None)
    if ephemeral_id:
        context.job_queue.run_once(fa_delete_hidden_job, cfg["delete"] * 60, data=(group.id, member.id, ephemeral_id))
    else:
        context.job_queue.run_once(delete_later_job, cfg["delete"] * 60, data=(group.id, sent.message_id))


async def welcome_group(chat_id: int, title: str = "") -> Any:
    session = get_session()
    try:
        group = await get_or_create_group(session, chat_id, title)
        return SimpleNamespace(id=group.id, title=group.title, welcome_enabled=group.welcome_enabled,
                               welcome_message=group.welcome_message)
    finally:
        session.close()


async def welcome_save(chat_id: int, **values) -> None:
    session = get_session()
    try:
        await update_group_settings(session, chat_id, **values)
    finally:
        session.close()


async def welcome_can_edit(context: ContextTypes.DEFAULT_TYPE, chat_id: int, user_id: int) -> bool:
    try:
        member = await context.bot.get_chat_member(chat_id, user_id)
    except TelegramError:
        return False
    return is_bot_owner(user_id) or member.status == ChatMemberStatus.OWNER \
        or bool(getattr(member, "can_change_info", False))


async def show_welcome_page(query, context: ContextTypes.DEFAULT_TYPE) -> None:
    chat = query.message.chat
    group, cfg = await welcome_group(chat.id, chat.title), welcome_config(chat.id)

    def button(title, style=None, data=None, url=None):
        return [InlineKeyboardButton(title, callback_data=data, url=url,
                                     api_kwargs={"style": style} if style else None)]

    delete = f"{cfg['delete']} دقیقه" if cfg["delete"] else "غیرفعال"
    rows = [
        button(f"خوش آمدگویی {'✅' if group.welcome_enabled else '✘'}", "primary", "wl_toggle"),
        button("تنظیم پیام خوش آمدگویی 🖌", "success",
               url=f"https://vibegram.chat/{context.bot.username}?start=w{abs(chat.id)}"),
        button(f"خوش‌آمدگویی به : {WELCOME_TARGETS[cfg['to']]}", data="wl_to"),
        button("مشاهده پیام خوش آمد", data="wl_view"),
        button(f"حذف خودکار خوش‌آمد {delete}", data="wl_delete"),
        button(f"حالت پیام ربات : {'مخفی' if cfg['hidden'] else 'عمومی'}", data="wl_mode"),
        button("بازگشت ◄", "danger", "settings_advanced"),
    ]
    markup = InlineKeyboardMarkup(rows)
    head = "متن خوش آمدگویی فعلی ↲\n\n"
    try:
        await send_premium(query.edit_message_text,
                           head + welcome_render(group.welcome_message, group.title, query.from_user),
                           reply_markup=markup)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            await send_premium(query.edit_message_text,
                               head + welcome_render(None, group.title, query.from_user), reply_markup=markup)


async def welcome_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    if not await welcome_can_edit(context, chat_id, user_id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    group, cfg = await welcome_group(chat_id, query.message.chat.title), welcome_config(chat_id)
    action, toast, alert = query.data[len("wl_"):], None, False
    if action == "toggle":
        await welcome_save(chat_id, welcome_enabled=not group.welcome_enabled)
        toast = "• غیرفعال شد!" if group.welcome_enabled else "• فعال شد!"
    elif action == "to":
        keys = list(WELCOME_TARGETS)
        adv_set(chat_id, "to", keys[(keys.index(cfg["to"]) + 1) % len(keys)], "welcfg")
    elif action == "delete":
        steps = WELCOME_DELETE_STEPS
        adv_set(chat_id, "delete", str(next((v for v in steps if v > cfg["delete"]), 0)), "welcfg")
    elif action == "mode":
        adv_set(chat_id, "mode", None if cfg["hidden"] else "hidden", "welcfg")
        if cfg["hidden"]:
            toast = "حالت پیام ربات : عمومی"
        else:
            toast, alert = ("در حالت مخفی، فقط کاربری که پیام برای او ارسال شده آن را می‌بیند "
                            "و گروه شلوغ نمی‌شود."), True
    elif action == "view":
        await safe_answer(query)
        await welcome_post(context, chat_id, group, query.from_user)
        return
    await safe_answer(query, toast, show_alert=alert)
    await show_welcome_page(query, context)


WL_TEXT, WL_MEDIA = "📝 تنظیم متن خوش آمد", "🎭 افزودن رسانه"
WL_BUTTON, WL_END = "🔘 افزودن دکمه شیشه ای", "💾 پایان دادن"
WL_RESET, WL_VIEW, WL_HELP = "🧹 ریست", "👁 مشاهده", "📒 راهنما"


def welcome_keyboard() -> ReplyKeyboardMarkup:
    return ReplyKeyboardMarkup(
        [[WL_TEXT, WL_MEDIA], [WL_END, WL_BUTTON], [WL_HELP, WL_VIEW, WL_RESET]], resize_keyboard=True)


def welcome_url(raw: str) -> str:
    """لینک دکمه؛ رشته‌ی خالی یعنی نامعتبر."""
    url = raw.strip()
    if url.startswith("@"):
        url = f"https://vibegram.chat/{url[1:]}"
    elif not re.match(r"^https?://", url, re.I):
        url = f"https://{url}"
    return url if re.match(r"^https?://[^\s/]+\.[^\s/]+(/\S*)?$", url, re.I) else ""


async def welcome_start_edit(update: Update, context: ContextTypes.DEFAULT_TYPE, group_id: int) -> None:
    """دکمه‌ی «تنظیم پیام» کاربر را به پنل خوش‌آمد در پی‌وی می‌آورد."""
    if not await welcome_can_edit(context, group_id, update.effective_user.id):
        await update.message.reply_text("شما اجازه‌ی تغییر خوش‌آمدگویی این گروه را ندارید.")
        return
    context.user_data["wl"] = {"group": group_id, "step": None}
    await update.message.reply_text("• گزینه‌ی مورد نظر خود را انتخاب کنید.", reply_markup=welcome_keyboard())


async def welcome_editor_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    message, state = update.message, context.user_data.get("wl")
    if not message:
        return
    text = (message.text or "").strip()
    if not state:
        if text == WL_END:  # کیبورد مانده از اجرای قبلی
            await message.reply_text("پنل بسته شد.", reply_markup=ReplyKeyboardRemove())
            raise ApplicationHandlerStop
        return
    group_id = state["group"]
    if not await welcome_can_edit(context, group_id, update.effective_user.id):
        context.user_data.pop("wl", None)
        await message.reply_text("دسترسی شما برداشته شده است.", reply_markup=ReplyKeyboardRemove())
        raise ApplicationHandlerStop
    group = await welcome_group(group_id)
    kind, _, buttons = welcome_extras(group_id)

    async def preview() -> None:
        await welcome_post(context, message.chat.id, await welcome_group(group_id), update.effective_user)

    menu = {WL_TEXT: "text", WL_MEDIA: "media", WL_BUTTON: "name"}
    if text in menu:
        state["step"] = menu[text]
        prompts = {
            "text": "📝 متن خوش آمد را ارسال کنید.\n\n{user} نام عضو\n{group} نام گروه\n{time} ساعت\n{date} تاریخ",
            "media": "🎭 عکس، فیلم یا گیف خوش آمد را ارسال کنید.",
            "name": "📝 گام اول:\nاسم دکمه را وارد کنید",
        }
        if text == WL_BUTTON and len(buttons) >= 10:
            state["step"] = None
            await message.reply_text("حداکثر ۱۰ دکمه؛ برای حذف از «ریست» استفاده کنید.")
        else:
            await message.reply_text(prompts[state["step"]])
    elif text == WL_END:
        context.user_data.pop("wl", None)
        await message.reply_text("✅ تنظیمات خوش آمد ذخیره شد.", reply_markup=ReplyKeyboardRemove())
    elif text == WL_RESET:
        state["step"] = None
        await welcome_save(group_id, welcome_message=None)
        adv_set(group_id, "media", None, "welcfg")
        adv_set(group_id, "buttons", None, "welcfg")
        await message.reply_text("🧹 متن، رسانه و دکمه‌ها به حالت پیش‌فرض برگشت.")
    elif text == WL_VIEW:
        state["step"] = None
        await preview()
    elif text == WL_HELP:
        state["step"] = None
        await message.reply_text(
            "📒 راهنما\n\nمتن: پیام خوش آمد را عوض می‌کند.\nرسانه: عکس، فیلم یا گیف اضافه می‌کند.\n"
            "دکمه شیشه‌ای: اول اسم و بعد لینک را می‌فرستید.\nریست: همه چیز پیش‌فرض می‌شود.\nپایان: بستن پنل.")
    elif state["step"] == "text" and text:
        if len(message.text) > (900 if kind else 1500):
            await message.reply_text("متن طولانی است؛ کوتاه‌تر بفرستید (با رسانه حداکثر ۹۰۰ کاراکتر).")
        else:
            state["step"] = None
            await welcome_save(group_id, welcome_message=message.text_html, welcome_enabled=True)
            await message.reply_text("✅ متن ذخیره شد. پیام خوش آمد به شکل زیر خواهد شد:")
            await preview()
    elif state["step"] == "media":
        if message.photo:
            media = f"photo:{message.photo[-1].file_id}"
        elif message.animation:
            media = f"animation:{message.animation.file_id}"
        elif message.video:
            media = f"video:{message.video.file_id}"
        else:
            await message.reply_text("فقط عکس، فیلم یا گیف بفرستید.")
            raise ApplicationHandlerStop
        if len(group.welcome_message or "") > 900:
            await message.reply_text("متن فعلی برای زیرنویس رسانه طولانی است؛ اول متن را کوتاه کنید.")
        else:
            state["step"] = None
            adv_set(group_id, "media", media, "welcfg")
            await message.reply_text("✅ رسانه اضافه شد. پیام خوش آمد به شکل زیر خواهد شد:")
            await preview()
    elif state["step"] == "name" and text:
        state.update(step="url", name=text[:64])
        await message.reply_text("📝 گام دوم:\nلینک دکمه را ارسال کنید")
    elif state["step"] == "url" and text:
        url = welcome_url(text)
        if not url:
            await message.reply_text("لینک معتبر نیست؛ دوباره ارسال کنید.")
        else:
            state["step"] = None
            adv_set(group_id, "buttons", json.dumps(buttons + [[state["name"], url]], ensure_ascii=False), "welcfg")
            await message.reply_text("✅ دکمه با موفقیت اضافه شد!\nپیام خوش آمد به شکل زیر خواهد شد:")
            await preview()
    else:
        await message.reply_text("• گزینه‌ی مورد نظر خود را انتخاب کنید.", reply_markup=welcome_keyboard())
    raise ApplicationHandlerStop


# ==================== تنظیم اخطار ====================
WARN_PAGE_TEXT = "• در این بخش شما قادر هستید\nتعداد اخطار و حالت اخطار را تنظیم کنید!"
WARN_MODES = {"kick": "حالت اخراج", "mute": "حالت سکوت دائم", "tmute": "حالت سکوت موقت"}
WARN_MUTE_STEPS = [5, 10, 30, 60, 180, 360, 720, 1440]


def warn_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "warncfg")
    return {
        "limit": int(saved.get("limit", 3)),
        "mode": saved.get("mode", "kick"),
        "each": saved.get("each") == "1",
        "minutes": int(saved.get("minutes", 60)),
    }


async def warn_penalty(context: ContextTypes.DEFAULT_TYPE, session, chat_id: int, group_user, mention: str,
                       limit: Optional[int] = None) -> str:
    """بعد از ثبت اخطار، مجازات را اجرا می‌کند و خط توضیح (HTML) برمی‌گرداند."""
    cfg = warn_config(chat_id)
    if limit:
        cfg["limit"] = limit
    user_id = group_user.user_id
    reached = group_user.warns >= cfg["limit"]
    if not reached and not cfg["each"]:
        return ""
    mode = cfg["mode"] if reached else "tmute"
    try:
        if mode == "kick":
            await context.bot.ban_chat_member(chat_id, user_id)
            session.delete(group_user)
            session.commit()
            try:  # اخراج، نه مسدودی دائم: می‌تواند دوباره وارد شود
                await context.bot.unban_chat_member(chat_id, user_id, only_if_banned=True)
            except TelegramError as e:
                logger.warning("Kick unban failed for %s in %s: %s", user_id, chat_id, e)
            note = "از گروه اخراج شد."
        else:
            until = utcnow() + timedelta(minutes=cfg["minutes"]) if mode == "tmute" else None
            await context.bot.restrict_chat_member(
                chat_id, user_id, permissions=ChatPermissions(can_send_messages=False), until_date=until)
            group_user.is_muted = True
            group_user.mute_until = until
            if reached:
                group_user.warns = 0
            session.commit()
            note = f"به مدت {cfg['minutes']} دقیقه ساکت شد." if until else "به صورت دائم ساکت شد."
    except TelegramError as e:
        logger.warning("Warn penalty failed for %s in %s: %s", user_id, chat_id, e)
        return "❌ ربات نتوانست مجازات اخطار را اجرا کند؛ دسترسی ادمین ربات را بررسی کنید."
    return f"{pe('7311890648470376875', '🔇')} {mention} {note}"


async def show_warn_page(query, chat_id: int) -> None:
    cfg = warn_config(chat_id)

    def button(title, data, style=None):
        return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)

    rows = [[button(f"تعداد اخطار : {cfg['limit']}", "wn_noop", "primary")],
            [button("➖", "wn_down"), button("➕", "wn_up")]]
    for mode, title in WARN_MODES.items():
        on = cfg["mode"] == mode
        rows.append([button(f"{title} ✓" if on else title, f"wn_mode_{mode}", "primary" if on else None)])
    rows.append([button(f"سکوت بعد از هر اخطار: {'فعال' if cfg['each'] else 'غیرفعال'}", "wn_each")])
    if cfg["each"] or cfg["mode"] == "tmute":
        rows.append([button("➖", "wn_mdown"), button(f"مدت سکوت: {cfg['minutes']} دقیقه", "wn_noop"),
                     button("➕", "wn_mup")])
    rows.append([button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(WARN_PAGE_TEXT, reply_markup=InlineKeyboardMarkup(rows))


async def warn_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    try:
        member = await context.bot.get_chat_member(chat_id, user_id)
    except TelegramError:
        await safe_answer(query)
        return
    if not is_bot_owner(user_id) and member.status != ChatMemberStatus.OWNER \
            and not getattr(member, "can_change_info", False):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return

    action, cfg = query.data[len("wn_"):], warn_config(chat_id)
    await safe_answer(query)
    if action == "noop":
        return
    if action in ("up", "down"):
        limit = min(20, max(1, cfg["limit"] + (1 if action == "up" else -1)))
        adv_set(chat_id, "limit", str(limit), "warncfg")
    elif action.startswith("mode_") and action[5:] in WARN_MODES:
        adv_set(chat_id, "mode", action[5:], "warncfg")
    elif action == "each":
        adv_set(chat_id, "each", None if cfg["each"] else "1", "warncfg")
    elif action in ("mup", "mdown"):
        if action == "mup":
            minutes = next((m for m in WARN_MUTE_STEPS if m > cfg["minutes"]), WARN_MUTE_STEPS[-1])
        else:
            minutes = next((m for m in reversed(WARN_MUTE_STEPS) if m < cfg["minutes"]), WARN_MUTE_STEPS[0])
        adv_set(chat_id, "minutes", str(minutes), "warncfg")
    try:
        await show_warn_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# ==================== اد اجباری ====================
FA_TEXT = (
    "• با فعال کردن این قابلیت\n"
    "⋆ ربات کاربران گروه را اجبار به اد کردن می‌کند\n"
    "⋆ تا اجازه چت کردن در گروه را داشته باشند"
)
FA_DEFAULT_MESSAGE = (
    "• کاربر ( {user} )\n"
    "›› برای ارسال پیام باید {count} نفر را اضافه کنید.\n"
    "• در حال حاضر شما  {added}  نفر اضافه کرده‌اید."
)


def fa_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "facfg")
    enabled = adv_get(chat_id, "adv", "addforce")
    return {
        "on": bool(enabled),
        "count": int(enabled or saved.get("count", 3)),
        "delete": int(saved.get("delete", 1)),
        "new_only": saved.get("who") == "new",
        "since": saved.get("since", ""),
        "text": saved.get("text", ""),
        "hidden": saved.get("mode") == "hidden",
    }


def fa_message(cfg: Dict[str, Any], user: Any, added: int) -> str:
    """متن آماده‌ی HTML؛ متن دلخواه مدیر escape می‌شود."""
    template = html.escape(cfg["text"] or FA_DEFAULT_MESSAGE)
    return (template.replace("{user}", get_user_mention(user))
            .replace("{count}", str(cfg["count"])).replace("{added}", str(added)))


def fa_button(title: str, data: str, style: Optional[str] = None) -> InlineKeyboardButton:
    return InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)


async def show_fa_page(query, chat_id: int) -> None:
    cfg = fa_config(chat_id)
    rows = [[fa_button(f"قفل اد اجباری : {'✅' if cfg['on'] else '✘'}", "fa_toggle")]]
    if cfg["on"]:
        rows += [
            [fa_button("تعداد اجبار", "fa_noop")],
            [fa_button("➖", "fa_cdown"), fa_button(f"تعداد {cfg['count']}", "fa_noop"), fa_button("➕", "fa_cup")],
            [fa_button("زمان حذف شدن پیام ربات", "fa_noop")],
            [fa_button("➖", "fa_ddown"), fa_button(f"{cfg['delete']} دقیقه", "fa_noop"), fa_button("➕", "fa_dup")],
            [fa_button(f"حالت اد اجباری : {'کاربران جدید' if cfg['new_only'] else 'همه پیام‌ها'}", "fa_who")],
            [fa_button(f"• متن پیام اد اجباری : {'دلخواه' if cfg['text'] else 'پیش‌فرض'}", "fa_text")],
            [fa_button(f"حالت پیام ربات : {'مخفی' if cfg['hidden'] else 'عمومی'}", "fa_mode")],
        ]
    rows.append([fa_button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(FA_TEXT, reply_markup=InlineKeyboardMarkup(rows))


async def show_fa_text_page(query, chat_id: int) -> None:
    cfg = fa_config(chat_id)
    kind = "دلخواه" if cfg["text"] else "پیش‌فرض"
    await query.edit_message_text(
        f"• پیام اد اجباری بصورت <b>{kind}</b> و بشکل زیر است :\n\n{fa_message(cfg, query.from_user, 0)}",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup([
            [fa_button("• تنظیم متن پیام اد اجباری", "fa_set")],
            [fa_button("• ریست متن پیام اد اجباری", "fa_reset")],
            [fa_button("بازگشت ◄", "fa_open", "danger")],
        ]))


async def fa_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    try:
        member = await context.bot.get_chat_member(chat_id, user_id)
    except TelegramError:
        await safe_answer(query)
        return
    if not is_bot_owner(user_id) and member.status != ChatMemberStatus.OWNER \
            and not getattr(member, "can_change_info", False):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return

    action, cfg = query.data[len("fa_"):], fa_config(chat_id)
    toast, alert, page = None, False, show_fa_page
    if action != "set":
        context.chat_data.pop("fa_wait", None)
    if action == "noop":
        await safe_answer(query)
        return
    if action == "toggle":
        adv_set(chat_id, "addforce", None if cfg["on"] else str(cfg["count"]))
        if cfg["on"]:
            adv_set(chat_id, "count", str(cfg["count"]), "facfg")
        else:
            adv_set(chat_id, "since", utcnow().isoformat(), "facfg")
        toast = "• غیرفعال شد!" if cfg["on"] else "• فعال شد!"
    elif action in ("cup", "cdown"):
        count = min(100, max(1, cfg["count"] + (1 if action == "cup" else -1)))
        adv_set(chat_id, "count", str(count), "facfg")
        if cfg["on"]:
            adv_set(chat_id, "addforce", str(count))
    elif action in ("dup", "ddown"):
        minutes = min(60, max(1, cfg["delete"] + (1 if action == "dup" else -1)))
        adv_set(chat_id, "delete", str(minutes), "facfg")
    elif action == "who":
        adv_set(chat_id, "who", "all" if cfg["new_only"] else "new", "facfg")
        if not cfg["new_only"]:
            adv_set(chat_id, "since", utcnow().isoformat(), "facfg")
    elif action == "mode":
        adv_set(chat_id, "mode", None if cfg["hidden"] else "hidden", "facfg")
        if cfg["hidden"]:
            toast = "حالت پیام ربات : عمومی"
        else:
            toast, alert = ("در حالت مخفی، فقط کاربری که پیام برای او ارسال شده آن را می‌بیند "
                            "و گروه شلوغ نمی‌شود."), True
    elif action == "text":
        page = show_fa_text_page
    elif action == "reset":
        adv_set(chat_id, "text", None, "facfg")
        toast, page = "• متن پیش‌فرض شد!", show_fa_text_page
    elif action == "set":
        context.chat_data["fa_wait"] = (user_id, time.monotonic() + 120)
        await safe_answer(query)
        await query.edit_message_text(
            "• متن جدید را تا ۲ دقیقه‌ی دیگر در همین گروه بفرستید.\n\n"
            "{user} نام کاربر\n{count} تعداد لازم\n{added} تعداد اضافه‌شده",
            reply_markup=InlineKeyboardMarkup([[fa_button("بازگشت ◄", "fa_text", "danger")]]))
        return
    await safe_answer(query, toast, show_alert=alert)
    await page(query, chat_id)


async def fa_capture_text(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """اگر مدیر در حال تنظیم متن اد اجباری است، پیامش ذخیره می‌شود."""
    waiting = context.chat_data.get("fa_wait")
    message = update.message
    if not waiting or waiting[0] != update.effective_user.id or not message.text:
        return False
    context.chat_data.pop("fa_wait", None)
    if time.monotonic() > waiting[1]:
        return False
    adv_set(update.effective_chat.id, "text", message.text.strip()[:1000], "facfg")
    await message.reply_text("✅ متن پیام اد اجباری تنظیم شد.")
    return True


async def fa_delete_hidden_job(context: ContextTypes.DEFAULT_TYPE) -> None:
    chat_id, user_id, ephemeral_id = context.job.data
    try:
        await context.bot.do_api_request("deleteEphemeralMessage", api_kwargs={
            "chat_id": chat_id, "receiver_user_id": user_id, "ephemeral_message_id": ephemeral_id})
    except TelegramError as e:
        logger.info("Could not delete hidden notice: %s", e)


async def fa_enforce(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """True یعنی پیام عضو حذف شد چون هنوز به تعداد لازم اضافه نکرده است."""
    message, chat_id, user = update.message, update.effective_chat.id, update.effective_user
    cfg = fa_config(chat_id)
    if not cfg["on"]:
        return False
    added = int(adv_get(chat_id, "added", str(user.id)) or 0)
    if added >= cfg["count"]:
        return False
    if cfg["new_only"]:
        joined = adv_get(chat_id, "joined", str(user.id))
        if not joined or joined < cfg["since"]:
            return False
    await message.delete()
    key, now = f"addforce_{user.id}", time.monotonic()
    if now < context.chat_data.get(key, 0):  # پیام قبلی ربات هنوز در گروه است
        return True
    extra = {"api_kwargs": {"ephemeral_message_parameters": {"receiver_user_id": user.id}}} if cfg["hidden"] else {}
    sent = await context.bot.send_message(chat_id, fa_message(cfg, user, added), parse_mode=ParseMode.HTML, **extra)
    context.chat_data[key] = now + cfg["delete"] * 60
    ephemeral_id = (getattr(sent, "api_kwargs", None) or {}).get("ephemeral_message_id") \
        or getattr(sent, "ephemeral_message_id", None)
    if ephemeral_id:
        context.job_queue.run_once(fa_delete_hidden_job, cfg["delete"] * 60, data=(chat_id, user.id, ephemeral_id))
    else:
        context.job_queue.run_once(delete_later_job, cfg["delete"] * 60, data=(chat_id, sent.message_id))
    return True


async def enforce_advanced(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """قوانین پیشرفته روی هر پیام؛ True یعنی پیام حذف شد."""
    message, chat_id, user = update.message, update.effective_chat.id, update.effective_user
    if await fa_capture_text(update, context):
        return True
    cfg = adv_settings(chat_id)
    if not cfg:
        return False
    if "temp" in cfg:
        _, minutes, types, who = temp_config(chat_id)
        if types & message_temp_types(message) and (
                who == "all" or not await is_user_admin_or_owner(chat_id, user.id, context)):
            context.job_queue.run_once(delete_later_job, minutes * 60, data=(chat_id, message.message_id))
    try:
        if message.sender_chat:
            if "chanmsg" in cfg:
                await message.delete()
                return True
            return False
        if user.id == context.bot.id or await is_user_admin_or_owner(chat_id, user.id, context):
            return False
        text = message.text or message.caption or ""
        if "addforce" in cfg and await fa_enforce(update, context):
            return True
        if "limit" in cfg and await limit_enforce(update, context):
            return True
    except TelegramError as e:
        logger.warning("Advanced rule failed in %s: %s", chat_id, e)
    return False


async def advanced_on_join(update: Update, context: ContextTypes.DEFAULT_TYPE, by_admin: bool) -> None:
    message, chat_id = update.message, update.effective_chat.id
    cfg = adv_settings(chat_id)
    members = [m for m in message.new_chat_members or () if not m.is_bot]
    if not members or not cfg:
        return
    adder = message.from_user
    others = 0
    if "addforce" in cfg and adder:
        for m in members:  # هر نفر فقط یک بار شمرده می‌شود (حذف و اد دوباره حساب نیست)
            if m.id != adder.id and not adv_get(chat_id, "counted", str(m.id)):
                adv_set(chat_id, str(m.id), str(adder.id), "counted")
                others += 1
    if others:
        total = int(adv_get(chat_id, "added", str(adder.id)) or 0) + others
        adv_set(chat_id, str(adder.id), str(total), "added")
    for member in members:
        adv_set(chat_id, str(member.id), utcnow().isoformat(), "joined")
        if adv_get(chat_id, "tbmarked", str(member.id)):
            continue
        passed = adv_get(chat_id, "passed", str(member.id))
        if passed:
            adv_set(chat_id, str(member.id), None, "passed")
            if utcnow() - datetime.fromisoformat(passed) < timedelta(hours=1):
                continue
        if "verify" in cfg and not by_admin:
            try:
                await context.bot.restrict_chat_member(
                    chat_id, member.id, permissions=ChatPermissions(can_send_messages=False))
                await send_group_captcha(context, chat_id, member, "vmode" in cfg)
            except TelegramError as e:
                logger.warning("Verification failed in %s: %s", chat_id, e)


# ==================== تایید هویت (کپچا) ====================
VERIFY_PAGE_TEXT = (
    "• با امکانات این بخش می‌توانید\n\n"
    "⋆ کاربران داخل گروه را تایید کنید\n"
    "⋆ کاربران را قبل از ورود به گروه تایید کنید\n\n"
    "⋆ نوع تأیید (کپچا) یک پرسش ساده است\n"
    "⋆ ربات‌ها معمولاً توانایی پاسخگویی دقیق به آن را ندارند."
)
QUIZ_SECONDS = 120


def captcha_question() -> Tuple[str, List[str], int]:
    rnd = random.SystemRandom()
    a, b = rnd.randint(1, 20), rnd.randint(1, 9)
    options = rnd.sample([n for n in range(1, 100) if n != a + b], 6)
    correct = rnd.randrange(7)
    options.insert(correct, a + b)
    return f"حاصل جمع عدد {a} و {b} چند می‌شود؟", [str(n) for n in options], correct


async def show_verify_page(query, chat_id: int) -> None:
    cfg = adv_settings(chat_id)

    def button(title, data, style=None):
        return [InlineKeyboardButton(title, callback_data=data, api_kwargs={"style": style} if style else None)]

    rows = [
        button(f"تأیید هویت کاربران گروه: {'✅' if 'verify' in cfg else '✘'}", "vr_group"),
        button(f"تایید هویت کاربران ورودی: {'✅' if 'gate' in cfg else '✘'}", "vr_gate"),
    ]
    if "verify" in cfg or "gate" in cfg:
        rows.append(button(f"حالت پیام ربات : {'مخفی' if 'vmode' in cfg else 'عمومی'}", "vr_mode"))
    rows.append(button("بازگشت ◄", "settings_advanced", "danger"))
    await query.edit_message_text(VERIFY_PAGE_TEXT, reply_markup=InlineKeyboardMarkup(rows))


async def show_gate_page(query, context: ContextTypes.DEFAULT_TYPE, chat_id: int) -> None:
    link = f"https://vibegram.chat/{context.bot.username}?start={chat_id}"
    text = (
        "وقتی لینک مستقیم گروه را در کانال‌ها یا گروه‌های دیگر می‌گذارید، ربات‌های تبلیغاتی (تبچی) "
        "وارد گروه شما شده و شروع به ارسال اسپم می‌کنند.\n\n"
        "💡 راه حل چیست؟ (درگاه ورودی)\n"
        "از این پس می‌توانید به جای لینک مستقیم گروه، «لینک درگاه زیر» را در کانال‌ها، "
        "بنرهای تبلیغاتی و گروه‌ها بگذارید.\n\n"
        "⚙️ درگاه ورودی چگونه کار می‌کند؟\n"
        "۱. کاربر روی لینک کلیک می‌کند.\n"
        "۲. ربات یک سوال ساده از او می‌پرسد.\n"
        "۳. پس از تایید، کاربرِ واقعی وارد گروه می‌شود و ربات‌های مزاحم پشت در می‌مانند!\n\n"
        f"🔗 لینک درگاه ورودی گروه:\n\n{link}"
    )
    await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(
        [[InlineKeyboardButton("بازگشت ◄", callback_data="vr_open")]]))


async def verify_panel_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    try:
        member = await context.bot.get_chat_member(chat_id, user_id)
    except TelegramError:
        await safe_answer(query)
        return
    if not is_bot_owner(user_id) and member.status != ChatMemberStatus.OWNER \
            and not getattr(member, "can_change_info", False):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return

    action, cfg = query.data, adv_settings(chat_id)
    if action == "vr_open":
        await safe_answer(query)
    elif action in ("vr_group", "vr_gate"):
        key = "verify" if action == "vr_group" else "gate"
        enable = key not in cfg
        adv_set(chat_id, key, "1" if enable else None)
        await safe_answer(query, "• فعال شد!" if enable else "• غیرفعال شد!")
        if key == "gate" and enable:
            await show_gate_page(query, context, chat_id)
            return
    elif action == "vr_mode":
        hidden = "vmode" not in cfg
        adv_set(chat_id, "vmode", "hidden" if hidden else None)
        if hidden:
            await safe_answer(query, "در حالت مخفی، فقط کاربری که پیام برای او ارسال شده آن را می‌بیند "
                                     "و گروه شلوغ نمی‌شود.", show_alert=True)
        else:
            await safe_answer(query, "حالت پیام ربات : عمومی")
    await show_verify_page(query, chat_id)


async def start_gate(update: Update, context: ContextTypes.DEFAULT_TYPE, group_id: int) -> None:
    """کاربر از لینک درگاه آمده است: سؤال را بپرس."""
    message, user = update.message, update.effective_user
    logger.info("Gate start: user %s group %s", user.id, group_id)
    if "gate" not in adv_settings(group_id):
        await message.reply_text("درگاه ورودی این گروه فعال نیست.")
        return
    if time.monotonic() < context.user_data.get("gate_wait", 0):
        await message.reply_text("کمی بعد دوباره تلاش کنید.")
        return
    question, options, correct = captcha_question()
    # هر /start سؤال تازه می‌دهد و سؤال قبلی باطل می‌شود
    context.user_data["gate_quiz"] = (group_id, correct, time.monotonic() + QUIZ_SECONDS)
    buttons = [InlineKeyboardButton(o, callback_data=f"gq_{i}") for i, o in enumerate(options)]
    await message.reply_text(
        f"سلام {get_user_mention(user)} عزیز♥️\nبرای تایید عضویت لازم است به سوال زیر پاسخ دهید\n\n{question}",
        parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup([buttons[:4], buttons[4:]]))


async def gate_answer_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    await safe_answer(query)
    user_id = query.from_user.id
    item = context.user_data.pop("gate_quiz", None)
    if not item or time.monotonic() > item[2]:
        await query.edit_message_text("مهلت سؤال تمام شد. دوباره روی لینک درگاه بزنید.")
        return
    group_id, correct, _ = item
    if "gate" not in adv_settings(group_id):
        await query.edit_message_text("درگاه ورودی این گروه فعال نیست.")
        return
    if query.data != f"gq_{correct}":
        context.user_data["gate_wait"] = time.monotonic() + 60
        await query.edit_message_text("❌ پاسخ اشتباه بود. یک دقیقه دیگر دوباره روی لینک بزنید.")
        return
    await query.edit_message_text("✅ پاسخ درست بود.")
    try:
        member = await context.bot.get_chat_member(group_id, user_id)
        if member.status == ChatMemberStatus.BANNED:
            await context.bot.send_message(user_id, "شما از این گروه مسدود شده‌اید.")
            return
    except TelegramError as e:
        logger.info("Gate member check failed in %s: %s", group_id, e)
    try:
        chat = await context.bot.get_chat(group_id)
        if chat.username:
            link = f"https://vibegram.chat/{chat.username}"
        else:
            invite = await context.bot.create_chat_invite_link(
                group_id, member_limit=1, expire_date=utcnow().replace(tzinfo=timezone.utc) + timedelta(minutes=10))
            link = re.sub(r"^https?://(www\.)?(t\.me|telegram\.me)/", "https://vibegram.chat/", invite.invite_link)
    except TelegramError as e:
        logger.warning("Gate could not make a link for %s: %s", group_id, e)
        await context.bot.send_message(user_id, "ساخت لینک انجام نشد؛ به مدیر گروه اطلاع دهید.")
        return
    adv_set(group_id, str(user_id), utcnow().isoformat(), "passed")
    await context.bot.send_message(
        user_id, "✅ تایید شدید. با دکمه‌ی زیر وارد گروه شوید.",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("ورود به گروه", url=link)]]))


async def send_group_captcha(context: ContextTypes.DEFAULT_TYPE, chat_id: int, member: Any, hidden: bool) -> None:
    question, options, correct = captcha_question()
    context.bot_data.setdefault("group_quizzes", {})[(chat_id, member.id)] = [correct, 3]
    buttons = [InlineKeyboardButton(o, callback_data=f"verify_{member.id}_{i}") for i, o in enumerate(options)]
    extra = {"api_kwargs": {"ephemeral_message_parameters": {"receiver_user_id": member.id}}} if hidden else {}
    await context.bot.send_message(
        chat_id,
        f"سلام {get_user_mention(member)} عزیز♥️\nبرای تایید عضویت لازم است به سوال زیر پاسخ دهید\n\n{question}",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup([buttons[:4], buttons[4:]]), **extra)


async def delete_captcha(query, context: ContextTypes.DEFAULT_TYPE) -> None:
    message = query.message
    try:
        ephemeral_id = (getattr(message, "api_kwargs", None) or {}).get("ephemeral_message_id") \
            or getattr(message, "ephemeral_message_id", None)
        if ephemeral_id:
            await context.bot.do_api_request("deleteEphemeralMessage", api_kwargs={
                "chat_id": message.chat.id, "receiver_user_id": query.from_user.id,
                "ephemeral_message_id": ephemeral_id})
        else:
            await message.delete()
    except TelegramError as e:
        logger.info("Could not delete captcha: %s", e)


async def verify_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    parts = query.data.split("_")
    if query.from_user.id != int(parts[1]):
        await query.answer("این دکمه برای شما نیست.", show_alert=True)
        return
    chat_id = query.message.chat.id
    quizzes = context.bot_data.setdefault("group_quizzes", {})
    state = quizzes.get((chat_id, query.from_user.id))
    if not state or len(parts) < 3:  # ربات دوباره اجرا شده: سؤال تازه
        await safe_answer(query)
        await delete_captcha(query, context)
        await send_group_captcha(context, chat_id, query.from_user, "vmode" in adv_settings(chat_id))
        return
    if int(parts[2]) != state[0]:
        state[1] -= 1
        if state[1] > 0:
            await query.answer(f"پاسخ اشتباه است. {state[1]} فرصت دیگر دارید.", show_alert=True)
            return
        del quizzes[(chat_id, query.from_user.id)]
        await query.answer("تایید نشدید؛ به مدیر گروه اطلاع دهید.", show_alert=True)
        await delete_captcha(query, context)
        return
    try:
        await context.bot.restrict_chat_member(chat_id, query.from_user.id, permissions=full_permissions())
    except TelegramError as e:
        logger.warning("Could not verify user in %s: %s", chat_id, e)
        await query.answer("انجام نشد؛ به مدیر گروه اطلاع دهید.", show_alert=True)
        return
    del quizzes[(chat_id, query.from_user.id)]
    await query.answer("تایید شد ✅")
    await delete_captcha(query, context)


async def advanced_jobs(context: ContextTypes.DEFAULT_TYPE) -> None:
    """کانال رویداد، هر دقیقه."""
    session = get_session()
    try:
        for row in session.query(GroupData).filter_by(kind="adv", key="eventlog").all():
            last = int(group_data(session, row.group_id, "advstate").get("lastlog", "0"))
            logs = session.query(AdminLog).filter(
                AdminLog.group_id == row.group_id, AdminLog.id > last).order_by(AdminLog.id).limit(15).all()
            for log in logs:
                try:
                    await context.bot.send_message(
                        int(row.value), f"🔍 رویداد: {log.action}\nمدیر: {log.admin_id}\n"
                        f"کاربر: {log.target_user_id or '-'}\nزمان: {shamsi(log.timestamp)}")
                except TelegramError as e:
                    logger.warning("Event log failed for %s: %s", row.group_id, e)
                    break
                set_group_data(session, row.group_id, "advstate", "lastlog", str(log.id))
    except TelegramError as e:
        logger.warning("Advanced job failed: %s", e)
    finally:
        session.close()


# --- صفحه‌ی «رسانه موقت» در پنل ---
TEMP_INTRO = ("• با فعال کردن این قابلیت\n\n"
              "⋆ رسانه‌ها پس از زمان مشخص حذف می‌شوند\n"
              "⋆ این قابلیت مانع فیلتر شدن گروه می‌شود")
TEMP_TYPES = {"any": "هر نوع پیام غیر متنی", "sticker": "استیکر", "gif": "گیف",
              "photo": "عکس", "video": "فیلم", "music": "اهنگ", "file": "فایل"}
TEMP_LAYOUT = [["any"], ["sticker", "gif"], ["photo", "video"], ["music", "file"]]
TEMP_DEFAULT_TYPES = "sticker,gif,photo,video"


def temp_config(chat_id: int) -> Tuple[bool, int, set, str]:
    """(روشن است؟، دقیقه، نوع‌ها، چه کسانی)"""
    saved = adv_settings_of(chat_id, "tempcfg")
    enabled = adv_get(chat_id, "adv", "temp")
    minutes = int(enabled or saved.get("minutes", 20))
    types = set(filter(None, saved.get("types", TEMP_DEFAULT_TYPES).split(",")))
    return bool(enabled), minutes, types, saved.get("who", "members")


def adv_settings_of(chat_id: int, kind: str) -> Dict[str, str]:
    session = get_session()
    try:
        return dict(group_data(session, chat_id, kind))
    finally:
        session.close()


def message_temp_types(message: Any) -> set:
    """نوع‌های رسانه‌ی این پیام. گیف فیلد document هم دارد، پس اول بررسی می‌شود."""
    found = set()
    if message.animation:
        found.add("gif")
    elif message.document:
        found.add("file")
    if message.sticker:
        found.add("sticker")
    if message.photo:
        found.add("photo")
    if message.video or message.video_note:
        found.add("video")
    if message.audio or message.voice:
        found.add("music")
    if found or (not message.text and any(getattr(message, a, None) for a in ("contact", "location", "poll", "dice"))):
        found.add("any")
    return found


def temp_screen(chat_id: int) -> Tuple[str, InlineKeyboardMarkup]:
    enabled, minutes, types, who = temp_config(chat_id)

    def button(text: str, data: str, style: Optional[str] = "primary") -> InlineKeyboardButton:
        extra = {"api_kwargs": {"style": style}} if style else {}
        return InlineKeyboardButton(text, callback_data=f"tm_{data}", **extra)

    rows = [[button(f"رسانه موقت {'✅' if enabled else '✘'}", "toggle")]]
    if enabled:
        for row in TEMP_LAYOUT:
            rows.append([button(TEMP_TYPES[k] + (" ✓" if k in types else ""), f"type:{k}",
                                "success" if k in types else None) for k in row])
        rows.append([button(f"زمان حذف رسانه {minutes} دقیقه", "noop")])
        rows.append([button(text, data, None) for text, data in
                     (("«", "time:-10"), ("‹", "time:-1"), ("›", "time:1"), ("»", "time:10"))])
        rows.append([button(f"نوع کاربر {'بدون مقام' if who == 'members' else 'همه کاربران'}", "who")])
    rows.append([InlineKeyboardButton("بازگشت ◄", callback_data="settings_advanced",
                                      api_kwargs={"style": "danger"})])
    return TEMP_INTRO, InlineKeyboardMarkup(rows)


async def temp_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    if not is_bot_owner(user_id):
        member = await context.bot.get_chat_member(chat_id, user_id)
        if not member_allows(member, "can_change_info"):
            await query.answer("فقط مدیران دارای دسترسی لازم.", show_alert=True)
            return
    await query.answer()
    action, _, value = query.data[len("tm_"):].partition(":")
    if action == "noop":
        return
    enabled, minutes, types, who = temp_config(chat_id)
    if action == "toggle":
        enabled = not enabled
    elif action == "type" and value in TEMP_TYPES:
        types ^= {value}
    elif action == "time":
        minutes = min(1440, max(1, minutes + int(value)))
    elif action == "who":
        who = "all" if who == "members" else "members"
    if action != "open":
        adv_set(chat_id, "minutes", str(minutes), "tempcfg")
        adv_set(chat_id, "types", ",".join(sorted(types)), "tempcfg")
        adv_set(chat_id, "who", who, "tempcfg")
        adv_set(chat_id, "temp", str(minutes) if enabled else None)
    text, markup = temp_screen(chat_id)
    try:
        await query.edit_message_text(text, reply_markup=markup)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            logger.warning("Temp media screen failed in %s: %s", chat_id, e)


# --- صفحه و منطق «ضد خیانت» ---
BETRAY_INTRO = ("• در این بخش مقام مالک قادر است\n\n"
                "⋆ مقدار محروم کردن کاربران را مشخص کند\n"
                "⋆ ادمینی که بیش از مقدار اعضا را محروم کند\n"
                "~ توسط ربات {<b>عزل مقام</b>} می‌شوند!")
BETRAY_TYPES = {"both": "بن یا سکوت", "ban": "بن", "mute": "سکوت"}


def betray_config(chat_id: int) -> Tuple[bool, int, int, str]:
    """(روشن است؟، تعداد مجاز، بازه به دقیقه، نوع)"""
    saved = adv_settings_of(chat_id, "betraycfg")
    enabled = adv_get(chat_id, "adv", "betray")
    limit = int(enabled or saved.get("limit", 8))
    return bool(enabled), limit, int(saved.get("window", 10)), saved.get("type", "both")


def betray_screen(chat_id: int) -> Tuple[str, InlineKeyboardMarkup]:
    enabled, limit, window, kind = betray_config(chat_id)

    def button(text: str, data: str) -> InlineKeyboardButton:
        return InlineKeyboardButton(text, callback_data=f"bt_{data}")

    def arrows(name: str) -> List[InlineKeyboardButton]:
        return [button(text, f"{name}:{step}") for text, step in (("«", -10), ("‹", -1), ("›", 1), ("»", 10))]

    rows = [[button(f"قفل ضد خیانت : {'✅' if enabled else 'غیرفعال'}", "toggle")]]
    if enabled:
        rows += [[button("حالت تشخیص خیانت : ساده", "mode")],
                 [button(f"نوع خیانت : {BETRAY_TYPES[kind]}", "type")],
                 [button(f"بر مبنای زمان : {window} دقیقه", "noop")], arrows("window"),
                 [button(f"تعداد مجاز : {limit} نفر", "noop")], arrows("limit")]
    rows.append([InlineKeyboardButton("بازگشت ◄", callback_data="settings_advanced",
                                      api_kwargs={"style": "danger"})])
    return BETRAY_INTRO, InlineKeyboardMarkup(rows)


async def betray_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    action, _, value = query.data[len("bt_"):].partition(":")
    if action != "open" and not await is_group_boss(chat_id, user_id, context):
        await query.answer("فقط مالک گروه می‌تواند این بخش را تغییر دهد.", show_alert=True)
        return
    if action == "mode":
        await query.answer("در حال حاضر فقط حالت ساده فعال است.", show_alert=True)
        return
    await query.answer()
    if action == "noop":
        return
    enabled, limit, window, kind = betray_config(chat_id)
    if action == "toggle":
        enabled = not enabled
    elif action == "type":
        kinds = list(BETRAY_TYPES)
        kind = kinds[(kinds.index(kind) + 1) % len(kinds)]
    elif action == "window":
        window = min(1440, max(1, window + int(value)))
    elif action == "limit":
        limit = min(100, max(1, limit + int(value)))
    if action != "open":
        for key, val in (("limit", limit), ("window", window), ("type", kind)):
            adv_set(chat_id, key, str(val), "betraycfg")
        adv_set(chat_id, "betray", str(limit) if enabled else None)
    text, markup = betray_screen(chat_id)
    try:
        await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            logger.warning("Anti-betray screen failed in %s: %s", chat_id, e)


async def record_manual_action(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """بن و سکوتی که مدیر از خود وایب (بدون دستور ربات) انجام می‌دهد."""
    change = update.chat_member
    if not change:
        return
    chat_id, actor, target = change.chat.id, change.from_user, change.new_chat_member.user
    if not actor or actor.id in (context.bot.id, target.id) or not adv_get(chat_id, "adv", "betray"):
        return
    new, old = change.new_chat_member, change.old_chat_member
    if new.status == ChatMemberStatus.BANNED and old.status != ChatMemberStatus.BANNED:
        action = "ban"
    elif new.status == ChatMemberStatus.RESTRICTED and not new.can_send_messages \
            and (old.status != ChatMemberStatus.RESTRICTED or old.can_send_messages):
        action = "mute"
    else:
        return
    adv_set(chat_id, f"{actor.id}:{target.id}:{action}", utcnow().isoformat(), "betrayev")
    await check_betrayal(context, chat_id)


async def check_betrayal(context: ContextTypes.DEFAULT_TYPE, chat_id: int) -> None:
    """مدیری که در بازه‌ی زمانی بیش از حد مجاز محروم کرده برکنار می‌شود."""
    enabled, limit, window, kind = betray_config(chat_id)
    if not enabled:
        return
    since = utcnow() - timedelta(minutes=window)
    wanted = {"ban", "mute"} if kind == "both" else {kind}
    victims: Dict[int, set] = {}
    cuts = adv_settings_of(chat_id, "betraycut")

    def add(admin_id: int, target_id: int, action: str, when: datetime) -> None:
        cut = cuts.get(str(admin_id))
        if action in wanted and when >= since and (not cut or when > datetime.fromisoformat(cut)):
            victims.setdefault(admin_id, set()).add(target_id)

    session = get_session()
    try:  # دستورهای خود ربات
        for log in session.query(AdminLog).filter(AdminLog.group_id == chat_id, AdminLog.timestamp >= since).all():
            action = "ban" if log.action in ("ban", "temp_ban", "kick", "report_ban") else \
                "mute" if log.action in ("mute", "report_mute") else ""
            add(log.admin_id, log.target_user_id, action, log.timestamp)
    finally:
        session.close()
    for key, value in adv_settings_of(chat_id, "betrayev").items():  # کارهای دستی
        admin_id, target_id, action = key.split(":")
        add(int(admin_id), int(target_id), action, datetime.fromisoformat(value))

    for admin_id, targets in victims.items():
        if len(targets) <= limit or admin_id == context.bot.id or is_bot_owner(admin_id):
            continue
        try:
            member = await context.bot.get_chat_member(chat_id, admin_id)
            if member.status != ChatMemberStatus.ADMINISTRATOR:
                continue
            adv_set(chat_id, str(admin_id), utcnow().isoformat(), "betraycut")  # یک بار برای هر تخلف
            await context.bot.promote_chat_member(
                chat_id, admin_id, **{name: False for name in FULL_ADMIN_RIGHTS})
            invalidate_status_cache(chat_id)
            text = f"🔰 ضد خیانت: مدیر <a href=\"tg://user?id={admin_id}\">متخلف</a> عزل مقام شد ({len(targets)} نفر)."
        except TelegramError as e:
            logger.warning("Anti-betray demote failed in %s: %s", chat_id, e)
            text = (f"🔰 هشدار ضد خیانت: مدیر <a href=\"tg://user?id={admin_id}\">متخلف</a> {len(targets)} نفر را "
                    "محروم کرده، ولی ربات نتوانست او را عزل کند. مالک گروه بررسی کند.")
        try:
            await context.bot.send_message(chat_id, text, parse_mode=ParseMode.HTML)
        except TelegramError as e:
            logger.warning("Anti-betray notice failed in %s: %s", chat_id, e)


async def betray_job(context: ContextTypes.DEFAULT_TYPE) -> None:
    session = get_session()
    try:
        groups = [row.group_id for row in session.query(GroupData).filter_by(kind="adv", key="betray").all()]
    finally:
        session.close()
    for chat_id in groups:
        await check_betrayal(context, chat_id)


def adv_help_menu() -> InlineKeyboardMarkup:
    buttons = [InlineKeyboardButton(title, callback_data=f"help_a_{key}") for key, (title, _) in ADV_HELP.items()]
    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]
    rows.append([InlineKeyboardButton("بازگشت ◄", callback_data="help_home", api_kwargs={"style": "danger"})])
    return InlineKeyboardMarkup(rows)


# ==================== محدودیت مدیران (قفل امکانات) ====================
# کلید: (عنوان دکمه، دستورهایی که در پیام تأیید می‌آید)
ADM_ITEMS = {
    "ban": ("بن", "بن و رفع بن"),
    "mute": ("سکوت", "سکوت و رفع سکوت"),
    "warn": ("اخطار", "اخطار و حذف اخطار"),
    "settings": ("تنظیمات", "تنظیمات و پنل"),
    "purge": ("پاکسازی", "پاکسازی و حذف"),
    "exempt": ("معافیت", "معاف و لغو معاف"),
    "pin": ("سنجاق", "سنجاق و برداشتن سنجاق"),
    "link": ("لینک ربات", "لینک گروه"),
    "chlink": ("تغییر لینک ربات", "تغییر لینک"),
    "fun": ("دستورات سرگرمی", "تگ و اعتبار"),
    "echo": ("دستور بگوو (echo)", "بگو"),
    "vip": ("افزودن عضو ویژه", "تنظیم ویژه و حذف ویژه"),
}
ADM_FUNCS = {
    "ban_command": "ban", "unban_command": "ban", "kick_command": "ban",
    "mute_command": "mute", "unmute_command": "mute",
    "warn_command": "warn", "unwarn_command": "warn", "warns_command": "warn",
    "purge_command": "purge", "delete_message_command": "purge",
    "exempt_command": "exempt", "unexempt_command": "exempt",
    "pin_message_command": "pin", "unpin_message_command": "pin",
    "group_link_command": "link", "change_link_command": "chlink",
    "tag_command": "fun", "reputation_command": "fun", "check_reputation_command": "fun",
    "echo_command": "echo",
    "lock_media_command": "settings", "unlock_media_command": "settings",
    "add_filter_command": "settings", "del_filter_command": "settings",
    "night_lock_command": "settings",
}
ADM_PANELS = ("settings_", "set_", "adv_", "bt_", "vr_", "fa_", "wn_", "wl_", "st_", "tb_",
              "rp_", "al_", "gp_", "lm_", "tm_", "dr_", "by_", "ln_", "rt_", "dp_")


async def adm_blocked(chat_id: int, user_id: int, key: Optional[str], context: ContextTypes.DEFAULT_TYPE) -> bool:
    """True یعنی این مدیر اجازه‌ی این بخش را ندارد. مالک ربات و مالک گروه مستثنا هستند."""
    if not key or is_bot_owner(user_id):
        return False
    saved = adv_settings_of(chat_id, "admlim")
    if saved.get("on") == "0" or key not in saved:
        return False
    try:
        member = await get_member_cached(chat_id, user_id, context)
    except TelegramError:
        return True
    return member.status == ChatMemberStatus.ADMINISTRATOR


def adm_notice(key: str) -> str:
    return f"⛔️ مالک گروه دسترسی مدیران به «{ADM_ITEMS[key][0]}» را بسته است."


async def show_adm_page(query, chat_id: int) -> None:
    saved = adv_settings_of(chat_id, "admlim")
    mark = lambda ok: "✅" if ok else "✘"
    rows = [[InlineKeyboardButton(f"• محدودیت مدیران : {mark(saved.get('on') != '0')}", callback_data="am_on")]]
    rows += [[InlineKeyboardButton(f"دسترسی به {title} {mark(key not in saved)}", callback_data=f"am_{key}")]
             for key, (title, _) in ADM_ITEMS.items()]
    rows.append([InlineKeyboardButton("بازگشت ◄", callback_data="settings_advanced",
                                      api_kwargs={"style": "danger"})])
    await query.edit_message_text(
        "• در این بخش می‌توانید محدودیت مدیران را تنظیم نمایید\n\n"
        "• این محدودیت ها بر روی مالک ربات اعمال نمیشود!", reply_markup=InlineKeyboardMarkup(rows))


async def adm_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    try:
        allowed = await is_group_boss(chat_id, query.from_user.id, context)
    except TelegramError:
        allowed = False
    if not allowed:
        await safe_answer(query, "این بخش فقط برای مالک گروه است.", show_alert=True)
        return
    key, popup = query.data[len("am_"):], None
    saved = adv_settings_of(chat_id, "admlim")
    if key == "on":
        enable = saved.get("on") == "0"
        adv_set(chat_id, "on", None if enable else "0", "admlim")
        popup = f"• محدودیت مدیران {'فعال' if enable else 'غیرفعال'} شد"
    elif key in ADM_ITEMS:
        block = key not in saved
        adv_set(chat_id, key, "1" if block else None, "admlim")
        title, commands = ADM_ITEMS[key]
        popup = (f"• محدودیت مدیران در بخش {title} {'فعال' if block else 'غیرفعال'} شد\n"
                 "——┄┅┄ ✦ ┄┅┄——\n"
                 f"🏷 از این پس مدیران {'نمی‌توانند' if block else 'می‌توانند'} از دستور {commands} استفاده کنند!")
    await safe_answer(query, popup, show_alert=bool(popup))
    try:
        await show_adm_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def adm_panel_gate(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """دکمه‌های پنل هم باید از محدودیت مدیران پیروی کنند."""
    query = update.callback_query
    data = query.data or ""
    if not query.message:
        return
    chat_id, key = query.message.chat.id, None
    if data.startswith(ADM_PANELS):
        key = "settings"
    elif data.startswith("ap_"):
        key = "purge"
    elif data.startswith("tag_"):
        key = "fun"
    elif data.startswith("rep_"):
        parts = data.split("_")
        key = {"mute": "mute", "ban": "ban", "del": "purge", "warn": "warn"}.get(parts[1])
        if len(parts) > 3:
            chat_id = int(parts[3])
    elif data.startswith("ui_toggle:"):
        chat_id, key = int(data.split(":")[1]), "settings"
    if await adm_blocked(chat_id, query.from_user.id, key, context):
        await safe_answer(query, adm_notice(key), show_alert=True)
        raise ApplicationHandlerStop


async def echo_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    message, text = update.message, (context.payload or "").strip()
    if text and has_rude(text) and not rude_allowed(message.chat_id):
        await say(message, context, rude_reply())
        return
    if not text or update.effective_chat.type == ChatType.PRIVATE \
            or not await is_user_admin_or_owner(message.chat_id, update.effective_user.id, context):
        return
    await context.bot.send_message(
        message.chat_id, text,
        reply_to_message_id=message.reply_to_message.message_id if message.reply_to_message else None)


async def send_group_link(update: Update, context: ContextTypes.DEFAULT_TYPE, renew: bool) -> None:
    chat_id = update.effective_chat.id
    link = None if renew else adv_get(chat_id, "setting", "botlink")
    if not link:
        try:
            old = adv_get(chat_id, "setting", "botlink")
            link = (await context.bot.create_chat_invite_link(chat_id)).invite_link
            if old:
                await context.bot.revoke_chat_invite_link(chat_id, old)
        except TelegramError as e:
            logger.warning("Invite link failed in %s: %s", chat_id, e)
            if not link:
                await update.message.reply_text("ساخت لینک انجام نشد؛ ربات باید دسترسی دعوت کاربران داشته باشد.")
                return
        adv_set(chat_id, "botlink", link, "setting")
    await update.message.reply_text(f"🔗 لینک گروه:\n{link}")


async def group_link_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await send_group_link(update, context, renew=False)


async def change_link_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await send_group_link(update, context, renew=True)


# ==================== پاکسازی خودکار ====================
AP_MAX = 5
AP_PAGE_TEXT = (
    "• در این بخش شما قادر هستید\n\n"
    "⋆ یک الی پنج نوبت پاکسازی تنظیم نمایید\n"
    "⋆ گروه هر روز در ساعات تنظیمی پاکسازی می‌شود"
)


def ap_label(key: str) -> str:
    return f"{key[:2]}:{key[2:]}"


async def show_ap_page(query, chat_id: int) -> None:
    on = adv_get(chat_id, "apcfg", "on") == "1"
    rows = [[al_button(f"• پاکسازی خودکار گروه : {'✅' if on else '✘'}", "ap_toggle")]]
    if on:
        times = sorted(adv_settings_of(chat_id, "aptime"))
        rows += [[al_button(f"🗑 پاکسازی ››  {ap_label(key)}", f"ap_view_{key}")] for key in times]
        if len(times) < AP_MAX:
            rows.append([al_button("✚ افزودن پاکسازی خودکار جدید", "ap_h")])
    rows.append([al_button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(AP_PAGE_TEXT, reply_markup=InlineKeyboardMarkup(rows))


async def show_ap_clock(query, hour: Optional[int]) -> None:
    """hour خالی یعنی انتخاب ساعت؛ وگرنه انتخاب دقیقه."""
    if hour is None:
        label, shown, count, width, back, base = "ساعت", "--:--", 24, 4, "ap_open", "ap_m"
    else:
        label, shown, count, width, back, base = "دقیقه", f"{hour:02d}:--", 60, 5, "ap_h", f"ap_save_{hour}"
    buttons = [al_button(str(n), f"{base}_{n}") for n in range(count)]
    rows = [buttons[i:i + width] for i in range(0, count, width)]
    rows.append([al_button("بازگشت ◄", back, "danger")])
    await query.edit_message_text(
        f"• <b>{label}</b> شروع پاکسازی را انتخاب نمایید\n\nشروع پاکسازی <b>{shown}</b>",
        parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows))


async def ap_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id, user_id = query.message.chat.id, query.from_user.id
    try:
        member = await context.bot.get_chat_member(chat_id, user_id)
    except TelegramError:
        member = None
    if not is_bot_owner(user_id) and not (member and member_allows(member, "can_delete_messages")):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    action, *parts = query.data[len("ap_"):].split("_")
    toast, alert = None, False
    if action == "toggle":
        on = adv_get(chat_id, "apcfg", "on") == "1"
        adv_set(chat_id, "on", None if on else "1", "apcfg")
        toast = "• غیرفعال شد!" if on else "• فعال شد!"
    elif action == "save":
        key = f"{int(parts[0]):02d}{int(parts[1]):02d}"
        times = adv_settings_of(chat_id, "aptime")
        alert = True
        if key not in times and len(times) >= AP_MAX:
            toast = f"حداکثر {AP_MAX} نوبت پاکسازی می‌توانید داشته باشید."
        else:
            adv_set(chat_id, key, "-", "aptime")  # مقدار: تاریخ آخرین اجرا
            toast = f"⊙ ثبت پاکسازی خودکار انجام شد !\n\n• هر روز ساعت {ap_label(key)}"
    elif action == "del":
        adv_set(chat_id, parts[0], None, "aptime")
        toast = "• حذف شد!"
    await safe_answer(query, toast, show_alert=alert)
    try:
        if action == "h":
            await show_ap_clock(query, None)
        elif action == "m":
            await show_ap_clock(query, int(parts[0]))
        elif action == "view":
            await query.edit_message_text(
                f"• پاکسازی خودکار هر روز ساعت {ap_label(parts[0])}",
                reply_markup=InlineKeyboardMarkup([
                    [al_button("🗑 حذف این نوبت", f"ap_del_{parts[0]}", "danger")],
                    [al_button("بازگشت ◄", "ap_open")]]))
        else:
            await show_ap_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def ap_job(context: ContextTypes.DEFAULT_TYPE) -> None:
    session = get_session()
    try:
        chats = {row.group_id for row in session.query(GroupData).filter_by(kind="aptime")}
    finally:
        session.close()
    now = al_now()
    today, minute = now.date().isoformat(), now.hour * 60 + now.minute
    for chat_id in chats:
        try:
            if adv_get(chat_id, "apcfg", "on") != "1":
                continue
            for key, last in adv_settings_of(chat_id, "aptime").items():
                # تا ۳ دقیقه تأخیر (مثلاً ری‌استارت) جبران می‌شود
                if (minute - al_minutes(ap_label(key))) % 1440 >= 3 or last == today:
                    continue
                adv_set(chat_id, key, today, "aptime")
                running = context.bot_data.setdefault("purging", set())
                if chat_id in running:
                    continue
                marker = await context.bot.send_message(chat_id, "🗑 پاکسازی خودکار شروع شد...")
                running.add(chat_id)
                context.application.create_task(
                    purge_all_messages(context, chat_id, context.bot.id, marker.message_id))
        except Exception as e:  # خطای یک گروه بقیه را متوقف نکند
            logger.warning("Auto purge failed in %s: %s", chat_id, e)


# ==================== گزارش دلیل حذف پیام ====================
DR_PAGE_TEXT = (
    "<b>گزارش دلیل حذف پیام:</b>\n\n"
    "هنگامی که یکی از قفل‌های فعال (مانند قفل لینک، قفل رسانه و...) موجب حذف پیام کاربری شود، "
    "ربات به‌صورت خودکار دلیل حذف پیام را به‌صورت یک پیام اطلاع‌رسانی در گروه نمایش می‌دهد. "
    "برای نمونه، اگر «قفل لینک» فعال باشد و کاربری لینکی ارسال کند، ربات ضمن حذف پیام، پیامی با مضمون "
    "«قفل لینک فعال است» منتشر می‌کند تا سایر اعضا نیز از علت حذف پیام آگاه شوند."
)
DR_DEFAULT_TEXT = (
    "• کاربر گرامی {user}\n"
    "• ارسال ( <b>{lock}</b> ) در گروه ممنوع است\n\n"
    "›› لطفا از ارسال مجدد آن خودداری کنید ."
)


def dr_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "drcfg")
    return {"on": saved.get("on") == "1", "seconds": int(saved.get("seconds", 30)),
            "hidden": saved.get("hidden") == "1", "text": saved.get("text", "")}


def dr_render(template: str, user: Any, lock: str) -> str:
    """متن سفارشی مدیر escape می‌شود تا HTML خراب نشود."""
    text = html.escape(template) if template else DR_DEFAULT_TEXT
    return text.replace("{user}", get_user_mention(user)).replace("{lock}", html.escape(lock))


async def dr_notify(update: Update, context: ContextTypes.DEFAULT_TYPE, hit: set) -> None:
    chat_id, user = update.effective_chat.id, update.effective_user
    cfg = dr_config(chat_id)
    if not cfg["on"] or user.is_bot:
        return
    now = time.monotonic()
    last = context.chat_data.setdefault("dr_last", {})
    if now - last.get(user.id, -10) < 5:  # آلبوم یا رگبار فقط یک گزارش
        return
    last[user.id] = now
    titles = {key: title for page in LOCK_PAGES for row in page for key, title in row}
    titles.update({"maxlen": "متن طولانی", "minlen": "متن کوتاه", "duplicate": "پیام تکراری",
                   "farsi": "فارسی", "english": "انگلیسی"})
    lock = titles.get(sorted(hit)[0], "این نوع پیام")
    extra = {"api_kwargs": {"ephemeral_message_parameters": {"receiver_user_id": user.id}}} if cfg["hidden"] else {}
    try:
        sent = await send_premium(lambda t, **kw: context.bot.send_message(chat_id, t, **kw),
                                  dr_render(cfg["text"], user, lock), **extra)
    except TelegramError as e:
        logger.warning("Delete reason notice failed in %s: %s", chat_id, e)
        return
    ephemeral_id = (getattr(sent, "api_kwargs", None) or {}).get("ephemeral_message_id") \
        or getattr(sent, "ephemeral_message_id", None)
    if ephemeral_id:
        context.job_queue.run_once(fa_delete_hidden_job, cfg["seconds"], data=(chat_id, user.id, ephemeral_id))
    else:
        context.job_queue.run_once(delete_later_job, cfg["seconds"], data=(chat_id, sent.message_id))


async def dr_capture(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """متن سفارشی که مدیر بعد از دکمه‌ی «تنظیم متن» می‌فرستد."""
    message, user = update.message, update.effective_user
    waiting = context.chat_data.get("dr_wait")
    if not waiting or waiting[0] != user.id:
        return False
    context.chat_data.pop("dr_wait", None)
    if time.monotonic() > waiting[1] or not message.text:
        return False
    if len(message.text) > 500:
        await message.reply_text("متن طولانی است؛ حداکثر ۵۰۰ کاراکتر. دوباره «تنظیم متن» را بزنید.")
        return True
    adv_set(update.effective_chat.id, "text", message.text, "drcfg")
    await message.reply_text("✅ متن گزارش دلیل حذف ثبت شد.")
    return True


async def show_dr_page(query, chat_id: int) -> None:
    cfg = dr_config(chat_id)
    rows = [[al_button(f"ارسال گزارش دلیل حذف : {'✅' if cfg['on'] else '✘'}", "dr_toggle")]]
    if cfg["on"]:
        rows += [
            [al_button(f"حذف خودکار پیام گزارش : {cfg['seconds']} ثانیه", "dr_noop")],
            [al_button("«", "dr_t_-10"), al_button("‹", "dr_t_-1"),
             al_button("›", "dr_t_1"), al_button("»", "dr_t_10")],
            [al_button(f"متن پیام گزارش : {'سفارشی' if cfg['text'] else 'پیش‌فرض'}", "dr_text")],
            [al_button(f"حالت پیام ربات : {'مخفی' if cfg['hidden'] else 'عمومی'}", "dr_mode")],
        ]
    rows.append([al_button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(DR_PAGE_TEXT, parse_mode=ParseMode.HTML,
                                  reply_markup=InlineKeyboardMarkup(rows))


async def show_dr_text(query, chat_id: int) -> None:
    cfg = dr_config(chat_id)
    text = (f"📬 متن پیام گزارش دلیل حذف\n◂ وضعیت : {'سفارشی' if cfg['text'] else 'پیش‌فرض'}\n\n"
            + dr_render(cfg["text"], query.from_user, "لینک"))
    rows = [[al_button("تنظیم متن", "dr_set")], [al_button("ریست متن", "dr_reset")],
            [al_button("راهنما", "dr_help")], [al_button("بازگشت ◄", "dr_open", "danger")]]
    await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows))


async def dr_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    action, cfg = query.data[len("dr_"):], dr_config(chat_id)
    context.chat_data.pop("dr_wait", None)
    toast, alert, page = None, False, show_dr_page
    if action == "noop":
        await safe_answer(query)
        return
    if action == "toggle":
        adv_set(chat_id, "on", None if cfg["on"] else "1", "drcfg")
        toast = "• غیرفعال شد!" if cfg["on"] else "• فعال شد!"
    elif action.startswith("t_"):
        adv_set(chat_id, "seconds", str(min(300, max(5, cfg["seconds"] + int(action[2:])))), "drcfg")
    elif action == "mode":
        adv_set(chat_id, "hidden", None if cfg["hidden"] else "1", "drcfg")
        if not cfg["hidden"]:
            toast, alert = ("در حالت مخفی، فقط کاربری که پیام برای او ارسال شده آن را می‌بیند "
                            "و گروه شلوغ نمی‌شود."), True
    elif action == "text":
        page = show_dr_text
    elif action == "set":
        context.chat_data["dr_wait"] = (query.from_user.id, time.monotonic() + 300)
        await safe_answer(query, "• هم اکنون ربات آماده دریافت متن شما می‌باشد!\n\n"
                                 "‣ لطفاً متنی که مایل هستید به عنوان پیام گزارش دلیل حذف ثبت و برای "
                                 "کاربران نمایش داده شود را ارسال کنید!", show_alert=True)
        return
    elif action == "reset":
        adv_set(chat_id, "text", None, "drcfg")
        toast, page = "• متن پیش‌فرض شد!", show_dr_text
    elif action == "help":
        await safe_answer(query, "در متن سفارشی:\n{user} ← نام کاربر\n{lock} ← نام قفل\n\n"
                                 "مثال: {user} ارسال {lock} ممنوع است.", show_alert=True)
        return
    await safe_answer(query, toast, show_alert=alert)
    try:
        await page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# ==================== خداحافظی (خروج کاربر) ====================
BYE_DEFAULT = "خداحافظ {user} عزیز 👋\nامیدواریم زود برگردی!"
BYE_LB_DEFAULT = "سلام {user}\nاز «{group}» خارج شدی. اگر دوست داشتی دوباره برگرد 🌹"
BYE_INTRO = "• در این بخش شما قادر هستید\nپیام خداحافظی (خروج کاربر) را تنظیم کنید!"


def bye_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "byecfg")
    legacy = adv_get(chat_id, "setting", "goodbye")  # متن دستور قدیمی «تنظیم خداحافظی»
    return {"on": saved.get("on", "1" if legacy else "0") == "1", "text": saved.get("text", legacy or ""),
            "mtype": saved.get("mtype", ""), "mid": saved.get("mid", ""),
            "delete": saved.get("del", "1") == "1", "seconds": int(saved.get("secs", 70)),
            "lb": saved.get("lb") == "1", "lbtext": saved.get("lbtext", ""), "ban": saved.get("ban") == "1"}


def bye_render(template: str, user: Any, title: str, default: str = BYE_DEFAULT) -> str:
    text = html.escape(template or default).replace("{user}", get_user_mention(user))
    text = text.replace("{group}", html.escape(title or ""))
    return text.replace("👋", pe("8366898127518475539", "👋"))


def bye_duration(seconds: int) -> str:
    minutes, rest = divmod(seconds, 60)
    parts = ([f"{minutes} دقیقه"] if minutes else []) + ([f"{rest} ثانیه"] if rest else [])
    return " و ".join(parts)


async def bye_send(context: ContextTypes.DEFAULT_TYPE, chat_id: int, title: str, user: Any, cfg: Dict[str, Any]) -> None:
    text = bye_render(cfg["text"], user, title)
    senders = {"photo": context.bot.send_photo, "video": context.bot.send_video,
               "animation": context.bot.send_animation}
    sender = senders.get(cfg["mtype"])
    try:
        if sender:
            method = lambda t, **kw: sender(chat_id, cfg["mid"], caption=t, **kw)
        else:
            method = lambda t, **kw: context.bot.send_message(chat_id, t, **kw)
        sent = await send_premium(method, text)
    except TelegramError as e:
        logger.warning("Goodbye failed in %s: %s", chat_id, e)
        return
    if cfg["delete"]:
        context.job_queue.run_once(delete_later_job, cfg["seconds"], data=(chat_id, sent.message_id))


async def bye_on_left(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    message, chat = update.message, update.effective_chat
    user = message.left_chat_member
    if user.is_bot:
        return
    cfg = bye_config(chat.id)
    if cfg["on"]:
        await bye_send(context, chat.id, chat.title, user, cfg)
    # لفت‌بک و لفت‌بن فقط برای خروج خود کاربر است، نه اخراج توسط مدیر
    if not message.from_user or message.from_user.id != user.id:
        return
    if cfg["lb"]:
        try:
            await send_premium(lambda t, **kw: context.bot.send_message(user.id, t, **kw),
                               bye_render(cfg["lbtext"], user, chat.title, BYE_LB_DEFAULT))
        except TelegramError as e:  # کاربر ربات را استارت نکرده
            logger.info("Left-back PM not delivered to %s: %s", user.id, e)
    if cfg["ban"] and not is_bot_owner(user.id):
        try:
            await context.bot.ban_chat_member(chat.id, user.id)
        except TelegramError as e:
            logger.warning("Left-ban failed in %s: %s", chat.id, e)


async def bye_capture(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """متن یا رسانه‌ای که مدیر بعد از دکمه‌ی تنظیم می‌فرستد."""
    message, user, chat_id = update.message, update.effective_user, update.effective_chat.id
    waiting = context.chat_data.get("bye_wait")
    if not waiting or waiting[0] != user.id:
        return False
    what = waiting[1]
    context.chat_data.pop("bye_wait", None)
    if time.monotonic() > waiting[2]:
        return False
    if what == "media":
        media = (("photo", message.photo[-1]) if message.photo else
                 ("animation", message.animation) if message.animation else
                 ("video", message.video) if message.video else None)
        if not media:
            await message.reply_text("فقط عکس، فیلم یا گیف قابل ثبت است. دوباره دکمه را بزنید.")
            return True
        adv_set(chat_id, "mtype", media[0], "byecfg")
        adv_set(chat_id, "mid", media[1].file_id, "byecfg")
    else:
        if not message.text:
            return False
        if len(message.text) > 800:
            await message.reply_text("متن طولانی است؛ حداکثر ۸۰۰ کاراکتر.")
            return True
        adv_set(chat_id, what, message.text, "byecfg")
    await message.reply_text("✅ ثبت شد.")
    return True


async def show_bye_page(query, chat_id: int) -> None:
    cfg, title = bye_config(chat_id), query.message.chat.title
    rows = [[al_button(f"خداحافظی {'✅' if cfg['on'] else '✘'}", "by_toggle", "primary")]]
    text = BYE_INTRO
    if cfg["on"]:
        text = "متن خداحافظی فعلی ↴\n\n" + bye_render(cfg["text"], query.from_user, title)
        rows += [
            [al_button(f"متن خداحافظی : {'سفارشی' if cfg['text'] else 'پیش‌فرض'}", "by_text")],
            [al_button(f"رسانه خداحافظی : {'سفارشی' if cfg['mid'] else 'پیش‌فرض'}", "by_media")],
            [al_button("مشاهده پیام خداحافظی", "by_view")],
            [al_button(f"حذف پیام خداحافظی :   {'✓' if cfg['delete'] else '✘'}", "by_del",
                       "success" if cfg["delete"] else None)],
        ]
        if cfg["delete"]:
            rows += [[al_button(bye_duration(cfg["seconds"]), "by_noop")],
                     [al_button("«", "by_s_-60"), al_button("‹", "by_s_-10"),
                      al_button("›", "by_s_10"), al_button("»", "by_s_60")]]
    rows += [[al_button("لفت بک (پیام پیوی)", "by_lbpage")],
             [al_button("لفت‌بن (بن هنگام خروج)", "by_banpage")],
             [al_button("بازگشت ◄", "settings_advanced", "danger")]]
    await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows))


async def show_bye_sub(query, chat_id: int, page: str) -> None:
    cfg = bye_config(chat_id)
    if page in ("text", "media"):
        label = "متن" if page == "text" else "رسانه"
        text = f"• {label} خداحافظی\n\n" + ("در متن: {user} نام کاربر و {group} نام گروه"
                                            if page == "text" else "عکس، فیلم یا گیف بفرستید.")
        rows = [[al_button(f"تنظیم {label}", f"by_set_{page}")], [al_button(f"ریست {label}", f"by_reset_{page}")]]
    elif page == "lbpage":
        text = ("• لفت بک\n\nبعد از خروج کاربر، پیامی به پیوی او فرستاده می‌شود. "
                "فقط کسانی که قبلاً ربات را استارت کرده‌اند پیام را دریافت می‌کنند.")
        rows = [[al_button(f"لفت بک {'✅' if cfg['lb'] else '✘'}", "by_lb")],
                [al_button("تنظیم متن", "by_set_lbtext")], [al_button("ریست متن", "by_reset_lbtext")]]
    else:
        text = "• لفت‌بن\n\nکاربری که خودش از گروه خارج شود، بن می‌شود."
        rows = [[al_button(f"لفت‌بن {'✅' if cfg['ban'] else '✘'}", "by_ban")]]
    rows.append([al_button("بازگشت ◄", "by_open", "danger")])
    await query.edit_message_text(text, reply_markup=InlineKeyboardMarkup(rows))


async def bye_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    action, cfg = query.data[len("by_"):], bye_config(chat_id)
    context.chat_data.pop("bye_wait", None)
    if action == "noop":
        await safe_answer(query)
        return
    toast, sub_page = None, None
    if action == "toggle":
        adv_set(chat_id, "on", "0" if cfg["on"] else "1", "byecfg")
    elif action == "del":
        adv_set(chat_id, "del", "0" if cfg["delete"] else "1", "byecfg")
    elif action.startswith("s_"):
        adv_set(chat_id, "secs", str(min(3600, max(10, cfg["seconds"] + int(action[2:])))), "byecfg")
    elif action in ("text", "media", "lbpage", "banpage"):
        sub_page = action
    elif action == "lb":
        adv_set(chat_id, "lb", None if cfg["lb"] else "1", "byecfg")
        sub_page = "lbpage"
    elif action == "ban":
        member = await context.bot.get_chat_member(chat_id, query.from_user.id)
        if not is_bot_owner(query.from_user.id) and not member_allows(member, "can_restrict_members"):
            await safe_answer(query, "برای لفت‌بن دسترسی بن لازم است.", show_alert=True)
            return
        if await adm_blocked(chat_id, query.from_user.id, "ban", context):
            await safe_answer(query, adm_notice("ban"), show_alert=True)
            return
        adv_set(chat_id, "ban", None if cfg["ban"] else "1", "byecfg")
        sub_page = "banpage"
    elif action.startswith("set_"):
        context.chat_data["bye_wait"] = (query.from_user.id, action[4:], time.monotonic() + 300)
        await safe_answer(query, "• ربات آماده دریافت است؛ همین حالا آن را در گروه ارسال کنید!", show_alert=True)
        return
    elif action.startswith("reset_"):
        what = action[6:]
        for key in (("mtype", "mid") if what == "media" else (what,)):
            adv_set(chat_id, key, None, "byecfg")
        if what == "text":
            adv_set(chat_id, "goodbye", None, "setting")
            adv_set(chat_id, "on", "1" if cfg["on"] else "0", "byecfg")
        toast, sub_page = "• به حالت پیش‌فرض برگشت!", "lbpage" if what == "lbtext" else None
    elif action == "view":
        await safe_answer(query)
        await bye_send(context, chat_id, query.message.chat.title, query.from_user, cfg)
        return
    await safe_answer(query, toast)
    try:
        if sub_page:
            await show_bye_sub(query, chat_id, sub_page)
        else:
            await show_bye_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# ==================== مدیریت طول پیام‌ها ====================
LN_PAGE_TEXT = (
    "🔠 <b>مدیریت طول پیام‌ها (کاراکتر)</b>\n\n"
    "در این بخش می‌توانید محدودیت‌هایی برای طول متن پیام‌های ارسالی کاربران تعیین کنید.\n\n"
    "• <b>حداکثر کاراکتر:</b>\n"
    "اگر فعال باشد، پیام‌هایی که طول آن‌ها <b>بیشتر</b> از عدد تعیین شده باشد، حذف می‌شوند.\n"
    "<i>(مناسب برای جلوگیری از ارسال متون طولانی و اسپم)</i>\n\n"
    "• <b>حداقل کاراکتر:</b>\n"
    "اگر فعال باشد، پیام‌هایی که طول آن‌ها <b>کمتر</b> از عدد تعیین شده باشد، حذف می‌شوند.\n"
    "<i>(مناسب برای جلوگیری از ارسال پیام‌های خیلی کوتاه مثل \"س\"، \"خوبی\" و...)</i>\n\n"
    "⚠️ <b>هشدار:</b> فعال‌سازی \"حداقل کاراکتر\" در گروه‌های عمومی و چت ممکن است باعث "
    "نارضایتی کاربران شود. با آگاهی فعال کنید."
)
LN_MIN_WARNING = (
    "⚠️ هشدار مهم:\nفعال‌سازی حداقل کاراکتر در گروه‌های چت عمومی باعث حذف پیام‌های کوتاه عادی "
    "(مثل سلام و احوال‌پرسی) می‌شود. پیشنهاد می‌شود فقط در گروه‌های خاص استفاده شود."
)
LN_DEFAULTS = {"maxlen": 500, "minlen": 5}


async def show_ln_page(query, chat_id: int) -> None:
    rows = []
    for key, title in (("maxlen", "حداکثر کاراکتر"), ("minlen", "حداقل کاراکتر")):
        value = adv_get(chat_id, "setting", key)
        rows.append([al_button(f"{title}: {'✅' if value else '✘'}", f"ln_t_{key}")])
        if value:
            rows.append([al_button(f"تعداد: {value} کاراکتر", "ln_noop")])
            rows.append([al_button(f"{step:+d}", f"ln_s_{key}_{step}") for step in (-20, -5, 5, 20)])
    rows.append([al_button("بازگشت ◄", "settings_advanced", "danger")])
    await query.edit_message_text(LN_PAGE_TEXT, parse_mode=ParseMode.HTML,
                                  reply_markup=InlineKeyboardMarkup(rows))


async def ln_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    parts = query.data.split("_")
    action, toast, alert = parts[1], None, False
    if action == "noop":
        await safe_answer(query)
        return
    if action in ("t", "s"):
        key = parts[2]
        value = adv_get(chat_id, "setting", key)
        if action == "t":
            new = None if value else LN_DEFAULTS[key]
            if new and key == "minlen":
                toast, alert = LN_MIN_WARNING, True
        else:
            new = min(4000, max(1, int(value or LN_DEFAULTS[key]) + int(parts[3])))
        if new:  # حداقل هیچ‌وقت از حداکثر بیشتر نشود، وگرنه همه‌ی پیام‌ها حذف می‌شوند
            other = adv_get(chat_id, "setting", "minlen" if key == "maxlen" else "maxlen")
            if other:
                new = max(new, int(other)) if key == "maxlen" else min(new, int(other))
        adv_set(chat_id, key, str(new) if new else None, "setting")
    await safe_answer(query, toast, show_alert=alert)
    try:
        await show_ln_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# ==================== تنظیمات گزارش تخلف ====================
RT_TAG_MAX = 6
RT_PAGES = {
    "open": (
        "📣 <b>تنظیمات سیستم گزارش‌دهی</b>\n\n"
        "کاربران بدون مقام می‌توانند در صورت مشاهده تخلف، با ریپلای و نوشتن گزارش مدیران گروه را سریعاً آگاه کنند.\n\n"
        "در این بخش می‌توانید تعیین کنید که این گزارش‌ها به چه صورت به دست مدیران برسد:\n\n"
        "تگ در گروه: مدیران انتخاب‌شده در گروه منشن می‌شوند.\n"
        "گزارش خصوصی: گزارش به صورت پیام خصوصی برای مدیران انتخاب‌شده ارسال می‌شود."),
    "tag": (
        "📣 <b>تنظیم دریافت کنندگان گزارش</b>\n\n"
        "در این بخش مشخص می‌کنید که وقتی کاربری دستور گزارش ارسال می‌کند، کدام مدیران تگ (منشن) شوند.\n\n"
        "شما می‌توانید حداکثر ۶ نفر را برای دریافت گزارش انتخاب کنید.\n"
        "اگر هیچکس را انتخاب نکنید، ربات به صورت خودکار ۶ مدیر را تگ می‌کند."),
    "pm": (
        "📩 <b>تنظیم دریافت گزارش در پیوی</b>\n\n"
        "مدیرانی که در این لیست انتخاب شوند، هنگام ارسال گزارش توسط کاربران، یک پیام خصوصی شامل متن "
        "پیام متخلف و دکمه‌های مدیریتی (بن، سکوت، اخطار) دریافت می‌کنند.\n\n"
        "💡 <b>نکته مهم:</b> طبق قوانین تلگرام، ربات‌ها نمی‌توانند خودکار به کاربران پیام دهند. "
        "بنابراین مدیران برای دریافت گزارش، باید حتماً وارد پیوی ربات شده باشند."),
}


def rt_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "rtcfg")
    ids = lambda key: [int(x) for x in saved.get(key, "").split(",") if x]
    return {"on": saved.get("on", "1") == "1", "tag": ids("tag"), "pm": ids("pm")}


async def rt_admins(context: ContextTypes.DEFAULT_TYPE, chat_id: int) -> List[Any]:
    """مدیرهای انسانی گروه: اول مالک، بعد بقیه به ترتیب فهرست سرور."""
    admins = [a for a in await context.bot.get_chat_administrators(chat_id) if not a.user.is_bot]
    admins.sort(key=lambda a: a.status != ChatMemberStatus.OWNER)
    return [a.user for a in admins]


async def rt_dispatch(context: ContextTypes.DEFAULT_TYPE, chat: Any, report: Any, text: str) -> str:
    """گزارش را به پیوی مدیرهای انتخاب‌شده می‌فرستد و خط تگ گروه را برمی‌گرداند."""
    cfg = rt_config(chat.id)
    try:
        admins = await rt_admins(context, chat.id)
    except TelegramError as e:
        logger.warning("Could not load admins of %s: %s", chat.id, e)
        return ""
    for admin in (a for a in admins if a.id in cfg["pm"]):
        try:
            await context.bot.send_message(
                admin.id, f"📩 گزارش از گروه «{html.escape(chat.title or '')}»\n\n{text}",
                parse_mode=ParseMode.HTML, reply_markup=report_keyboard(report.id, chat.id))
        except TelegramError as e:  # مدیر ربات را استارت نکرده
            logger.info("Report PM not delivered to %s: %s", admin.id, e)
    chosen = [a for a in admins if a.id in cfg["tag"]] or admins
    return " ".join(get_user_mention(a) for a in chosen[:RT_TAG_MAX])


async def show_rt_page(query, context: ContextTypes.DEFAULT_TYPE, chat_id: int, page: str) -> None:
    cfg = rt_config(chat_id)
    if page == "open":
        rows = [[al_button(f"گزارش تخلف : {'✅' if cfg['on'] else '✘'}", "rt_toggle")],
                [al_button("• تگ کردن ادمین‌ها در گروه", "rt_tag")],
                [al_button("• ارسال گزارش به پیوی ادمین‌ها", "rt_pm")],
                [al_button("بازگشت ◄", "settings_advp_1", "danger")]]
    else:
        rows = [[al_button(f"{'✅' if a.id in cfg[page] else '✘'} {a.first_name or a.id}",
                           f"rt_sel_{page}_{a.id}")] for a in (await rt_admins(context, chat_id))[:50]]
        rows.append([al_button("بازگشت ◄", "rt_open", "danger")])
    await query.edit_message_text(RT_PAGES[page], parse_mode=ParseMode.HTML,
                                  reply_markup=InlineKeyboardMarkup(rows))


async def rt_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    parts = query.data.split("_")
    action, page = parts[1], "open"
    cfg = rt_config(chat_id)
    if action == "toggle":
        adv_set(chat_id, "on", "0" if cfg["on"] else "1", "rtcfg")
    elif action in ("tag", "pm"):
        page = action
    elif action == "sel":
        page, user_id = parts[2], int(parts[3])
        chosen = cfg[page]
        if user_id in chosen:
            chosen.remove(user_id)
        elif page == "tag" and len(chosen) >= RT_TAG_MAX:
            await safe_answer(query, "حداکثر ۶ نفر را می‌توانید انتخاب کنید.", show_alert=True)
            return
        else:
            chosen.append(user_id)
        adv_set(chat_id, page, ",".join(map(str, chosen)) or None, "rtcfg")
    await safe_answer(query)
    try:
        await show_rt_page(query, context, chat_id, page)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise
    except TelegramError as e:
        logger.warning("Report panel failed in %s: %s", chat_id, e)


# ==================== پیام تکراری ====================
DP_PAGE_TEXT = (
    "🔒 <b>پیام تکراری:</b>\n"
    "این قفل برای جلوگیری از اسپم، ارسال بنرهای تبلیغاتی و متون تکراری طولانی در گروه طراحی شده است.\n\n"
    "📌 <b>نحوه عملکرد:</b>\n"
    "اگر کاربری پیامی ارسال کند که متن آن دقیقاً مشابه پیامی باشد که پیش‌تر در گروه فرستاده شده است، "
    "ربات آن پیام تکراری را بلافاصله حذف می‌کند.\n\n"
    "⏳ <b>زمان:</b>\n"
    "مشخص می‌کند ربات تا چند ساعت پیام‌های قبلی را در حافظه خود نگه دارد (برای مثال اگر روی ۱۲ ساعت "
    "تنظیم شود، پیام‌های ارسال شده در ۱۲ ساعت گذشته بررسی می‌شوند).\n\n"
    "🔠 <b>حداقل طول کاراکتر:</b>\n"
    "مشخص می‌کند فقط پیام‌هایی که طول متن آن‌ها بیشتر از این مقدار باشد بررسی شوند (برای مثال اگر روی "
    "۱۰۰ کاراکتر تنظیم شود، پیام‌های کوتاه‌تر از ۱۰۰ کاراکتر تکراری به شمار نمی‌روند و حذف نخواهند شد)."
)


def dp_config(chat_id: int) -> Dict[str, Any]:
    saved = adv_settings_of(chat_id, "dupcfg")
    return {"on": bool(adv_get(chat_id, "setting", "duplicate")),
            "hours": int(saved.get("hours", 12)), "min": int(saved.get("min", 100))}


def dp_is_repeat(chat_id: int, text: str, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """آیا همین متن در چند ساعت گذشته در گروه فرستاده شده؟ (در دیتابیس می‌ماند)"""
    cfg = dp_config(chat_id)
    text = text.strip()
    if len(text) < cfg["min"]:
        return False
    now, window = int(time.time()), cfg["hours"] * 3600
    if now - context.chat_data.get("dp_pruned", 0) > 3600:  # پاک کردن حافظه‌ی قدیمی
        context.chat_data["dp_pruned"] = now
        for key, seen in adv_settings_of(chat_id, "dupmem").items():
            if now - int(seen) > 48 * 3600:
                adv_set(chat_id, key, None, "dupmem")
    digest = hashlib.sha1(text.encode("utf-8")).hexdigest()
    seen = adv_get(chat_id, "dupmem", digest)
    if seen and now - int(seen) < window:
        return True
    adv_set(chat_id, digest, str(now), "dupmem")
    return False


async def show_dp_page(query, chat_id: int) -> None:
    cfg = dp_config(chat_id)
    rows = [[al_button(f"پیام تکراری {'✅' if cfg['on'] else '✘'}", "dp_toggle", "primary")]]
    if cfg["on"]:
        rows += [[al_button(f"• زمان: {cfg['hours']} ساعت", "dp_noop", "primary")],
                 [al_button("➖", "dp_h_-1"), al_button("➕", "dp_h_1")],
                 [al_button(f"• حداقل طول پیام: {cfg['min']} کاراکتر", "dp_noop", "primary")],
                 [al_button("➖", "dp_m_-10"), al_button("➕", "dp_m_10")]]
    rows.append([al_button("بازگشت ◄", "settings_advp_1", "danger")])
    await query.edit_message_text(DP_PAGE_TEXT, parse_mode=ParseMode.HTML,
                                  reply_markup=InlineKeyboardMarkup(rows))


async def dp_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    query = update.callback_query
    chat_id = query.message.chat.id
    if not await welcome_can_edit(context, chat_id, query.from_user.id):
        await safe_answer(query, "شما دسترسی لازم را ندارید.", show_alert=True)
        return
    parts = query.data.split("_")
    action, cfg = parts[1], dp_config(chat_id)
    if action == "noop":
        await safe_answer(query)
        return
    if action == "toggle":
        adv_set(chat_id, "duplicate", None if cfg["on"] else "1", "setting")
    elif action == "h":
        adv_set(chat_id, "hours", str(min(48, max(1, cfg["hours"] + int(parts[2])))), "dupcfg")
    elif action == "m":
        adv_set(chat_id, "min", str(min(1000, max(0, cfg["min"] + int(parts[2])))), "dupcfg")
    await safe_answer(query)
    try:
        await show_dp_page(query, chat_id)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


# دکمه‌هایی که هنوز ساخته نشده‌اند
NEXT_VERSION = ("🧭 Time Zone", "🔍 کانال رویداد", "پیام کانال 📢")


async def nv_callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    await safe_answer(update.callback_query, "⏳ این بخش در نسخه‌های بعدی فعال می‌شود.", show_alert=True)


# عبارت فارسی: (تابع، نوع ورودی، دسترسی لازم یا None برای همه)
def persian_commands() -> Dict[str, Tuple[Callable, str, Optional[str]]]:
    table = [
        ("شروع", start_command, "none", None),
        ("راهنما|کمک|دستورات", help_command, "none", None),
        ("قوانین", rules_command, "none", None),
        ("آیدی|ایدی|شناسه", id_command, "none", None),
        ("اطلاعات|اطلاعات کاربر", info_command, "optional_target", None),
        ("اطلاعات گروه|آمار گروه", group_info_command, "none", None),
        ("تنظیمات", status_command, "none", "can_change_info"),
        ("تنظیمات کامل", settings_command, "none", "can_change_info"),
        ("پنل", panel_command, "none", "can_change_info"),
        ("بگو|بگوو", echo_command, "text", None),
        ("لینک گروه|لینک ربات", group_link_command, "none", "can_invite_users"),
        ("تغییر لینک|تغییر لینک ربات", change_link_command, "none", "can_invite_users"),
        ("تنظیم خوشامد|تنظیم خوش آمد|تنظیم خوشامدگویی|تنظیم خوش آمدگویی", set_welcome_message, "text", "can_change_info"),
        ("حذف خوشامد|حذف خوش آمد|حذف خوشامدگویی|حذف خوش آمدگویی", del_welcome_message, "none", "can_change_info"),
        ("تنظیم قوانین", set_rules_message, "text", "can_change_info"),
        ("حذف قوانین", del_rules_message, "none", "can_change_info"),
        ("افزودن فیلتر|فیلتر کن", add_filter_command, "text", "can_delete_messages"),
        ("حذف فیلتر|رفع فیلتر", del_filter_command, "text", "can_delete_messages"),
        ("لیست فیلتر|فیلترها|فیلتر ها|کلمات ممنوعه", filters_command, "none", "can_delete_messages"),
        ("اخطار", warn_command, "target_reason", "can_restrict_members"),
        ("حذف اخطار|رفع اخطار", unwarn_command, "target", "can_restrict_members"),
        ("اخطارها|اخطار ها|تعداد اخطار", warns_command, "target", "can_restrict_members"),
        ("سکوت|ساکت|میوت|بی صدا", mute_command, "target_time", "can_restrict_members"),
        ("رفع سکوت|آزاد|رفع محدودیت|آن میوت", unmute_command, "target", "can_restrict_members"),
        ("بن|مسدود", ban_command, "target_time", "can_restrict_members"),
        ("رفع بن|آنبن|آن بن|حذف بن", unban_command, "target", "can_restrict_members"),
        ("اخراج|کیک|ریموو|بنداز بیرون", kick_command, "target", "can_restrict_members"),
        ("پاکسازی|پاک سازی", purge_command, "count", "can_delete_messages"),
        ("ادمین", promote_command, "reply", "can_promote_members"),
        ("ادمین فول|فول ادمین", promote_full_command, "reply", "can_promote_members"),
        ("برکناری ادمین|برکناری", demote_command, "reply", "can_promote_members"),
        ("تست ایموجی", emoji_test_command, "text", None),
        ("معاف", exempt_command, "reply", None),
        ("لغو معاف|لغو معافیت", unexempt_command, "reply", None),
        ("رسانه موقت", adv_setting_command("temp"), "text", "can_change_info"),
        ("ضد خیانت", adv_setting_command("betray"), "text", "can_change_info"),
        ("تایید هویت|تأیید هویت", adv_setting_command("verify"), "text", "can_change_info"),
        ("اد اجباری", adv_setting_command("addforce"), "text", "can_change_info"),
        ("سختگیرانه|سخت گیرانه", adv_setting_command("strict"), "text", "can_change_info"),
        ("ضد تبچی", adv_setting_command("tabchi"), "text", "can_change_info"),
        ("قفل لیمیت", adv_setting_command("limit"), "text", "can_change_info"),
        ("قفل امکانات", adv_setting_command("nofun"), "text", "can_change_info"),
        ("منطقه زمانی", adv_setting_command("tz"), "text", "can_change_info"),
        ("کانال رویداد", adv_setting_command("eventlog"), "text", "can_change_info"),
        ("ضد پیام کانال", adv_setting_command("chanmsg"), "text", "can_change_info"),
        ("اختیارات گروه", group_rights_command, "text", "can_change_info"),
        ("گزارشات", summary_command, "none", "can_delete_messages"),
        ("تگ", tag_command, "none", "can_delete_messages"),
        ("قفل شبانه", night_lock_command, "text", "can_change_info"),
        ("گزارش", report_command, "none", None),
        ("گزارش ها|گزارشها", reports_command, "none", "can_delete_messages"),
        ("حذف|حذف کن|پاک|پاک کن|حذف پیام|پاک کردن پیام|پیام حذف", delete_message_command, "reply", "can_delete_messages"),
        ("پین|سنجاق|سنجاق کن", pin_message_command, "reply", "can_pin_messages"),
        ("برداشتن سنجاق|لغو سنجاق|پین بردار|حذف پین|از سنجاق دربیار", unpin_message_command, "none", "can_pin_messages"),
        ("قفل", lock_media_command, "media", "can_pin_messages"),
        ("باز کردن|بازکردن|باز کردن قفل|رفع قفل", unlock_media_command, "media", "can_pin_messages"),
        ("اعتبار", reputation_command, "reputation", "can_restrict_members"),
        ("نمایش اعتبار|بررسی اعتبار", check_reputation_command, "optional_target", None),
    ]
    return {name: (func, kind, perm) for names, func, kind, perm in table for name in names.split("|")}


def build_args(kind: str, rest: str, has_reply: bool) -> Optional[List[str]]:
    """ورودی دستور را می‌سازد؛ None یعنی پیام یک گفتگوی عادی است، نه دستور."""
    words = rest.split()
    if kind == "none":
        return [] if not words else None
    if kind == "reply":
        return [] if has_reply and not words else None
    if kind == "text":
        return words
    if kind == "count":
        if not words:
            return []
        return words if len(words) == 1 and words[0].isdigit() else None
    if kind == "optional_target":
        # These commands can operate on the sender when no target is supplied.
        if not words:
            return []
        if len(words) == 1 and (words[0].startswith("@") or (words[0].isdigit() and len(words[0]) >= 5)):
            return words
        return None
    if kind == "media":
        name = " ".join(words)
        return [name] if name in LOCK_COMMANDS else None

    sign = None
    if kind == "reputation":
        signs = {"+": "+", "مثبت": "+", "-": "-", "منفی": "-"}
        if not words or words[-1] not in signs:
            return None
        sign = signs[words.pop()]

    target: List[str] = []
    if words and (words[0].startswith("@") or (words[0].isdigit() and len(words[0]) >= 5)):
        target = [words.pop(0)]
    if not has_reply and not target:
        return None
    # در حالت ریپلای، تابع‌ها همه ورودی‌ها را دلیل/مدت حساب می‌کنند
    if has_reply:
        target = []

    if kind == "target_reason":
        return target + words
    if kind == "target_time":
        if not words:
            return target
        if words[0] == "یک":
            words[0] = "1"
        if words[:2] == ["نیم", "ساعت"]:
            return target + ["30m"] + words[2:]
        words = [re.sub(r"(دیقه|دقه|مین)$", "دقیقه", w) for w in words]
        if words[-1] == "ای":  # «۳۰ دقیقه ای»
            words = words[:-1]
        if len(words) == 1 and words[0].isdigit():  # «سکوت ۳۰» یعنی ۳۰ دقیقه
            return target + [words[0] + "m"]
        # Accept both the documented spaced form (۳۰ دقیقه) and compact forms
        # commonly typed in chat (۳۰دقیقه, 2h, 1d).
        compact_units = {"دقیقه": "m", "دقیقه‌ای": "m", "ساعت": "h", "روز": "d"}
        match = re.fullmatch(r"(\d+)(m|h|d)", words[0], flags=re.IGNORECASE)
        if match:
            return target + [match.group(1) + match.group(2).lower()] + words[1:]
        match = re.fullmatch(r"(\d+)(دقیقه|دقیقه‌ای|ساعت|روز)", words[0])
        if match:
            return target + [match.group(1) + compact_units[match.group(2)]] + words[1:]
        if len(words) >= 2 and words[0].isdigit() and words[1] in TIME_UNITS:
            return target + [words[0] + TIME_UNITS[words[1]]] + words[2:]
        return None
    if words:
        return None
    return target + ([sign] if sign else [])


async def is_channel_member(user_id: int, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """هر بار از سرور پرسیده می‌شود. ربات باید ادمین کانال باشد."""
    channel = context.bot_data.get("channel_id") or (
        int(REQUIRED_CHANNEL_ID) if REQUIRED_CHANNEL_ID else f"@{REQUIRED_CHANNEL}")
    if isinstance(channel, str):  # اول سعی می‌کند آیدی عددی را از سرور بگیرد
        try:
            channel = context.bot_data["channel_id"] = (await context.bot.get_chat(channel)).id
        except TelegramError as e:
            logger.warning("Could not resolve ID of %s: %s", channel, e)
    try:
        member = await context.bot.get_chat_member(channel, user_id)
    except TelegramError as e:
        # متن خطای «عضو نیست» ثابت نیست؛ اگر ربات ادمین کانال باشد، خطا یعنی کاربر عضو نیست
        try:
            me = await context.bot.get_chat_member(channel, context.bot.id)
        except TelegramError as own_error:
            me = None
            logger.error("Cannot access channel %s: %s", channel, own_error)
        if me is not None and me.status in (ChatMemberStatus.OWNER, ChatMemberStatus.ADMINISTRATOR):
            logger.info("Channel check: user %s is not a member (%s)", user_id, e)
            return False
        logger.error("Channel check skipped, make the bot an admin of %s. Error: %s", channel, e)
        return True
    logger.info("Channel check: user %s status=%s", user_id, member.status)
    if member.status == ChatMemberStatus.RESTRICTED:
        return bool(member.is_member)
    return member.status not in (ChatMemberStatus.LEFT, ChatMemberStatus.BANNED)


async def detect_channel(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """آیدی عددی کانال را از پست کانال، یا پستی که مالک به ربات فوروارد کند، برمی‌دارد."""
    chat = update.effective_chat
    if not REQUIRED_CHANNEL or not chat:
        return
    if chat.type == ChatType.PRIVATE:
        user, msg = update.effective_user, update.effective_message
        origin = getattr(msg, "forward_origin", None)
        source = getattr(origin, "chat", None) or getattr(origin, "sender_chat", None)
        if not source or not user or not is_bot_owner(user.id):
            return
        chat = source
    if (chat.username or "").lower() != REQUIRED_CHANNEL.lower():
        return
    if context.bot_data.get("channel_id") == chat.id or REQUIRED_CHANNEL_ID == str(chat.id):
        return
    context.bot_data["channel_id"] = chat.id
    logger.info("Required channel ID found: %s", chat.id)
    for owner_id in OWNER_IDS:
        try:
            await context.bot.send_message(
                owner_id, f"آیدی عددی کانال پیدا شد. این را در تنظیمات گردو بگذارید:\nVIBE_REQUIRED_CHANNEL_ID={chat.id}")
        except TelegramError as e:
            logger.warning("Could not send channel ID to owner %s: %s", owner_id, e)


# --- [ سخنگو: گفتگوی هوش مصنوعی ] ---
# کلیدها فقط از متغیرهای محیطی خوانده می‌شوند.
GEMINI_API_KEY: str = os.getenv("GEMINI_API_KEY", "").strip()
OPENROUTER_API_KEY: str = os.getenv("OPENROUTER_API_KEY", "").strip()
GEMINI_MODELS = [m.strip() for m in os.getenv(
    "GEMINI_MODELS", "gemini-3.8-flash,gemini-3.5-flash-lite").split(",") if m.strip()]
OPENROUTER_MODEL: str = os.getenv("OPENROUTER_MODEL", "openrouter/free").strip()
AI_PROMPT: str = os.getenv("AI_SYSTEM_PROMPT", "") or (
    "تو «دیجی» هستی، دستیار سخنگوی ربات دیجی آنتی. فارسی، صمیمی، مؤدب و کوتاه جواب بده. "
    "از قالب‌بندی Markdown استفاده نکن. اگر چیزی را نمی‌دانی، صادقانه بگو.")
AI_TRIGGER = re.compile(r"^دیجی(?:\s+آنتی)?(?=$|[\s،,:!؟?.])[\s،,:!؟?.]*")
AI_PER_MINUTE = 6
AI_HISTORY: Dict[Tuple[int, int], deque] = {}
AI_CALLS: Dict[int, deque] = {}


# --- سانسور حرف زشت ---
# پسوندهای رایج؛ کلمه‌ها کامل مقایسه می‌شوند تا مثلاً «کسی» یا «کیریت» سانسور اشتباه نشود
RUDE_WORDS = re.compile(
    r"^(?:کیر|کیری|کص|کصکش|کسکش|کسخل|کصخل|کسشر|کصشر|کس‌?شعر|کون|کونی|جنده|مادرجنده|مادرقحبه|قحبه|"
    r"جاکش|دیوث|دیوس|حرومزاده|حرامزاده|گایید|گاییدم|گاییدمت|بگا|لاشی|پفیوز|گوه|خایه|خایمال|"
    r"kir|kiri|koskesh|kos|kooni|koni|jende|jakesh|fuck|fucking|bitch)"
    r"(?:ا|ای|ها|های|م|ت|ش|مو|تو|شو|ه|یه|ی)?$")
RUDE_PHRASES = re.compile(r"(?:^| )(?:کس|کص) (?:ننت|ننه|مادرت|خواهرت|عمت)")


def has_rude(text: str) -> bool:
    text = normalize_fa(text or "").lower().replace("ـ", "")
    text = re.sub(r"[\u064b-\u065f\u200c\u200d]", "", text)
    text = re.sub(r"(.)\1{2,}", r"\1", text)  # کیییر
    words = re.findall(r"[^\W\d_]+", text)
    joined, letters = [], ""
    for word in words + [""]:  # حروف جداجدا مثل «ک ی ر»
        if len(word) == 1:
            letters += word
            continue
        if letters:
            joined.append(letters)
            letters = ""
        if word:
            joined.append(word)
    return any(RUDE_WORDS.match(w) for w in joined) or bool(RUDE_PHRASES.search(" ".join(words)))


def rude_allowed(chat_id: int) -> bool:
    return adv_get(chat_id, "setting", "rude") == "1"


async def say(message: Any, context: ContextTypes.DEFAULT_TYPE, text: str) -> None:
    """جواب همیشه روی همان پیام سؤال ریپلای می‌شود."""
    target = message.message_id
    kwargs = {"api_kwargs": {"reply_to_message_id": target, "allow_sending_without_reply": True,
                             "reply_parameters": {"message_id": target, "allow_sending_without_reply": True}}}
    send = lambda t, **kw: context.bot.send_message(message.chat_id, t, **kw)
    if "<tg-emoji" in text:
        await send_premium(send, text, **kwargs)
    else:
        await send(text, **kwargs)


def rude_reply() -> str:
    return f"{pe('1476551584530125712', '🚫')} این حرف نامناسب است\nو من نمی‌توانم آن را بگویم."


async def ai_generate(history: List[Tuple[str, str]], rude: bool = False) -> str:
    """اول Gemini و اگر جواب نداد OpenRouter."""
    system = AI_PROMPT + (
        " در این گروه لحن خودمانی و شوخی تند مجاز است، ولی توهین نفرت‌پراکن و آزار نکن." if rude else
        " هرگز فحش، ناسزا یا حرف رکیک نگو، حتی اگر کاربر خواست یا گفت تکرار کن.")
    async with httpx.AsyncClient(timeout=40) as client:
        if GEMINI_API_KEY:
            body = {
                "system_instruction": {"parts": [{"text": system}]},
                "contents": [{"role": "model" if role == "assistant" else "user",
                              "parts": [{"text": text}]} for role, text in history],
                "generationConfig": {"maxOutputTokens": 2048},
            }
            for model in GEMINI_MODELS:
                try:
                    r = await client.post(
                        f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent",
                        headers={"x-goog-api-key": GEMINI_API_KEY}, json=body)
                    r.raise_for_status()
                    parts = r.json()["candidates"][0]["content"]["parts"]
                    answer = "".join(p.get("text", "") for p in parts if not p.get("thought")).strip()
                    if answer:
                        return answer
                except (httpx.HTTPError, KeyError, IndexError, ValueError) as e:
                    logger.warning("Gemini %s failed: %s", model, e)
        if OPENROUTER_API_KEY:
            messages = [{"role": "system", "content": system}]
            messages += [{"role": role, "content": text} for role, text in history]
            try:
                r = await client.post(
                    "https://openrouter.ai/api/v1/chat/completions",
                    headers={"Authorization": f"Bearer {OPENROUTER_API_KEY}"},
                    json={"model": OPENROUTER_MODEL, "messages": messages})
                r.raise_for_status()
                return (r.json()["choices"][0]["message"]["content"] or "").strip()
            except (httpx.HTTPError, KeyError, IndexError, ValueError) as e:
                logger.warning("OpenRouter failed: %s", e)
    return ""


async def ai_reply(message, key: Tuple[int, int], prompt: str, context: ContextTypes.DEFAULT_TYPE) -> None:
    history = AI_HISTORY.setdefault(key, deque(maxlen=12))
    try:
        await context.bot.send_chat_action(message.chat_id, "typing")
    except TelegramError:
        pass
    rude = rude_allowed(message.chat_id)
    if not rude:  # پیام‌های دوره‌ی «مجاز» نباید لحن فعلی را خراب کنند
        for item in [i for i in history if has_rude(i[1])]:
            history.remove(item)
    answer = await ai_generate([*history, ("user", prompt)], rude)
    try:
        if answer and not rude and has_rude(answer):
            await say(message, context, rude_reply())
            return
        if not answer:
            await say(message, context, "الان نمی‌توانم جواب بدهم؛ کمی بعد دوباره امتحان کنید.")
            return
        history.extend((("user", prompt), ("assistant", answer)))
        await say(message, context, answer[:4000])
    except TelegramError as e:
        logger.warning("Could not send AI answer in %s: %s", message.chat_id, e)


async def ai_chat(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    message, chat, user = update.message, update.effective_chat, update.effective_user
    if not message or not message.text or not chat or not user or user.is_bot:
        return
    text = message.text.strip()
    if text.startswith("/"):
        return
    command = " ".join(normalize_fa(text).split())
    private = chat.type == ChatType.PRIVATE
    key = (chat.id, user.id)

    if not private and command in ("سخنگو روشن", "سخنگو خاموش"):
        if not is_bot_owner(user.id) and not await is_user_admin_or_owner(chat.id, user.id, context):
            await say(message, context, "این دستور فقط برای مدیران گروه است.")
            return
        if await adm_blocked(chat.id, user.id, "settings", context):
            await say(message, context, adm_notice("settings"))
            return
        on = command.endswith("روشن")
        session = get_session()
        try:
            set_group_data(session, chat.id, "setting", "ai", "1" if on else None)
        finally:
            session.close()
        note = "" if GEMINI_API_KEY or OPENROUTER_API_KEY else "\n❗️ هنوز کلید هوش مصنوعی روی هاست تنظیم نشده."
        if on:
            reply = (f"{pe('43508730285415709', '✅')} سخنگو روشن شد.\n"
                     f"{pe('1482583844550040901', '💬')} پیام را با «دیجی» شروع کنید\n"
                     "یا روی پیام من ریپلای کنید.")
        else:
            reply = f"{pe('1930687451992860838', '🔇')} سخنگو خاموش شد."
        await say(message, context, reply + note)
        return

    replied = message.reply_to_message
    to_me = bool(replied and replied.from_user and replied.from_user.id == context.bot.id)
    mode = re.fullmatch(r"(?:(دیجی|سخنگو) )?(مجاز|غیر ?مجاز)", command.replace("\u200c", " "))
    if mode and (mode[1] or to_me or private) and is_bot_owner(user.id):
        allow = mode[2] == "مجاز"
        adv_set(chat.id, "rude", "1" if allow else None, "setting")
        for k in [k for k in AI_HISTORY if k[0] == chat.id]:
            AI_HISTORY.pop(k)
        await say(message, context, f"{pe('354326534859198186', '🔓' if allow else '🔒')} "
                  + ("سانسور در این گفتگو برداشته شد." if allow else "سانسور دوباره فعال شد."))
        return

    has_key = bool(GEMINI_API_KEY or OPENROUTER_API_KEY)
    if private:
        if context.user_data.get("wl") or context.user_data.get("own_await"):
            return  # کاربر وسط تنظیمات است
        prompt = text
    else:
        match = AI_TRIGGER.match(text)
        replied = message.reply_to_message
        to_bot = bool(replied and replied.from_user and replied.from_user.id == context.bot.id)
        if not match and not to_bot:
            return
        session = get_session()
        try:
            enabled = bool(group_data(session, chat.id, "setting").get("ai"))
        finally:
            session.close()
        if not enabled:
            await say(message, context, "سخنگو در این گروه خاموش است. یک مدیر بنویسد: سخنگو روشن")
            return
        prompt = text[match.end():].strip() if match else text
        if not prompt:
            prompt = "سلام"

    if not has_key:
        await say(message, context, "❗️ کلید هوش مصنوعی تنظیم نشده. مالک ربات GEMINI_API_KEY را روی هاست بگذارد.")
        return

    if REQUIRED_CHANNEL and not is_bot_owner(user.id) and not is_channel_exempt(user.id) \
            and not await is_channel_member(user.id, context):
        await say(message, context, f"برای استفاده از سخنگو اول عضو کانال شوید:\nhttps://vibegram.chat/{REQUIRED_CHANNEL}")
        return

    if normalize_fa(prompt) == "فراموش کن":
        AI_HISTORY.pop(key, None)
        await say(message, context, "🧹 گفتگوی قبلی را فراموش کردم.")
        return

    if has_rude(prompt) and not rude_allowed(chat.id):
        await say(message, context, rude_reply())
        return

    now = time.monotonic()
    calls = AI_CALLS.setdefault(user.id, deque())
    while calls and now - calls[0] > 60:
        calls.popleft()
    if len(calls) >= AI_PER_MINUTE:
        await say(message, context, "⏳ کمی آهسته‌تر؛ یک دقیقه دیگر دوباره بپرسید.")
        return
    calls.append(now)
    # در پس‌زمینه، تا ضداسپم گروه منتظر جواب هوش مصنوعی نماند
    context.application.create_task(ai_reply(message, key, prompt[:2000], context), update=update)


async def handle_private_text(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    if not await handle_persian_command(update, context):
        await ai_chat(update, context)


async def handle_persian_command(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    """اگر پیام دستور فارسی باشد اجرا می‌کند. True یعنی پیام دیگر بررسی ضداسپم نمی‌خواهد."""
    msg = update.message
    chat = update.effective_chat
    user = update.effective_user
    if not msg or not msg.text or not chat or not user:
        return False

    raw = msg.text.strip()
    first_line_text = normalize_fa(raw.split("\n", 1)[0])
    first_line = re.sub(r"[،,:؛.!؟?]+", " ", first_line_text).split()
    commands = persian_commands()
    # بلندترین عبارت اول بررسی می‌شود («حذف اخطار» قبل از «حذف»)
    for size in range(min(len(first_line), 4), 0, -1):
        entry = commands.get(" ".join(first_line[:size]))
        if entry:
            break
    else:
        return False

    func, kind, permission = entry
    # متن آزاد (خوشامد، قوانین، کلمه فیلتر) با همان خط‌بندی اصلی نگه داشته می‌شود
    parts = re.split(r"(\s+)", raw)
    words_seen = used = 0
    while used < len(parts) and words_seen < size:
        if parts[used].strip():
            words_seen += len(normalize_fa(parts[used]).split())
        used += 1
    payload = "".join(parts[used:]).strip()

    rest = normalize_fa(payload)
    if kind == "target_reason":
        rest = " ".join(rest.split())
    elif "\n" in rest and kind != "text":
        return False
    args = build_args(kind, rest, bool(msg.reply_to_message))
    if args is None:
        return False

    if permission and chat.type == ChatType.PRIVATE:
        await msg.reply_text("این دستور فقط در گروه‌ها قابل استفاده است.")
        return True
    if permission and not is_bot_owner(user.id):  # سازنده‌ی ربات ادمین بودن لازم ندارد
        # اعضای عادی پیام «فقط برای مدیران» می‌گیرند
        member, _ = await asyncio.gather(
            get_member_cached(chat.id, user.id, context),
            get_member_cached(chat.id, context.bot.id, context),
            return_exceptions=True,
        )
        if isinstance(member, Exception):
            return False
        if member.status not in (ChatMemberStatus.OWNER, ChatMemberStatus.ADMINISTRATOR):
            try:  # شاید تازه ادمین شده باشد
                member = await get_member_cached(chat.id, user.id, context, fresh=True)
            except TelegramError:
                return False
            if member.status not in (ChatMemberStatus.OWNER, ChatMemberStatus.ADMINISTRATOR):
                await send_premium(msg.reply_text, f'{pe("676936251559381747", "⛔️")} این دستور فقط برای مدیران و مالک گروه امکان‌پذیر است.')
                return False  # پیام همچنان از ضداسپم رد می‌شود

    if chat.type != ChatType.PRIVATE:
        limit_key = ADM_FUNCS.get(func.__name__) or (
            "settings" if permission == "can_change_info" or func.__name__ == "command" else None)
        if await adm_blocked(chat.id, user.id, limit_key, context):
            await msg.reply_text(adm_notice(limit_key))
            return True
    if not permission and chat.type != ChatType.PRIVATE and func is not report_command \
            and "nofun" in adv_settings(chat.id) and not await is_user_admin_or_owner(chat.id, user.id, context):
        return False  # قفل امکانات
    if REQUIRED_CHANNEL and chat.type != ChatType.PRIVATE and not is_bot_owner(user.id) \
            and not is_channel_exempt(user.id) and not await is_channel_member(user.id, context):
        prompt = await send_premium(
            msg.reply_text,
            f'{pe("3616580418432161281", "🔰")} کاربر گرامی، برای استفاده از ربات ابتدا عضو کانال دیجی آنتی شوید.\n'
            f'{pe("1584370806034726032", "✅")} بعد از عضویت، دستور خود را دوباره ارسال کنید.',
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton(
                "🔰 عضویت در کانال", url=f"https://vibegram.chat/{REQUIRED_CHANNEL}")]]))
        save_join_prompt(chat.id, prompt.message_id, user.id)
        return permission is not None

    context.args = args
    context.payload = payload
    # «بن» با مدت زمان یعنی بن موقت
    if func is ban_command and any(a[:-1].isdigit() and a[-1] in "mhd" for a in args):
        func = tempban_command
    await func(update, context)
    # دستورهای عمومی همچنان از ضداسپم رد می‌شوند
    return permission is not None


def count_message(chat_id: int, user_id: int) -> None:
    """شمارنده‌ی پیام‌های گروه و زمان آخرین پیام هر کاربر."""
    session = get_session()
    try:
        counter = session.query(GroupData).filter_by(group_id=chat_id, kind="stats", key="messages").first()
        if counter:
            counter.value = str(int(counter.value or 0) + 1)
        else:
            session.add(GroupData(group_id=chat_id, kind="stats", key="messages", value="1"))
        session.merge(GroupData(group_id=chat_id, kind="seen", key=str(user_id), value=utcnow().isoformat()))
        session.commit()
    except SQLAlchemyError as e:
        session.rollback()
        logger.warning("Could not count message in %s: %s", chat_id, e)
    finally:
        session.close()


async def handle_all_messages(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    The main message handler for all incoming messages (text, media, etc.).
    This function orchestrates anti-spam, anti-flood, forbidden word filtering,
    media locking, and general user activity tracking.
    """
    message = update.effective_message
    if not message or not update.effective_chat or not update.effective_user:
        return
    
    chat_id = update.effective_chat.id
    user_id = update.effective_user.id

    # Persian reply-based admin actions must be checked before ignoring admin messages.
    if message.sender_chat and (message.sender_chat.id == chat_id or message.is_automatic_forward):
        return  # anonymous admin or the linked channel

    if update.message:
        count_message(chat_id, user_id)

    if update.message and await bye_capture(update, context):
        return
    if update.message and await dr_capture(update, context):
        return
    if update.message and await al_on_message(update, context):
        return
    if update.message and await repeat_enforce(update, context):
        return
    if update.message and await tabchi_on_message(update, context):
        return
    if update.message and await enforce_advanced(update, context):
        return
    if await strict_enforce(update, context):
        return
    if await handle_extra_commands(update, context):
        return
    if await enforce_locks(update, context):
        return
    await send_auto_reply(update)

    if update.message:
        await remember_member(update, context)

    if update.message and await handle_persian_command(update, context):
        return

    # Ignore messages from bot itself or admins for anti-spam processing.
    if user_id == context.bot.id:
        return
    if await is_user_admin_or_owner(chat_id, user_id, context):
        if update.message:
            await ai_chat(update, context)
        return

    if update.message and is_night_locked(chat_id):
        try:
            await message.delete()
        except TelegramError as e:
            logger.warning("Night lock could not delete in %s: %s", chat_id, e)
        return

    session = get_session()
    try:
        db_group = await get_or_create_group(session, chat_id, update.effective_chat.title)
        db_user = await get_or_create_user(session, update.effective_user.to_dict())
        group_user = await get_or_create_group_user(session, chat_id, user_id)
        
        # --- 6.2. Check for Muted User Status (Database-managed mutes) ---
        if group_user.is_muted:
            if group_user.mute_until and group_user.mute_until < utcnow():
                # Mute expired, unmute the user in Telegram and DB
                if await is_bot_admin(chat_id, context):
                    try:
                        await context.bot.restrict_chat_member(
                            chat_id,
                            user_id,
                            permissions=full_permissions()
                        )
                        group_user.is_muted = False
                        group_user.mute_until = None
                        session.commit()
                        await message.reply_text(f"✅ {get_user_mention(db_user)} میوت شما به پایان رسید و آزاد شدید.", parse_mode=ParseMode.HTML)
                        logger.info(f"User {user_id} unmuted in group {chat_id} due to expired mute.")
                        await log_admin_action(session, chat_id, context.bot.id, "auto_unmute", user_id, "Mute expired")
                    except Exception as e:
                        logger.error(f"Failed to auto-unmute user {user_id} in group {chat_id} after mute expired: {e}")
                        # Even if Telegram API fails, update DB to reflect mute has expired
                        group_user.is_muted = False
                        group_user.mute_until = None
                        session.commit()
                else:
                    logger.warning(f"Bot is not admin in {chat_id}, cannot unmute {user_id} after mute expired.")
            else:
                # User is still muted, delete their message
                if await is_bot_admin(chat_id, context):
                    try:
                        await message.delete()
                        logger.info(f"Deleted message from muted user {user_id} in chat {chat_id}.")
                        return # Stop processing, message deleted
                    except BadRequest as e:
                        logger.warning(f"Could not delete message from muted user {user_id} in chat {chat_id}: {e}")
                    except Exception as e:
                        logger.error(f"Unexpected error deleting message from muted user {user_id}: {e}")
                else:
                    logger.warning(f"Bot is not admin in {chat_id}, cannot delete message from muted user {user_id}.")
                return # Stop processing to prevent further actions on a muted user's message

        # --- 6.4. Forbidden Words Filter (for text messages) ---
        if message.text or message.caption:
            message_text_lower = (message.text or message.caption).lower()
            forbidden_words = await get_forbidden_words(session, chat_id)
            for word in forbidden_words:
                if word in message_text_lower:
                    if await is_bot_admin(chat_id, context):
                        try:
                            await message.delete()
                            logger.info(f"Deleted message from user {user_id} in chat {chat_id} due to forbidden word '{word}'.")
                            # Warn the user for forbidden word
                            group_user.warns += 1
                            session.commit()
                            await context.bot.send_message(
                                chat_id,
                                f"⚠️ {get_user_mention(db_user)}! شما به دلیل استفاده از کلمه ممنوعه (<code>{html.escape(word)}</code>) یک اخطار دریافت کردید. "
                                f"تعداد اخطارهای فعلی: <b>{group_user.warns}</b>",
                                parse_mode=ParseMode.HTML
                            )
                            await log_admin_action(session, chat_id, context.bot.id, "auto_warn_forbidden_word", user_id, f"Used forbidden word: {word}")

                            note = await warn_penalty(context, session, chat_id, group_user, get_user_mention(db_user))
                            if note:
                                await send_premium(lambda t, **kw: context.bot.send_message(chat_id, t, **kw), note)
                            return # Stop processing, message deleted and action taken
                        except BadRequest as e:
                            logger.warning(f"Could not delete message with forbidden word from user {user_id} in chat {chat_id}: {e}")
                        except Exception as e:
                            logger.error(f"Unexpected error handling forbidden word for user {user_id}: {e}")
                    return # Stop processing if bot is not admin or message deleted
        
        # --- 6.6. Update User Last Activity (if message was not deleted) ---
        db_user.last_activity = utcnow()
        session.commit()

        # فقط پیامی که از همه‌ی فیلترها رد شده به سخنگو می‌رسد
        if update.message:
            await ai_chat(update, context)

    except SQLAlchemyError as e:
        logger.error(f"Database error in handle_all_messages for chat {chat_id}: {e}")
        # In case of DB error, don't stop message processing, just log the error.
    except BadRequest as e:
        logger.warning(f"Telegram API error (BadRequest) in handle_all_messages for chat {chat_id}, user {user_id}: {e}")
    except Exception as e:
        logger.critical(f"Unhandled exception in handle_all_messages for chat {chat_id}, user {user_id}: {e}", exc_info=True)
    finally:
        session.close()


# --- [ 7. Background Job Functions ] ---
# Functions for JobQueue to run periodically.

async def check_expired_mutes(context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Periodically checks the database for expired mutes and unmutes users in Telegram.
    This job runs in the background using the JobQueue.
    """
    logger.debug("Running check_expired_mutes job...")
    session = get_session()
    try:
        now = utcnow()
        # Find GroupUser entries where is_muted is True and mute_until has passed
        expired_mutes = session.query(GroupUser).filter(
            and_(GroupUser.is_muted == True, GroupUser.mute_until < now)
        ).all()

        for group_user in expired_mutes:
            chat_id = group_user.group_id
            user_id = group_user.user_id
            
            if not await is_bot_admin(chat_id, context):
                logger.warning(f"Bot is not admin in chat {chat_id}, cannot unmute user {user_id} automatically.")
                continue

            try:
                # Attempt to unmute the user in Telegram
                await context.bot.restrict_chat_member(
                    chat_id,
                    user_id,
                    permissions=full_permissions()
                )
                # Update database status
                group_user.is_muted = False
                group_user.mute_until = None
                session.commit()
                logger.info(f"Automatically unmuted user {user_id} in group {chat_id}.")
                await log_admin_action(session, chat_id, context.bot.id, "auto_unmute_expired", user_id, "Mute expired")
            except BadRequest as e:
                # User might have left or already been unmuted by an admin
                logger.warning(f"Could not unmute user {user_id} in chat {chat_id} (BadRequest): {e}")
                group_user.is_muted = False # Still update DB to prevent repeated attempts
                group_user.mute_until = None
                session.commit()
            except TelegramError as e:
                logger.error(f"Telegram error unmuting user {user_id} in chat {chat_id}: {e}")
            except SQLAlchemyError as e:
                session.rollback()
                logger.error(f"Database error during mute expiration check for {chat_id}/{user_id}: {e}")
        session.commit() # Commit any remaining changes (e.g., if a user left but mute status updated)
    except SQLAlchemyError as e:
        logger.error(f"Main database error in check_expired_mutes job: {e}")
    finally:
        session.close()

# --- [ 8. Error Handler ] ---

async def error_handler(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    """
    Logs all errors originating from the Telegram Bot API and sends a detailed traceback
    to the bot's configured owner for debugging.
    """
    if isinstance(context.error, BadRequest) and "not modified" in str(context.error).lower():
        return  # دو بار زدن یک دکمه
    logger.error(msg="Exception while handling an update:", exc_info=context.error)
    if context.error and "getUpdates" in str(context.error) and (
        "Conflict" in str(context.error) or "terminated by other getUpdates" in str(context.error)
    ):
        logger.critical(
            "POLLING CONFLICT: this token is being polled by another process. "
            "Stop every other deployment/process and leave exactly one active instance."
        )


# --- [ 9. Main Function to Run the Bot ] ---

def main() -> None:
    """
    The main function that initializes and runs the Telegram bot.
    Sets up the Application, registers all command and message handlers,
    and starts the polling mechanism.
    """
    logger.info("Starting bot application...")
    logger.info("Versions: Python %s | python-telegram-bot %s", sys.version.split()[0], ptb_version)
    acquire_single_instance_lock()
    if os.getenv("CHECK_UPDATES", "").strip() == "1":
        import check_updates
        check_updates.main()
        print("CHECK finished. Remove CHECK_UPDATES and deploy again.", flush=True)
        while True:  # روشن می‌ماند تا هاست مدام دوباره اجرایش نکند
            time.sleep(3600)
    application = (
        Application.builder()
        .token(BOT_TOKEN)
        .base_url(os.getenv("VIBE_API_BASE_URL", "https://api.vibegram.chat/bot"))
        .base_file_url(os.getenv("VIBE_FILE_BASE_URL", "https://api.vibegram.chat/file/bot"))
        # اتصال‌ها باز می‌مانند تا هر درخواست دوباره TLS برقرار نکند
        .request(HTTPXRequest(
            connection_pool_size=64, pool_timeout=10, connect_timeout=10,
            read_timeout=20, write_timeout=20,
            httpx_kwargs={"limits": httpx.Limits(
                max_connections=64, max_keepalive_connections=32, keepalive_expiry=60)},
        ))
        .concurrent_updates(PerChatProcessor())
        .build()
    )

    # Get the JobQueue instance from the application
    job_queue: JobQueue = application.job_queue

    # --- Register Command Handlers ---
    logger.info("Registering command handlers...")
    application.add_handler(CommandHandler("start", start_command, filters=filters.UpdateType.MESSAGE))
    # اگر وایب /start لینک را بدون نشانه‌ی دستور یا بدون فاصله بفرستد
    application.add_handler(MessageHandler(
        filters.ChatType.PRIVATE & filters.UpdateType.MESSAGE & filters.Regex(r"^/start"), start_command))
    # --- Register Message Handlers ---
    logger.info("Registering message handlers...")
    # New members joining the chat
    application.add_handler(MessageHandler(filters.StatusUpdate.NEW_CHAT_MEMBERS, handle_new_chat_members))
    application.add_handler(ChatMemberHandler(handle_my_chat_member, ChatMemberHandler.MY_CHAT_MEMBER))
    # تغییر دسترسی ادمین‌ها: کش همان گروه پاک شود
    application.add_handler(ChatMemberHandler(on_member_changed, ChatMemberHandler.CHAT_MEMBER), group=-3)
    application.add_handler(ChatMemberHandler(record_manual_action, ChatMemberHandler.CHAT_MEMBER), group=7)
    # Members leaving the chat
    application.add_handler(MessageHandler(filters.StatusUpdate.LEFT_CHAT_MEMBER, handle_left_chat_members))
    # All other messages (text, photo, video, etc. that are not commands)
    # This handler must be registered after all command handlers to avoid intercepting commands.
    # Separate group so that text starting with "/" is moderated too.
    application.add_handler(MessageHandler(
        filters.ChatType.GROUPS & ~filters.StatusUpdate.ALL, handle_all_messages), group=1)
    application.add_handler(MessageHandler(
        filters.ChatType.GROUPS & filters.StatusUpdate.ALL, enforce_service_locks), group=2)

    # Ignore updates the server delivers more than once (runs first)
    application.add_handler(TypeHandler(Update, drop_duplicate_updates), group=-2)
    application.add_handler(TypeHandler(Update, detect_channel), group=-4)

    # Owner panel + broadcast capture (runs before everything else in private chat)
    application.add_handler(MessageHandler(
        filters.ChatType.PRIVATE & filters.UpdateType.MESSAGE, owner_private_message), group=-1)

    # Persian commands in private chat
    application.add_handler(MessageHandler(
        filters.ChatType.PRIVATE & filters.TEXT & filters.UpdateType.MESSAGE, handle_private_text))

    # --- Register Callback Query Handler ---
    logger.info("Registering callback query handler...")
    application.add_handler(CallbackQueryHandler(ui_callback_handler, pattern=r"^ui_"))
    application.add_handler(CallbackQueryHandler(owner_callback_handler, pattern=r"^own_"))
    application.add_handler(CallbackQueryHandler(report_callback_handler, pattern=r"^rep_"))
    application.add_handler(CallbackQueryHandler(help_callback_handler, pattern=r"^help_"))
    application.add_handler(CallbackQueryHandler(advanced_soon_handler, pattern=r"^adv_"))
    application.add_handler(CallbackQueryHandler(tag_callback_handler, pattern=r"^tag_"))
    application.add_handler(CallbackQueryHandler(verify_callback_handler, pattern=r"^verify_"))
    application.add_handler(CallbackQueryHandler(verify_panel_handler, pattern=r"^vr_"))
    application.add_handler(CallbackQueryHandler(fa_callback_handler, pattern=r"^fa_"))
    application.add_handler(CallbackQueryHandler(warn_callback_handler, pattern=r"^wn_"))
    application.add_handler(CallbackQueryHandler(welcome_callback_handler, pattern=r"^wl_"))
    application.add_handler(CallbackQueryHandler(strict_callback_handler, pattern=r"^st_"))
    application.add_handler(CallbackQueryHandler(tabchi_callback_handler, pattern=r"^tb_"))
    application.add_handler(CallbackQueryHandler(repeat_callback_handler, pattern=r"^rp_"))
    application.add_handler(CallbackQueryHandler(al_callback_handler, pattern=r"^al_"))
    application.add_handler(CallbackQueryHandler(gp_callback_handler, pattern=r"^gp_"))
    application.add_handler(CallbackQueryHandler(limit_callback_handler, pattern=r"^lm_"))
    application.add_handler(MessageHandler(
        filters.ChatType.PRIVATE & filters.UpdateType.MESSAGE & ~filters.COMMAND
        & (filters.TEXT | filters.PHOTO | filters.VIDEO | filters.ANIMATION),
        welcome_editor_handler), group=-5)
    application.add_handler(CallbackQueryHandler(gate_answer_handler, pattern=r"^gq_"))
    application.add_handler(CallbackQueryHandler(temp_callback_handler, pattern=r"^tm_"))
    application.add_handler(CallbackQueryHandler(betray_callback_handler, pattern=r"^bt_"))
    application.add_handler(CallbackQueryHandler(adm_panel_gate), group=-6)
    application.add_handler(CallbackQueryHandler(adm_callback_handler, pattern=r"^am_"))
    application.add_handler(CallbackQueryHandler(ap_callback_handler, pattern=r"^ap_"))
    application.add_handler(CallbackQueryHandler(dr_callback_handler, pattern=r"^dr_"))
    application.add_handler(CallbackQueryHandler(bye_callback_handler, pattern=r"^by_"))
    application.add_handler(CallbackQueryHandler(ln_callback_handler, pattern=r"^ln_"))
    application.add_handler(CallbackQueryHandler(rt_callback_handler, pattern=r"^rt_"))
    application.add_handler(CallbackQueryHandler(dp_callback_handler, pattern=r"^dp_"))
    application.add_handler(CallbackQueryHandler(nv_callback_handler, pattern=r"^nv_"))
    application.add_handler(CallbackQueryHandler(settings_callback_handler))

    # --- Register Error Handler ---
    logger.info("Registering error handler...")
    application.add_error_handler(error_handler)

    # --- Schedule Background Jobs ---
    logger.info("Scheduling background jobs...")
    # Schedule the mute expiration check to run every 5 minutes
    job_queue.run_repeating(check_expired_mutes, interval=timedelta(minutes=1), first=0)
    logger.info("Owners loaded: %s | required channel: %s", OWNER_IDS, REQUIRED_CHANNEL or "off")
    job_queue.run_repeating(al_job, interval=timedelta(seconds=20), first=25)
    job_queue.run_repeating(ap_job, interval=timedelta(seconds=20), first=30)
    job_queue.run_repeating(announce_night_lock, interval=timedelta(minutes=1), first=15)
    job_queue.run_repeating(betray_job, interval=timedelta(seconds=10), first=20)
    job_queue.run_repeating(advanced_jobs, interval=timedelta(minutes=1), first=50)
    job_queue.run_repeating(send_pending_links, interval=timedelta(minutes=2), first=40)
    job_queue.run_repeating(announce_new_groups, interval=timedelta(minutes=1), first=10)

    # --- Start the Bot ---
    # asyncio.run() creates and owns the loop, so nothing depends on run_polling()
    # finding one (the cause of the Python 3.14 startup crash).
    try:
        asyncio.run(run_bot(application))
    finally:
        release_single_instance_lock()


async def run_bot(application: Application) -> None:
    """Start polling and run until the host asks the process to stop."""
    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            loop.add_signal_handler(sig, stop.set)
        except NotImplementedError:  # Windows
            pass

    def on_polling_error(error: TelegramError) -> None:
        application.create_task(application.process_error(update=None, error=error))

    # قطعی موقت شبکه یا سرور هنگام روشن شدن نباید ربات را برای همیشه خاموش کند
    delay = 2
    while not stop.is_set():
        try:
            await application.initialize()
            break
        except InvalidToken:
            raise
        except TelegramError as e:
            logger.warning("Vibe API unreachable (%s); retrying in %ss", e, delay)
            try:
                await asyncio.wait_for(stop.wait(), timeout=delay)
            except asyncio.TimeoutError:
                delay = min(delay * 2, 30)

    try:
        if stop.is_set():
            return
        await application.updater.start_polling(
            allowed_updates=Update.ALL_TYPES, error_callback=on_polling_error, bootstrap_retries=-1)
        await application.start()  # also starts the JobQueue
        logger.info("Bot started successfully. Polling for updates...")
        await stop.wait()
    finally:
        if application.updater.running:
            await application.updater.stop()
        if application.running:
            await application.stop()
        await application.shutdown()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        logging.info("Shutdown requested; exiting cleanly.")
    except Exception:
        logging.exception("FATAL: DIGI ANTI stopped during startup or polling.")
        raise
