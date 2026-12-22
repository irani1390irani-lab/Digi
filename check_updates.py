"""بررسی می‌کند وایب offset در getUpdates را رعایت می‌کند یا نه. توکن چاپ نمی‌شود."""
import json
import os
import urllib.error
import urllib.parse
import urllib.request

try:
    from dotenv import load_dotenv
    load_dotenv()
except ImportError:
    pass

TOKEN = (os.getenv("VIBE_BOT_TOKEN") or os.getenv("BOT_TOKEN", "")).strip()
BASE = os.getenv("VIBE_API_BASE_URL", "https://api.vibegram.chat/bot")


def call(method, post=False, **params):
    data = urllib.parse.urlencode(params)
    url = f"{BASE}{TOKEN}/{method}"
    request = (urllib.request.Request(url, data=data.encode()) if post
               else urllib.request.Request(url + ("?" + data if data else "")))
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return json.load(response)
    except urllib.error.HTTPError as error:
        return {"ok": False, "description": f"HTTP {error.code}: {error.read()[:200]!r}"}
    except Exception as error:
        return {"ok": False, "description": type(error).__name__}


def updates(label, post=False, **params):
    reply = call("getUpdates", post=post, timeout=0, **params)
    if not reply.get("ok"):
        print(label, "ERROR:", reply.get("description"))
        return None
    ids = [u["update_id"] for u in reply["result"]]
    print(label, f"count={len(ids)}", f"first={ids[:1]}", f"last={ids[-1:]}",
          f"sorted={ids == sorted(ids)}")
    return ids


def main():
    info = call("getWebhookInfo").get("result") or {}
    print("webhook set:", bool(info.get("url")), "| pending:", info.get("pending_update_count"))
    ids = updates("1) before:", limit=100)
    if not ids:
        print("RESULT: queue is empty or unreadable. Send /start to the bot, then run again.")
        return
    offset = max(ids) + 1
    for label, post in (("2) POST offset:", True), ("3) GET offset:", False)):
        after = updates(label, post=post, offset=offset, limit=100)
        if after is not None and not set(after) & set(ids):
            print("RESULT: offset works with", "POST" if post else "GET")
            return
    print("4) clearing queue:", call("deleteWebhook", post=True, drop_pending_updates="true").get("ok"))
    after = updates("5) after clear:", limit=100)
    if after is not None and not set(after) & set(ids):
        print("RESULT: offset ignored, but clearing works")
    else:
        print("RESULT: server keeps the same updates; report this to Vibe support")


if __name__ == "__main__":
    main()
