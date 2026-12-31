"""
CRYPTO NEWS + EVENTS + ENTRY-PLANNER BOT  (v2, signals only - never places orders)

What it does
  1. Live news + market-mover signals (LONG/SHORT) with SL / TP1 / TP2
  2. 30-day event calendar with LIVE countdown clocks (auto-edited Telegram board)
     and reminders (24h / 6h / 1h / 15m / 5m / NOW)
  3. /entry COIN  -> multi-timeframe analysis with exact future entry zone,
     timeframe, SL, targets, confidence grade, historical check and the reasons
  4. /spot        -> which coins look best to accumulate in SPOT, with buy tranches
  5. Daily morning digest, performance stats (in R), circuit breaker, event blackout

Chat with the bot in Telegram:  /help
"""

import os
import re
import json
import math
import calendar
import time
import hashlib
import traceback
import xml.etree.ElementTree as ET
from datetime import datetime, timezone, timedelta, date
from email.utils import parsedate_to_datetime
from urllib.parse import quote_plus
from zoneinfo import ZoneInfo

import ccxt
import numpy as np
import pandas as pd
import requests

from strategy import load_strategy


# ============================================================
# CONFIGURATION
# ============================================================

TOKEN = os.environ.get("TELEGRAM_TOKEN")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID")
STATE_FILE = os.environ.get("STATE_FILE", "news_state.json")
CUSTOM_EVENTS_FILE = os.environ.get("CUSTOM_EVENTS_FILE", "events_custom.json")
COINMARKETCAL_KEY = os.environ.get("COINMARKETCAL_KEY")      # optional (free key)

# Your local time zone is shown next to UTC everywhere (change with env LOCAL_TZ)
LOCAL_TZ_NAME = os.environ.get("LOCAL_TZ", "Asia/Karachi")
try:
    LOCAL_TZ = ZoneInfo(LOCAL_TZ_NAME)
except Exception:
    LOCAL_TZ_NAME, LOCAL_TZ = "UTC", timezone.utc
try:
    ET_TZ = ZoneInfo("America/New_York")
except Exception:
    ET_TZ = timezone(timedelta(hours=-5))

# Coins watched 24/7 for live news signals. (/entry works for ANY coin on OKX.)
COINS = {
    "BTC": {"names": ["bitcoin"], "query": "Bitcoin"},
    "ETH": {"names": ["ethereum", "ether"], "query": "Ethereum"},
    "SOL": {"names": ["solana"], "query": "Solana"},
    "BNB": {"names": ["bnb chain", "binance coin"], "query": "BNB"},
    "XRP": {"names": ["ripple"], "query": "XRP Ripple"},
    "DOGE": {"names": ["dogecoin"], "query": "Dogecoin"},
    "ADA": {"names": ["cardano"], "query": "Cardano"},
    "AVAX": {"names": ["avalanche"], "query": "Avalanche AVAX"},
    "LINK": {"names": ["chainlink"], "query": "Chainlink"},
    "TON": {"names": ["toncoin"], "query": "Toncoin"},
    "SUI": {"names": ["sui network"], "query": "Sui SUI"},
    "PEPE": {"names": ["pepe coin"], "query": "Pepe coin"},
}

TF = "5m"
POLL = 45                          # seconds between market scans
CMD_POLL = 2                       # seconds between Telegram command checks
RUN_SECONDS = 345 * 60             # fits inside a 6h GitHub Actions job

GENERAL_NEWS_INTERVAL = 180        # RSS feeds
COIN_NEWS_INTERVAL = 600           # Google News per coin
DERIV_INTERVAL = 300               # funding / open interest
FNG_INTERVAL = 1800                # fear & greed
HTF_INTERVAL = 300                 # 1h trend refresh for live signals
DAILY_REPORT_INTERVAL = 24 * 3600
MORNING_HOUR_UTC = int(os.environ.get("MORNING_HOUR_UTC", "3"))   # daily digest hour

NEWS_MAX_AGE_MIN = 90              # ignore older headlines

# ---- Signal rules ----
MIN_SCORE = 6                      # out of ~13
MIN_SCORE_GAP = 2                  # winner must beat other side by this
MAX_ACTIVE_SIGNALS = 3
MAX_SIGNALS_PER_DAY = 12
COOLDOWN_MIN = 90                  # per coin + direction
WATCH_COOLDOWN_MIN = 30
SEND_WATCH_ALERTS = True           # high-impact news with no price reaction yet
SIGNAL_EXPIRY_HOURS = 24

BTC_BLOCK_1H = 1.5                 # % BTC move that blocks opposite alt signals
MAX_EXTENDED_1H = 8.0              # skip if already moved this much in 1h

# ---- Risk guards (new) ----
BREAKER_LOSSES = 3                 # this many SL in a row pauses new signals
BREAKER_PAUSE_HOURS = 3
DAILY_LOSS_LIMIT_R = -3.0          # stop sending signals for the day below this
BLACKOUT_BEFORE_MIN = 15           # no new signals this long before a big event
BLACKOUT_AFTER_MIN = 10            # ...and this long after it

# ---- Levels ----
MIN_STOP_PCT = 0.006
MAX_STOP_PCT = 0.04
TP1_R = 1.5
TP2_R = 3.0

# ---- Suggested size (information only) ----
ACCOUNT_SIZE = float(os.environ.get("ACCOUNT_SIZE", "100"))
RISK_PCT = 0.005                   # 0.5% = 0.50 USDT on a 100 USDT account
LEVERAGE = 3                       # isolated; alts are volatile
MAX_MARGIN_PER_TRADE = 20.0
FEE_RATE = 0.0005

# ---- Events / countdown ----
EVENT_DAYS = 30
EVENT_REFRESH = 1800               # rebuild event list every 30 min
FF_REFRESH = 6 * 3600              # weekly macro calendar refresh
BOARD_EDIT_SEC = int(os.environ.get("BOARD_EDIT_SEC", "20"))        # live clock tick
BOARD_EDIT_FAST_SEC = int(os.environ.get("BOARD_EDIT_FAST_SEC", "5"))   # when an event is <10 min away
BOARD_MAX_ROWS = 12
# (seconds-before, label): reminder steps. Impact-3 events use all, impact-2 only the last four.
REMINDER_STEPS = [(86400, "24 HOURS"), (21600, "6 HOURS"), (3600, "1 HOUR"),
                  (900, "15 MINUTES"), (300, "5 MINUTES"), (0, "NOW")]

# ---- Spot scanner ----
SPOT_UNIVERSE_SIZE = 40
SPOT_MIN_QUOTE_VOL = 3_000_000     # 24h USDT volume filter (liquidity)
SPOT_CACHE_SEC = 1800

# ---- Market alerts / quiet hours ----
MARKET_ALERT_INTERVAL = 300
QUIET_HOURS = os.environ.get("QUIET_HOURS", "")     # local hours, e.g. "2-7": alerts arrive silently

RSS_FEEDS = [
    ("CoinDesk", "https://www.coindesk.com/arc/outboundfeeds/rss/"),
    ("Cointelegraph", "https://cointelegraph.com/rss"),
    ("Decrypt", "https://decrypt.co/feed"),
    ("The Block", "https://www.theblock.co/rss.xml"),
    ("Bitcoin Magazine", "https://bitcoinmagazine.com/.rss/full/"),
]

STABLES = {"USDT", "USDC", "DAI", "FDUSD", "TUSD", "USDP", "PYUSD", "USDG", "USDE",
           "USDD", "EURT", "EUR", "GUSD", "BUSD", "USTC", "XAUT", "PAXG", "USD1"}
WRAPPED = {"WBTC", "WETH", "STETH", "WSTETH", "WEETH", "BTCB", "CBBTC", "CBETH", "RETH"}

# ---- Self-improvement ----
# Extra score needed per side (0 = same rules for both). strategy.json overrides
# the signal settings above; improve.py changes that file once a day.
LONG_EXTRA_SCORE = 0
SHORT_EXTRA_SCORE = 0
globals().update(load_strategy())

START_TS = time.time()


# ============================================================
# EXCHANGE / HTTP
# ============================================================

exchange = ccxt.okx({"enableRateLimit": True, "timeout": 15000})

session = requests.Session()
session.headers.update({"User-Agent": "Mozilla/5.0 (NewsSignalBot/2.0)"})


# ============================================================
# TELEGRAM
# ============================================================

def tg(method, data=None, timeout=15, retries=2):
    """Raw Telegram call. Returns the parsed JSON dict or None."""
    if not TOKEN:
        return None
    url = f"https://api.telegram.org/bot{TOKEN}/{method}"
    for attempt in range(retries + 1):
        try:
            r = session.post(url, data=data or {}, timeout=timeout)
            try:
                j = r.json()
            except Exception:
                j = {"ok": False, "description": r.text[:200]}
            if r.status_code == 429:
                wait = (j.get("parameters") or {}).get("retry_after", 3)
                time.sleep(min(float(wait) + 0.5, 30))
                continue
            return j
        except Exception as e:
            print(f"Telegram {method} error:", str(e)[:100])
            time.sleep(1 + attempt)
    return None


def split_message(msg, limit=3900):
    """Split on line boundaries so we never cut a line in half."""
    if len(msg) <= limit:
        return [msg]
    chunks, cur = [], ""
    for line in msg.split("\n"):
        while len(line) > limit:                     # pathological long line
            if cur:
                chunks.append(cur)
                cur = ""
            chunks.append(line[:limit])
            line = line[limit:]
        if len(cur) + len(line) + 1 > limit:
            chunks.append(cur)
            cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    if cur:
        chunks.append(cur)
    return chunks


def quiet_now():
    m = re.fullmatch(r"(\d{1,2})-(\d{1,2})", QUIET_HOURS.strip())
    if not m:
        return False
    a, b = int(m.group(1)), int(m.group(2))
    h = datetime.now(LOCAL_TZ).hour
    return (a <= h < b) if a < b else (h >= a or h < b)


def keyboard(buttons):
    """buttons = [[(text, callback_data), ...], ...]"""
    if not buttons:
        return None
    return json.dumps({"inline_keyboard": [[{"text": t, "callback_data": d} for t, d in row] for row in buttons]})


MENU_ROWS = [
    ["🌍 Market", "📅 Events", "⏱ Timer"],
    ["🔎 Entry plan", "💱 Spot", "🧩 Sectors"],
    ["⚖️ Compare", "🧪 Backtest", "🗓 Outlook"],
    ["📌 Signals", "📊 Stats", "❓ Help"],
]


def menu_markup():
    """Permanent buttons at the bottom of the chat (Telegram 'reply keyboard')."""
    return json.dumps({"keyboard": [[{"text": t} for t in row] for row in MENU_ROWS],
                       "resize_keyboard": True, "is_persistent": True,
                       "input_field_placeholder": "Tap a button or type a coin, e.g. SOL"})


def tg_upload(method, data, files, timeout=40):
    if not TOKEN:
        return None
    try:
        r = session.post(f"https://api.telegram.org/bot{TOKEN}/{method}", data=data, files=files, timeout=timeout)
        return r.json()
    except Exception as e:
        print(f"Telegram {method} upload error:", str(e)[:100])
        return None


def send_photo(path, caption="", chat_id=None, buttons=None):
    chat_id = chat_id or CHAT_ID
    data = {"chat_id": chat_id, "caption": caption[:1000]}
    if buttons:
        data["reply_markup"] = keyboard(buttons)
    with open(path, "rb") as f:
        j = tg_upload("sendPhoto", data, {"photo": f})
    ok = bool(j and j.get("ok"))
    if not ok:
        print("sendPhoto failed:", (j or {}).get("description"))
    return ok


def send_alert(msg, chat_id=None):
    """Signals / market alerts: silent (no sound) during your quiet hours."""
    return send(msg, chat_id, silent=quiet_now())


def send(msg, chat_id=None, return_id=False, silent=False, buttons=None, markup=None):
    """Send a message (auto-split). Returns True/False, or the first message_id."""
    chat_id = chat_id or CHAT_ID
    if not TOKEN or not chat_id:
        print("ERROR: TELEGRAM_TOKEN or TELEGRAM_CHAT_ID is missing.")
        print(msg[:500])
        return None if return_id else False

    ok, first_id = True, None
    chunks = split_message(msg)
    for ci, chunk in enumerate(chunks):
        payload = {"chat_id": chat_id, "text": chunk, "disable_web_page_preview": "true"}
        if silent:
            payload["disable_notification"] = "true"
        if ci == len(chunks) - 1:
            if markup:
                payload["reply_markup"] = markup            # persistent menu keyboard
            elif buttons:
                payload["reply_markup"] = keyboard(buttons)
        j = tg("sendMessage", payload)
        if not j or not j.get("ok"):
            print("Telegram send failed:", (j or {}).get("description"))
            ok = False
        elif first_id is None:
            first_id = (j.get("result") or {}).get("message_id")
        time.sleep(0.15)
    return first_id if return_id else ok


def edit_message(chat_id, message_id, text):
    """Returns 'ok' | 'same' | 'gone' | 'fail'."""
    j = tg("editMessageText", {"chat_id": chat_id, "message_id": message_id,
                               "text": text[:4000], "disable_web_page_preview": "true"},
           retries=1)
    if j and j.get("ok"):
        return "ok"
    desc = ((j or {}).get("description") or "").lower()
    if "not modified" in desc:
        return "same"
    if "not found" in desc or "can't be edited" in desc or "message to edit" in desc:
        return "gone"
    return "fail"


# ============================================================
# HELPERS
# ============================================================

def safe_float(v, default=None):
    try:
        f = float(v)
        return default if math.isnan(f) else f
    except Exception:
        return default


def pct(new, old):
    if new is None or old in (None, 0):
        return None
    return (new - old) / old * 100


def fmt_pct(v, d=2):
    return "N/A" if v is None else f"{v:+.{d}f}%"


def fmt_price(p):
    if p is None:
        return "N/A"
    if p >= 100:
        return f"{p:,.2f}"
    if p >= 1:
        return f"{p:.4f}"
    if p >= 0.01:
        return f"{p:.5f}"
    return f"{p:.8f}"


def fmt_qty(q):
    return f"{q:,.0f}" if q >= 1000 else f"{q:.4f}"


def fmt_big(v):
    if v is None:
        return "N/A"
    for unit, div in (("B", 1e9), ("M", 1e6), ("K", 1e3)):
        if abs(v) >= div:
            return f"{v / div:.1f}{unit}"
    return f"{v:.0f}"


def now_utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


def today_str():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


def side_emoji(side):
    return "🟢" if side == "LONG" else "🔴"


def utc_dt(ts):
    return datetime.fromtimestamp(ts, timezone.utc)


def fmt_when(ts):
    """'Wed 09 Dec 19:00 UTC | 00:00 PKT (Thu 10 Dec)'"""
    u = utc_dt(ts)
    s = u.strftime("%a %d %b %H:%M UTC")
    if LOCAL_TZ_NAME.upper() != "UTC":
        l = u.astimezone(LOCAL_TZ)
        extra = "" if l.date() == u.date() else f" ({l.strftime('%a %d %b')})"
        s += f" | {l.strftime('%H:%M %Z')}{extra}"
    return s


def fmt_countdown(sec, with_seconds=True):
    """Live clock text: '2d 03h 14m 20s' / '03:14:20' / '14:20'."""
    sec = int(sec)
    if sec < 0:
        return "LIVE"
    d, rem = divmod(sec, 86400)
    h, rem = divmod(rem, 3600)
    m, s = divmod(rem, 60)
    if d > 0:
        return f"{d}d {h:02d}h {m:02d}m {s:02d}s" if with_seconds else f"{d}d {h:02d}h {m:02d}m"
    if h > 0:
        return f"{h:02d}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def short_title(t, n=34):
    t = re.split(r" \+ | \(", t)[0]
    return t if len(t) <= n else t[:n - 1].rstrip() + "…"


def tf_seconds(tf):
    return {"1m": 60, "5m": 300, "15m": 900, "30m": 1800, "1h": 3600,
            "4h": 14400, "1d": 86400}.get(tf, 3600)


# ============================================================
# STATE
# ============================================================

def default_state():
    return {
        "active": [], "closed": [], "log": [],
        "seen": {}, "cooldown": {}, "watch_cd": {},
        "counter": 0, "last_daily_report": 0,
        "day": {"date": today_str(), "count": 0, "watch": 0},
        # --- new in v2 ---
        "tg_offset": 0,
        "board": {},                 # {"chat_id":..., "message_id":...}
        "event_alerts": {},          # "eventid:step" -> ts
        "ff_cache": {"ts": 0, "items": []},
        "cmc_cache": {"ts": 0, "items": []},
        "custom_events": [],         # added with /addevent
        "last_morning": "",
        "breaker_until": 0,
        "mkt_alerts": {},            # market-alert de-duplication
        "last_outlook": "",
    }


def load_state():
    state = default_state()
    try:
        if os.path.exists(STATE_FILE):
            with open(STATE_FILE) as f:
                state.update(json.load(f))
            print("State loaded.")
    except Exception:
        traceback.print_exc()
    return state


def save_state(state):
    try:
        state["log"] = state["log"][-3000:]
        state["closed"] = state["closed"][-1500:]
        cutoff = time.time() - 6 * 3600
        state["seen"] = {k: v for k, v in state["seen"].items() if v > cutoff}
        state["event_alerts"] = {k: v for k, v in state["event_alerts"].items()
                                 if v > time.time() - 3 * 86400}
        state["mkt_alerts"] = {k: v for k, v in state.get("mkt_alerts", {}).items()
                               if v > time.time() - 3 * 86400}
        tmp = STATE_FILE + ".tmp"
        with open(tmp, "w") as f:
            json.dump(state, f)
        os.replace(tmp, STATE_FILE)
    except Exception:
        traceback.print_exc()


def ensure_day(state):
    if state["day"]["date"] != today_str():
        state["day"] = {"date": today_str(), "count": 0, "watch": 0}


# ============================================================
# NEWS: SENTIMENT KEYWORDS  (regex, weight)
# ============================================================

BULLISH_RAW = [
    (r"\betf\b.*\bapprov\w+|\bapprov\w+.*\betf\b", 3),
    (r"\b(binance|coinbase|upbit|robinhood|okx|bybit)\b.*\b(list|lists|listing|adds)\b", 2.5),
    (r"\bpartnership\b|\bpartners? with\b", 1.5),
    (r"\bmainnet\b", 1),
    (r"\bupgrade\b", 1),
    (r"\badoption\b", 1),
    (r"\b(surge[sd]?|soar(s|ed)?|skyrocket\w*|jumps?|rall(y|ies|ied))\b", 1.5),
    (r"\b(record high|all-time high|new high)\b", 2),
    (r"\bbreakout\b", 1.5),
    (r"\bbuyback\b", 1.5),
    (r"\binflows?\b", 1.5),
    (r"\bbullish\b", 1),
    (r"\brate cuts?\b", 2),
    (r"\b(acquires?|buys|purchases?)\b", 1),
    (r"\bapproved?\b|\bapproves\b", 1),
    (r"\bstrategic (bitcoin |crypto )?reserve\b", 2),
    (r"\b(token )?burns?\b|\bburned\b", 1),
    (r"\b(etf)\b.*\b(launch(es|ed)?|debut\w*)\b", 1.5),
]

BEARISH_RAW = [
    (r"\b(hack(ed|s)?|exploit(ed|s)?|drain(ed)?|stolen|breach(ed)?)\b", 3),
    (r"\brug ?pull\b", 3),
    (r"\bdelist(s|ed|ing)?\b", 3),
    (r"\b(sec|cftc|doj)\b.*\b(sues?|charges?|lawsuit|probe|investigat\w+)\b", 3),
    (r"\blawsuit\b|\bsues?\b|\bsued\b", 2),
    (r"\b(ban|bans|banned|banning)\b", 2),
    (r"\b(crash(es|ed)?|plunge[sd]?|plummet\w*|tumbles?|collapse[sd]?)\b", 2),
    (r"\b(dump(s|ed)?|sell-?off)\b", 1.5),
    (r"\bliquidat\w+", 1),
    (r"\boutflows?\b", 1.5),
    (r"\b(fraud|scam|ponzi)\b", 2.5),
    (r"\b(bankrupt\w*|insolven\w*)\b", 3),
    (r"\b(halts?|suspends?|outage|paused)\b", 2),
    (r"\b(token )?unlocks?\b", 1),
    (r"\brate hikes?\b", 2),
    (r"\b(rejects?|rejected|denies|denied)\b", 1.5),
    (r"\barrest\w*", 2),
    (r"\bbearish\b", 1),
    (r"\btariffs?\b", 1),
    (r"\bwithdrawals? (halted|suspended|paused)\b", 3),
    (r"\b(depeg\w*|de-peg\w*)\b", 3),
    (r"\bshutdown\b|\bshuts? down\b", 2),
]

BULLISH = [(re.compile(p, re.I), w) for p, w in BULLISH_RAW]
BEARISH = [(re.compile(p, re.I), w) for p, w in BEARISH_RAW]

MACRO = re.compile(
    r"\b(fed|federal reserve|fomc|cpi|inflation|interest rates?|rate (cut|hike)s?|"
    r"tariffs?|treasury|jobs report|powell|sec|etf|crypto regulation|stablecoin bill)\b",
    re.I,
)

RUMOR = re.compile(r"\b(rumou?rs?|unconfirmed|fake|hoax|alleged(ly)?|speculat\w+)\b", re.I)

COIN_PATTERNS = {}
for _sym, _info in COINS.items():
    names = "|".join(re.escape(n) for n in _info["names"])
    COIN_PATTERNS[_sym] = (
        re.compile(r"\b(" + names + r")\b", re.I),
        re.compile(r"(?<![A-Za-z])" + _sym + r"(?![A-Za-z])"),
    )


def detect_coins(title):
    found = []
    for sym, (name_re, tick_re) in COIN_PATTERNS.items():
        if name_re.search(title) or tick_re.search(title):
            found.append(sym)
    return found


def score_headline(title):
    score, hits = 0.0, []
    for rx, w in BULLISH:
        if rx.search(title):
            score += w
            hits.append(f"+{rx.pattern[:18]}")
    for rx, w in BEARISH:
        if rx.search(title):
            score -= w
            hits.append(f"-{rx.pattern[:18]}")
    if score and RUMOR.search(title):          # unconfirmed stories count half
        score *= 0.5
        hits.append("rumour-guard")
    return max(-5.0, min(5.0, score)), hits


# ============================================================
# NEWS: FETCHING
# ============================================================

NEWS_ITEMS = {}          # id -> item (in memory, last ~90 min)
RT = {"first_news": True, "last_general": 0, "last_coin": 0}


def fetch_rss(url, source, hint_coin=None):
    items = []
    try:
        r = session.get(url, timeout=12)
        root = ET.fromstring(r.content)
    except Exception as e:
        print(f"RSS error {source}:", str(e)[:120])
        return items

    for it in root.iter("item"):
        title = (it.findtext("title") or "").strip()
        link = (it.findtext("link") or "").strip()
        pub = it.findtext("pubDate")
        if not title or not pub:
            continue
        try:
            ts = parsedate_to_datetime(pub).timestamp()
        except Exception:
            continue

        src = source
        if source == "Google News" and " - " in title:
            title, src = title.rsplit(" - ", 1)

        coins = detect_coins(title)
        if not coins and hint_coin:
            coins = [hint_coin]
        if not coins and MACRO.search(title):
            coins = ["MARKET"]
        if not coins:
            continue

        score, hits = score_headline(title)
        items.append({
            "id": hashlib.sha1(title.lower().encode()).hexdigest()[:16],
            "title": title, "link": link, "source": src,
            "ts": ts, "coins": coins, "score": score, "hits": hits,
        })
    return items


def update_news(state):
    """Fetch feeds, keep fresh items, return NEW high-impact items."""
    now = time.time()
    fetched = []

    if now - RT["last_general"] >= GENERAL_NEWS_INTERVAL:
        for source, url in RSS_FEEDS:
            fetched += fetch_rss(url, source)
        RT["last_general"] = now

    if now - RT["last_coin"] >= COIN_NEWS_INTERVAL:
        for sym, info in COINS.items():
            q = quote_plus(f"{info['query']} crypto when:1d")
            url = f"https://news.google.com/rss/search?q={q}&hl=en-US&gl=US&ceid=US:en"
            fetched += fetch_rss(url, "Google News", hint_coin=sym)
            time.sleep(0.3)
        RT["last_coin"] = now

    new_high = []
    max_age = NEWS_MAX_AGE_MIN * 60

    for item in fetched:
        if now - item["ts"] > max_age or item["ts"] > now + 300:
            continue
        NEWS_ITEMS[item["id"]] = item

        if item["id"] not in state["seen"]:
            state["seen"][item["id"]] = now
            # first fetch of each run only fills the memory (no spam on start)
            if not RT["first_news"] and abs(item["score"]) >= 3:
                new_high.append(item)

    RT["first_news"] = False

    for k in [k for k, v in NEWS_ITEMS.items() if now - v["ts"] > max_age]:
        del NEWS_ITEMS[k]

    return new_high


def news_for(coin):
    """Time-decayed sentiment for a coin + top headlines."""
    now = time.time()
    total, used = 0.0, []

    for it in NEWS_ITEMS.values():
        if coin not in it["coins"] or it["score"] == 0:
            continue
        age = (now - it["ts"]) / 60
        decay = 1.0 if age < 30 else 0.6 if age < 60 else 0.3
        total += it["score"] * decay
        used.append(it)

    market = 0.0
    for it in NEWS_ITEMS.values():
        if "MARKET" in it["coins"]:
            age = (now - it["ts"]) / 60
            decay = 1.0 if age < 30 else 0.6 if age < 60 else 0.3
            market += it["score"] * decay
    market = max(-4.0, min(4.0, market))

    total = max(-6.0, min(6.0, total + 0.3 * market))
    used.sort(key=lambda x: abs(x["score"]), reverse=True)
    return {"score": total, "items": used[:3], "market": market}


# ============================================================
# MARKET DATA
# ============================================================

DF_CACHE = {}


def get_df(symbol, timeframe=TF, limit=200, retries=2):
    last_err = None
    for attempt in range(retries + 1):
        try:
            raw = exchange.fetch_ohlcv(symbol, timeframe, limit=limit)
            if raw:
                return pd.DataFrame(raw, columns=["time", "open", "high", "low", "close", "volume"])
        except Exception as e:
            last_err = e
            time.sleep(0.8 * (attempt + 1))
    raise last_err or RuntimeError(f"No candles for {symbol} {timeframe}")


def get_df_cached(symbol, timeframe, limit=300, ttl=120):
    key = (symbol, timeframe, limit)
    hit = DF_CACHE.get(key)
    if hit and time.time() - hit[0] < ttl:
        return hit[1]
    df = add_indicators(get_df(symbol, timeframe, limit))
    DF_CACHE[key] = (time.time(), df)
    if len(DF_CACHE) > 400:                       # keep memory small
        for k in sorted(DF_CACHE, key=lambda k: DF_CACHE[k][0])[:100]:
            DF_CACHE.pop(k, None)
    return df


def get_df_deep(symbol, timeframe, pages=2, limit=300):
    """Older history for the back-test. Falls back to a single page on any problem."""
    df = get_df(symbol, timeframe, limit)
    try:
        step = tf_seconds(timeframe) * 1000
        for _ in range(pages - 1):
            first = int(df["time"].iloc[0])
            raw = exchange.fetch_ohlcv(symbol, timeframe, since=first - limit * step, limit=limit)
            if not raw:
                break
            older = pd.DataFrame(raw, columns=df.columns)
            older = older[older["time"] < first]
            if older.empty:
                break
            df = pd.concat([older, df]).drop_duplicates("time").sort_values("time").reset_index(drop=True)
    except Exception as e:
        print("deep history:", str(e)[:80])
    return df


def add_indicators(df):
    df = df.copy()
    c = df["close"]
    df["ema_fast"] = c.ewm(span=9, adjust=False).mean()
    df["ema_slow"] = c.ewm(span=21, adjust=False).mean()
    df["ema_trend"] = c.ewm(span=50, adjust=False).mean()
    df["ema9"], df["ema21"], df["ema50"] = df["ema_fast"], df["ema_slow"], df["ema_trend"]
    df["ema200"] = c.ewm(span=200, adjust=False).mean()

    delta = c.diff()
    gain = delta.clip(lower=0).ewm(alpha=1 / 14, adjust=False).mean()
    loss = (-delta.clip(upper=0)).ewm(alpha=1 / 14, adjust=False).mean()
    df["rsi"] = 100 - 100 / (1 + gain / loss.replace(0, np.nan))

    tr = pd.concat([
        df["high"] - df["low"],
        (df["high"] - c.shift()).abs(),
        (df["low"] - c.shift()).abs(),
    ], axis=1).max(axis=1)
    df["atr"] = tr.ewm(alpha=1 / 14, adjust=False).mean()

    macd = c.ewm(span=12, adjust=False).mean() - c.ewm(span=26, adjust=False).mean()
    df["macd"] = macd
    df["macd_sig"] = macd.ewm(span=9, adjust=False).mean()
    df["macd_hist"] = df["macd"] - df["macd_sig"]

    mid = c.rolling(20).mean()
    sd = c.rolling(20).std()
    df["bb_mid"], df["bb_up"], df["bb_lo"] = mid, mid + 2 * sd, mid - 2 * sd
    df["vol_ma"] = df["volume"].rolling(20).mean()
    return df


def coin_metrics(df):
    if df is None or len(df) < 60:
        return None

    c, live = df.iloc[-2], df.iloc[-1]
    if pd.isna(c["atr"]) or pd.isna(c["rsi"]):
        return None

    vol_avg = df["volume"].iloc[-26:-2].mean()
    vr = float(c["volume"] / vol_avg) if vol_avg and vol_avg > 0 else None
    price = float(live["close"])

    if c["ema_fast"] > c["ema_slow"] > c["ema_trend"] and c["close"] > c["ema_slow"]:
        trend = "UP"
    elif c["ema_fast"] < c["ema_slow"] < c["ema_trend"] and c["close"] < c["ema_slow"]:
        trend = "DOWN"
    else:
        trend = "MIXED"

    return {
        "price": price,
        "ch5": pct(float(c["close"]), float(c["open"])),
        "ch15": pct(price, float(df.iloc[-5]["close"])),
        "ch1h": pct(price, float(df.iloc[-14]["close"])),
        "vr": vr,
        "rsi": float(c["rsi"]),
        "atr": float(c["atr"]),
        "trend": trend,
        "candle_up": c["close"] > c["open"],
    }


DERIV = {}
OI_HIST = {}
FNG = {"value": None, "label": None, "ts": 0}
HTF = {}                 # coin -> 1h trend info for live signals
LAST_PRICE = {}          # coin -> last scan price


def fetch_deriv(coin):
    """Funding + open interest for one coin (works for any OKX swap)."""
    sym = f"{coin}/USDT:USDT"
    d = {"funding": None, "oi": None, "oi_change": None}
    try:
        fr = exchange.fetch_funding_rate(sym)
        d["funding"] = safe_float(fr.get("fundingRate"))
    except Exception as e:
        print(f"Funding {coin}:", str(e)[:80])

    try:
        oi = exchange.fetch_open_interest(sym)
        val = safe_float(oi.get("openInterestValue")) or safe_float(oi.get("openInterestAmount"))
        if val:
            d["oi"] = val
            hist = OI_HIST.setdefault(coin, [])
            hist.append((time.time(), val))
            OI_HIST[coin] = [x for x in hist if time.time() - x[0] < 4200]
            old = [x for x in OI_HIST[coin] if time.time() - x[0] >= 900]
            if old:
                d["oi_change"] = pct(val, old[0][1])
    except Exception as e:
        print(f"OI {coin}:", str(e)[:80])
    return d


def update_derivs():
    for coin in COINS:
        DERIV[coin] = fetch_deriv(coin)


def update_fng():
    try:
        r = session.get("https://api.alternative.me/fng/?limit=1", timeout=10)
        data = r.json()["data"][0]
        FNG["value"] = int(data["value"])
        FNG["label"] = data["value_classification"]
        FNG["ts"] = time.time()
    except Exception as e:
        print("F&G error:", str(e)[:80])


def update_htf():
    """1h trend for each live-signal coin (new in v2: stops fighting the bigger trend)."""
    for coin in COINS:
        try:
            df = get_df_cached(f"{coin}/USDT", "1h", 120, ttl=240)
            c = df.iloc[-2]
            price = float(df.iloc[-1]["close"])
            if c["ema21"] > c["ema50"] and price > c["ema21"]:
                trend = "UP"
            elif c["ema21"] < c["ema50"] and price < c["ema21"]:
                trend = "DOWN"
            else:
                trend = "MIXED"
            HTF[coin] = {"trend": trend, "rsi": float(c["rsi"])}
        except Exception as e:
            print(f"HTF {coin}:", str(e)[:80])


# ============================================================
# EVENTS: 30-DAY CALENDAR + LIVE COUNTDOWN CLOCKS
# ============================================================
#
# Sources (merged, de-duplicated):
#   1. Built-in verified schedule (FOMC / CPI / PPI / jobs report / options expiry)
#      -> keep the lists below up to date once a year (links in the README comment).
#   2. Live macro calendar (ForexFactory JSON feed, current + next week, USD only)
#   3. events_custom.json in the repo   +   /addevent in Telegram
#   4. CoinMarketCal (listings, upgrades, unlocks...)  - only if COINMARKETCAL_KEY is set
#
# FOMC dates: https://www.federalreserve.gov/monetarypolicy/fomccalendars.htm
# BLS dates : https://www.bls.gov/schedule/news_release/
#
# Decision day of each FOMC meeting (statement 14:00 ET, press conference 14:30 ET).
# (date, rate_vote, has_projections)   Oct-2027 is a strategy-only meeting (no rate vote).
FOMC_DECISIONS = [
    ("2026-12-09", True, True),
    ("2027-01-27", True, False),
    ("2027-03-17", True, True),
    ("2027-04-28", True, False),
    ("2027-06-09", True, True),
    ("2027-07-28", True, False),
    ("2027-09-15", True, True),
    ("2027-10-27", False, False),
    ("2027-11-17", True, True),
]

# All 08:30 ET.  CPI / PPI dates are from the official BLS release calendar.
CPI_DATES = ["2026-12-10", "2027-01-13", "2027-02-11", "2027-03-10", "2027-04-13",
             "2027-05-12", "2027-06-10", "2027-07-14", "2027-08-11", "2027-09-14",
             "2027-10-14", "2027-11-10", "2027-12-10"]
PPI_DATES = ["2026-12-15", "2027-01-14", "2027-02-12"]
PCE_DATES = ["2026-12-23", "2027-01-28"]            # BEA Personal Income & Outlays (PCE), 08:30 ET
NFP_VERIFIED = {"2026-12-04", "2027-01-08", "2027-02-05", "2027-04-02", "2027-12-03"}

DEDUP_CATS = {"FOMC", "CPI", "PPI", "NFP", "PCE"}       # built-in wins over the live feed
MACRO_CATS = {"FOMC", "CPI", "PPI", "NFP", "PCE"}  # used for the trading blackout

CAT_NOTE = {
    "FOMC": "Fed rate decision (statement 14:00 ET) then press conference 14:30 ET. The biggest "
            "scheduled volatility driver - BTC often swings 2-5% in hours. No fresh leverage 30 min "
            "before; let the first 2-3 candles pass after the release.",
    "CPI": "US inflation. Hotter than forecast = bearish (fewer cuts), cooler = bullish. Violent "
           "two-way spikes in the first minutes - wait for the candle close.",
    "PPI": "US producer prices (inflation pipeline). Usually a smaller move than CPI, but it can "
           "extend the CPI reaction.",
    "NFP": "US jobs report. Strong jobs + hot wages = bearish for risk; weak jobs can be bullish "
           "(rate-cut hopes) or bearish (recession fear). Expect a fast spike.",
    "PCE": "Fed's preferred inflation gauge. Medium impact, mostly confirms CPI.",
    "MINUTES": "FOMC minutes. Usually calm, but hawkish/dovish wording can move the market.",
    "EXPIRY": "Deribit options expiry at 08:00 UTC. Price often pins to 'max pain' before expiry and "
              "moves sharply after. Quarterly expiries are the largest.",
    "UNLOCK": "Token unlock: new supply can pressure that coin; often priced in 1-3 days before.",
    "UPGRADE": "Network upgrade / mainnet: 'buy the rumour, sell the news' is common.",
    "LISTING": "Exchange listing: usually a spike then fade; do not chase the first candle.",
    "GDP": "US GDP. Medium impact.",
    "OTHER": "",
}


def _mk_event(title, ts, impact, category, coin=None, source="", note=None,
              est=False, forecast=None, previous=None):
    return {
        "id": hashlib.sha1(f"{category}|{title}|{int(ts)}".encode()).hexdigest()[:8],
        "title": title, "ts": float(ts), "impact": impact, "category": category,
        "coin": coin, "source": source, "note": CAT_NOTE.get(category, "") if note is None else note,
        "est": est, "forecast": forecast, "previous": previous,
    }


def _et_ts(d, hh, mm):
    """date + ET wall-clock -> UTC timestamp (handles DST)."""
    return datetime(d.year, d.month, d.day, hh, mm, tzinfo=ET_TZ).timestamp()


def _parse_date(s):
    return datetime.strptime(s, "%Y-%m-%d").date()


def nfp_release_date(year, month):
    """Jobs report for data-month `month`: third Friday after the week containing the 12th."""
    ref = date(year, month, 12)
    sat = ref + timedelta(days=(5 - ref.weekday()) % 7)
    rel = sat + timedelta(days=6 + 14)
    if (rel.month, rel.day) == (1, 1):          # New Year's Day -> following Friday
        rel += timedelta(days=7)
    return rel


def last_friday(year, month):
    d = date(year, month, calendar.monthrange(year, month)[1])
    while d.weekday() != 4:
        d -= timedelta(days=1)
    return d


def builtin_events(start_ts, end_ts):
    out = []

    for ds, vote, proj in FOMC_DECISIONS:
        d = _parse_date(ds)
        ts = _et_ts(d, 14, 0)
        if vote:
            title = "FOMC Rate Decision + press conference" + (" (new projections)" if proj else "")
            out.append(_mk_event(title, ts, 3, "FOMC", "BTC", "Federal Reserve"))
        else:
            out.append(_mk_event("FOMC strategy meeting (no rate vote)", ts, 2, "FOMC", "BTC",
                                 "Federal Reserve", note="Strategy discussion only - no rate decision."))
        out.append(_mk_event("FOMC Minutes released", _et_ts(d + timedelta(days=21), 14, 0), 2,
                             "MINUTES", "BTC", "Federal Reserve"))

    for ds in CPI_DATES:
        out.append(_mk_event("US CPI (inflation)", _et_ts(_parse_date(ds), 8, 30), 3, "CPI", "BTC", "BLS"))
    for ds in PPI_DATES:
        out.append(_mk_event("US PPI (producer prices)", _et_ts(_parse_date(ds), 8, 30), 2, "PPI", "BTC", "BLS"))

    for ds in PCE_DATES:
        out.append(_mk_event("US PCE inflation (Personal Income & Outlays)", _et_ts(_parse_date(ds), 8, 30),
                             2, "PCE", "BTC", "BEA"))

    # Jobs report: rule-based (validated against the official calendar), flagged 'est' when unverified
    base = utc_dt(start_ts)
    for k in range(-1, 4):
        y, m = base.year, base.month + k
        y += (m - 1) // 12
        m = (m - 1) % 12 + 1
        rel = nfp_release_date(y, m)
        est = rel.isoformat() not in NFP_VERIFIED
        out.append(_mk_event("US Jobs Report (NFP)", _et_ts(rel, 8, 30), 3, "NFP", "BTC", "BLS",
                             est=est))

    # Deribit monthly options expiry (last Friday 08:00 UTC)
    for k in range(-1, 4):
        y, m = base.year, base.month + k
        y += (m - 1) // 12
        m = (m - 1) % 12 + 1
        lf = last_friday(y, m)
        ts = datetime(lf.year, lf.month, lf.day, 8, 0, tzinfo=timezone.utc).timestamp()
        quarterly = m in (3, 6, 9, 12)
        out.append(_mk_event("Deribit BTC/ETH " + ("QUARTERLY" if quarterly else "monthly") + " options expiry",
                             ts, 3 if quarterly else 2, "EXPIRY", "BTC", "Deribit"))

    return [e for e in out if start_ts <= e["ts"] <= end_ts]


FF_URLS = ["https://nfs.faireconomy.media/ff_calendar_thisweek.json",
           "https://nfs.faireconomy.media/ff_calendar_nextweek.json"]


def categorize_macro(title):
    t = title.lower()
    if re.search(r"fomc|federal funds|fed chair|powell|warsh|monetary policy", t):
        return "FOMC"
    if re.search(r"\bcpi\b", t):
        return "CPI"
    if re.search(r"\bppi\b", t):
        return "PPI"
    if re.search(r"non-?farm|nfp|unemployment rate|average hourly", t):
        return "NFP"
    if re.search(r"\bpce\b", t):
        return "PCE"
    if re.search(r"\bgdp\b", t):
        return "GDP"
    return "OTHER"


def fetch_ff():
    """Current + next week USD high/medium impact events."""
    items = []
    for url in FF_URLS:
        try:
            r = session.get(url, timeout=15)
            if r.status_code != 200:
                print("FF calendar HTTP", r.status_code)
                continue
            for e in r.json():
                if e.get("country") != "USD":
                    continue
                impact = {"High": 3, "Medium": 2}.get(e.get("impact"))
                if not impact:
                    continue
                ts = datetime.fromisoformat(e["date"]).timestamp()
                title = (e.get("title") or "").strip()
                cat = categorize_macro(title)
                if cat == "OTHER" and impact < 3:          # skip weekly claims & other noise
                    continue
                items.append(_mk_event(
                    f"US {title}", ts, impact, cat, "BTC", "ForexFactory",
                    forecast=e.get("forecast") or None, previous=e.get("previous") or None))
        except Exception as ex:
            print("FF calendar error:", str(ex)[:100])
    return items


def fetch_coinmarketcal(start_ts, end_ts):
    if not COINMARKETCAL_KEY:
        return []
    items = []
    try:
        r = session.get(
            "https://developers.coinmarketcal.com/v1/events",
            headers={"x-api-key": COINMARKETCAL_KEY, "Accept": "application/json"},
            params={"max": 75, "sortBy": "hot_events",
                    "dateRangeStart": utc_dt(start_ts).strftime("%Y-%m-%d"),
                    "dateRangeEnd": utc_dt(end_ts).strftime("%Y-%m-%d")},
            timeout=20)
        for ev in (r.json().get("body") or []):
            title = ev.get("title")
            title = title.get("en") if isinstance(title, dict) else title
            when = ev.get("date_event")
            if not title or not when:
                continue
            ts = datetime.fromisoformat(when.replace("Z", "+00:00")).timestamp()
            coins = [c.get("symbol") for c in (ev.get("coins") or []) if c.get("symbol")]
            cats = " ".join(c.get("name", "") for c in (ev.get("categories") or [])).lower()
            category = ("UNLOCK" if "unlock" in cats or "burn" in cats else
                        "UPGRADE" if re.search(r"fork|mainnet|upgrade|release", cats) else
                        "LISTING" if "exchange" in cats or "listing" in cats else "OTHER")
            tracked = any(c in COINS for c in coins)
            pctv = safe_float(ev.get("percentage"), 0) or 0
            impact = 3 if (tracked and pctv >= 60) else 2 if (tracked or pctv >= 75) else 1
            coin = coins[0] if coins else None
            label = f"{coin}: {title}" if coin else title
            items.append(_mk_event(label[:110], ts, impact, category, coin, "CoinMarketCal",
                                   est=bool(ev.get("can_occur_before"))))
    except Exception as ex:
        print("CoinMarketCal error:", str(ex)[:100])
    return items


def load_custom_events(state):
    items = []
    raw = []
    try:
        if os.path.exists(CUSTOM_EVENTS_FILE):
            with open(CUSTOM_EVENTS_FILE) as f:
                data = json.load(f)
            raw += data if isinstance(data, list) else data.get("events", [])
    except Exception as ex:
        print("custom events file:", str(ex)[:100])
    raw += state.get("custom_events", [])

    for e in raw:
        try:
            t = str(e["time"]).replace("Z", "+00:00")
            dt = datetime.fromisoformat(t)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            impact = {"high": 3, "medium": 2, "low": 1}.get(str(e.get("impact", "medium")).lower(), 2)
            cat = str(e.get("category", "OTHER")).upper()
            ev = _mk_event(e["title"], dt.timestamp(), impact, cat, e.get("coin"), "custom",
                           note=e.get("note"))
            ev["custom"] = True
            items.append(ev)
        except Exception as ex:
            print("bad custom event:", e, str(ex)[:60])
    return items


EVENTS = []          # merged, sorted list (in memory)
RT_EVENTS = {"last": 0}


def build_events(state, force_remote=False):
    now = time.time()
    start, end = now - 1800, now + EVENT_DAYS * 86400
    merged, by_key = [], {}

    def key_of(ev):
        if ev["category"] in DEDUP_CATS:
            return (ev["category"], utc_dt(ev["ts"]).astimezone(ET_TZ).date().isoformat())
        return ("id", ev["id"])

    def add(ev):
        k = key_of(ev)
        if k in by_key:
            old = by_key[k]
            for f in ("forecast", "previous"):          # enrich built-in item with live-feed data
                if not old.get(f) and ev.get(f):
                    old[f] = ev[f]
            return
        by_key[k] = ev
        merged.append(ev)

    for ev in builtin_events(start, end):
        add(ev)

    # --- live macro feed (cached, it is rate limited) ---
    ff = state["ff_cache"]
    if force_remote or now - ff.get("ts", 0) >= FF_REFRESH:
        fresh = fetch_ff()
        if fresh:
            state["ff_cache"] = ff = {"ts": now, "items": fresh}
        else:
            ff["ts"] = now - FF_REFRESH + 600         # retry in 10 min, keep old items
    for ev in ff.get("items", []):
        if start <= ev["ts"] <= end:
            add(ev)

    # --- CoinMarketCal ---
    if COINMARKETCAL_KEY:
        cmc = state["cmc_cache"]
        if force_remote or now - cmc.get("ts", 0) >= FF_REFRESH:
            fresh = fetch_coinmarketcal(start, end)
            if fresh:
                state["cmc_cache"] = cmc = {"ts": now, "items": fresh}
            else:
                cmc["ts"] = now - FF_REFRESH + 600
        for ev in cmc.get("items", []):
            if start <= ev["ts"] <= end:
                add(ev)

    for ev in load_custom_events(state):
        if start <= ev["ts"] <= end:
            add(ev)

    merged.sort(key=lambda e: (e["ts"], -e["impact"]))
    return merged


def refresh_events(state, force=False, force_remote=False):
    global EVENTS
    if force or time.time() - RT_EVENTS["last"] >= EVENT_REFRESH:
        try:
            EVENTS = build_events(state, force_remote=force_remote)
            RT_EVENTS["last"] = time.time()
            print(f"Events refreshed: {len(EVENTS)} in next {EVENT_DAYS} days")
        except Exception:
            traceback.print_exc()
    return EVENTS


def upcoming(events, now=None, min_impact=1, days=None, include_recent=True):
    now = now or time.time()
    lo = now - (1800 if include_recent else 0)
    hi = now + (days or EVENT_DAYS) * 86400
    return [e for e in events if lo <= e["ts"] <= hi and e["impact"] >= min_impact]


IMPACT_ICON = {3: "🔴", 2: "🟠", 1: "🟡"}


def event_blackout(events, now=None):
    """Big macro event close by? -> returns that event (new signals are paused)."""
    now = now or time.time()
    for e in events:
        if e["impact"] >= 3 and e["category"] in MACRO_CATS:
            dt = e["ts"] - now
            if -BLACKOUT_AFTER_MIN * 60 <= dt <= BLACKOUT_BEFORE_MIN * 60:
                return e
    return None


def events_within(events, hours, now=None, min_impact=2):
    now = now or time.time()
    return [e for e in events if 0 <= e["ts"] - now <= hours * 3600 and e["impact"] >= min_impact]


def _event_line(e, now):
    est = " ~est" if e.get("est") else ""
    left = e["ts"] - now
    if left < 0:
        clock = f"released {int(-left // 60)}m ago"
    else:
        clock = fmt_countdown(left)
    return f"{IMPACT_ICON[e['impact']]} ⏳ {clock} - {e['title']}{est}"


def format_board(events, now=None):
    now = now or time.time()
    evs = upcoming(events, now, min_impact=2)
    shown = evs[:BOARD_MAX_ROWS]
    lines = [
        f"⏱ LIVE EVENT CLOCK - next {EVENT_DAYS} days",
        f"Updated {utc_dt(now).strftime('%H:%M:%S')} UTC (auto-refresh)",
        "🔴 high  🟠 medium  | ~est = date estimated",
        "━━━━━━━━━━━━━━━━━━━━",
    ]
    if not shown:
        lines.append("No medium/high-impact events found in this window.")
    for e in shown:
        lines.append(_event_line(e, now))
        lines.append(f"     📅 {fmt_when(e['ts'])}")
    if len(evs) > len(shown):
        lines.append(f"\n+{len(evs) - len(shown)} more - send /events for the full list")
    return "\n".join(lines)


def format_event_list(events, now=None, days=EVENT_DAYS, min_impact=2):
    now = now or time.time()
    evs = upcoming(events, now, min_impact=min_impact, days=days)
    head = [f"📅 UPCOMING EVENTS - next {days} days ({len(evs)})",
            f"Now: {utc_dt(now).strftime('%a %d %b %H:%M')} UTC | times shown in UTC | {LOCAL_TZ_NAME}",
            "Live ticking clocks: /timer", "━━━━━━━━━━━━━━━━━━━━"]
    if not evs:
        return "\n".join(head + ["Nothing found. Add your own with /addevent."])
    cur_day, lines = None, []
    for e in evs:
        day = utc_dt(e["ts"]).strftime("%a %d %b %Y")
        if day != cur_day:
            lines.append(f"\n🗓 {day}")
            cur_day = day
        est = " ~est" if e.get("est") else ""
        left = e["ts"] - now
        clock = f"released {int(-left // 60)}m ago" if left < 0 else fmt_countdown(left, with_seconds=False)
        loc = utc_dt(e["ts"]).astimezone(LOCAL_TZ)
        lines.append(f"{IMPACT_ICON[e['impact']]} {utc_dt(e['ts']).strftime('%H:%M')} UTC "
                     f"({loc.strftime('%H:%M %Z')}) - {e['title']}{est}")
        extra = f"    ⏳ in {clock}" if left >= 0 else f"    ⏳ {clock}"
        if e.get("forecast") or e.get("previous"):
            extra += f" | forecast {e.get('forecast') or '-'} / prev {e.get('previous') or '-'}"
        if e.get("custom"):
            extra += f" | id {e['id']}"
        lines.append(extra)
    return "\n".join(head + lines)


def format_next(events, now=None):
    now = now or time.time()
    evs = upcoming(events, now, min_impact=2, include_recent=False)
    if not evs:
        return "No upcoming medium/high-impact events in the next 30 days."
    e = evs[0]
    est = "  (date estimated)" if e.get("est") else ""
    txt = [f"{IMPACT_ICON[e['impact']]} NEXT EVENT: {e['title']}{est}",
           f"⏳ {fmt_countdown(e['ts'] - now)} left",
           f"📅 {fmt_when(e['ts'])}", f"Source: {e['source']}"]
    if e.get("forecast") or e.get("previous"):
        txt.append(f"Forecast {e.get('forecast') or '-'} | Previous {e.get('previous') or '-'}")
    if e.get("note"):
        txt += ["", "What to expect:", e["note"]]
    txt += ["", "Then:"]
    for n in evs[1:4]:
        txt.append(f"• {fmt_countdown(n['ts'] - now, with_seconds=False)} - {n['title']}")
    return "\n".join(txt)


# ---------------- live board (message edited in place) ----------------

RT_BOARD = {"last": 0}


def pin_message(chat_id, message_id):
    tg("pinChatMessage", {"chat_id": chat_id, "message_id": message_id,
                          "disable_notification": "true"}, retries=0)


def update_board(state, force_new=False):
    """Keeps ONE message that is edited every few seconds so the clocks tick."""
    chat_id = CHAT_ID
    if not chat_id or not TOKEN:
        return
    now = time.time()
    nxt = upcoming(EVENTS, now, min_impact=2, include_recent=False)
    fast = bool(nxt) and (nxt[0]["ts"] - now) <= 600
    interval = BOARD_EDIT_FAST_SEC if fast else BOARD_EDIT_SEC
    if not force_new and now - RT_BOARD["last"] < interval:
        return
    RT_BOARD["last"] = now

    text = format_board(EVENTS, now)
    board = state.get("board") or {}

    if board.get("message_id") and not force_new:
        res = edit_message(board["chat_id"], board["message_id"], text)
        if res in ("ok", "same"):
            return
        if res == "fail":
            return                                   # transient problem: try again next tick
        # res == "gone" -> fall through and post a fresh one

    mid = send(text, chat_id=chat_id, return_id=True, silent=True)
    if mid:
        state["board"] = {"chat_id": chat_id, "message_id": mid}
        pin_message(chat_id, mid)


# ---------------- reminders ----------------

def check_event_reminders(state):
    now = time.time()
    steps = sorted(REMINDER_STEPS)                   # ascending seconds-before
    for e in upcoming(EVENTS, now, min_impact=2):
        remaining = e["ts"] - now
        allowed = steps if e["impact"] >= 3 else [s for s in steps if s[0] <= 3600]
        pending = [s for s in allowed if remaining <= s[0] and f"{e['id']}:{s[0]}" not in state["event_alerts"]]
        if not pending:
            continue
        # NOW only counts in the first 3 minutes after the event; otherwise stay silent
        if remaining < -180:
            for s in pending:
                state["event_alerts"][f"{e['id']}:{s[0]}"] = now
            continue
        pending_valid = [s for s in pending if not (s[0] == 0 and remaining > 0)]
        if not pending_valid:
            continue
        chosen = pending_valid[0]                    # most imminent unsent step
        for s in pending:                            # mark all bigger steps as handled
            if s[0] >= chosen[0]:
                state["event_alerts"][f"{e['id']}:{s[0]}"] = now
        send_event_reminder(e, chosen, remaining)


def send_event_reminder(e, step, remaining):
    sec, label = step
    px = LAST_PRICE.get("BTC")
    if sec == 0:
        head = f"🚨 EVENT HAPPENING NOW - {e['title']}"
        body = ["The number/decision is out. Volatility is at its highest.",
                "• Do NOT chase the first candle", "• Wait for 2-3 candles to close before trading"]
    else:
        head = f"{IMPACT_ICON[e['impact']]} EVENT IN {label} - {e['title']}"
        body = [f"⏳ {fmt_countdown(remaining)} left"]
        if sec <= 3600:
            body.append("• Reduce leverage / avoid new entries; widen stops or stay flat")
    lines = [head, "━━━━━━━━━━━━━━━━━━━━", f"📅 {fmt_when(e['ts'])}"] + body
    if e.get("forecast") or e.get("previous"):
        lines.append(f"Forecast {e.get('forecast') or '-'} | Previous {e.get('previous') or '-'}")
    if e.get("note") and sec in (86400, 3600, 0):
        lines += ["", e["note"]]
    if px:
        lines.append(f"\nBTC now: {fmt_price(px)}")
    send("\n".join(lines))


# ============================================================
# ANALYSIS ENGINE  (/entry COIN)
# ============================================================

ANALYSIS_TFS = ["15m", "1h", "4h", "1d"]
STYLES = [
    {"name": "SCALP", "entry_tf": "15m", "bias_tf": "1h", "hold": "a few hours (1-8h)", "valid_bars": 12},
    {"name": "INTRADAY", "entry_tf": "1h", "bias_tf": "4h", "hold": "1-3 days", "valid_bars": 12},
    {"name": "SWING", "entry_tf": "4h", "bias_tf": "1d", "hold": "3-14 days", "valid_bars": 10},
]


def find_pivots(df, left=3, right=3):
    h, l = df["high"].values, df["low"].values
    highs, lows = [], []
    for i in range(left, len(df) - right):
        wh, wl = h[i - left:i + right + 1], l[i - left:i + right + 1]
        if h[i] == wh.max() and int(np.argmax(wh)) == left:
            highs.append((i, float(h[i])))
        if l[i] == wl.min() and int(np.argmin(wl)) == left:
            lows.append((i, float(l[i])))
    return highs, lows


def cluster_levels(points, tol, n_bars):
    """Merge nearby pivot prices into support/resistance levels with a touch count."""
    clusters = []
    for idx, price in sorted(points, key=lambda x: x[1]):
        if clusters and abs(price - clusters[-1]["price"]) <= tol:
            c = clusters[-1]
            c["touches"] += 1
            c["sum"] += price
            c["price"] = c["sum"] / c["touches"]
            c["last"] = max(c["last"], idx)
        else:
            clusters.append({"price": price, "sum": price, "touches": 1, "last": idx})
    for c in clusters:
        c["recency"] = c["last"] / max(n_bars, 1)
    return clusters


def detect_patterns(closed, highs, lows, atr, price, vr):
    """Divergence, double top/bottom, breakout, squeeze - on closed candles."""
    out, n = [], len(closed)
    rsi = closed["rsi"].values
    if len(lows) >= 2:
        (i1, p1), (i2, p2) = lows[-2], lows[-1]
        if n - 1 - i2 <= 15 and i2 - i1 >= 5 and p2 < p1 - 0.1 * atr and rsi[i2] > rsi[i1] + 2:
            out.append({"name": "Bullish RSI divergence", "dir": 1})
        if abs(p2 - p1) <= 0.5 * atr and i2 - i1 >= 8 and n - 1 - i2 <= 30 and price > p2 + 0.3 * atr:
            out.append({"name": f"Double bottom ({fmt_price((p1 + p2) / 2)})", "dir": 1})
    if len(highs) >= 2:
        (i1, p1), (i2, p2) = highs[-2], highs[-1]
        if n - 1 - i2 <= 15 and i2 - i1 >= 5 and p2 > p1 + 0.1 * atr and rsi[i2] < rsi[i1] - 2:
            out.append({"name": "Bearish RSI divergence", "dir": -1})
        if abs(p2 - p1) <= 0.5 * atr and i2 - i1 >= 8 and n - 1 - i2 <= 30 and price < p2 - 0.3 * atr:
            out.append({"name": f"Double top ({fmt_price((p1 + p2) / 2)})", "dir": -1})
    hh20 = closed["high"].iloc[-21:-1].max()
    ll20 = closed["low"].iloc[-21:-1].min()
    last = closed["close"].iloc[-1]
    if last > hh20 and (vr or 0) >= 1.3:
        out.append({"name": "Breakout above 20-bar high on volume", "dir": 1})
    elif last < ll20 and (vr or 0) >= 1.3:
        out.append({"name": "Breakdown below 20-bar low on volume", "dir": -1})
    w = ((closed["bb_up"] - closed["bb_lo"]) / closed["bb_mid"]).iloc[-100:].dropna()
    if len(w) >= 50 and w.iloc[-1] <= np.percentile(w, 15):
        out.append({"name": "Volatility squeeze (big move building)", "dir": 0})
    return out


def liquidity_pools(highs, lows, atr, price):
    """Equal highs / equal lows = clusters of stop orders that price tends to sweep."""
    def pools(points, above):
        cl = cluster_levels(points, 0.35 * atr, 1)
        res = [(c["price"], c["touches"]) for c in cl
               if c["touches"] >= 2 and ((c["price"] > price) if above else (c["price"] < price))
               and abs(c["price"] - price) <= 10 * atr]
        return sorted(res, key=lambda x: abs(x[0] - price))[:2]
    return pools(list(highs), True), pools(list(lows), False)


def tf_snapshot(df):
    """Everything we need to know about one timeframe (last CLOSED candle + live price)."""
    if df is None or len(df) < 60:
        return None
    c, prev, live = df.iloc[-2], df.iloc[-3], df.iloc[-1]
    atr = safe_float(c["atr"])
    if not atr or atr <= 0 or pd.isna(c["rsi"]):
        return None

    closed = df.iloc[:-1].iloc[-220:].reset_index(drop=True)
    highs, lows = find_pivots(closed)
    pts = highs + lows
    levels = cluster_levels(pts, 0.5 * atr, len(closed))

    hh = len(highs) >= 2 and highs[-1][1] > highs[-2][1]
    lh = len(highs) >= 2 and highs[-1][1] < highs[-2][1]
    hl = len(lows) >= 2 and lows[-1][1] > lows[-2][1]
    ll = len(lows) >= 2 and lows[-1][1] < lows[-2][1]
    structure = "HH/HL" if hh and hl else "LH/LL" if lh and ll else "MIXED"

    vol_avg = df["volume"].iloc[-22:-2].mean()
    s = {
        "price": float(live["close"]), "atr": atr, "atr_pct": atr / float(c["close"]) * 100,
        "close": float(c["close"]),
        "ema9": float(c["ema9"]), "ema21": float(c["ema21"]), "ema50": float(c["ema50"]),
        "ema200": float(c["ema200"]), "rsi": float(c["rsi"]),
        "macd_hist": float(c["macd_hist"]), "macd_prev": float(prev["macd_hist"]),
        "bb_pos": safe_float((c["close"] - c["bb_lo"]) / (c["bb_up"] - c["bb_lo"])) if pd.notna(c["bb_up"]) else None,
        "vr": float(c["volume"] / vol_avg) if vol_avg and vol_avg > 0 else None,
        "structure": structure, "levels": levels,
        "swing_hi": float(closed["high"].iloc[-30:].max()), "swing_lo": float(closed["low"].iloc[-30:].min()),
        "last_pivot_hi": highs[-1][1] if highs else None, "last_pivot_lo": lows[-1][1] if lows else None,
    }
    s["patterns"] = detect_patterns(closed, highs, lows, atr, s["price"], s["vr"])
    s["pools_up"], s["pools_dn"] = liquidity_pools(highs, lows, atr, s["price"])
    sc = 0.0
    sc += 1 if s["ema21"] > s["ema50"] else -1
    sc += 1 if s["price"] > s["ema50"] else -1
    sc += 0.5 if s["price"] > s["ema200"] else -0.5
    sc += 1 if s["macd_hist"] > 0 else -1
    sc += 0.5 if s["macd_hist"] > s["macd_prev"] else -0.5
    sc += 0.5 if s["rsi"] > 55 else (-0.5 if s["rsi"] < 45 else 0)
    sc += {"HH/HL": 1.5, "LH/LL": -1.5}.get(structure, 0)
    s["bias"] = sc
    s["label"] = "BULLISH" if sc >= 2.5 else "BEARISH" if sc <= -2.5 else "NEUTRAL"
    s["dist21_atr"] = (s["price"] - s["ema21"]) / atr
    return s


def fib_levels(df, side, atr):
    """Fibonacci pullback levels of the latest impulse leg (100 bars)."""
    win = df.iloc[:-1].iloc[-100:].reset_index(drop=True)
    if len(win) < 30:
        return []
    hi_i, lo_i = int(win["high"].idxmax()), int(win["low"].idxmin())
    hi, lo = float(win["high"].iloc[hi_i]), float(win["low"].iloc[lo_i])
    if hi - lo < 2.5 * atr:
        return []
    if side == "LONG" and lo_i < hi_i:
        return [(hi - r * (hi - lo), f"Fib {r}") for r in (0.5, 0.618)]
    if side == "SHORT" and hi_i < lo_i:
        return [(lo + r * (hi - lo), f"Fib {r}") for r in (0.5, 0.618)]
    return []


def pick_zone(side, snap, df, bias_snap, bias_tf, entry_tf):
    """Best pullback zone = the cluster with the most confluence that is still reachable."""
    d = 1 if side == "LONG" else -1
    price, atr = snap["price"], snap["atr"]

    def ok(v):
        return (v <= price + 0.1 * atr) if d == 1 else (v >= price - 0.1 * atr)

    def near(v):
        return abs(price - v) <= 5 * atr

    cands = []
    for name, label, w in (("ema21", "EMA21", 1.0), ("ema50", "EMA50", 1.3), ("ema200", "EMA200", 1.6)):
        v = snap[name]
        if ok(v) and near(v):
            cands.append((v, f"{entry_tf} {label}", w, "ema"))
    for name, label, w in (("ema21", "EMA21", 1.2), ("ema50", "EMA50", 1.7)):
        v = bias_snap[name]
        if ok(v) and near(v):
            cands.append((v, f"{bias_tf} {label}", w, "htf"))
    for src, tag, extra in ((snap, entry_tf, 0.0), (bias_snap, bias_tf, 0.5)):
        for lv in src["levels"]:
            v = lv["price"]
            if ok(v) and near(v):
                cands.append((v, f"{tag} level x{lv['touches']}", 1.0 + 0.5 * min(lv["touches"], 4) + extra, "level"))
    for v, label in fib_levels(df, side, atr):
        if ok(v) and near(v):
            cands.append((v, f"{entry_tf} {label}", 1.2, "fib"))

    if not cands:
        return None

    cands.sort(key=lambda c: abs(price - c[0]))
    clusters, cur = [], [cands[0]]
    for c in cands[1:]:
        if abs(c[0] - cur[0][0]) <= 0.6 * atr:
            cur.append(c)
        else:
            clusters.append(cur)
            cur = [c]
    clusters.append(cur)

    best, best_adj = None, -1e9
    for cl in clusters:
        prices = [x[0] for x in cl]
        edge = max(prices) if d == 1 else min(prices)
        dist_atr = abs(price - edge) / atr
        kinds = len({x[3] for x in cl})
        score = sum(x[2] for x in cl) + 0.8 * (kinds - 1)
        adj = score - 0.45 * dist_atr
        if adj > best_adj:
            best, best_adj = (cl, score, dist_atr), adj

    cl, score, dist_atr = best
    prices = [x[0] for x in cl]
    lo, hi = min(prices), max(prices)
    if hi - lo < 0.3 * atr:
        mid = (hi + lo) / 2
        lo, hi = mid - 0.15 * atr, mid + 0.15 * atr
    labels = []
    for x in sorted(cl, key=lambda x: -x[2]):
        if x[1] not in labels:
            labels.append(x[1])
    return {"lo": lo, "hi": hi, "score": score, "n": len(cl), "dist_atr": dist_atr, "labels": labels[:4]}


def pick_targets(side, entry, risk, level_prices, atr):
    d = 1 if side == "LONG" else -1
    pool = sorted([p for p in level_prices if (p - entry) * d > 0], key=lambda p: (p - entry) * d)
    mins, fallback, caps = [1.3, 2.3, 3.8], [1.6, 2.8, 4.6], [3.0, 5.0, 9.0]   # level-based TPs must be realistic
    out, last_r, used = [], 0.0, set()
    for k in range(3):
        pick = None
        for lv in pool:
            tp = lv - d * 0.12 * atr                      # front-run the level a little
            r = (tp - entry) * d / risk
            if max(mins[k], last_r + 0.5) <= r <= caps[k] and lv not in used:
                pick, used = tp, used | {lv}
                break
        if pick is None:
            pick = entry + d * risk * max(fallback[k], last_r + 0.7)
        out.append(pick)
        last_r = (pick - entry) * d / risk
    return out


# ---------------- confidence ----------------

def grade_of(conf):
    return "A (high)" if conf >= 70 else "B (medium)" if conf >= 55 else "C (low)" if conf >= 40 else "D (skip)"


def score_plan(plan, side, snaps, ctx, style):
    """0-100 confidence + human reasons / warnings."""
    d = 1 if side == "LONG" else -1
    bias, ent, day = snaps[style["bias_tf"]], snaps[style["entry_tf"]], snaps["1d"]
    pts, why, warn = 0.0, [], []

    b = bias["bias"] * d
    if b >= 2.5:
        pts += 25; why.append(f"{style['bias_tf']} trend is {bias['label']} ({bias['bias']:+.1f}), {bias['structure']} structure")
    elif b >= 1:
        pts += 14; why.append(f"{style['bias_tf']} trend leans {side.lower()} ({bias['bias']:+.1f})")
    elif b > -1:
        pts += 6; warn.append(f"{style['bias_tf']} trend is neutral - plan is conditional")
    else:
        warn.append(f"{style['bias_tf']} trend is AGAINST this direction")

    dd = day["bias"] * d
    if dd >= 2.5:
        pts += 10; why.append(f"Daily trend supports it ({day['label']}, {day['bias']:+.1f})")
    elif dd >= 0.5:
        pts += 5
    elif dd <= -2.5:
        warn.append("Daily trend is against it - counter-trend trade, take profits early")

    ed = ent["bias"] * d
    if ed >= 1.5:
        pts += 10; why.append(f"{style['entry_tf']} momentum agrees (MACD/EMA/RSI)")
    elif ed > 0:
        pts += 5
    else:
        warn.append(f"{style['entry_tf']} momentum has not turned yet - wait for the trigger candle")

    rsi = ent["rsi"] if d == 1 else 100 - ent["rsi"]
    if 38 <= rsi <= 65:
        pts += 8; why.append(f"RSI {ent['rsi']:.0f} on {style['entry_tf']} has room to run")
    elif rsi < 38:
        pts += 4; why.append(f"RSI {ent['rsi']:.0f} is stretched the other way - bounce zone")
    elif rsi <= 72:
        pts += 3
    else:
        warn.append(f"RSI {ent['rsi']:.0f} overextended - do not chase, wait for the pullback")

    vr = ent.get("vr") or 0
    if vr >= 1.3:
        pts += 4; why.append(f"Volume {vr:.1f}x average")
    elif vr >= 0.9:
        pts += 2
    elif vr and vr < 0.6:
        warn.append("Volume is thin")

    fund = ctx.get("funding")
    if fund is None:
        pts += 3
    elif (d == 1 and fund > 0.0008) or (d == -1 and fund < -0.0008):
        warn.append(f"Crowded positioning (funding {fund * 100:+.3f}%) - squeeze risk")
    elif (d == 1 and fund < 0.0002) or (d == -1 and fund > -0.0002):
        pts += 7; why.append(f"Funding {fund * 100:+.3f}% is not crowded on your side")
    else:
        pts += 4

    ns = (ctx.get("news_score") or 0) * d
    if ns >= 1.5:
        pts += 7; why.append(f"News flow supports it (score {ctx['news_score']:+.1f})")
    elif ns <= -1.5:
        pts -= 4; warn.append(f"News flow is against it (score {ctx['news_score']:+.1f})")
    else:
        pts += 3

    fng = ctx.get("fng")
    if fng is not None:
        if (d == 1 and fng >= 80) or (d == -1 and fng <= 20):
            warn.append(f"Fear & Greed {fng}: crowded extreme against this side")
        else:
            pts += 4

    btc = ctx.get("btc_bias")
    if ctx.get("coin") == "BTC" or btc is None:
        pts += 3
    elif btc * d >= 1.5:
        pts += 4; why.append("BTC trend supports the direction")
    elif btc * d <= -1.5:
        warn.append("BTC trend is against it (alts follow BTC)")
    else:
        pts += 2

    rr2 = plan["rr"][1]
    if rr2 >= 3:
        pts += 8
    elif rr2 >= 2:
        pts += 6
    elif rr2 >= 1.5:
        pts += 3
    else:
        warn.append(f"R:R to TP2 only 1:{rr2:.1f} - weak")

    zs = plan.get("zone_score") or 0
    if zs >= 4:
        pts += 8; why.append(f"Strong confluence zone: {', '.join(plan['labels'][:3])}")
    elif zs >= 2.5:
        pts += 5; why.append(f"Zone confluence: {', '.join(plan['labels'][:3])}")
    elif zs > 0:
        pts += 2

    pat_pts = 0
    for tf in {style["entry_tf"], style["bias_tf"]}:
        for pt in snaps[tf].get("patterns", []):
            if pt["dir"] * d > 0:
                pat_pts += 4
                why.append(f"{pt['name']} on {tf}")
            elif pt["dir"] * d < 0:
                pat_pts -= 4
                warn.append(f"{pt['name']} on {tf} (against this trade)")
    pts += max(-8, min(6, pat_pts))

    ev = ctx.get("events") or []
    if ev:
        warn.append(f"{short_title(ev[0]['title'])} in {fmt_countdown(ev[0]['ts'] - time.time(), False)} - expect a spike")
        pts -= 8
    else:
        pts += 5

    return max(0, min(100, round(pts))), why, warn


# ---------------- plans ----------------

def build_pullback_plan(side, style, dfs, snaps, ctx):
    et, bt = style["entry_tf"], style["bias_tf"]
    e, b = snaps[et], snaps[bt]
    d = 1 if side == "LONG" else -1
    price, atr = e["price"], e["atr"]

    z = pick_zone(side, e, dfs[et], b, bt, et)
    fallback = False
    if z is None:                                   # nothing to pull back to -> price is the zone
        fallback = True
        piv = e["last_pivot_lo"] if d == 1 else e["last_pivot_hi"]
        lo, hi = (price - 0.4 * atr, price) if d == 1 else (price, price + 0.4 * atr)
        z = {"lo": lo, "hi": hi, "score": 1.0, "n": 1, "dist_atr": 0,
             "labels": ["current price (no pullback level nearby)"]}
    entry = (z["lo"] + z["hi"]) / 2
    edge = z["hi"] if d == 1 else z["lo"]
    far = z["lo"] if d == 1 else z["hi"]

    sl = far - d * 0.7 * atr
    if fallback:
        piv = e["last_pivot_lo"] if d == 1 else e["last_pivot_hi"]
        if piv and abs(price - piv) <= 3 * atr:
            sl = piv - d * 0.3 * atr
    risk = abs(entry - sl)
    if risk < entry * 0.004:
        sl = entry - d * entry * 0.004
        risk = abs(entry - sl)

    lvl_prices = [lv["price"] for lv in e["levels"] + b["levels"]]
    lvl_prices += [e["swing_hi"] if d == 1 else e["swing_lo"]]
    tps = pick_targets(side, entry, risk, lvl_prices, atr)
    rr = [abs(t - entry) / risk for t in tps]

    now_flag = (price - edge) * d <= 0.35 * atr
    tf_sec = tf_seconds(et)
    plan = {
        "kind": "PULLBACK", "style": style["name"], "side": side,
        "entry_tf": et, "bias_tf": bt, "hold": style["hold"],
        "zone_lo": z["lo"], "zone_hi": z["hi"], "entry": entry, "sl": sl, "tps": tps, "rr": rr,
        "risk": risk, "now": now_flag, "labels": z["labels"], "zone_score": z["score"],
        "dist_pct": abs(price - edge) / price * 100,
        "valid_until": time.time() + style["valid_bars"] * tf_sec,
    }
    plan["conf"], plan["why"], plan["warn"] = score_plan(plan, side, snaps, ctx, style)
    plan["grade"] = grade_of(plan["conf"])

    if side == "LONG":
        plan["trigger"] = (f"Price taps {fmt_price(z['lo'])}-{fmt_price(z['hi'])}, then a {et} candle CLOSES back above "
                           f"{fmt_price(z['hi'])} (bullish candle / RSI turning up). No close = no trade.")
        plan["cancel"] = (f"A {et} candle closes below {fmt_price(sl)} before you are filled, or price runs to "
                          f"{fmt_price(tps[0])} without touching the zone.")
    else:
        plan["trigger"] = (f"Price taps {fmt_price(z['lo'])}-{fmt_price(z['hi'])}, then a {et} candle CLOSES back below "
                           f"{fmt_price(z['lo'])} (bearish candle / RSI turning down). No close = no trade.")
        plan["cancel"] = (f"A {et} candle closes above {fmt_price(sl)} before you are filled, or price falls to "
                          f"{fmt_price(tps[0])} without touching the zone.")
    return plan


def build_breakout_plan(side, style, dfs, snaps, ctx):
    """Used when the bigger trend is neutral: conditional entry on a confirmed breakout."""
    et, bt = style["entry_tf"], style["bias_tf"]
    e, b = snaps[et], snaps[bt]
    d = 1 if side == "LONG" else -1
    price, atr = e["price"], e["atr"]

    lv = [x["price"] for x in e["levels"] + b["levels"] if (x["price"] - price) * d > 0.2 * atr]
    lv.append(e["swing_hi"] if d == 1 else e["swing_lo"])
    lv = [x for x in lv if (x - price) * d > 0.05 * atr]
    level = min(lv, key=lambda x: abs(x - price)) if lv else price + d * atr
    entry = level + d * 0.15 * atr
    sl = level - d * 1.1 * atr
    risk = abs(entry - sl)
    tps = pick_targets(side, entry, risk, [x["price"] for x in e["levels"] + b["levels"]], atr)
    rr = [abs(t - entry) / risk for t in tps]

    plan = {
        "kind": "BREAKOUT", "style": style["name"], "side": side, "entry_tf": et, "bias_tf": bt,
        "hold": style["hold"], "zone_lo": min(level, entry), "zone_hi": max(level, entry),
        "entry": entry, "sl": sl, "tps": tps, "rr": rr, "risk": risk, "now": False,
        "labels": [f"{et} range edge {fmt_price(level)}"], "zone_score": 1.5,
        "dist_pct": abs(level - price) / price * 100,
        "valid_until": time.time() + style["valid_bars"] * tf_seconds(et),
    }
    plan["conf"], plan["why"], plan["warn"] = score_plan(plan, side, snaps, ctx, style)
    plan["conf"] = min(plan["conf"], 54)           # breakouts in a neutral trend never rate above grade C
    plan["grade"] = grade_of(plan["conf"])
    word = "above" if d == 1 else "below"
    plan["trigger"] = (f"A {et} candle CLOSES {word} {fmt_price(level)} with volume >= 1.5x average, "
                       f"then enter on the retest/continuation. Wicks through the level do not count.")
    plan["cancel"] = "Price closes back inside the range within 2 candles of the break = fake-out, skip."
    return plan


# ---------------- historical check ----------------

def backtest_pullback(df, side, rr=2.0, atr_mult=1.5, horizon=40):
    """How did the generic 'trend + pullback to EMA21 + bounce candle' rule perform recently?"""
    d = 1 if side == "LONG" else -1
    n = len(df)
    if n < 120:
        return None
    o, h, l, c = (df[k].values for k in ("open", "high", "low", "close"))
    e21, e50, atr = df["ema21"].values, df["ema50"].values, df["atr"].values
    wins = losses = timeouts = 0
    r_sum, i = 0.0, 60
    while i < n - 2:
        a = atr[i]
        if not a or np.isnan(a):
            i += 1
            continue
        if d == 1:
            cond = e21[i] > e50[i] and c[i] > e50[i] and l[i] <= e21[i] + 0.1 * a and c[i] > e21[i] and c[i] > o[i]
        else:
            cond = e21[i] < e50[i] and c[i] < e50[i] and h[i] >= e21[i] - 0.1 * a and c[i] < e21[i] and c[i] < o[i]
        if not cond:
            i += 1
            continue
        entry, risk = c[i], atr_mult * a
        sl, tp = entry - d * risk, entry + d * risk * rr
        outcome, end = None, min(i + horizon, n - 2)
        for j in range(i + 1, end + 1):
            hit_sl = (l[j] <= sl) if d == 1 else (h[j] >= sl)
            hit_tp = (h[j] >= tp) if d == 1 else (l[j] <= tp)
            if hit_sl:
                outcome = -1.0
                break
            if hit_tp:
                outcome = rr
                break
        if outcome is None:
            outcome = (c[end] - entry) * d / risk
            timeouts += 1
        elif outcome > 0:
            wins += 1
        else:
            losses += 1
        r_sum += outcome
        i = (j if outcome is not None else end) + 3
    total = wins + losses + timeouts
    if total == 0:
        return None
    return {"n": total, "wins": wins, "losses": losses, "timeouts": timeouts,
            "winrate": wins / total * 100, "avg_r": r_sum / total, "rr": rr, "bars": n}


# ---------------- orchestration ----------------

def coin_exists(coin):
    try:
        if not exchange.markets:
            exchange.load_markets()
        return f"{coin}/USDT" in exchange.markets
    except Exception as e:
        print("load_markets:", str(e)[:100])
        return True


def build_ctx(coin, snaps):
    deriv = fetch_deriv(coin)
    DERIV[coin] = deriv
    news = news_for(coin)
    if not FNG["value"] or time.time() - FNG["ts"] > 3600:
        update_fng()
    btc_bias = None
    if coin != "BTC":
        try:
            bd = get_df_cached("BTC/USDT", "4h", 300, ttl=300)
            bs = tf_snapshot(bd)
            btc_bias = bs["bias"] if bs else None
        except Exception:
            pass
    ftrend = None
    try:
        hist = exchange.fetch_funding_rate_history(f"{coin}/USDT:USDT", limit=12)
        rates = [safe_float(x.get("fundingRate")) for x in hist if x.get("fundingRate") is not None]
        if len(rates) >= 6:
            a, b = float(np.mean(rates[-3:])), float(np.mean(rates[-6:-3]))
            ftrend = "rising" if a > b + 0.00005 else "falling" if a < b - 0.00005 else "flat"
    except Exception:
        pass
    return {"coin": coin, "funding": deriv.get("funding"), "oi_change": deriv.get("oi_change"),
            "funding_trend": ftrend,
            "news_score": news["score"], "news_items": news["items"], "fng": FNG["value"],
            "btc_bias": btc_bias, "events": events_within(EVENTS, 6, min_impact=3)}


def analyze_coin(coin):
    coin = coin.upper().replace("/USDT", "").strip()
    if not re.fullmatch(r"[A-Z0-9]{1,12}", coin):
        return {"error": "Send a coin ticker like /entry BTC"}
    if not coin_exists(coin):
        return {"error": f"{coin}/USDT was not found on OKX spot. Check the ticker."}

    sym = f"{coin}/USDT"
    dfs, snaps = {}, {}
    for tf in ANALYSIS_TFS:
        try:
            dfs[tf] = get_df_cached(sym, tf, 300, ttl=90)
            snaps[tf] = tf_snapshot(dfs[tf])
        except Exception as e:
            return {"error": f"Could not load {tf} candles for {sym}: {str(e)[:80]}"}
        if snaps[tf] is None:
            return {"error": f"Not enough {tf} history for {sym} (new listing?)."}

    ctx = build_ctx(coin, snaps)
    plans = []
    for style in STYLES:
        label = snaps[style["bias_tf"]]["label"]
        if label == "BULLISH":
            plans.append(build_pullback_plan("LONG", style, dfs, snaps, ctx))
        elif label == "BEARISH":
            plans.append(build_pullback_plan("SHORT", style, dfs, snaps, ctx))
        else:
            ent = snaps[style["entry_tf"]]
            side = "LONG" if (ent["bias"] > 0 or (ent["bias"] == 0 and ent["price"] > ent["ema50"])) else "SHORT"
            plans.append(build_breakout_plan(side, style, dfs, snaps, ctx))

    primary = max(plans, key=lambda p: (p["conf"], p["rr"][1]))

    bt = None
    try:
        deep = add_indicators(get_df_deep(sym, primary["entry_tf"], pages=2))
        bt = backtest_pullback(deep, primary["side"])
    except Exception as e:
        print("backtest:", str(e)[:100])

    spot = None
    try:
        btc1d = get_df_cached("BTC/USDT", "1d", 300, ttl=600)
        spot = spot_features(dfs["1d"], btc1d)
    except Exception as e:
        print("spot view:", str(e)[:100])

    return {"coin": coin, "dfs": dfs, "snaps": snaps, "ctx": ctx, "plans": plans,
            "primary": primary, "backtest": bt, "spot": spot}


def verdict_of(p):
    if p["kind"] == "BREAKOUT":
        return ("↔️ NO CLEAR TREND EDGE - wait for a confirmed breakout (conditional plan below)"
                if p["conf"] >= 40 else "⛔ NO TRADE - market is choppy, wait")
    if p["conf"] < 40:
        return "⛔ SKIP - setup quality too low right now (levels below are for watching only)"
    if p["conf"] < 55:
        return f"⚠️ LOW-QUALITY {p['side']} - only with small size and strict stop"
    if p["now"]:
        return f"✅ {p['side']} SETUP IS ACTIVE - price is in/near the entry zone, wait for the trigger candle"
    return f"⏳ {p['side']} SETUP LOADING - place a LIMIT in the zone and WAIT, do not chase"


def format_analysis(res):
    coin, snaps, ctx, primary, bt = res["coin"], res["snaps"], res["ctx"], res["primary"], res["backtest"]
    p = primary
    price = snaps["1h"]["price"]
    day_open = float(res["dfs"]["1d"].iloc[-1]["open"])

    L = [f"📊 {coin}/USDT - ENTRY PLAN", "━━━━━━━━━━━━━━━━━━━━",
         f"Price {fmt_price(price)} | today {fmt_pct(pct(price, day_open))} | {now_utc()}", "",
         "🧭 TREND MAP (score +5 bullish ... -5 bearish)"]
    for tf in ("1d", "4h", "1h", "15m"):
        s = snaps[tf]
        arrow = "↑" if s["macd_hist"] > s["macd_prev"] else "↓"
        L.append(f"{tf.upper():>3} {s['label']:<8} {s['bias']:+.1f} | RSI {s['rsi']:.0f} | {s['structure']} | MACD {arrow}")
    L += ["", verdict_of(p), ""]

    kind = "CONDITIONAL BREAKOUT" if p["kind"] == "BREAKOUT" else "BEST SETUP"
    L += [f"🏆 {kind}: {p['style']} {side_emoji(p['side'])} {p['side']}",
          f"Timeframe: enter on {p['entry_tf'].upper()} chart, trend filter {p['bias_tf'].upper()} | Hold: {p['hold']}",
          f"Confidence: {p['conf']}/100 - grade {p['grade']}", ""]

    if p["kind"] == "BREAKOUT":
        L.append(f"📍 Trigger level: {fmt_price(p['zone_lo'])}-{fmt_price(p['zone_hi'])}  "
                 f"({p['dist_pct']:.1f}% from price)")
        L.append(f"   Entry on confirmation: ~{fmt_price(p['entry'])}")
    else:
        L.append(f"📍 ENTRY ZONE: {fmt_price(p['zone_lo'])} - {fmt_price(p['zone_hi'])}")
        L.append(f"   Best limit price: {fmt_price(p['entry'])}   (price now {p['dist_pct']:.1f}% away)")
        L.append(f"   Confluence: {', '.join(p['labels'])}")
    L.append(f"✅ Trigger: {p['trigger']}")
    sl_pct = abs(p["sl"] - p["entry"]) / p["entry"] * 100
    L.append(f"🛑 Stop loss: {fmt_price(p['sl'])}  ({sl_pct:.2f}% from entry)")
    for i, (tp, rr) in enumerate(zip(p["tps"], p["rr"]), 1):
        gain = abs(tp - p["entry"]) / p["entry"] * 100
        L.append(f"🎯 TP{i}: {fmt_price(tp)}  (+{gain:.2f}%, R:R 1:{rr:.1f})")
    L.append("↪ At TP1 take ~50% and move SL to entry; trail the rest under each new swing.")
    L.append(f"⌛ Plan valid until {fmt_when(p['valid_until'])}")
    L.append(f"❌ Cancel if: {p['cancel']}")

    size = suggest_size(p["entry"], p["sl"], p["side"])
    L += ["", f"📐 Size on {ACCOUNT_SIZE:.0f} USDT (risk {RISK_PCT * 100:.1f}%, {LEVERAGE}x isolated): "
          f"{fmt_qty(size['qty'])} {coin} ≈ {size['notional']:.2f} USDT | margin {size['margin']:.2f} | "
          f"max loss {size['max_loss']:.2f} USDT"]

    if p["why"]:
        L += ["", "🧠 WHY"] + [f"• {w}" for w in p["why"][:7]]
    if p["warn"]:
        L += ["", "⚠️ RISKS"] + [f"• {w}" for w in p["warn"][:6]]

    pats, seen_p = [], set()
    for tf in (p["entry_tf"], p["bias_tf"], "1d"):
        for pt in snaps[tf].get("patterns", []):
            if (tf, pt["name"]) not in seen_p:
                seen_p.add((tf, pt["name"]))
                pats.append(f"• {tf}: {pt['name']}")
    if pats:
        L += ["", "🔍 PATTERNS"] + pats[:5]
    pe = snaps[p["entry_tf"]]
    mags = [f"above {fmt_price(x)} (equal highs x{t})" for x, t in pe["pools_up"]] + \
           [f"below {fmt_price(x)} (equal lows x{t})" for x, t in pe["pools_dn"]]
    if mags:
        L += ["", "🧲 LIQUIDITY MAGNETS (stop clusters price often sweeps)"] + [f"• {m}" for m in mags]

    fund = ctx.get("funding")
    ft = f" ({ctx['funding_trend']})" if ctx.get("funding_trend") else ""
    L += ["", "🌐 CONTEXT",
          f"Funding {fmt_pct(None if fund is None else fund * 100, 4)}{ft} | OI 15m {fmt_pct(ctx.get('oi_change'), 1)} | "
          f"Fear&Greed {ctx['fng'] if ctx['fng'] is not None else 'N/A'}",
          f"News score {ctx['news_score']:+.1f}" + (f" | {ctx['news_items'][0]['title'][:90]}" if ctx["news_items"] else "")]
    soon = events_within(EVENTS, 48, min_impact=3)
    if soon:
        L.append("Events: " + "; ".join(f"{short_title(e['title'])} in {fmt_countdown(e['ts'] - time.time(), False)}" for e in soon[:3]))

    if bt:
        flag = "" if bt["n"] >= 10 else "  (small sample - weak evidence)"
        L += ["", f"📈 HISTORICAL CHECK ({p['entry_tf']}, last {bt['bars']} candles, generic trend-pullback rule, {p['side']})",
              f"{bt['n']} trades: TP({bt['rr']:.0f}R) hit {bt['winrate']:.0f}% | SL hit "
              f"{bt['losses'] / bt['n'] * 100:.0f}% | timeouts {bt['timeouts'] / bt['n'] * 100:.0f}% | avg {bt['avg_r']:+.2f}R{flag}"]

    others = [x for x in res["plans"] if x is not p]
    if others:
        L += ["", "🔭 OTHER TIMEFRAMES"]
        for o in others:
            tag = "breakout" if o["kind"] == "BREAKOUT" else "pullback"
            L.append(f"• {o['style']} {o['side']} ({o['entry_tf']}, {tag}): "
                     f"{fmt_price(o['zone_lo'])}-{fmt_price(o['zone_hi'])} | SL {fmt_price(o['sl'])} | "
                     f"TP1 {fmt_price(o['tps'][0])} | conf {o['conf']}")

    e = snaps["4h"]
    ups = sorted({round(l["price"], 8) for l in e["levels"] + snaps["1d"]["levels"] if l["price"] > price})[:3]
    dns = sorted({round(l["price"], 8) for l in e["levels"] + snaps["1d"]["levels"] if l["price"] < price}, reverse=True)[:3]
    L += ["", "🧱 KEY LEVELS",
          "Above: " + (" | ".join(fmt_price(x) for x in ups) or "none (price discovery)"),
          "Below: " + (" | ".join(fmt_price(x) for x in dns) or "none")]

    if res.get("spot"):
        sp = res["spot"]
        L += ["", f"💱 SPOT VIEW: {sp['verdict']} (spot score {sp['score']}/100)"]

    L += ["", "Analysis, not advice. Markets can ignore any level - always use the stop."]
    return "\n".join(L)


# ============================================================
# SPOT SCANNER  (/spot)  - which coins to ACCUMULATE, not trade
# ============================================================

SPOT_FALLBACK = ["BTC", "ETH", "SOL", "BNB", "XRP", "DOGE", "ADA", "AVAX", "LINK", "TON", "SUI",
                 "DOT", "LTC", "NEAR", "ARB", "OP", "APT", "ATOM", "INJ", "AAVE", "UNI", "TRX",
                 "FIL", "HBAR", "ICP", "RENDER", "TAO", "SEI", "TIA", "PEPE"]


def spot_features(df, btc_df):
    """Score a coin for spot accumulation from its DAILY chart (0-100) + buy plan."""
    if df is None or len(df) < 120:
        return None
    c = df.iloc[-2]
    price = float(df.iloc[-1]["close"])
    atr = safe_float(c["atr"])
    if not atr or atr <= 0 or pd.isna(c["rsi"]):
        return None

    closes = df["close"].values
    ema21, ema50, ema200 = float(c["ema21"]), float(c["ema50"]), float(c["ema200"])
    rsi = float(c["rsi"])
    ret7 = pct(price, float(closes[-8]))
    ret30 = pct(price, float(closes[-31]))
    btc30 = None
    if btc_df is not None and len(btc_df) > 40:
        btc30 = pct(float(btc_df["close"].iloc[-1]), float(btc_df["close"].iloc[-31]))
    rs30 = None if (ret30 is None or btc30 is None) else ret30 - btc30
    hi90 = float(df["high"].iloc[-91:-1].max())
    dd = (hi90 - price) / hi90 * 100
    slope = pct(ema50, float(df["ema50"].iloc[-12]))
    v7, v30 = df["volume"].iloc[-8:-1].mean(), df["volume"].iloc[-31:-1].mean()
    volr = float(v7 / v30) if v30 and v30 > 0 else 1.0
    dist21 = (price - ema21) / atr
    atr_pct = atr / price * 100

    score, why, warn = 0.0, [], []
    # --- trend (30) ---
    if price > ema200:
        score += 10; why.append("Above the 200-day EMA (long-term uptrend)")
    else:
        warn.append("Below the 200-day EMA - long-term downtrend")
    if ema50 > ema200:
        score += 8
    if price > ema50:
        score += 6
    if slope is not None and slope > 0:
        score += 6; why.append(f"50-day EMA rising ({slope:+.1f}% in 11d)")
    # --- momentum health (20) ---
    if 40 <= rsi <= 60:
        score += 12; why.append(f"Daily RSI {rsi:.0f}: healthy, not overheated")
    elif 60 < rsi <= 68:
        score += 8
    elif 30 <= rsi < 40:
        score += 6; why.append(f"Daily RSI {rsi:.0f}: oversold bounce area")
    elif rsi > 75:
        warn.append(f"Daily RSI {rsi:.0f}: overheated - wait for a dip")
    if c["macd_hist"] > 0:
        score += 4
        if c["macd_hist"] > df["macd_hist"].iloc[-3]:
            score += 4
    # --- relative strength (20) ---
    if rs30 is not None and rs30 > 0:
        score += 10; why.append(f"Beating BTC over 30d ({ret30:+.1f}% vs {btc30:+.1f}%)")
        if rs30 > 5:
            score += 5
    if ret7 is not None and ret7 > 0:
        score += 5
    # --- entry value (20) ---
    if -2.0 <= dist21 <= 1.2 and price > ema50:
        score += 12; why.append("Pulling back into its 21/50-day EMA zone - good entry area")
    elif dist21 > 2.5:
        warn.append("Extended above its 21-day EMA - chasing risk")
    if 8 <= dd <= 35:
        score += 8; why.append(f"{dd:.0f}% below the 90-day high - room to recover")
    elif dd < 3:
        warn.append("At 90-day highs - breakout or top, size small")
    # --- volume (10) ---
    if volr >= 1.4:
        score += 10; why.append(f"Volume rising ({volr:.1f}x 30d average)")
    elif volr >= 1.1:
        score += 6

    # --- penalties / caps ---
    if price < ema200:
        score = min(score, 45)
    if rsi > 75:
        score -= 10
    if atr_pct > 12:
        score -= 5; warn.append(f"Very volatile (ATR {atr_pct:.0f}% per day) - small size")
    score = max(0, min(100, round(score)))

    extended = dist21 > 1.8 or rsi > 68
    if price < ema200:
        action, verdict = "AVOID", "🚫 AVOID (downtrend)"
    elif score >= 70 and not extended:
        action, verdict = "BUY", "✅ ACCUMULATE NOW"
    elif score >= 65 and extended:
        action, verdict = "WAIT", "⏳ STRONG but extended - buy the dip"
    elif score >= 55:
        action, verdict = "WATCH", "👀 WATCHLIST - only on dips"
    else:
        action, verdict = "AVOID", "🚫 AVOID for now"

    # --- buy plan: 3 tranches ---
    if action in ("WAIT",) or (action == "WATCH" and extended):
        t1, t2, t3 = ema21 + 0.3 * atr, ema21, min(ema50, ema21 - 1.0 * atr)
        now_note = False
    else:
        t1 = price
        t2 = price - 0.9 * atr if ema21 >= price - 0.3 * atr else max(ema21, price - 1.0 * atr)
        t3 = min(t2 - 0.6 * atr, max(ema50, price - 2.4 * atr))
        now_note = True
    tranches = [(t1, 40, "now" if now_note else "first dip"), (t2, 30, "EMA21 area"), (t3, 30, "EMA50/support")]

    low30 = float(df["low"].iloc[-31:-1].min())
    invalid = max(ema200 * 0.97, min(low30, ema50) - 0.5 * atr)
    if invalid >= price:
        invalid = price - 3 * atr

    highs, _ = find_pivots(df.iloc[:-1].iloc[-250:].reset_index(drop=True), 4, 4)
    res = sorted({round(h[1], 8) for h in highs if h[1] > price + 1.5 * atr})
    t_1 = res[0] if res else price + 3 * atr
    t_2 = next((x for x in res if x > t_1 + 2 * atr), max(hi90, t_1 + 3 * atr))
    t_3 = max(t_2 + (t_2 - t_1), hi90 * 1.05)
    targets = [t_1, t_2, t_3]

    return {"price": price, "score": score, "action": action, "verdict": verdict,
            "tranches": tranches, "invalid": invalid, "targets": targets,
            "why": why[:4], "warn": warn[:3], "rsi": rsi, "dd": dd, "ret7": ret7, "ret30": ret30,
            "btc30": btc30, "rs30": rs30, "above50": price > ema50, "above200": price > ema200, "atr_pct": atr_pct, "ema21": ema21, "dist21": dist21}


def spot_universe():
    try:
        tickers = exchange.fetch_tickers()
        rows = []
        for sym, t in tickers.items():
            if not sym.endswith("/USDT") or ":" in sym:
                continue
            base = sym.split("/")[0]
            if base in STABLES or base in WRAPPED:
                continue
            qv = safe_float(t.get("quoteVolume"))
            if qv is None:
                bv, last = safe_float(t.get("baseVolume")), safe_float(t.get("last"))
                qv = bv * last if bv and last else 0
            if qv >= SPOT_MIN_QUOTE_VOL:
                rows.append((base, qv))
        rows.sort(key=lambda x: -x[1])
        coins = [b for b, _ in rows[:SPOT_UNIVERSE_SIZE]]
        if len(coins) >= 10:
            return coins
    except Exception as e:
        print("spot universe:", str(e)[:100])
    return SPOT_FALLBACK[:SPOT_UNIVERSE_SIZE]


SPOT_CACHE = {"ts": 0, "data": None}


def run_spot_scan(force=False):
    if not force and SPOT_CACHE["data"] and time.time() - SPOT_CACHE["ts"] < SPOT_CACHE_SEC:
        return SPOT_CACHE["data"]
    t0 = time.time()
    coins = spot_universe()
    try:
        btc_df = get_df_cached("BTC/USDT", "1d", 300, ttl=SPOT_CACHE_SEC)
    except Exception as e:
        print("spot BTC:", str(e)[:80])
        btc_df = None

    rows = []
    for coin in coins:
        if time.time() - t0 > 150:                       # never block the bot for long
            break
        try:
            df = get_df_cached(f"{coin}/USDT", "1d", 300, ttl=SPOT_CACHE_SEC)
            f = spot_features(df, btc_df)
            if f:
                f["coin"] = coin
                rows.append(f)
        except Exception as e:
            print(f"spot {coin}:", str(e)[:60])

    regime = None
    if btc_df is not None:
        regime = tf_snapshot(btc_df)
    btc7 = None
    if btc_df is not None and len(btc_df) > 10:
        btc7 = pct(float(btc_df["close"].iloc[-1]), float(btc_df["close"].iloc[-8]))
    data = {"rows": sorted(rows, key=lambda r: -r["score"]), "regime": regime, "btc7": btc7,
            "scanned": len(rows), "ts": time.time()}
    SPOT_CACHE.update({"ts": time.time(), "data": data})
    return data


def regime_text(regime):
    if not regime:
        return "Market regime: unknown (BTC data unavailable)"
    fng = FNG["value"]
    fng_txt = f" | Fear&Greed {fng} ({FNG['label']})" if fng is not None else ""
    if regime["label"] == "BULLISH" and (fng is None or fng < 80):
        advice = "RISK-ON: you can deploy ~50-60% of your spot budget, in 3 tranches"
    elif regime["label"] == "BEARISH":
        advice = "RISK-OFF: only BTC/ETH DCA, max ~15% now - keep the rest in stablecoins"
    else:
        advice = "SELECTIVE: deploy ~25-30% now, keep the rest for dips"
    return f"BTC daily trend {regime['label']} ({regime['bias']:+.1f}){fng_txt}\n👉 {advice}"


def format_spot(data, top=5, compact=False):
    rows = data["rows"]
    L = ["💱 SPOT BUY LIST (accumulate, not leverage)", "━━━━━━━━━━━━━━━━━━━━",
         f"{utc_dt(data['ts']).strftime('%d %b %H:%M')} UTC | scanned {data['scanned']} liquid OKX coins",
         regime_text(data["regime"]), ""]

    buy = [r for r in rows if r["action"] == "BUY"][:top]
    wait = [r for r in rows if r["action"] == "WAIT"][:4]
    watch = [r for r in rows if r["action"] == "WATCH"][:4]
    if not buy:
        L.append("No coin passes the strict 'buy now' filter today. Patience is a position.\n")

    medals = ["🥇", "🥈", "🥉", "4️⃣", "5️⃣"]
    for i, r in enumerate(buy):
        L.append(f"{medals[i]} {r['coin']}/USDT - score {r['score']}/100 - {r['verdict']}")
        L.append(f"Price {fmt_price(r['price'])} | 7d {fmt_pct(r['ret7'], 1)} | 30d {fmt_pct(r['ret30'], 1)}"
                 f" (BTC {fmt_pct(r['btc30'], 1)}) | RSI {r['rsi']:.0f} | {r['dd']:.0f}% below 90d high")
        L.append("Buy in 3 tranches: " + " | ".join(f"{pc}% @ {fmt_price(px)}" for px, pc, _ in r["tranches"]))
        if not compact:
            L.append("Targets: " + " → ".join(fmt_price(t) for t in r["targets"]) + "  (hold 2-8 weeks)")
            L.append(f"Re-evaluate / exit if a DAILY candle closes below {fmt_price(r['invalid'])}")
            for w in r["why"][:3]:
                L.append(f"  • {w}")
            for w in r["warn"][:2]:
                L.append(f"  ⚠ {w}")
        L.append("")

    if wait:
        L.append("⏳ STRONG BUT EXTENDED - set limit buys, do not chase")
        for r in wait:
            L.append(f"• {r['coin']} ({r['score']}): buy zone {fmt_price(r['tranches'][1][0])} "
                     f"(now {fmt_price(r['price'])}, {r['dist21']:.1f} ATR above EMA21)")
        L.append("")
    if watch and not compact:
        L.append("👀 WATCHLIST (needs a better setup)")
        L.append(", ".join(f"{r['coin']} ({r['score']})" for r in watch))
        L.append("")
    avoid = [r for r in rows if r["action"] == "AVOID"]
    if avoid and not compact:
        weak = sorted(avoid, key=lambda r: r["score"])[:6]
        L.append("🚫 AVOID FOR SPOT (downtrend / weak): " + ", ".join(r["coin"] for r in weak))
        L.append("")

    L.append("Rules: never put everything in at once, never buy below the invalidation level, "
             "and keep stablecoins for dips. Analysis only - not financial advice.")
    return "\n".join(L)


# ============================================================
# SCORING (live news + market-mover signals)
# ============================================================

def score_side(coin, m, d, news, deriv, btc_1h, htf=None):
    """Score one direction (d=+1 LONG, d=-1 SHORT). Max about 13."""
    s, why = 0, []
    word = "bullish" if d == 1 else "bearish"

    ns = news["score"] * d
    news_aligned = ns >= 1.5
    if ns >= 3:
        s += 3
        why.append(f"Strong {word} news flow (score {news['score']:+.1f})")
    elif ns >= 1.5:
        s += 2
        why.append(f"{word.capitalize()} news (score {news['score']:+.1f})")

    ch15 = (m["ch15"] or 0) * d
    if ch15 >= 3:
        s += 3
        why.append(f"Explosive 15m move ({m['ch15']:+.2f}%)")
    elif ch15 >= 2:
        s += 2
        why.append(f"Strong 15m move ({m['ch15']:+.2f}%)")
    elif ch15 >= 1:
        s += 1
        why.append(f"15m move ({m['ch15']:+.2f}%)")

    vr = m["vr"] or 0
    candle_ok = (m["candle_up"] and d == 1) or ((not m["candle_up"]) and d == -1)
    if vr >= 3 and candle_ok:
        s += 2
        why.append(f"Volume spike {vr:.1f}x average")
    elif vr >= 2 and candle_ok:
        s += 1
        why.append(f"Above-average volume {vr:.1f}x")

    if (m["ch1h"] or 0) * d >= 1.5:
        s += 1
        why.append(f"1h trend agrees ({m['ch1h']:+.2f}%)")

    if (m["trend"] == "UP" and d == 1) or (m["trend"] == "DOWN" and d == -1):
        s += 1
        why.append("5m EMA structure agrees")

    if htf:                                           # NEW: bigger-timeframe filter
        if (htf["trend"] == "UP" and d == 1) or (htf["trend"] == "DOWN" and d == -1):
            s += 1
            why.append(f"1h EMA trend agrees ({htf['trend']})")
        elif (htf["trend"] == "DOWN" and d == 1) or (htf["trend"] == "UP" and d == -1):
            s -= 1
            why.append(f"Penalty: against the 1h trend ({htf['trend']})")

    rsi_side = m["rsi"] if d == 1 else 100 - m["rsi"]
    if rsi_side >= 80:
        s -= 1
        why.append("Penalty: RSI overextended (chasing risk)")

    funding = deriv.get("funding")
    if funding is not None:
        if d == 1 and funding > 0.0005:
            s -= 1
            why.append(f"Penalty: crowded longs (funding {funding * 100:+.3f}%)")
        if d == -1 and funding < -0.0005:
            s -= 1
            why.append(f"Penalty: crowded shorts (funding {funding * 100:+.3f}%)")

    oi_ch = deriv.get("oi_change")
    if oi_ch is not None and oi_ch >= 1.5 and ch15 >= 1:
        s += 1
        why.append(f"Open interest rising with price ({oi_ch:+.1f}%)")

    if coin != "BTC" and btc_1h is not None and btc_1h * d >= 0.5:
        s += 1
        why.append(f"BTC supports direction ({btc_1h:+.2f}% 1h)")

    return s, why, news_aligned


def levels(side, entry, atr, df):
    d = 1 if side == "LONG" else -1
    recent = df.iloc[-8:-1]
    swing = recent["low"].min() if d == 1 else recent["high"].max()

    dist_struct = abs(entry - swing) + 0.2 * atr
    lower = max(1.2 * atr, entry * MIN_STOP_PCT)
    upper = max(lower, min(2.5 * atr, entry * MAX_STOP_PCT))
    dist = min(max(dist_struct, lower), upper)

    return entry - d * dist, entry + d * dist * TP1_R, entry + d * dist * TP2_R


def suggest_size(entry, sl, side):
    risk = ACCOUNT_SIZE * RISK_PCT
    stop_pct = abs(entry - sl) / entry
    notional = risk / (stop_pct + 2 * FEE_RATE)
    margin = notional / LEVERAGE

    capped = margin > MAX_MARGIN_PER_TRADE
    if capped:
        margin = MAX_MARGIN_PER_TRADE
        notional = margin * LEVERAGE

    liq = entry * (1 - 1 / LEVERAGE) if side == "LONG" else entry * (1 + 1 / LEVERAGE)
    return {
        "qty": notional / entry, "notional": notional, "margin": margin,
        "max_loss": notional * (stop_pct + 2 * FEE_RATE),
        "stop_pct": stop_pct * 100, "liq": liq, "capped": capped,
    }


# ============================================================
# RESULTS IN R  (new: real performance numbers)
# ============================================================

def r_of(t):
    """R multiple of a closed signal (50% off at TP1, rest to TP2 / breakeven)."""
    if t.get("r") is not None:
        return t["r"]
    reason = t.get("reason")
    tp1_r, tp2_r = t.get("tp1_r", TP1_R), t.get("tp2_r", TP2_R)
    if reason == "SL":
        return -1.0
    if reason == "BE":
        return 0.5 * tp1_r
    if reason == "TP2":
        return 0.5 * tp1_r + 0.5 * tp2_r
    return 0.5 * tp1_r if t.get("tp1_hit") else 0.0          # EXPIRED


def perf_stats(closed):
    rs = [r_of(t) for t in closed]
    n = len(rs)
    if not n:
        return None
    wins = [r for r in rs if r > 0]
    losses = [r for r in rs if r < 0]
    gross_l = abs(sum(losses))
    return {"n": n, "total_r": sum(rs), "avg_r": sum(rs) / n,
            "winrate": len(wins) / n * 100,
            "pf": (sum(wins) / gross_l) if gross_l > 0 else None}


def breaker_reason(state):
    now = time.time()
    if now < state.get("breaker_until", 0):
        return "circuit breaker (losing streak)"
    day_start = datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0).timestamp()
    day_r = sum(r_of(t) for t in state["closed"] if t.get("closed_ts", 0) >= day_start)
    if day_r <= DAILY_LOSS_LIMIT_R:
        return f"daily loss limit ({day_r:+.1f}R)"
    return None


# ============================================================
# SIGNALS
# ============================================================

def log_event(state, coin, side, action):
    state["log"].append({"ts": time.time(), "coin": coin, "side": side, "action": action})


def evaluate_coin(state, coin, m, df, btc_1h):
    news = news_for(coin)
    deriv = DERIV.get(coin, {})
    htf = HTF.get(coin)

    long_s, long_w, long_news = score_side(coin, m, 1, news, deriv, btc_1h, htf)
    short_s, short_w, short_news = score_side(coin, m, -1, news, deriv, btc_1h, htf)

    if long_s >= MIN_SCORE + LONG_EXTRA_SCORE and long_s >= short_s + MIN_SCORE_GAP:
        side, score, why, news_aligned, d = "LONG", long_s, long_w, long_news, 1
    elif short_s >= MIN_SCORE + SHORT_EXTRA_SCORE and short_s >= long_s + MIN_SCORE_GAP:
        side, score, why, news_aligned, d = "SHORT", short_s, short_w, short_news, -1
    else:
        return

    # ---- Gates ----
    ch15, ch1h = (m["ch15"] or 0) * d, (m["ch1h"] or 0) * d

    catalyst = news_aligned or ((m["vr"] or 0) >= 2.5 and ch15 >= 1.5)
    if not catalyst:
        return
    if ch15 < 0.5:                       # price must be reacting
        return
    if ch1h > MAX_EXTENDED_1H:           # already ran too far
        return
    if coin != "BTC" and btc_1h is not None:
        if d == 1 and btc_1h <= -BTC_BLOCK_1H:
            return
        if d == -1 and btc_1h >= BTC_BLOCK_1H:
            return

    if event_blackout(EVENTS):           # NEW: no entries around FOMC/CPI/NFP
        return
    if breaker_reason(state):            # NEW: losing streak / daily loss guard
        return

    ensure_day(state)
    if state["day"]["count"] >= MAX_SIGNALS_PER_DAY:
        return
    if len(state["active"]) >= MAX_ACTIVE_SIGNALS:
        return
    if any(a["coin"] == coin for a in state["active"]):
        return
    if time.time() < state["cooldown"].get(f"{coin}:{side}", 0):
        return

    send_signal(state, coin, side, score, why, m, df, news, deriv, btc_1h)


def send_signal(state, coin, side, score, why, m, df, news, deriv, btc_1h):
    entry = m["price"]
    sl, tp1, tp2 = levels(side, entry, m["atr"], df)
    size = suggest_size(entry, sl, side)

    dist = abs(entry - sl)
    rr1, rr2 = abs(tp1 - entry) / dist, abs(tp2 - entry) / dist
    d = 1 if side == "LONG" else -1
    chase = entry + d * 0.3 * dist

    state["counter"] += 1
    sid = state["counter"]
    state["active"].append({
        "id": sid, "coin": coin, "side": side, "entry": entry,
        "sl": sl, "tp1": tp1, "tp2": tp2, "tp1_hit": False,
        "tp1_r": TP1_R, "tp2_r": TP2_R,
        "opened_ts": time.time(), "last_checked": int(df.iloc[-1]["time"]),
    })
    state["cooldown"][f"{coin}:{side}"] = time.time() + COOLDOWN_MIN * 60
    state["day"]["count"] += 1
    log_event(state, coin, side, "SIGNAL")

    headlines = "\n".join(
        f"• {it['title'][:110]} ({it['source']})\n  {it['link']}" for it in news["items"]
    ) or "• No headline - move driven by price/volume"

    warnings = []
    if size["capped"]:
        warnings.append(f"Tight stop: size capped at {MAX_MARGIN_PER_TRADE:.0f} USDT margin (real risk < {RISK_PCT * 100:.1f}%)")
    if FNG["value"] is not None:
        if side == "LONG" and FNG["value"] >= 80:
            warnings.append(f"Extreme Greed ({FNG['value']}) - late-long risk")
        if side == "SHORT" and FNG["value"] <= 20:
            warnings.append(f"Extreme Fear ({FNG['value']}) - short-squeeze risk")
    if m["trend"] == "UP" and side == "SHORT" or m["trend"] == "DOWN" and side == "LONG":
        warnings.append("Against the 5m EMA trend (news-driven reversal attempt)")
    for e in events_within(EVENTS, 6, min_impact=3)[:2]:
        warnings.append(f"{short_title(e['title'])} in {fmt_countdown(e['ts'] - time.time(), False)} - expect a spike")
    warnings.append("News can reverse fast. Use the stop loss.")

    funding = deriv.get("funding")
    fng_txt = f"{FNG['value']} ({FNG['label']})" if FNG["value"] is not None else "N/A"
    htf = HTF.get(coin)

    send_alert(
        f"{side_emoji(side)} {side} SIGNAL - {coin}/USDT\n"
        f"News + Market Mover | Score {score}/13\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"Time: {now_utc()}\n"
        f"Signal ID: #{sid}\n"
        f"Timeframe: 5m trigger | 1h trend {htf['trend'] if htf else 'N/A'} | "
        f"expected hold 1-8h | tracked {SIGNAL_EXPIRY_HOURS}h\n\n"
        f"💰 Entry: {fmt_price(entry)}  (don't chase beyond {fmt_price(chase)})\n"
        f"🛑 Stop Loss: {fmt_price(sl)}  ({size['stop_pct']:.2f}% away)\n"
        f"🎯 TP1: {fmt_price(tp1)}  (R:R 1:{rr1:.1f})\n"
        f"🎯 TP2: {fmt_price(tp2)}  (R:R 1:{rr2:.1f})\n"
        f"↪ At TP1: take partial profit, move SL to entry\n\n"
        f"📰 CATALYST\n{headlines}\n\n"
        f"📈 MARKET\n"
        f"5m {fmt_pct(m['ch5'])} | ~15m {fmt_pct(m['ch15'])} | ~1h {fmt_pct(m['ch1h'])}\n"
        f"Volume {m['vr'] or 0:.1f}x | RSI {m['rsi']:.0f} | Trend {m['trend']}\n"
        f"Funding {fmt_pct(None if funding is None else funding * 100, 4)} | "
        f"OI {fmt_pct(deriv.get('oi_change'), 1)}\n"
        f"BTC 1h {fmt_pct(btc_1h)} | Fear&Greed {fng_txt}\n\n"
        f"📐 SUGGESTED SIZE ({ACCOUNT_SIZE:.0f} USDT account)\n"
        f"ISOLATED | {LEVERAGE}x\n"
        f"Position: {fmt_qty(size['qty'])} {coin} (≈ {size['notional']:.2f} USDT)\n"
        f"Margin: {size['margin']:.2f} USDT | Max loss at SL: {size['max_loss']:.2f} USDT\n"
        f"Approx. liquidation: {fmt_price(size['liq'])}\n\n"
        f"🧠 WHY\n" + "\n".join(f"• {w}" for w in why[:8]) + "\n\n"
        f"⚠️ " + "\n⚠️ ".join(warnings) + "\n\n"
        f"Signal only. The bot places NO orders. Want the full plan? /entry {coin}"
    )


def send_watch_alerts(state, items, metrics):
    if not SEND_WATCH_ALERTS:
        return
    ensure_day(state)

    for it in items:
        for coin in it["coins"]:
            if coin == "MARKET" or coin not in COINS:
                continue
            key = f"{coin}"
            if time.time() < state["watch_cd"].get(key, 0):
                continue
            state["watch_cd"][key] = time.time() + WATCH_COOLDOWN_MIN * 60
            state["day"]["watch"] += 1
            log_event(state, coin, "WATCH", "WATCH")

            m = metrics.get(coin) or {}
            direction = "BULLISH" if it["score"] > 0 else "BEARISH"
            send_alert(
                f"👀 HIGH-IMPACT NEWS - {coin} ({direction})\n"
                f"━━━━━━━━━━━━━━━━━━━━\n"
                f"{it['title'][:200]}\n"
                f"Source: {it['source']}\n{it['link']}\n\n"
                f"Impact score: {it['score']:+.1f}\n"
                f"Price now: {fmt_price(m.get('price'))} | ~15m {fmt_pct(m.get('ch15'))} | "
                f"Volume {m.get('vr') or 0:.1f}x\n\n"
                f"No trade signal yet - waiting for price/volume confirmation.\n"
                f"A signal is sent only if the market reacts. Full plan: /entry {coin}"
            )


# ============================================================
# OUTCOME TRACKING
# ============================================================

def close_signal(state, s, reason):
    rec = {
        "id": s["id"], "coin": s["coin"], "side": s["side"],
        "reason": reason, "tp1_hit": s["tp1_hit"], "closed_ts": time.time(),
        "tp1_r": s.get("tp1_r", TP1_R), "tp2_r": s.get("tp2_r", TP2_R),
    }
    rec["r"] = r_of(rec)
    state["closed"].append(rec)
    if s in state["active"]:
        state["active"].remove(s)
    if reason == "SL":
        state["cooldown"][f"{s['coin']}:{s['side']}"] = time.time() + 2 * COOLDOWN_MIN * 60

    titles = {
        "SL": "❌ STOP LOSS HIT", "TP2": "✅ TP2 HIT",
        "BE": "🔒 CLOSED AT BREAKEVEN (after TP1)", "EXPIRED": "⌛ SIGNAL EXPIRED",
    }
    send(
        f"{titles[reason]} - {s['coin']}\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"#{s['id']} {s['side']} | Entry {fmt_price(s['entry'])}\n"
        f"SL {fmt_price(s['sl'])} | TP1 {fmt_price(s['tp1'])} | TP2 {fmt_price(s['tp2'])}\n"
        f"TP1 hit: {'Yes' if s['tp1_hit'] else 'No'} | Result: {rec['r']:+.2f}R\n"
        f"Tracking only - no real trade."
    )

    # losing-streak breaker
    last = [t for t in state["closed"] if t["reason"] in ("SL", "BE", "TP2")][-BREAKER_LOSSES:]
    if reason == "SL" and len(last) == BREAKER_LOSSES and all(t["reason"] == "SL" for t in last):
        state["breaker_until"] = time.time() + BREAKER_PAUSE_HOURS * 3600
        send(f"⏸ CIRCUIT BREAKER: {BREAKER_LOSSES} stop-losses in a row.\n"
             f"New signals paused for {BREAKER_PAUSE_HOURS}h - the market is not behaving like the news model expects.")


def check_active(state, dfs):
    for s in state["active"][:]:
        df = dfs.get(s["coin"])
        if df is None:
            continue

        if time.time() - s["opened_ts"] > SIGNAL_EXPIRY_HOURS * 3600:
            close_signal(state, s, "EXPIRED")
            continue

        d = 1 if s["side"] == "LONG" else -1
        closed = df.iloc[:-1]

        for _, cd in closed[closed["time"] > s["last_checked"]].iterrows():
            fav = float(cd["high"]) if d == 1 else float(cd["low"])
            adv = float(cd["low"]) if d == 1 else float(cd["high"])
            s["last_checked"] = int(cd["time"])

            sl_now = s["entry"] if s["tp1_hit"] else s["sl"]

            if adv * d <= sl_now * d:                      # SL first (conservative)
                close_signal(state, s, "BE" if s["tp1_hit"] else "SL")
                break
            if fav * d >= s["tp2"] * d:
                s["tp1_hit"] = True
                close_signal(state, s, "TP2")
                break
            if not s["tp1_hit"] and fav * d >= s["tp1"] * d:
                s["tp1_hit"] = True
                send(
                    f"🎯 TP1 HIT - {s['coin']}\n"
                    f"#{s['id']} {s['side']} | TP1 {fmt_price(s['tp1'])}\n"
                    f"Take partial profit and move SL to entry ({fmt_price(s['entry'])}).\n"
                    f"Next target TP2: {fmt_price(s['tp2'])}\n"
                    f"Tracking only - no real trade."
                )


# ============================================================
# REPORTS
# ============================================================

def format_stats(state, hours=24, title=None):
    since = time.time() - hours * 3600
    log = [x for x in state["log"] if x["ts"] >= since]
    closed = [t for t in state["closed"] if t["closed_ts"] >= since]

    signals = [x for x in log if x["action"] == "SIGNAL"]
    watches = [x for x in log if x["action"] == "WATCH"]

    tp1 = sum(1 for t in closed if t["tp1_hit"]) + sum(1 for a in state["active"] if a["tp1_hit"])
    tp2 = sum(1 for t in closed if t["reason"] == "TP2")
    sl = sum(1 for t in closed if t["reason"] == "SL")
    be = sum(1 for t in closed if t["reason"] == "BE")
    exp = sum(1 for t in closed if t["reason"] == "EXPIRED")
    winners = sum(1 for t in closed if t["tp1_hit"])
    rate = winners / len(closed) * 100 if closed else 0.0
    ps = perf_stats(closed)

    lines = [
        title or f"📈 {hours}-HOUR NEWS-SIGNAL REPORT", "━━━━━━━━━━━━━━━━━━━━", now_utc(), "",
        f"Signals sent: {len(signals)} (LONG {sum(1 for x in signals if x['side'] == 'LONG')} / "
        f"SHORT {sum(1 for x in signals if x['side'] == 'SHORT')})",
        f"High-impact news alerts: {len(watches)}", "",
        f"TP1 hits: {tp1} | TP2 hits: {tp2}",
        f"SL hits: {sl} | Breakeven: {be} | Expired: {exp}",
        f"Still running: {len(state['active'])}",
        f"Hit rate (TP1+): {rate:.1f}% ({winners}/{len(closed)})",
    ]
    if ps:
        pf = f"{ps['pf']:.2f}" if ps["pf"] is not None else "n/a"
        lines += [f"Net result: {ps['total_r']:+.1f}R | avg {ps['avg_r']:+.2f}R/trade | profit factor {pf}"]
    lines += ["", "By coin:"]
    for coin in COINS:
        n = sum(1 for x in signals if x["coin"] == coin)
        if n:
            w = sum(1 for t in closed if t["coin"] == coin and t["tp1_hit"])
            c = sum(1 for t in closed if t["coin"] == coin)
            rr = sum(r_of(t) for t in closed if t["coin"] == coin)
            lines.append(f"  {coin}: {n} signals | {w}/{c} reached TP1+ | {rr:+.1f}R")
    br = breaker_reason(state)
    if br:
        lines += ["", f"⏸ New signals currently paused: {br}"]
    lines += ["", "Signals only. No orders are placed."]
    return "\n".join(lines)


def send_daily_report(state):
    send(format_stats(state, 24, "📈 24-HOUR NEWS-SIGNAL REPORT"))


def format_active(state):
    if not state["active"]:
        return "No active signals right now. Use /entry COIN for a fresh plan."
    L = ["📌 ACTIVE SIGNALS", "━━━━━━━━━━━━━━━━━━━━"]
    for s in state["active"]:
        px = LAST_PRICE.get(s["coin"])
        d = 1 if s["side"] == "LONG" else -1
        risk = abs(s["entry"] - s["sl"])
        r_now = (px - s["entry"]) * d / risk if px and risk else None
        age = fmt_countdown(time.time() - s["opened_ts"], False)
        left = fmt_countdown(SIGNAL_EXPIRY_HOURS * 3600 - (time.time() - s["opened_ts"]), False)
        L.append(f"#{s['id']} {side_emoji(s['side'])} {s['side']} {s['coin']} | open {age} | expires in {left}")
        L.append(f"   Entry {fmt_price(s['entry'])} | now {fmt_price(px)} "
                 f"({'N/A' if r_now is None else f'{r_now:+.2f}R'}) | TP1 hit: {'yes' if s['tp1_hit'] else 'no'}")
        L.append(f"   SL {fmt_price(s['entry'] if s['tp1_hit'] else s['sl'])} | TP1 {fmt_price(s['tp1'])} | TP2 {fmt_price(s['tp2'])}")
    return "\n".join(L)


# ============================================================
# EXTRA ANALYSIS TOOLS  (/market /sectors /compare /heat /backtest /chart /outlook + market alerts)
# ============================================================

SECTORS = {
    "Majors": ["BTC", "ETH", "BNB", "XRP", "TRX", "LTC", "BCH"],
    "Layer-1": ["SOL", "ADA", "AVAX", "DOT", "NEAR", "APT", "SUI", "SEI", "TON", "ATOM", "ICP", "HBAR", "INJ", "ALGO", "TIA", "KAS"],
    "Layer-2": ["ARB", "OP", "POL", "MATIC", "STRK", "IMX", "MNT", "ZK"],
    "DeFi": ["UNI", "AAVE", "LINK", "MKR", "CRV", "LDO", "JUP", "ONDO", "ENA", "PENDLE", "DYDX", "COMP", "SNX", "HYPE"],
    "Memes": ["DOGE", "SHIB", "PEPE", "WIF", "BONK", "FLOKI", "TRUMP", "PENGU", "POPCAT", "BRETT"],
    "AI / Data": ["TAO", "FET", "RENDER", "WLD", "AR", "GRT", "VIRTUAL", "ARKM", "AI16Z"],
    "Legacy / Infra": ["FIL", "THETA", "QNT", "VET", "XLM", "ETC", "EOS", "STX"],
}
COIN_SECTOR = {c: s for s, cs in SECTORS.items() for c in cs}


def norm_coin(text):
    return (text or "").upper().replace("/USDT", "").replace("-USDT", "").replace("USDT", "").strip() or (text or "").upper()


def trend_icon(label):
    return {"BULLISH": "🟢", "BEARISH": "🔴"}.get(label, "⚪")


def macd_arrow(s):
    return "↑" if s["macd_hist"] > s["macd_prev"] else "↓"


# ---------------- /market ----------------

def fetch_dominance():
    try:
        j = session.get("https://api.coingecko.com/api/v3/global", timeout=10).json()["data"]
        return {"btc": j["market_cap_percentage"]["btc"], "eth": j["market_cap_percentage"].get("eth"),
                "mcap_ch24": j.get("market_cap_change_percentage_24h_usd")}
    except Exception as e:
        print("dominance:", str(e)[:80])
        return None


def format_market():
    data = run_spot_scan()
    rows = data["rows"]
    L = ["🌍 MARKET OVERVIEW", "━━━━━━━━━━━━━━━━━━━━", now_utc(), ""]

    snaps = {}
    for tf in ("1d", "4h", "1h"):
        try:
            snaps[tf] = tf_snapshot(get_df_cached("BTC/USDT", tf, 300, ttl=300))
        except Exception:
            snaps[tf] = None
    L.append("₿ BTC TREND")
    for tf in ("1d", "4h", "1h"):
        s = snaps[tf]
        if s:
            L.append(f"{tf.upper():>3} {trend_icon(s['label'])} {s['label']:<8} {s['bias']:+.1f} | RSI {s['rsi']:.0f} | {s['structure']}")
    if snaps["1d"]:
        L.append(f"Price {fmt_price(snaps['1d']['price'])} | daily EMA50 {fmt_price(snaps['1d']['ema50'])} | EMA200 {fmt_price(snaps['1d']['ema200'])}")

    dom = fetch_dominance()
    if dom:
        L += ["", f"👑 BTC dominance {dom['btc']:.1f}%" + (f" | ETH {dom['eth']:.1f}%" if dom.get("eth") else "")
              + (f" | total market cap 24h {dom['mcap_ch24']:+.1f}%" if dom.get("mcap_ch24") is not None else "")]

    alts = [r for r in rows if r["coin"] not in ("BTC",)]
    if alts:
        b50 = sum(1 for r in alts if r.get("above50")) / len(alts) * 100
        b200 = sum(1 for r in alts if r.get("above200")) / len(alts) * 100
        btc7 = data.get("btc7")
        beat = (sum(1 for r in alts if btc7 is not None and r["ret7"] is not None and r["ret7"] > btc7) / len(alts) * 100) if btc7 is not None else None
        L += ["", f"📊 BREADTH ({len(alts)} liquid alts)",
              f"Above daily EMA50: {b50:.0f}% | above EMA200: {b200:.0f}%"]
        if beat is not None:
            L.append(f"Beating BTC over 7d: {beat:.0f}%  ({'alts leading' if beat >= 60 else 'BTC leading' if beat <= 35 else 'mixed'})")
        top = sorted([r for r in alts if r["ret7"] is not None], key=lambda r: -r["ret7"])
        if top:
            L.append("7d leaders: " + ", ".join(f"{r['coin']} {r['ret7']:+.0f}%" for r in top[:4]))
            L.append("7d laggards: " + ", ".join(f"{r['coin']} {r['ret7']:+.0f}%" for r in top[-4:][::-1]))
    else:
        b50 = beat = None

    fr = [(c, d.get("funding")) for c, d in DERIV.items() if d.get("funding") is not None]
    if fr:
        avg = sum(f for _, f in fr) / len(fr)
        hot = [c for c, f in fr if f > 0.0006]
        cold = [c for c, f in fr if f < -0.0006]
        L += ["", f"💸 FUNDING avg {avg * 100:+.4f}%" + (f" | crowded longs: {', '.join(hot)}" if hot else "")
              + (f" | crowded shorts: {', '.join(cold)}" if cold else "")]
    if FNG["value"] is not None:
        L.append(f"😱 Fear & Greed {FNG['value']} ({FNG['label']})")

    d1 = snaps["1d"]
    L.append("")
    if d1 and d1["label"] == "BULLISH" and (b50 is None or b50 >= 55):
        L.append("🧭 VERDICT: RISK-ON. Trend and breadth agree - look for long pullbacks; alts are tradeable.")
    elif d1 and d1["label"] == "BEARISH" and (b50 is None or b50 < 40):
        L.append("🧭 VERDICT: RISK-OFF. Weak trend and weak breadth - avoid alt longs, trade small or stay flat.")
    else:
        L.append("🧭 VERDICT: MIXED. Be selective - majors with clear levels only, smaller size on alts.")
    if beat is not None and d1 and d1["label"] != "BEARISH":
        if beat >= 60:
            L.append("Alts are outperforming BTC - alt setups have a tailwind.")
        elif beat <= 35:
            L.append("BTC is leading and alts lag - alt rallies tend to fade.")
    L.append("Sectors: /sectors | Coin plan: /entry COIN")
    return "\n".join(L)


# ---------------- /sectors ----------------

def format_sectors():
    data = run_spot_scan()
    groups = {}
    for r in data["rows"]:
        groups.setdefault(COIN_SECTOR.get(r["coin"], "Other"), []).append(r)
    stats = []
    for name, rs in groups.items():
        if len(rs) < 2:
            continue
        r7 = [r["ret7"] for r in rs if r["ret7"] is not None]
        r30 = [r["ret30"] for r in rs if r["ret30"] is not None]
        stats.append({"name": name, "n": len(rs), "r7": sum(r7) / len(r7) if r7 else 0,
                      "r30": sum(r30) / len(r30) if r30 else 0,
                      "score": sum(r["score"] for r in rs) / len(rs),
                      "best": max(rs, key=lambda r: r["score"])})
    if not stats:
        return "Not enough sector data right now. Try again in a minute."
    stats.sort(key=lambda s: -s["r7"])
    L = ["🧩 SECTOR STRENGTH (daily data, liquid OKX coins)", "━━━━━━━━━━━━━━━━━━━━", now_utc(), ""]
    for i, s in enumerate(stats):
        tag = "🔥 leading" if i == 0 else "🧊 lagging" if i == len(stats) - 1 else ""
        L.append(f"{s['name']} ({s['n']} coins) {tag}")
        L.append(f"   7d {s['r7']:+.1f}% | 30d {s['r30']:+.1f}% | avg spot score {s['score']:.0f} | best: {s['best']['coin']} ({s['best']['score']})")
    L += ["", f"Money rotates by sector: focus your search in {stats[0]['name']} (leader) and watch whether "
              f"{stats[1]['name'] if len(stats) > 1 else stats[0]['name']} turns up next.",
          "Then run /entry on the best coin of that sector."]
    return "\n".join(L)


# ---------------- /compare ----------------

def cmd_compare(chat_id, args):
    coins = []
    for a in args:
        c = norm_coin(a)
        if c and c not in coins:
            coins.append(c)
    coins = coins[:4]
    if len(coins) < 2:
        send("Usage: /compare SOL ETH   (2 to 4 coins)", chat_id)
        return
    typing(chat_id)
    send(f"🔎 Comparing {', '.join(coins)} ...", chat_id, silent=True)
    out = []
    for c in coins:
        res = analyze_coin(c)
        if "error" in res:
            send(f"⚠️ {c}: {res['error']}", chat_id)
            continue
        out.append(res)
    if len(out) < 2:
        return
    L = ["⚖️ COIN COMPARISON", "━━━━━━━━━━━━━━━━━━━━"]
    for res in out:
        s, p, sp = res["snaps"], res["primary"], res.get("spot")
        L.append(f"{res['coin']}  {fmt_price(s['1h']['price'])}")
        L.append("  " + " | ".join(f"{tf.upper()} {trend_icon(s[tf]['label'])}{s[tf]['bias']:+.1f}" for tf in ("1d", "4h", "1h", "15m")))
        L.append(f"  Best plan: {p['style']} {p['side']} ({p['entry_tf']}) conf {p['conf']} ({p['grade'].split()[0]}) | R:R 1:{p['rr'][1]:.1f}"
                 f" | {'ACTIVE' if p['now'] else 'wait ' + format(p['dist_pct'], '.1f') + '% away'}")
        if sp:
            L.append(f"  Spot: score {sp['score']}/100 {sp['verdict']} | 30d vs BTC {fmt_pct(sp['rs30'], 1)}")
        L.append("")
    best_trade = max(out, key=lambda r: r["primary"]["conf"])
    runner = sorted(out, key=lambda r: -r["primary"]["conf"])[1]["primary"]["conf"]
    L.append(f"🏆 Best trade setup now: {best_trade['coin']} (confidence {best_trade['primary']['conf']})"
             + ("  - close call, margin is small" if best_trade["primary"]["conf"] - runner < 8 else ""))
    spots = [r for r in out if r.get("spot")]
    if spots:
        bs = max(spots, key=lambda r: r["spot"]["score"])
        L.append(f"💱 Best for spot accumulation: {bs['coin']} (score {bs['spot']['score']})")
    L.append("Details: /entry COIN")
    send("\n".join(L), chat_id, buttons=[[(f"🔎 {r['coin']}", f"entry:{r['coin']}") for r in out]])


# ---------------- /heat ----------------

def format_heat(coin):
    coin = norm_coin(coin)
    if not coin_exists(coin):
        return f"{coin}/USDT was not found on OKX spot."
    sym = f"{coin}/USDT"
    L = [f"🌡 {coin} MULTI-TIMEFRAME HEAT MAP", "━━━━━━━━━━━━━━━━━━━━",
         "TF   trend      score  RSI  MACD  vs EMA50   structure"]
    score_sum, n = 0.0, 0
    for tf, bars in (("15m", 300), ("1h", 300), ("4h", 300), ("1d", 300), ("1w", 150)):
        try:
            s = tf_snapshot(get_df_cached(sym, tf, bars, ttl=120))
        except Exception:
            s = None
        if not s:
            L.append(f"{tf.upper():<4} n/a")
            continue
        weight = {"15m": 0.5, "1h": 1, "4h": 1.5, "1d": 2, "1w": 1.5}[tf]
        score_sum += s["bias"] * weight
        n += weight
        L.append(f"{tf.upper():<4} {trend_icon(s['label'])} {s['label']:<8} {s['bias']:+4.1f}  {s['rsi']:>3.0f}   {macd_arrow(s)}   "
                 f"{pct(s['price'], s['ema50']):+6.1f}%   {s['structure']}")
    if n:
        avg = score_sum / n
        word = "STRONGLY BULLISH" if avg >= 3 else "BULLISH" if avg >= 1.5 else "STRONGLY BEARISH" if avg <= -3 else "BEARISH" if avg <= -1.5 else "MIXED / RANGE"
        L += ["", f"Overall (higher timeframes weigh more): {word} ({avg:+.1f})",
              "Agreement across timeframes = cleaner trade. Disagreement = wait or trade smaller."]
    return "\n".join(L)


# ---------------- /backtest ----------------

def backtest_rule(df, side, rule, rr=2.0, atr_mult=1.5, horizon=40):
    """Simulate a price/volume rule. Fees included. Stop is checked before target in the same candle."""
    d = 1 if side == "LONG" else -1
    n = len(df)
    if n < 120:
        return None
    o, h, l, c = (df[k].values for k in ("open", "high", "low", "close"))
    e21, e50, atr = df["ema21"].values, df["ema50"].values, df["atr"].values
    h20 = df["high"].rolling(20).max().shift(1).values
    l20 = df["low"].rolling(20).min().shift(1).values
    volr = (df["volume"] / df["vol_ma"].shift(1)).values
    rs, tp_hits, sl_hits, i = [], 0, 0, 60
    while i < n - 2:
        a = atr[i]
        if not a or np.isnan(a):
            i += 1
            continue
        if rule == "pullback":
            if d == 1:
                cond = e21[i] > e50[i] and c[i] > e50[i] and l[i] <= e21[i] + 0.1 * a and c[i] > e21[i] and c[i] > o[i]
            else:
                cond = e21[i] < e50[i] and c[i] < e50[i] and h[i] >= e21[i] - 0.1 * a and c[i] < e21[i] and c[i] < o[i]
        else:
            v = volr[i] if not np.isnan(volr[i]) else 0
            if d == 1:
                cond = (not np.isnan(h20[i])) and c[i] > h20[i] and v >= 1.5 and c[i] > e50[i]
            else:
                cond = (not np.isnan(l20[i])) and c[i] < l20[i] and v >= 1.5 and c[i] < e50[i]
        if not cond:
            i += 1
            continue
        entry, risk = c[i], atr_mult * a
        sl, tp = entry - d * risk, entry + d * risk * rr
        end, outcome, exit_j = min(i + horizon, n - 2), None, min(i + horizon, n - 2)
        for j in range(i + 1, end + 1):
            hit_sl = (l[j] <= sl) if d == 1 else (h[j] >= sl)
            hit_tp = (h[j] >= tp) if d == 1 else (l[j] <= tp)
            if hit_sl:
                outcome, exit_j = -1.0, j
                sl_hits += 1
                break
            if hit_tp:
                outcome, exit_j = rr, j
                tp_hits += 1
                break
        if outcome is None:
            outcome = (c[end] - entry) * d / risk
        outcome -= 2 * FEE_RATE * entry / risk
        rs.append(float(outcome))
        i = exit_j + 3
    if not rs:
        return None
    eq = np.cumsum(rs)
    dd = float(np.max(np.maximum.accumulate(eq) - eq)) if len(eq) else 0.0
    return {"n": len(rs), "tp": tp_hits, "sl": sl_hits, "to": len(rs) - tp_hits - sl_hits,
            "winrate": tp_hits / len(rs) * 100, "avg_r": float(np.mean(rs)), "total_r": float(sum(rs)),
            "max_dd": dd, "rs": rs}


def edge_word(bt):
    if bt["n"] >= 30 and bt["avg_r"] >= 0.15:
        return "✅ positive"
    if bt["n"] >= 15 and bt["avg_r"] > 0:
        return "🟡 weak"
    if bt["n"] < 15:
        return "❔ too few trades"
    return "❌ none"


def bt_line(label, bt):
    if not bt:
        return f"{label}: no trades"
    return (f"{label}: {bt['n']} trades | TP {bt['winrate']:.0f}% SL {bt['sl'] / bt['n'] * 100:.0f}% | "
            f"avg {bt['avg_r']:+.2f}R | total {bt['total_r']:+.1f}R | max drawdown {bt['max_dd']:.1f}R | edge {edge_word(bt)}")


def format_backtest(coin, tf):
    coin = norm_coin(coin)
    if tf not in ("15m", "1h", "4h", "1d"):
        tf = "1h"
    if not coin_exists(coin):
        return f"{coin}/USDT was not found on OKX spot."
    df = add_indicators(get_df_deep(f"{coin}/USDT", tf, pages=3))
    days = len(df) * tf_seconds(tf) / 86400
    L = [f"🧪 BACKTEST {coin}/USDT {tf}", "━━━━━━━━━━━━━━━━━━━━",
         f"{len(df)} candles = about {days:.0f} days | fees included | stop checked first in a candle", "",
         "RULE 1 - Trend pullback (bounce off EMA21 in a trend), stop 1.5 ATR"]
    for side in ("LONG", "SHORT"):
        for rr in (1.5, 2.0, 3.0):
            L.append(bt_line(f"{side} {rr}R", backtest_rule(df, side, "pullback", rr)))
    L += ["", "RULE 2 - Breakout (close beyond 20-bar range with volume >=1.5x), stop 1.5 ATR"]
    for side in ("LONG", "SHORT"):
        L.append(bt_line(f"{side} 2R", backtest_rule(df, side, "breakout", 2.0)))
    L += ["", "How to read: avg R above +0.15 with 30+ trades = a real edge on this coin/timeframe. "
          "Below that, treat the rule as unproven here.",
          "Limits: tests price/volume rules only (news cannot be replayed). The past is not a promise."]
    return "\n".join(L)


def format_backtest_all(tf):
    tf = tf if tf in ("15m", "1h", "4h") else "1h"
    agg = {"pullback": [], "breakout": []}
    per = []
    for coin in COINS:
        try:
            df = add_indicators(get_df_deep(f"{coin}/USDT", tf, pages=3))
        except Exception:
            continue
        for rule in ("pullback", "breakout"):
            for side in ("LONG", "SHORT"):
                bt = backtest_rule(df, side, rule, 2.0)
                if bt:
                    agg[rule] += bt["rs"]
                    per.append((coin, rule, side, bt))
    if not per:
        return "Could not load enough history right now."
    L = [f"🧪 BACKTEST - all {len(COINS)} watched coins, {tf}, 2R target, fees included", "━━━━━━━━━━━━━━━━━━━━"]
    for rule, name in (("pullback", "Trend pullback"), ("breakout", "Breakout + volume")):
        rs = agg[rule]
        if rs:
            eq = np.cumsum(rs)
            dd = float(np.max(np.maximum.accumulate(eq) - eq))
            L.append(f"{name}: {len(rs)} trades | avg {np.mean(rs):+.2f}R | total {sum(rs):+.1f}R | win(R>0) {sum(1 for r in rs if r > 0) / len(rs) * 100:.0f}% | max DD {dd:.1f}R")
    ranked = sorted([p for p in per if p[3]["n"] >= 8], key=lambda p: -p[3]["avg_r"])
    if ranked:
        L += ["", "Best combos: " + "; ".join(f"{c} {s} {r[:4]} {b['avg_r']:+.2f}R (n={b['n']})" for c, r, s, b in ranked[:4]),
              "Worst combos: " + "; ".join(f"{c} {s} {r[:4]} {b['avg_r']:+.2f}R (n={b['n']})" for c, r, s, b in ranked[-3:])]
    L += ["", "Positive average R across many coins is a good sign; if it is near zero or negative, "
          "do not rely on that rule alone. News is not included in this test."]
    return "\n".join(L)


def cmd_backtest(chat_id, args):
    args = [a for a in args]
    tf = next((a.lower() for a in args if a.lower() in ("15m", "1h", "4h", "1d")), "1h")
    names = [a for a in args if a.lower() not in ("15m", "1h", "4h", "1d")]
    typing(chat_id)
    if names and names[0].lower() == "all":
        send(f"🧪 Back-testing {len(COINS)} coins on {tf} (about 30-60 s) ...", chat_id, silent=True)
        send(format_backtest_all(tf), chat_id)
        return
    coin = norm_coin(names[0]) if names else "BTC"
    send(f"🧪 Back-testing {coin} on {tf} ...", chat_id, silent=True)
    try:
        send(format_backtest(coin, tf), chat_id, buttons=[[("🔎 Entry plan", f"entry:{coin}"), ("🌡 Heat map", f"heat:{coin}")]])
    except Exception as e:
        send(f"⚠️ Backtest failed: {str(e)[:100]}", chat_id)


# ---------------- /chart ----------------

def make_chart(res, plan, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    tf = plan["entry_tf"]
    df = res["dfs"][tf].iloc[-75:].reset_index(drop=True)
    snap = res["snaps"][tf]
    x = np.arange(len(df))
    up = (df["close"] >= df["open"]).values
    cols = ["#26a69a" if u else "#ef5350" for u in up]
    price = snap["price"]

    lo = min(df["low"].min(), plan["sl"])
    hi = max(df["high"].max(), plan["tps"][1])
    pad = (hi - lo) * 0.07
    lo, hi = lo - pad, hi + pad
    span = hi - lo

    fig, ax = plt.subplots(figsize=(10, 6), dpi=110)
    fig.patch.set_facecolor("#10141c")
    ax.set_facecolor("#10141c")
    ax.vlines(x, df["low"], df["high"], colors=cols, linewidth=1)
    body = (df["close"] - df["open"]).abs().clip(lower=price * 1e-5)
    ax.bar(x, body, bottom=np.minimum(df["open"], df["close"]), color=cols, width=0.62)
    ax.plot(x, df["ema21"], color="#ffb300", linewidth=1.1, label="EMA21")
    ax.plot(x, df["ema50"], color="#29b6f6", linewidth=1.1, label="EMA50")

    ax.axhspan(plan["zone_lo"], plan["zone_hi"], color="#2962ff", alpha=0.28)
    ax.axhline(plan["sl"], color="#ef5350", linestyle="--", linewidth=1)
    for tp in plan["tps"]:
        if tp <= hi:
            ax.axhline(tp, color="#66bb6a", linestyle=":", linewidth=1)
    ax.axhline(price, color="#e0e0e0", linewidth=0.7, alpha=0.6)
    for lv in snap["levels"]:
        if lo <= lv["price"] <= hi and lv["touches"] >= 2:
            ax.axhline(lv["price"], color="#9e9e9e", linewidth=0.6, alpha=0.45)
            ax.text(0, lv["price"], f"{fmt_price(lv['price'])} x{lv['touches']}", color="#9e9e9e", fontsize=7, va="bottom")

    # right-hand labels, spread out so they never overlap
    labels = [(price, f"now {fmt_price(price)}", "#e0e0e0"),
              ((plan["zone_lo"] + plan["zone_hi"]) / 2,
               f"ENTRY {fmt_price(plan['zone_lo'])}-{fmt_price(plan['zone_hi'])}", "#82b1ff"),
              (plan["sl"], f"SL {fmt_price(plan['sl'])}", "#ef5350")]
    labels += [(tp, f"TP{i} {fmt_price(tp)}", "#66bb6a") for i, tp in enumerate(plan["tps"], 1) if tp <= hi]
    labels.sort(key=lambda t: -t[0])
    gap, ys = span * 0.045, []
    for y, _, _ in labels:
        ys.append(y if not ys else min(y, ys[-1] - gap))
    right = len(df) + 0.8
    for (y, text, col), ty in zip(labels, ys):
        ax.text(right, ty, text, color=col, va="center", fontsize=8,
                bbox=dict(boxstyle="round,pad=0.2", fc="#10141c", ec=col, lw=0.6))

    ax.set_ylim(lo, hi)
    ax.set_xlim(-1, len(df) + 16)
    ax.tick_params(colors="#9e9e9e", labelsize=8)
    for sp in ax.spines.values():
        sp.set_color("#2a2f3a")
    ax.grid(color="#1c212b", linewidth=0.5)
    ax.set_xticks([])
    ax.legend(loc="upper left", facecolor="#10141c", edgecolor="#2a2f3a", labelcolor="#cfd8dc", fontsize=8)
    ax.set_title(f"{res['coin']}/USDT {tf} - {plan['style']} {plan['side']} | confidence {plan['conf']}/100",
                 color="#eceff1", fontsize=11)
    fig.tight_layout()
    fig.savefig(path, facecolor=fig.get_facecolor())
    plt.close(fig)


def cmd_chart(chat_id, args):
    if not args:
        send("Usage: /chart BTC   (optional: /chart BTC swing | intraday | scalp)", chat_id)
        return
    coin = norm_coin(args[0])
    want = args[1].lower() if len(args) > 1 else None
    typing(chat_id)
    res = analyze_coin(coin)
    if "error" in res:
        send("⚠️ " + res["error"], chat_id)
        return
    plan = res["primary"]
    if want:
        for p in res["plans"]:
            if p["style"].lower() == want or p["entry_tf"] == want:
                plan = p
    path = f"/tmp/chart_{coin}.png"
    try:
        make_chart(res, plan, path)
    except Exception as e:
        traceback.print_exc()
        send(f"⚠️ Could not draw the chart: {str(e)[:100]}", chat_id)
        return
    cap = (f"{coin}/USDT {plan['entry_tf']} | {plan['style']} {plan['side']} | conf {plan['conf']}/100\n"
           f"Entry {fmt_price(plan['zone_lo'])}-{fmt_price(plan['zone_hi'])} | SL {fmt_price(plan['sl'])} | "
           f"TP1 {fmt_price(plan['tps'][0])}")
    send_photo(path, cap, chat_id, buttons=[[("📄 Full plan", f"entry:{coin}"), ("🌡 Heat map", f"heat:{coin}")]])
    try:
        os.remove(path)
    except OSError:
        pass


# ---------------- market alerts (not tied to any trade) ----------------

def check_market_alerts(state):
    alerts = state.setdefault("mkt_alerts", {})
    now = time.time()
    sent = 0

    def once(key, ttl=6 * 3600):
        if now - alerts.get(key, 0) < ttl:
            return False
        alerts[key] = now
        return True

    for coin in COINS:
        if sent >= 4:
            break
        try:
            df = get_df_cached(f"{coin}/USDT", "4h", 120, ttl=240)
        except Exception:
            continue
        c = df.iloc[-2]
        hh = df["high"].iloc[-22:-2].max()
        ll = df["low"].iloc[-22:-2].min()
        vavg = df["volume"].iloc[-22:-2].mean()
        vr = c["volume"] / vavg if vavg else 0
        key_t = int(c["time"])
        if c["close"] > hh and vr >= 1.5 and once(f"brk:{coin}:{key_t}", 12 * 3600):
            send_alert(f"📡 MARKET ALERT - {coin} BREAKOUT (4h)\n━━━━━━━━━━━━━━━━━━━━\n"
                       f"A 4h candle closed above the 20-candle high {fmt_price(hh)} on {vr:.1f}x volume.\n"
                       f"Close {fmt_price(c['close'])}. Retest of {fmt_price(hh)} holding = continuation.\nPlan: /entry {coin}")
            sent += 1
        elif c["close"] < ll and vr >= 1.5 and once(f"brd:{coin}:{key_t}", 12 * 3600):
            send_alert(f"📡 MARKET ALERT - {coin} BREAKDOWN (4h)\n━━━━━━━━━━━━━━━━━━━━\n"
                       f"A 4h candle closed below the 20-candle low {fmt_price(ll)} on {vr:.1f}x volume.\n"
                       f"Close {fmt_price(c['close'])}. Failure to reclaim {fmt_price(ll)} = more downside.\nPlan: /entry {coin}")
            sent += 1

    for coin, dv in DERIV.items():
        f = dv.get("funding")
        if f is None or sent >= 5:
            continue
        if f >= 0.0008 and once(f"fund+:{coin}:{today_str()}", 20 * 3600):
            send_alert(f"📡 MARKET ALERT - {coin} funding EXTREME POSITIVE ({f * 100:+.3f}%)\n"
                       f"Longs are crowded and paying a lot. Higher risk of a long squeeze / pullback. Plan: /entry {coin}")
            sent += 1
        elif f <= -0.0008 and once(f"fund-:{coin}:{today_str()}", 20 * 3600):
            send_alert(f"📡 MARKET ALERT - {coin} funding EXTREME NEGATIVE ({f * 100:+.3f}%)\n"
                       f"Shorts are crowded. Higher risk of a short squeeze bounce. Plan: /entry {coin}")
            sent += 1

    v = FNG["value"]
    if v is not None and (v <= 15 or v >= 85) and once(f"fng:{'low' if v <= 15 else 'high'}:{today_str()}", 20 * 3600):
        send_alert(f"📡 MARKET ALERT - Fear & Greed at {v} ({FNG['label']})\n"
                   + ("Extreme fear: historically near-capitulation zones - watch for reversals, but do not catch knives blindly."
                      if v <= 15 else "Extreme greed: crowded optimism - tighten risk, avoid chasing."))


# ---------------- weekly outlook ----------------

def format_outlook():
    L = [f"🗓 WEEKLY OUTLOOK - {utc_dt(time.time()).strftime('%a %d %b %Y')}", "━━━━━━━━━━━━━━━━━━━━"]
    try:
        d1 = tf_snapshot(get_df_cached("BTC/USDT", "1d", 300, ttl=600))
        h4 = tf_snapshot(get_df_cached("BTC/USDT", "4h", 300, ttl=600))
        try:
            w1 = tf_snapshot(get_df_cached("BTC/USDT", "1w", 150, ttl=3600))
        except Exception:
            w1 = None
    except Exception:
        return "Could not load BTC data for the outlook right now."
    price = d1["price"]
    L.append(f"₿ BTC {fmt_price(price)}")
    for name, s in (("Weekly", w1), ("Daily", d1), ("4h", h4)):
        if s:
            L.append(f"{name:<7}{trend_icon(s['label'])} {s['label']} ({s['bias']:+.1f}) | RSI {s['rsi']:.0f} | {s['structure']}")

    lv = [x["price"] for x in d1["levels"] + h4["levels"]]
    up = sorted({round(p, 2) for p in lv if p > price * 1.002})[:3]
    dn = sorted({round(p, 2) for p in lv if p < price * 0.998}, reverse=True)[:3]
    L += ["", "🧱 KEY LEVELS", "Resistance: " + (" | ".join(fmt_price(x) for x in up) or "none (price discovery)"),
          "Support:    " + (" | ".join(fmt_price(x) for x in dn) or "none")]
    if up and dn:
        L += ["", "📐 SCENARIOS",
              f"🟢 Bull: daily close above {fmt_price(up[0])} -> targets " + " / ".join(fmt_price(x) for x in up[1:3] or [up[0] * 1.03]),
              f"🔴 Bear: daily close below {fmt_price(dn[0])} -> targets " + " / ".join(fmt_price(x) for x in dn[1:3] or [dn[0] * 0.97]),
              f"⚪ Base case: range {fmt_price(dn[0])} - {fmt_price(up[0])} until one side breaks on volume."]
    evs = upcoming(EVENTS, min_impact=2, days=7, include_recent=False)
    L += ["", "📅 EVENTS THIS WEEK"]
    for e in evs[:8]:
        L.append(f"{IMPACT_ICON[e['impact']]} {utc_dt(e['ts']).strftime('%a %d %b %H:%M')} UTC - {e['title']} (in {fmt_countdown(e['ts'] - time.time(), False)})")
    if not evs:
        L.append("No medium/high-impact events.")
    L += ["", "Rule of thumb: trade smaller in the 30 minutes around the red events. Live clock: /timer"]
    return "\n".join(L)


# ============================================================
# TELEGRAM COMMANDS
# ============================================================

RT_STATUS = {"last_scan": 0, "coins_ok": 0, "scan_secs": 0.0}

HELP_TEXT = (
    "🤖 COMMANDS\n"
    "━━━━━━━━━━━━━━━━━━━━\n"
    "👇 Easiest: use the BUTTONS at the bottom (send /menu if you can't see them).\n\n"
    "/entry BTC  - exact entry zone, timeframe, SL, targets + why (works for ANY OKX coin)\n"
    "   (you can also just type a ticker like  sol)\n"
    "/chart BTC  - picture of the plan: candles, entry zone, SL, targets\n"
    "/heat BTC   - trend heat map across 15m / 1h / 4h / 1d / 1w\n"
    "/compare SOL ETH - side by side, which setup is better (2-4 coins)\n"
    "/market     - market overview: BTC trend, dominance, breadth, funding, risk-on/off\n"
    "/sectors    - which sectors (L1, memes, AI, DeFi...) are leading\n"
    "/backtest BTC 1h - did the rules work in the past? (/backtest all 1h for every coin)\n"
    "/outlook    - weekly outlook: levels, bull/bear scenarios, events\n"
    "/spot       - best coins to buy in SPOT now (3-tranche buy plan)\n"
    "/events     - all events for the next 30 days  (/events 7 = 7 days, /events all = incl. minor)\n"
    "/next       - next event with details\n"
    "/timer      - live ticking countdown board (auto-updating message)\n"
    "/signals    - active news signals with live R\n"
    "/stats 7    - performance of the last N days (in R)\n"
    "/fng        - Fear & Greed + BTC trend\n"
    "/addevent [high|medium|low] 2026-12-20 12:00 ARB token unlock\n"
    "/delevent ID - remove an event you added\n"
    "/digest     - morning digest now\n"
    "/status     - bot health\n"
    "/coins      - coins watched for live signals\n\n"
    "Market alerts (range breakouts, extreme funding, extreme fear/greed) arrive automatically.\n"
    f"Times: UTC + {LOCAL_TZ_NAME}. Analysis only - the bot never trades."
)

BOT_COMMANDS = [
    ("entry", "Exact entry plan for a coin, e.g. /entry BTC"),
    ("chart", "Chart of the plan, e.g. /chart BTC"),
    ("heat", "Multi-timeframe heat map"),
    ("compare", "Compare coins, e.g. /compare SOL ETH"),
    ("market", "Market overview + risk-on/off"),
    ("sectors", "Sector strength"),
    ("backtest", "Back-test the rules"),
    ("outlook", "Weekly outlook"),
    ("spot", "Best coins to buy in spot now"),
    ("events", "Events for the next 30 days"),
    ("next", "Next event + countdown"),
    ("timer", "Live countdown board"),
    ("signals", "Active signals"),
    ("stats", "Performance in R"),
    ("fng", "Fear & Greed + BTC trend"),
    ("addevent", "Add your own event"),
    ("digest", "Morning digest now"),
    ("status", "Bot health"),
    ("menu", "Show the button menu"),
    ("help", "All commands"),
]


# Button label (letters only, lower-case) -> action
MENU_ACTIONS = {
    "market": "/market", "events": "/events", "timer": "/timer", "spot": "/spot",
    "sectors": "/sectors", "outlook": "/outlook", "signals": "/signals", "stats": "/stats",
    "help": "/help", "menu": "/menu", "entry plan": "pick:entry", "compare": "pick:compare",
    "backtest": "pick:backtest",
}


def coin_rows(action, per_row=4, exclude=None, extra=None):
    coins = [c for c in COINS if c != exclude]
    rows = [[(c, f"{action}:{c}") for c in coins[i:i + per_row]] for i in range(0, len(coins), per_row)]
    if extra:
        rows.append(extra)
    return rows


def show_picker(chat_id, kind):
    if kind == "entry":
        send("🔎 Which coin? Tap one - or just type any ticker (e.g. ARB).", chat_id,
             buttons=coin_rows("entry"))
    elif kind == "compare":
        send("⚖️ Compare - pick the FIRST coin (then you pick the second):", chat_id,
             buttons=coin_rows("cmpa"))
    elif kind == "backtest":
        send("🧪 Back-test which coin? (1h timeframe)", chat_id,
             buttons=coin_rows("backtest", extra=[("📊 ALL coins", "backtest:ALL")]))


def typing(chat_id):
    tg("sendChatAction", {"chat_id": chat_id, "action": "typing"}, retries=0, timeout=5)


def cmd_entry(chat_id, args):
    if not args:
        send("Send a coin: /entry BTC   (or just type: btc)", chat_id)
        return
    coin = args[0].upper().replace("/USDT", "").replace("USDT", "") or args[0].upper()
    typing(chat_id)
    send(f"🔎 Analysing {coin}/USDT on 15m / 1h / 4h / 1d ...", chat_id, silent=True)
    res = analyze_coin(coin)
    if "error" in res:
        send("⚠️ " + res["error"], chat_id)
        return
    send(format_analysis(res), chat_id,
         buttons=[[("📈 Chart", f"chart:{coin}"), ("🌡 Heat map", f"heat:{coin}")],
                  [("🧪 Backtest", f"backtest:{coin}"), ("🔄 Refresh", f"entry:{coin}")]])


def cmd_spot(chat_id, args):
    typing(chat_id)
    fresh = not (SPOT_CACHE["data"] and time.time() - SPOT_CACHE["ts"] < SPOT_CACHE_SEC)
    if fresh:
        send("🔎 Scanning the most liquid OKX coins on the daily chart (about 30-60 s) ...", chat_id, silent=True)
    data = run_spot_scan()
    if not data["rows"]:
        send("⚠️ Could not load market data right now. Try again in a minute.", chat_id)
        return
    picks = [r for r in data["rows"] if r["action"] in ("BUY", "WAIT")][:3] or data["rows"][:3]
    send(format_spot(data, top=5), chat_id,
         buttons=[[(f"🔎 {r['coin']}", f"entry:{r['coin']}") for r in picks]] if picks else None)


def cmd_events(chat_id, args):
    days, min_imp = EVENT_DAYS, 2
    for a in args:
        if a.lower() == "all":
            min_imp = 1
        elif a.isdigit():
            days = max(1, min(EVENT_DAYS, int(a)))
    send(format_event_list(EVENTS, days=days, min_impact=min_imp), chat_id)


def cmd_fng(chat_id):
    update_fng()
    try:
        s = tf_snapshot(get_df_cached("BTC/USDT", "1d", 300, ttl=600))
    except Exception:
        s = None
    v = FNG["value"]
    txt = [f"😱 Fear & Greed: {v if v is not None else 'N/A'} ({FNG['label'] or 'N/A'})", ""]
    txt.append(regime_text(s))
    send("\n".join(txt), chat_id)


def cmd_status(state, chat_id):
    nxt = upcoming(EVENTS, include_recent=False, min_impact=2)
    up = fmt_countdown(time.time() - START_TS, False)
    last = fmt_countdown(time.time() - RT_STATUS["last_scan"], True) if RT_STATUS["last_scan"] else "never"
    br = breaker_reason(state)
    send("\n".join([
        "🩺 BOT STATUS", "━━━━━━━━━━━━━━━━━━━━",
        f"Session uptime: {up} (restarts every ~6h by design)",
        f"Last market scan: {last} ago | {RT_STATUS['coins_ok']}/{len(COINS)} coins OK | {RT_STATUS['scan_secs']:.0f}s per scan",
        f"News items in memory: {len(NEWS_ITEMS)} | Fear&Greed: {FNG['value']}",
        f"Events loaded: {len(EVENTS)}" + (f" | next: {nxt[0]['title'][:40]} in {fmt_countdown(nxt[0]['ts'] - time.time(), False)}" if nxt else ""),
        f"Active signals: {len(state['active'])}/{MAX_ACTIVE_SIGNALS} | today {state['day']['count']}/{MAX_SIGNALS_PER_DAY}",
        f"Signals paused: {br or 'no'}",
        f"CoinMarketCal feed: {'on' if COINMARKETCAL_KEY else 'off (set COINMARKETCAL_KEY to enable)'}",
        f"Time now: {now_utc()}",
    ]), chat_id)


def cmd_addevent(state, chat_id, args):
    usage = "Usage: /addevent [high|medium|low] 2026-12-20 12:00 Title   (time is UTC)"
    imp = "medium"
    if args and args[0].lower() in ("high", "medium", "low"):
        imp, args = args[0].lower(), args[1:]
    if len(args) < 3:
        send(usage, chat_id)
        return
    try:
        dt = datetime.strptime(f"{args[0]} {args[1]}", "%Y-%m-%d %H:%M").replace(tzinfo=timezone.utc)
    except ValueError:
        send("Could not read the date/time.\n" + usage, chat_id)
        return
    title = " ".join(args[2:])[:100]
    coin = args[2].upper() if args[2].isupper() and args[2].isalpha() and len(args[2]) <= 6 else None
    cat = "UNLOCK" if "unlock" in title.lower() else "UPGRADE" if re.search(r"upgrade|mainnet|fork", title, re.I) else "OTHER"
    entry = {"title": title, "time": dt.isoformat(), "impact": imp, "coin": coin, "category": cat}
    state["custom_events"].append(entry)
    refresh_events(state, force=True)
    ev = next((e for e in EVENTS if e.get("custom") and e["title"] == title and abs(e["ts"] - dt.timestamp()) < 1), None)
    if ev:
        send(f"✅ Event added (id {ev['id']})\n{IMPACT_ICON[ev['impact']]} {title}\n📅 {fmt_when(ev['ts'])}\n"
             f"⏳ {fmt_countdown(ev['ts'] - time.time())}\nIt will appear in /events and the live /timer board.", chat_id)
    else:
        send("Saved, but the date is outside the 30-day window or already past - it will show up when it gets close.", chat_id)


def cmd_delevent(state, chat_id, args):
    if not args:
        send("Usage: /delevent ID   (the id is shown in /events next to your own events)", chat_id)
        return
    target, kept, removed = args[0], [], 0
    for e in state["custom_events"]:
        try:
            dt = datetime.fromisoformat(e["time"])
            eid = _mk_event(e["title"], dt.timestamp(),
                            {"high": 3, "medium": 2, "low": 1}.get(e.get("impact", "medium"), 2),
                            e.get("category", "OTHER"), e.get("coin"), "custom")["id"]
        except Exception:
            eid = None
        if eid == target:
            removed += 1
        else:
            kept.append(e)
    state["custom_events"] = kept
    refresh_events(state, force=True)
    send("🗑 Removed." if removed else "No event of yours has that id (events from events_custom.json must be edited in the repo).", chat_id)


def cmd_stats(state, chat_id, args):
    days = int(args[0]) if args and args[0].isdigit() else 7
    days = max(1, min(90, days))
    send(format_stats(state, days * 24, f"📊 PERFORMANCE - last {days} day(s)"), chat_id)


def handle_command(state, chat_id, text):
    text = (text or "").strip()
    if not text:
        return
    key = re.sub(r"[^A-Za-z ]", "", text).strip().lower()      # tolerant to emoji / spacing
    if not text.startswith("/") and key in MENU_ACTIONS:
        action = MENU_ACTIONS[key]
        if action.startswith("pick:"):
            show_picker(chat_id, action.split(":")[1])
            return
        text = action
    if text.startswith("/"):
        parts = text.split()
        cmd = parts[0][1:].split("@")[0].lower()
        args = parts[1:]
    elif re.fullmatch(r"[A-Za-z0-9]{2,10}(/USDT|USDT)?", text):
        cmd, args = "entry", [text]
    else:
        return

    try:
        if cmd in ("start", "menu"):
            send("👇 Use the buttons below - no typing needed. Tap 🔎 Entry plan, pick a coin, done.\n"
                 "(You can also type any coin ticker, e.g. SOL.)", chat_id, markup=menu_markup())
        elif cmd == "help":
            send(HELP_TEXT, chat_id, markup=menu_markup())
        elif cmd in ("entry", "analyze", "analyse", "plan", "a"):
            cmd_entry(chat_id, args)
        elif cmd in ("spot", "buy"):
            cmd_spot(chat_id, args)
        elif cmd in ("events", "calendar", "ev"):
            cmd_events(chat_id, args)
        elif cmd == "next":
            send(format_next(EVENTS), chat_id)
        elif cmd in ("timer", "board", "clock"):
            update_board(state, force_new=True)
            send("⏱ Live clock posted (and pinned if I have permission). It updates itself.", chat_id, silent=True)
        elif cmd in ("signals", "active"):
            send(format_active(state), chat_id)
        elif cmd in ("stats", "report"):
            cmd_stats(state, chat_id, args)
        elif cmd == "fng":
            cmd_fng(chat_id)
        elif cmd == "addevent":
            cmd_addevent(state, chat_id, args)
        elif cmd == "delevent":
            cmd_delevent(state, chat_id, args)
        elif cmd == "digest":
            send_morning_digest(state, chat_id)
        elif cmd == "status":
            cmd_status(state, chat_id)
        elif cmd == "chart":
            cmd_chart(chat_id, args)
        elif cmd in ("heat", "heatmap"):
            if not args:
                send("Usage: /heat BTC", chat_id)
            else:
                typing(chat_id)
                send(format_heat(args[0]), chat_id, buttons=[[("🔎 Entry plan", f"entry:{norm_coin(args[0])}"),
                                                              ("📈 Chart", f"chart:{norm_coin(args[0])}")]])
        elif cmd in ("compare", "vs"):
            cmd_compare(chat_id, args)
        elif cmd == "market":
            typing(chat_id)
            send("🔎 Reading the market (up to 60 s the first time) ...", chat_id, silent=True)
            send(format_market(), chat_id)
        elif cmd == "sectors":
            typing(chat_id)
            send(format_sectors(), chat_id)
        elif cmd in ("backtest", "bt"):
            cmd_backtest(chat_id, args)
        elif cmd == "outlook":
            typing(chat_id)
            send(format_outlook(), chat_id)
        elif cmd == "coins":
            send("Live-signal watchlist: " + ", ".join(COINS) + "\n/entry works for any OKX coin.", chat_id)
    except Exception as e:
        traceback.print_exc()
        send(f"⚠️ Something went wrong with /{cmd}: {str(e)[:120]}", chat_id)


def process_updates(state):
    if not TOKEN:
        return
    j = tg("getUpdates", {"offset": state.get("tg_offset", 0), "timeout": 0,
                          "allowed_updates": json.dumps(["message", "callback_query"])}, timeout=10, retries=0)
    if not j or not j.get("ok"):
        return
    for u in j.get("result", []):
        state["tg_offset"] = u["update_id"] + 1
        cb = u.get("callback_query")
        if cb:                                             # inline button pressed
            cchat = str(((cb.get("message") or {}).get("chat") or {}).get("id", ""))
            tg("answerCallbackQuery", {"callback_query_id": cb.get("id")}, retries=0, timeout=5)
            if CHAT_ID and cchat != str(CHAT_ID):
                continue
            parts = (cb.get("data") or "").split(":")
            action, cargs = parts[0], parts[1:]
            if not cargs or not all(re.fullmatch(r"[A-Z0-9]{1,12}", a) for a in cargs):
                continue
            if action in ("entry", "chart", "heat") and len(cargs) == 1:
                handle_command(state, cchat, f"/{action} {cargs[0]}")
            elif action == "backtest" and len(cargs) == 1:
                handle_command(state, cchat, "/backtest all 1h" if cargs[0] == "ALL" else f"/backtest {cargs[0]} 1h")
            elif action == "cmpa" and len(cargs) == 1:
                send(f"⚖️ {cargs[0]} vs ? - pick the second coin:", cchat,
                     buttons=coin_rows("cmp:" + cargs[0], exclude=cargs[0]))
            elif action == "cmp" and len(cargs) == 2:
                handle_command(state, cchat, f"/compare {cargs[0]} {cargs[1]}")
            save_state(state)
            continue
        msg = u.get("message") or {}
        chat = str((msg.get("chat") or {}).get("id", ""))
        if CHAT_ID and chat != str(CHAT_ID):
            print("Ignored message from unauthorised chat", chat)
            continue
        if time.time() - msg.get("date", 0) > 900:        # stale (bot was offline)
            continue
        handle_command(state, chat, msg.get("text"))
        save_state(state)


# ============================================================
# MORNING DIGEST
# ============================================================

def send_morning_digest(state, chat_id=None):
    L = [f"☀️ MORNING DIGEST - {utc_dt(time.time()).strftime('%a %d %b %Y')}", "━━━━━━━━━━━━━━━━━━━━"]
    evs = upcoming(EVENTS, min_impact=2, days=7, include_recent=False)
    L.append("📅 NEXT 7 DAYS")
    if evs:
        for e in evs[:8]:
            L.append(f"{IMPACT_ICON[e['impact']]} {fmt_countdown(e['ts'] - time.time(), False):>10} - {e['title']}"
                     f"{' ~est' if e.get('est') else ''}  ({utc_dt(e['ts']).strftime('%a %d %b %H:%M')} UTC)")
    else:
        L.append("No medium/high-impact events.")
    L.append("Full list: /events | live clock: /timer")

    try:
        data = run_spot_scan()
        if data["rows"]:
            L += ["", regime_text(data["regime"]), "", "💱 TOP SPOT PICKS"]
            top = [r for r in data["rows"] if r["action"] == "BUY"][:3]
            for r in top:
                L.append(f"• {r['coin']} ({r['score']}): buy {fmt_price(r['tranches'][0][0])} / "
                         f"{fmt_price(r['tranches'][1][0])} / {fmt_price(r['tranches'][2][0])} | exit below {fmt_price(r['invalid'])}")
            if not top:
                L.append("• Nothing clean today - stay patient.")
            L.append("Details: /spot")
    except Exception:
        traceback.print_exc()

    ps = perf_stats([t for t in state["closed"] if t["closed_ts"] >= time.time() - 7 * 86400])
    if ps:
        L += ["", f"📊 7-day signal record: {ps['n']} closed | {ps['total_r']:+.1f}R | win {ps['winrate']:.0f}%"]
    send("\n".join(L), chat_id)


# ============================================================
# MAIN LOOP
# ============================================================

def scan_cycle(state, rt):
    t0 = time.time()
    now = t0

    new_high = update_news(state)

    if now - rt["deriv"] >= DERIV_INTERVAL:
        update_derivs()
        rt["deriv"] = now
    if now - rt["fng"] >= FNG_INTERVAL:
        update_fng()
        rt["fng"] = now
    if now - rt["htf"] >= HTF_INTERVAL:
        update_htf()
        rt["htf"] = now

    metrics, dfs = {}, {}
    for coin in COINS:
        try:
            df = add_indicators(get_df(f"{coin}/USDT"))
            m = coin_metrics(df)
            if m:
                metrics[coin], dfs[coin] = m, df
                LAST_PRICE[coin] = m["price"]
        except Exception as e:
            print(f"Market data {coin}:", str(e)[:100])

    check_active(state, dfs)
    send_watch_alerts(state, new_high, metrics)

    btc_1h = (metrics.get("BTC") or {}).get("ch1h")
    for coin, m in metrics.items():
        evaluate_coin(state, coin, m, dfs[coin], btc_1h)

    if state["last_daily_report"] == 0:
        state["last_daily_report"] = now
    elif now - state["last_daily_report"] >= DAILY_REPORT_INTERVAL:
        send_daily_report(state)
        state["last_daily_report"] = now

    RT_STATUS.update({"last_scan": time.time(), "coins_ok": len(metrics),
                      "scan_secs": time.time() - t0})
    save_state(state)
    print(datetime.now().strftime("%H:%M:%S"), "| coins:", len(metrics),
          "| news:", len(NEWS_ITEMS), "| active:", len(state["active"]),
          f"| scan {time.time() - t0:.0f}s")


def main():
    state = load_state()

    if TOKEN:
        tg("deleteWebhook", {"drop_pending_updates": "false"}, retries=0)
        tg("setMyCommands", {"commands": json.dumps(
            [{"command": c, "description": d} for c, d in BOT_COMMANDS])}, retries=0)
    try:
        exchange.load_markets()
    except Exception as e:
        print("load_markets:", str(e)[:100])

    refresh_events(state, force=True, force_remote=True)
    update_fng()

    nxt = upcoming(EVENTS, include_recent=False, min_impact=2)[:3]
    nxt_txt = "\n".join(f"  {IMPACT_ICON[e['impact']]} {fmt_countdown(e['ts'] - time.time(), False)} - {e['title']}"
                        for e in nxt) or "  (none in the next 30 days)"
    send(
        "🤖 CRYPTO SIGNAL + EVENTS BOT v2 STARTED\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"Live-signal coins: {', '.join(COINS)}\n"
        f"Events loaded: {len(EVENTS)} (next {EVENT_DAYS} days) | live clock: /timer\n"
        f"Next events:\n{nxt_txt}\n\n"
        f"Active signals restored: {len(state['active'])}\n"
        "Try:  /entry BTC   /chart BTC   /market   /spot   /events   /help\n"
        "❌ Analysis only - no orders placed\n"
        "👇 Menu buttons are at the bottom of the chat (send /menu if hidden)",
        markup=menu_markup(),
    )

    start = time.time()
    rt = {"scan": 0, "deriv": 0, "fng": time.time(), "htf": 0, "save": 0, "remind": 0,
          "mkt": time.time() - MARKET_ALERT_INTERVAL + 90}

    while time.time() - start < RUN_SECONDS:
        loop_start = time.time()
        try:
            process_updates(state)
        except Exception:
            traceback.print_exc()

        try:
            refresh_events(state)
            if loop_start - rt["remind"] >= 5:
                check_event_reminders(state)
                rt["remind"] = loop_start
            update_board(state)
        except Exception:
            traceback.print_exc()

        try:
            if loop_start - rt["scan"] >= POLL:
                rt["scan"] = loop_start
                scan_cycle(state, rt)
        except Exception:
            traceback.print_exc()

        try:
            if loop_start - rt["mkt"] >= MARKET_ALERT_INTERVAL:
                rt["mkt"] = loop_start
                check_market_alerts(state)
        except Exception:
            traceback.print_exc()

        try:
            utc_now = datetime.now(timezone.utc)
            if utc_now.weekday() == 6 and utc_now.hour >= MORNING_HOUR_UTC and state.get("last_outlook") != today_str():
                state["last_outlook"] = today_str()
                send(format_outlook())
            if utc_now.hour >= MORNING_HOUR_UTC and state.get("last_morning") != today_str():
                state["last_morning"] = today_str()
                send_morning_digest(state)
        except Exception:
            traceback.print_exc()

        if loop_start - rt["save"] >= 30:
            save_state(state)
            rt["save"] = loop_start

        time.sleep(max(0.5, CMD_POLL - (time.time() - loop_start)))

    save_state(state)
    send(
        "🛑 BOT SESSION FINISHED (a new one starts automatically)\n"
        f"Active signals carried over: {len(state['active'])}\n"
        "State saved. Signals only."
    )


if __name__ == "__main__":
    main()
