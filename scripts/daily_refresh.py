#!/usr/bin/env python3
"""Daily refresh for the Malee Commodity & Price Watch page (docs/index.html).

Fetches real public data from the sources the cards already cite and updates the
embedded data. Rules:
  * If a source fails, times out or returns something implausible, that series keeps
    its previous values and date labels. Good data is never replaced by empty/failed data.
  * Official monthly series keep their last published month; a month still in progress is
    marked partial (orange dot) and is not used for the 1M/3M/12M changes.
  * The visible "Updated" date (EN + TH) is the Bangkok date of the last run in which at
    least one source was refreshed.
Run:  python3 scripts/daily_refresh.py [--dry-run]
Writes docs/refresh_status.json with a per-series log.
"""
import csv, datetime as dt, fcntl, io, json, os, re, signal, subprocess, sys, time, html as htmlmod
import urllib.parse, urllib.request
from zoneinfo import ZoneInfo

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAGE = os.path.join(ROOT, "docs", "index.html")
STATUS = os.path.join(ROOT, "docs", "refresh_status.json")
BKK = ZoneInfo("Asia/Bangkok")
NOW = dt.datetime.now(BKK)
TODAY = NOW.date()
UA = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124 Safari/537.36"
MON = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
MONTHS_FULL = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]
THMON = ["ม.ค.", "ก.พ.", "มี.ค.", "เม.ย.", "พ.ค.", "มิ.ย.", "ก.ค.", "ส.ค.", "ก.ย.", "ต.ค.", "พ.ย.", "ธ.ค."]
THMON_FULL = ["มกราคม", "กุมภาพันธ์", "มีนาคม", "เมษายน", "พฤษภาคม", "มิถุนายน", "กรกฎาคม", "สิงหาคม", "กันยายน", "ตุลาคม", "พฤศจิกายน", "ธันวาคม"]

def dshort(d):
    return f"{d.day} {MON[d.month-1]} {d.year}"
def dlong(d):
    return f"{d.day} {MONTHS_FULL[d.month-1]} {d.year}"
def dth(d):
    return f"{d.day} {THMON[d.month-1]} {d.year}"
def mshort(k):
    return f"{MON[int(k[5:])-1]} {k[:4]}"
def mth(k):
    return f"{THMON[int(k[5:])-1]} {k[:4]}"
def mkey(d):
    return f"{d.year}-{d.month:02d}"
def add_month(k, n=1):
    y, m = int(k[:4]), int(k[5:]) + n
    while m > 12:
        m -= 12; y += 1
    while m < 1:
        m += 12; y -= 1
    return f"{y}-{m:02d}"
def month_end(k):
    n = add_month(k, 1)
    return dt.date(int(n[:4]), int(n[5:]), 1) - dt.timedelta(days=1)

LOG = []
def log(series, status, detail=""):
    LOG.append({"series": series, "status": status, "detail": detail})
    print(f"[{status}] {series}: {detail}", flush=True)

HARD_LIMIT = 75          # seconds: overall wall-clock cap for one source request (all attempts)
HOST_FAILS = {}          # host -> consecutive failures; after 2 the host is skipped for this run

def _host(url):
    return urllib.parse.urlparse(url).netloc

def fetch(url, binary=False, timeout=45, tries=2, data=None):
    """Fetch a URL with curl, with a hard wall-clock limit per attempt and for the whole call.
    curl is run as a subprocess, so even a stalled connection is killed at the limit."""
    host = _host(url)
    if HOST_FAILS.get(host, 0) >= 2:
        raise RuntimeError(f"{host} skipped after repeated failures in this run")
    deadline = time.monotonic() + HARD_LIMIT
    last = None
    for i in range(tries):
        left = deadline - time.monotonic()
        if left <= 3:
            break
        t = int(max(5, min(timeout, left - 1)))
        try:
            p = subprocess.run(["curl", "-sS", "-4", "--http1.1", "-L", "--compressed", "-A", UA, "--connect-timeout", "15",
                                "--max-time", str(t), "-w", "\n%{http_code}", url],
                               capture_output=True, timeout=t + 5)
            body, _, code = p.stdout.rpartition(b"\n")
            code = code.decode("ascii", "replace").strip()
            if p.returncode == 0 and code.startswith("2") and body:
                HOST_FAILS[host] = 0
                return body if binary else body.decode("utf-8", "replace")
            last = RuntimeError(f"curl rc={p.returncode} http={code} {p.stderr[:160]!r}")
        except subprocess.TimeoutExpired:
            last = RuntimeError(f"hard timeout after {t + 5}s")
        time.sleep(2)
    HOST_FAILS[host] = HOST_FAILS.get(host, 0) + 1
    raise RuntimeError(f"fetch failed {url}: {last}")

def num(s):
    return float(str(s).replace(",", ""))

def rnd(v, n=6):
    return None if v is None else round(v, n)

# ---------------------------------------------------------------- page access
class Page:
    def __init__(self, text):
        self.text = text
        self.lines = text.split("\n")
        self.cw_i = self._find("  const CW = ")
        self.news_i = self._find("  const NEWS = ")
        self.extra_i = self._find("  window.CW_EXTRA = ")
        self.CW = self._json(self.cw_i, "  const CW = ")
        self.NEWS = self._json(self.news_i, "  const NEWS = ")
        self.EXTRA = self._json(self.extra_i, "  window.CW_EXTRA = ")
        self.nth_start = text.find("window.NEWS_TH = ")
        j = text.find("[", self.nth_start)
        self.NEWS_TH, end = json.JSONDecoder().raw_decode(text[j:])
        self.nth_j, self.nth_end = j, j + end
        di = text.find("    var D = ")
        dj = text.find("{", di)
        self.D, dend = json.JSONDecoder().raw_decode(text[dj:])
        self.d_j, self.d_end = dj, dj + dend
        self.new_tr = {}

    def _find(self, prefix):
        idx = [i for i, l in enumerate(self.lines) if l.startswith(prefix)]
        if len(idx) != 1:
            raise RuntimeError(f"expected one line starting {prefix!r}, found {len(idx)}")
        return idx[0]

    def _json(self, i, prefix):
        t = self.lines[i][len(prefix):].rstrip()
        if t.endswith(";"):
            t = t[:-1]
        return json.loads(t)

    def series(self, sid):
        for s in self.CW["series"] + self.EXTRA:
            if s.get("id") == sid:
                return s
        return None

    @property
    def months(self):
        return self.CW["months"]

    def ensure_month(self, k):
        while self.months[-1] < k:
            nk = add_month(self.months[-1], 1)
            self.months.append(nk)
            for s in self.CW["series"] + self.EXTRA:
                if isinstance(s.get("d"), list):
                    s["d"].append(None)

    def idx(self, k):
        return self.months.index(k)

    def tr(self, en, th):
        if en != th:
            self.new_tr[en] = th

    def dump(self):
        js = lambda o: json.dumps(o, ensure_ascii=False)
        # text edits (notes) may have added lines, so locate the data lines again
        self.cw_i = self._find("  const CW = ")
        self.news_i = self._find("  const NEWS = ")
        self.extra_i = self._find("  window.CW_EXTRA = ")
        self.lines[self.cw_i] = "  const CW = " + js(self.CW) + ";"
        self.lines[self.news_i] = "  const NEWS = " + js(self.NEWS) + ";"
        self.lines[self.extra_i] = "  window.CW_EXTRA = " + js(self.EXTRA) + ";"
        text = "\n".join(self.lines)
        # NEWS_TH
        j = text.find("[", text.find("window.NEWS_TH = "))
        _, end = json.JSONDecoder().raw_decode(text[j:])
        text = text[:j] + js(self.NEWS_TH) + text[j + end:]
        # translation dictionary
        if self.new_tr:
            dj = text.find("{", text.find("    var D = "))
            D, dend = json.JSONDecoder().raw_decode(text[dj:])
            for k, v in self.new_tr.items():
                D[k] = v
            text = text[:dj] + js(D) + text[dj + dend:]
        return text

def plausible(old, new, lo=0.5, hi=2.0):
    if new is None:
        return False
    if old in (None, 0):
        return new > 0
    return lo <= new / old <= hi

def last_value(s):
    for v in reversed(s["d"]):
        if v is not None:
            return v
    return None

def set_point(P, s, k, v, partial=None, tol=1e-9):
    """Set monthly point k to v. Returns True if something changed."""
    P.ensure_month(k)
    i = P.idx(k)
    changed = False
    old = s["d"][i]
    if v is not None and (old is None or abs(old - v) > tol):
        s["d"][i] = v
        changed = True
    part = s.setdefault("partial", {})
    if partial:
        if part.get(k) != partial:
            part[k] = partial; changed = True
    elif k in part:
        del part[k]; changed = True
    return changed

def set_latest(s, v, when, when_th=None, src=None, href=None):
    lat = s.get("latest") or {}
    changed = lat.get("v") != v or lat.get("when") != when
    lat["v"] = v
    lat["when"] = when
    if when_th:
        lat["when_th"] = when_th
    elif "when_th" in lat:
        del lat["when_th"]
    if src:
        lat["src"] = src
    if href:
        lat["href"] = href
    s["latest"] = lat
    return changed

def set_cover(P, s, cover, cover_th=None):
    if s.get("cover") != cover:
        s["cover"] = cover
    if cover_th:
        P.tr(cover, cover_th)

UPDATED = set()   # series ids refreshed
UNCHANGED = {}    # series id -> reason

# ---------------------------------------------------------------- sources
def fred_csv(sid):
    t = fetch(f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={sid}")
    out = {}
    for row in list(csv.reader(io.StringIO(t)))[1:]:
        if len(row) >= 2 and row[1] not in ("", "."):
            out[row[0]] = float(row[1])
    if not out:
        raise RuntimeError(f"FRED {sid}: empty")
    return out

def ft_history(c):
    t = fetch("https://markets.ft.com/data/commodities/tearsheet/historical?c=" + c)
    rows = re.findall(r'mod-ui-hide-small-below">(\w+day, [^<]+)</span>.*?</td><td>([\d.,]+)</td><td>([\d.,]+)</td><td>([\d.,]+)</td><td>([\d.,]+)</td>', t)
    out = {}
    for d, o, h, l, cl in rows:
        d0 = dt.datetime.strptime(d.split(", ", 1)[1], "%B %d, %Y").date()
        out[d0] = num(cl)
    if not out:
        raise RuntimeError("FT: no rows parsed")
    return dict(sorted(out.items()))

def westmetall_daily(metal):
    out = {}
    for y in range(TODAY.year, TODAY.year - 4, -1):
        t = fetch(f"https://www.westmetall.com/en/markdaten.php?action=table&field=LME_{metal}_cash&year={y}")
        for d, c, _3m in re.findall(r'<td[^>]*>\s*(\d{2}\. \w+ \d{4})\s*</td>\s*<td[^>]*>\s*([\d,\.]+)\s*</td>\s*<td[^>]*>\s*([\d,\.\-]+)\s*</td>', t):
            out[dt.datetime.strptime(d, "%d. %B %Y").date()] = num(c)
    if not out:
        raise RuntimeError("Westmetall: no rows parsed")
    return dict(sorted(out.items()))

def ecb(freq, start):
    cur = "USD+THB+BRL+CNY+JPY+AUD+NZD+INR+MYR+IDR+PHP"
    t = fetch(f"https://data-api.ecb.europa.eu/service/data/EXR/{freq}.{cur}.EUR.SP00.A?startPeriod={start}&format=csvdata")
    out = {}
    for r in csv.DictReader(io.StringIO(t)):
        if r.get("OBS_VALUE") not in (None, ""):
            out.setdefault(r["TIME_PERIOD"], {})[r["CURRENCY"]] = float(r["OBS_VALUE"])
    if not out:
        raise RuntimeError("ECB: empty")
    return out

def monthly_avg(daily, k, key=None):
    vals = [v for d, v in daily.items() if (d.strftime("%Y-%m") if isinstance(d, dt.date) else d[:7]) == k]
    return (sum(vals) / len(vals), len(vals), max(d for d in daily if (d.strftime("%Y-%m") if isinstance(d, dt.date) else d[:7]) == k)) if vals else (None, 0, None)

# ---------------------------------------------------------------- updaters
def upd_futures(P, sid, c, name, dec_month):
    s = P.series(sid)
    try:
        h = ft_history(c)
    except Exception as e:
        log(sid, "kept", f"FT.com fetch failed: {e}"); UNCHANGED[sid] = "FT.com fetch failed"; return
    last_d = max(h)
    if (TODAY - last_d).days > 7:
        log(sid, "kept", f"FT.com latest row is {last_d}, too old"); UNCHANGED[sid] = "stale"; return
    changes = []
    # monthly averages from daily closes, for months covered by the FT window
    first_d = min(h)
    for k in sorted({d.strftime("%Y-%m") for d in h}):
        mk_first = dt.date(int(k[:4]), int(k[5:]), 1)
        if first_d > mk_first + dt.timedelta(days=3):
            continue  # window does not cover the start of this month
        avg, n, lastd = monthly_avg(h, k)
        complete = lastd >= month_end(k) - dt.timedelta(days=3) and TODAY > month_end(k)
        i = P.idx(k) if k in P.months else None
        old = s["d"][i] if i is not None else None
        if not plausible(old if old is not None else last_value(s), avg):
            continue
        if complete:
            if set_point(P, s, k, round(avg, dec_month)): changes.append(f"{mshort(k)} avg {round(avg, dec_month)} ({n} closes)")
        else:
            if set_point(P, s, k, round(avg, dec_month), f"month to date, {n} trading days to {dshort(lastd)}"): changes.append(f"{mshort(k)} month-to-date avg {round(avg, dec_month)} ({n} closes to {dshort(lastd)})")
    v = h[last_d]
    if plausible(s["latest"].get("v"), v):
        if set_latest(s, v, f"{dshort(last_d)} close", f"ปิด {dth(last_d)}"):
            changes.append(f"latest close {v} on {dshort(last_d)}")
    first_m, last_m = P.months[0], P.months[-1]
    set_cover(P, s, f"{mshort(first_m)} – {mshort(last_m)}. Full 3 years." + (f" {mshort(last_m)} is month to date." if last_m in (s.get('partial') or {}) else ""))
    UPDATED.add(sid)
    log(sid, "updated", "; ".join(changes) or "checked, no change")

def upd_lme(P, sid, metal):
    s = P.series(sid)
    try:
        h = westmetall_daily(metal)
    except Exception as e:
        log(sid, "kept", f"Westmetall fetch failed: {e}"); UNCHANGED[sid] = "Westmetall fetch failed"; return
    last_d = max(h)
    if (TODAY - last_d).days > 7:
        log(sid, "kept", f"Westmetall latest row {last_d} too old"); UNCHANGED[sid] = "stale"; return
    changes = []
    for k in sorted({d.strftime("%Y-%m") for d in h if d >= dt.date(2023, 11, 1)}):
        if k not in P.months and k > P.months[-1]:
            P.ensure_month(k)
        if k not in P.months:
            continue
        avg, n, lastd = monthly_avg(h, k)
        complete = TODAY > month_end(k) and lastd >= month_end(k) - dt.timedelta(days=3)
        old = s["d"][P.idx(k)]
        if not plausible(old if old is not None else last_value(s), avg):
            continue
        val = round(avg, 2) if abs(avg - round(avg)) > 1e-9 else round(avg)
        if complete:
            if old is None or k in (s.get("partial") or {}) or abs(old - avg) > 0.6:
                if set_point(P, s, k, val): changes.append(f"{mshort(k)} avg {val:,}")
        else:
            if set_point(P, s, k, val, f"month to date, {n} LME trading days to {dshort(lastd)}"): changes.append(f"{mshort(k)} month-to-date avg {val:,} ({n} days to {dshort(lastd)})")
    v = h[last_d]
    if plausible(s["latest"].get("v"), v):
        if set_latest(s, int(round(v)), f"{dshort(last_d)} LME cash settlement", f"ราคาชำระเงินสด LME {dth(last_d)}"):
            changes.append(f"latest {int(round(v)):,} on {dshort(last_d)}")
    first_m, last_m = P.months[0], P.months[-1]
    set_cover(P, s, f"{mshort(first_m)} – {mshort(last_m)}. Full 3 years." + (f" {mshort(last_m)} is month to date." if last_m in (s.get('partial') or {}) else ""))
    UPDATED.add(sid)
    log(sid, "updated", "; ".join(changes) or "checked, no change")

def upd_brent(P):
    sid = "brent"; s = P.series(sid)
    changes = []
    try:
        try:
            h = fred_csv("DCOILBRENTEU")
        except Exception as fe:
            # same EIA series (Europe Brent spot FOB, RBRTE) from EIA's own daily file
            import xlrd
            b = fetch("https://www.eia.gov/dnav/pet/hist_xls/RBRTEd.xls", binary=True)
            sh = xlrd.open_workbook(file_contents=b).sheet_by_name("Data 1")
            h = {}
            for ri in range(3, sh.nrows):
                dv, vv = sh.row_values(ri)[:2]
                if isinstance(vv, (int, float)):
                    h[xlrd.xldate_as_datetime(dv, sh.book.datemode).date().isoformat()] = float(vv)
            if not h:
                raise RuntimeError(f"FRED failed ({fe}) and EIA file empty")
            log(sid, "note", f"FRED DCOILBRENTEU unavailable ({fe}); used EIA RBRTE daily file instead")
        hd = {dt.date.fromisoformat(d): v for d, v in h.items()}
        last_d = max(hd)
        if (TODAY - last_d).days > 12:
            raise RuntimeError(f"latest EIA day {last_d} too old")
        for k in sorted({d.strftime("%Y-%m") for d in hd if d >= dt.date(2026, 10, 1)}):
            P.ensure_month(k)
            if k not in P.months: continue
            avg, n, lastd = monthly_avg(hd, k)
            old = s["d"][P.idx(k)]
            if not plausible(old if old is not None else last_value(s), avg):
                continue
            complete = TODAY > month_end(k) and lastd >= month_end(k) - dt.timedelta(days=4)
            if complete:
                if set_point(P, s, k, round(avg, 2)): changes.append(f"{mshort(k)} EIA avg {round(avg,2)}")
            else:
                if set_point(P, s, k, round(avg, 2), f"month to date, {n} trading days to {dshort(lastd)}"): changes.append(f"{mshort(k)} month-to-date EIA avg {round(avg,2)} ({n} days to {dshort(lastd)})")
        UPDATED.add(sid)
    except Exception as e:
        log(sid, "kept", f"EIA/FRED monthly fetch failed: {e}"); UNCHANGED[sid] = "EIA fetch failed"
    # latest quote: ICE Brent front-month close on FT.com (the card previously quoted ICE Brent via WSJ)
    try:
        f = ft_history("Brent+Crude+Oil")
        ld = max(f)
        if (TODAY - ld).days <= 7 and plausible(s["latest"].get("v"), f[ld], 0.5, 2.0):
            if set_latest(s, f[ld], f"{dshort(ld)} close (ICE Brent front month)", f"ปิด {dth(ld)} (ICE Brent เดือนใกล้)",
                          src="FT.com / ICE Brent front month", href="https://markets.ft.com/data/commodities/tearsheet/historical?c=Brent+Crude+Oil"):
                changes.append(f"latest ICE Brent close {f[ld]} on {dshort(ld)}")
            UPDATED.add(sid)
    except Exception as e:
        log(sid, "note", f"FT Brent latest fetch failed, latest quote kept: {e}")
    if sid in UPDATED:
        first_m, last_m = P.months[0], P.months[-1]
        set_cover(P, s, f"{mshort(first_m)} – {mshort(last_m)}. Full 3 years." + (f" {mshort(last_m)} is month to date." if last_m in (s.get('partial') or {}) else ""))
        log(sid, "updated", "; ".join(changes) or "checked, no change")

FX_FRED = {  # id: (numerator or None, denominator or None, scale)  using H.10 daily series
    "fx": (None, None, 1), "eurthb": (None, "DEXUSEU", -1), "cnythb": (None, "DEXCHUS", 1),
    "jpythb": (None, "DEXJPUS", 100), "audthb": ("DEXUSAL", None, 1), "nzdthb": ("DEXUSNZ", None, 1),
    "brlusd": ("DEXBZUS", None, 1), "inrthb": (None, "DEXINUS", 1), "myrthb": (None, "DEXMAUS", 1),
}

def ecb_as_h10(start):
    """ECB daily euro reference rates converted to the FRED H.10 quote conventions."""
    d = ecb("D", start)
    out = {k: {} for k in ["DEXTHUS", "DEXUSEU", "DEXCHUS", "DEXJPUS", "DEXBZUS", "DEXINUS", "DEXMAUS", "DEXUSAL", "DEXUSNZ"]}
    for day, x in d.items():
        usd = x.get("USD")
        if not usd:
            continue
        if "THB" in x: out["DEXTHUS"][day] = x["THB"] / usd
        out["DEXUSEU"][day] = usd
        for c, k in (("CNY", "DEXCHUS"), ("JPY", "DEXJPUS"), ("BRL", "DEXBZUS"), ("INR", "DEXINUS"), ("MYR", "DEXMAUS")):
            if c in x: out[k][day] = x[c] / usd
        if x.get("AUD"): out["DEXUSAL"][day] = usd / x["AUD"]
        if x.get("NZD"): out["DEXUSNZ"][day] = usd / x["NZD"]
    if not out["DEXTHUS"]:
        raise RuntimeError("ECB: no THB rates")
    return out

def upd_fx_fred(P):
    ids = list(FX_FRED)
    try:
        S = {k: fred_csv(k) for k in ["DEXTHUS", "DEXUSEU", "DEXCHUS", "DEXJPUS", "DEXBZUS", "DEXINUS", "DEXMAUS", "DEXUSAL", "DEXUSNZ"]}
        fxsrc = "H.10"
    except Exception as e:
        try:
            S = ecb_as_h10("2026-10-01")
            fxsrc = "ECB"
            log("fx", "note", f"FRED H.10 unavailable ({e}); using ECB euro reference rates crossed through the US dollar instead")
        except Exception as e2:
            for sid in ids:
                log(sid, "kept", f"FRED H.10 failed ({e}); ECB fallback failed ({e2})"); UNCHANGED[sid] = "FRED and ECB fetch failed"
            return
    thb = S["DEXTHUS"]
    last_day = max(thb)
    if (TODAY - dt.date.fromisoformat(last_day)).days > 14:
        for sid in ids:
            log(sid, "kept", f"FRED latest day {last_day} too old"); UNCHANGED[sid] = "stale"
        return
    def cross(sid, d):
        a, b, scale = FX_FRED[sid]
        if sid == "fx":
            return thb.get(d)
        if sid == "brlusd":
            return S["DEXBZUS"].get(d)
        base = thb.get(d)
        if base is None:
            return None
        if a:
            x = S[a].get(d)
            return None if x is None else base * x
        x = S[b].get(d)
        if not x:
            return None
        return base * x if scale < 0 else base / x * scale  # EUR: DEXUSEU is USD per EUR
    for sid in ids:
        s = P.series(sid)
        changes = []
        months = sorted({d[:7] for d in thb if d[:7] >= "2026-11"})
        for k in months:
            P.ensure_month(k)
            days = sorted(d for d in thb if d[:7] == k)
            vals = [cross(sid, d) for d in days]
            vals = [v for v in vals if v is not None]
            if not vals:
                continue
            avg = sum(vals) / len(vals)
            lastd = dt.date.fromisoformat(days[-1])
            old = s["d"][P.idx(k)]
            if not plausible(old if old is not None else last_value(s), avg, 0.7, 1.4):
                continue
            dec = s.get("dec", 3) + 3
            complete = TODAY > month_end(k) and lastd >= month_end(k) - dt.timedelta(days=3)
            if complete:
                if set_point(P, s, k, round(avg, dec)): changes.append(f"{mshort(k)} avg {round(avg, s.get('dec',3))}")
            else:
                if set_point(P, s, k, round(avg, dec), f"month to date, {len(vals)} trading days to {dshort(lastd)} ({'H.10' if fxsrc == 'H.10' else 'ECB'} daily)"):
                    changes.append(f"{mshort(k)} month-to-date avg {round(avg, s.get('dec',3))} (to {dshort(lastd)})")
        # latest quote: latest full-month average (same convention the cross-rate cards used), USD/THB uses latest H.10 day
        if sid == "fx":
            v = round(thb[last_day], 2); ld = dt.date.fromisoformat(last_day)
            if plausible(s["latest"].get("v"), v, 0.8, 1.25):
                if fxsrc == "H.10":
                    ok = set_latest(s, v, f"{dshort(ld)} (Federal Reserve H.10 noon rate)", f"{dth(ld)} (อัตรากลางวัน H.10 ของธนาคารกลางสหรัฐ)",
                                    src="FRED DEXTHUS", href="https://fred.stlouisfed.org/series/DEXTHUS")
                else:
                    ok = set_latest(s, v, f"{dshort(ld)} (ECB euro reference rates, crossed through the US dollar)", f"{dth(ld)} (อัตราอ้างอิงของ ECB เทียบผ่านดอลลาร์สหรัฐ)",
                                    src="ECB reference rates", href="https://data.ecb.europa.eu/data/datasets/EXR")
                if ok:
                    changes.append(f"latest {v} on {dshort(ld)}")
        else:
            full = [k for k in months if k in P.months and s["d"][P.idx(k)] is not None and k not in (s.get("partial") or {})]
            if full:
                k = full[-1]; v = round(s["d"][P.idx(k)], s.get("dec", 3))
                if set_latest(s, v, f"{mshort(k)} monthly average (latest full month)", f"ค่าเฉลี่ยเดือน {mth(k)} (เดือนเต็มล่าสุด)"):
                    changes.append(f"latest full month {mshort(k)} {v}")
        first_m, last_m = P.months[0], P.months[-1]
        set_cover(P, s, f"{mshort(first_m)} – {mshort(last_m)} (monthly averages from Federal Reserve H.10 data on FRED)." + (f" {mshort(last_m)} is month to date." if last_m in (s.get('partial') or {}) else "") + " Cross rates are computed from averages, so they can differ slightly from Bank of Thailand daily reference rates.")
        UPDATED.add(sid)
        log(sid, "updated", "; ".join(changes) or "checked, no change")

def upd_fx_ecb(P):
    spec = {"idrthb": ("IDR", 1000), "phpthb": ("PHP", 1)}
    try:
        m = ecb("M", "2026-10")
        d = ecb("D", "2026-11-01")
    except Exception as e:
        for sid in spec:
            log(sid, "kept", f"ECB fetch failed: {e}"); UNCHANGED[sid] = "ECB fetch failed"
        return
    for sid, (cur, scale) in spec.items():
        s = P.series(sid); changes = []
        for k in sorted(m):
            if k not in P.months and k > P.months[-1]:
                P.ensure_month(k)
            if k not in P.months or "THB" not in m[k] or cur not in m[k]:
                continue
            if not (TODAY > month_end(k)):
                continue
            v = m[k]["THB"] / m[k][cur] * scale
            old = s["d"][P.idx(k)]
            if plausible(old if old is not None else last_value(s), v, 0.7, 1.4):
                if set_point(P, s, k, round(v, 6)): changes.append(f"{mshort(k)} avg {round(v, s.get('dec',3))}")
        cur_m = mkey(TODAY)
        days = sorted(x for x in d if x[:7] == cur_m and "THB" in d[x] and cur in d[x])
        if days and TODAY <= month_end(cur_m):
            P.ensure_month(cur_m)
            vals = [d[x]["THB"] / d[x][cur] * scale for x in days]
            avg = sum(vals) / len(vals)
            lastd = dt.date.fromisoformat(days[-1])
            if plausible(last_value(s), avg, 0.7, 1.4):
                if set_point(P, s, cur_m, round(avg, 6), f"month to date, {len(vals)} ECB daily rates to {dshort(lastd)}"):
                    changes.append(f"{mshort(cur_m)} month-to-date avg {round(avg, s.get('dec',3))} (to {dshort(lastd)})")
        full = [k for k in P.months if s["d"][P.idx(k)] is not None and k not in (s.get("partial") or {})]
        if full:
            k = full[-1]; v = round(s["d"][P.idx(k)], s.get("dec", 3))
            if set_latest(s, v, f"{mshort(k)} monthly average (full month)", f"ค่าเฉลี่ยเดือน {mth(k)} (เดือนเต็ม)"):
                changes.append(f"latest full month {mshort(k)} {v}")
        first_m, last_m = P.months[0], P.months[-1]
        set_cover(P, s, f"{mshort(first_m)} – {mshort(last_m)} (monthly averages; ECB reference rates crossed through the euro)." + (f" {mshort(last_m)} is month to date." if last_m in (s.get('partial') or {}) else "") + " Cross rates are computed from monthly averages, so they can differ slightly from Bank of Thailand daily reference rates.")
        UPDATED.add(sid)
        log(sid, "updated", "; ".join(changes) or "checked, no change")

def gdt_events():
    S = "https://s3.amazonaws.com/www-production.globaldairytrade.info/results"
    latest = json.loads(fetch(S + "/latest.json"))["latestEvent"]
    ev = json.loads(fetch(f"{S}/{latest}/price_indices_twelve_events.json"))
    det = ev["PriceIndicesTwelveMonths"]["Events"]["EventDetails"]
    if isinstance(det, dict):
        det = [det]
    out = []
    for e in det:
        date = dt.datetime.strptime(" ".join(e["EventDate"].split(" ")[:3]), "%B %d, %Y").date()
        pg = json.loads(fetch(f"{S}/{e['EventGUID']}/product_groups_summary.json"))
        res = pg["ProductGroups"]["ProductGroupResult"]
        wmp = [p for p in res if p.get("ProductGroupCode") == "WMP"]
        price = float(wmp[0]["AveragePublishedPrice"]) if wmp and wmp[0].get("AveragePublishedPrice") else None
        ch = wmp[0].get("PriceIndexPercentageChange") if wmp else None
        out.append({"n": int(float(e["EventNumber"])), "date": date, "wmp": price, "wmp_chg": ch, "idx_chg": e.get("PriceIndexPercentageChange")})
    return sorted(out, key=lambda x: x["date"])

def upd_gdt(P):
    sid = "wmp"; s = P.series(sid)
    try:
        ev = [e for e in gdt_events() if e["wmp"]]
        if not ev:
            raise RuntimeError("no WMP events")
    except Exception as e:
        log(sid, "kept", f"GDT results fetch failed: {e}"); UNCHANGED[sid] = "GDT fetch failed"; return
    changes = []
    by = {}
    for e in ev:
        by.setdefault(mkey(e["date"]), []).append(e)
    for k, es in sorted(by.items()):
        if k < "2026-11":
            continue
        if k not in P.months and k > P.months[-1]:
            P.ensure_month(k)
        if k not in P.months:
            continue
        avg = sum(e["wmp"] for e in es) / len(es)
        old = s["d"][P.idx(k)]
        if not plausible(old if old is not None else last_value(s), avg, 0.6, 1.6):
            continue
        if len(es) >= 2 or TODAY > month_end(k):
            if set_point(P, s, k, round(avg)): changes.append(f"{mshort(k)} avg {round(avg):,} ({len(es)} events)")
        else:
            if set_point(P, s, k, round(avg), f"month to date, {len(es)} of 2 events"): changes.append(f"{mshort(k)} month-to-date {round(avg):,} ({len(es)} event)")
    last = ev[-1]
    ch = last["wmp_chg"]
    def pctxt(x):
        try:
            f = float(x); return ("−" if f < 0 else "+") + f"{abs(f):.1f}%"
        except Exception:
            return str(x)
    when = f"GDT event {last['n']}, {dshort(last['date'])} (WMP {pctxt(ch)}; overall index {pctxt(last['idx_chg'])})"
    when_th = f"GDT ครั้งที่ {last['n']}, {dth(last['date'])} (WMP {pctxt(ch)}; ดัชนีรวม {pctxt(last['idx_chg'])})"
    if plausible(s["latest"].get("v"), last["wmp"], 0.6, 1.6):
        if set_latest(s, int(round(last["wmp"])), when, when_th): changes.append(f"latest event {last['n']} WMP {int(round(last['wmp'])):,}")
    first_m, last_m = P.months[0], P.months[-1]
    set_cover(P, s, f"{mshort(first_m)} – {mshort(last_m)} (monthly average of the GDT events held in each month)." + (f" {mshort(last_m)} is month to date." if last_m in (s.get('partial') or {}) else ""))
    UPDATED.add(sid)
    log(sid, "updated", "; ".join(changes) or "checked, no change")
    return ev

PPI = {"smp_ppi": "PCU311514311514", "citric_ppi": "PCU325199325199", "resin_ppi": "WPU0662", "pe_film": "WPU072205011",
       "pet_bottles": "PCU326160326160", "pvc_film": "WPU072205013", "kraft_board": "WPU091405", "paperboard": "WPU091411",
       "occ_ppi": "WPU09120325", "pulp_ppi": "WPU09110501", "freight": "PCU483111483111"}

BLS_CACHE = {}
def bls_ppi(fid):
    """Same BLS PPI series via the public BLS API (fallback when FRED is unreachable)."""
    if not BLS_CACHE:
        ids = list(PPI.values())
        body = json.dumps({"seriesid": ids, "startyear": str(TODAY.year - 3), "endyear": str(TODAY.year)}).encode()
        req_ok = None
        last = None
        for i in range(2):
            try:
                p = subprocess.run(["curl", "-sS", "-4", "--http1.1", "--max-time", "45", "-H", "Content-Type: application/json", "-d", body.decode(),
                                    "https://api.bls.gov/publicAPI/v2/timeseries/data/"], capture_output=True, timeout=55)
                d = json.loads(p.stdout.decode("utf-8", "replace"))
                if d.get("status") != "REQUEST_SUCCEEDED":
                    raise RuntimeError(f"BLS status {d.get('status')} {d.get('message')}")
                for ser in d["Results"]["series"]:
                    m = {}
                    for r in ser["data"]:
                        if r["period"].startswith("M") and r["period"] != "M13" and r["value"] not in ("", "-"):
                            m[f"{r['year']}-{r['period'][1:]}-01"] = float(r["value"])
                    BLS_CACHE[ser["seriesID"]] = m
                req_ok = True
                break
            except Exception as e:
                last = e
                time.sleep(3)
        if not req_ok:
            BLS_CACHE["__failed__"] = str(last)
    if fid not in BLS_CACHE or not BLS_CACHE[fid]:
        raise RuntimeError("BLS API: " + BLS_CACHE.get("__failed__", "series missing"))
    return BLS_CACHE[fid]

def upd_ppi(P):
    got = {}
    for sid, fid in PPI.items():
        s = P.series(sid)
        try:
            try:
                f = fred_csv(fid)
            except Exception as fe:
                f = bls_ppi(fid)
                log(sid, "note", f"FRED {fid} unavailable; used the same series from the BLS API")
        except Exception as e:
            log(sid, "kept", f"FRED/BLS {fid} fetch failed: {e}"); UNCHANGED[sid] = "FRED and BLS fetch failed"; continue
        fm = {d[:7]: v for d, v in f.items()}
        got[sid] = fm
        changes = []; revised = 0
        for i, k in enumerate(P.months):
            if k in fm and s["d"][i] is not None and abs(s["d"][i] - fm[k]) > 0.0005:
                if plausible(s["d"][i], fm[k], 0.7, 1.4):
                    s["d"][i] = fm[k]; revised += 1
        for k in sorted(fm):
            if k > P.months[-1] or (k in P.months and s["d"][P.idx(k)] is None):
                if k < "2026-11":
                    continue
                P.ensure_month(k)
                if k in P.months and plausible(last_value(s), fm[k], 0.7, 1.4):
                    s["d"][P.idx(k)] = fm[k]; changes.append(f"{mshort(k)} {fm[k]}")
        ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
        k = ks[-1]; v = s["d"][P.idx(k)]
        if set_latest(s, v, f"{mshort(k)} (monthly index, not seasonally adjusted)", f"{mth(k)} (ดัชนีรายเดือน ไม่ปรับฤดูกาล)"):
            changes.append(f"latest {mshort(k)} {v}")
        if revised:
            changes.append(f"{revised} earlier months revised by BLS")
        set_cover(P, s, f"{mshort(P.months[0])} – {mshort(k)} (latest published month: {mshort(k)}).")
        UPDATED.add(sid)
        log(sid, "updated", "; ".join(changes) or "checked, no change")
    # carton composite
    s = P.series("carton_idx")
    kb, oc, pu = P.series("kraft_board"), P.series("occ_ppi"), P.series("pulp_ppi")
    if all(x in UPDATED for x in ("kraft_board", "occ_ppi", "pulp_ppi")):
        changes = []
        for i, k in enumerate(P.months):
            a, b, c = kb["d"][i], oc["d"][i], pu["d"][i]
            if None in (a, b, c):
                continue
            v = round((0.4 * a / kb["d"][0] + 0.4 * b / oc["d"][0] + 0.2 * c / pu["d"][0]) * 100, 2)
            if s["d"][i] is None or abs(s["d"][i] - v) > 0.005:
                s["d"][i] = v; changes.append(f"{mshort(k)} {v}")
        ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
        k = ks[-1]
        set_latest(s, s["d"][P.idx(k)], f"{mshort(k)} · computed from FRED PPI, base Nov 2023 = 100", f"{mth(k)} · คำนวณจากดัชนี PPI ของ FRED ฐาน พ.ย. 2023 = 100")
        UPDATED.add("carton_idx")
        log("carton_idx", "updated", "; ".join(changes) or "checked, no change")
    else:
        log("carton_idx", "kept", "one of its PPI inputs was not refreshed"); UNCHANGED["carton_idx"] = "inputs not refreshed"

EUROSTAT = {
    "apple": ("200979", "EXT_EU27_2020", 1), "pjc": ("200949", "TH", 1), "rgrape": ("200969", "EXT_EU27_2020", 1),
    "wgrape": ("200969", "EXT_EU27_2020", 1), "pear": ("20098919", "EXT_EU27_2020", 1), "mango": ("20089948", "IN", 1),
    "cwc": ("20098999", "TH", 1), "mpc": ("04049021", "EXT_EU27_2020", 2), "lactose": ("170211", "EXT_EU27_2020", 2),
    "ascorbic": ("293627", "CN", 1), "nascorbate": ("293627", "CN", 1), "pp_resin": ("390210", "EXT_EU27_2020", 1),
}

def eurostat_series(product, partner, flow, since):
    q = urllib.parse.urlencode([("format", "JSON"), ("lang", "EN"), ("freq", "M"), ("reporter", "EU27_2020"), ("partner", partner),
                                ("product", product), ("flow", str(flow)), ("indicators", "VALUE_IN_EUROS"), ("indicators", "QUANTITY_IN_100KG"),
                                ("sinceTimePeriod", since)])
    d = json.loads(fetch("https://ec.europa.eu/eurostat/api/comext/dissemination/statistics/1.0/data/DS-045409?" + q, tries=4))
    ids, size = d["id"], d["size"]
    idx = {k: d["dimension"][k]["category"]["index"] for k in ids}
    out = {}
    for t in idx["time"]:
        vals = {}
        for ind in ("VALUE_IN_EUROS", "QUANTITY_IN_100KG"):
            pos = {"freq": idx["freq"].get("M", 0), "reporter": 0, "partner": 0, "product": 0, "flow": 0, "indicators": idx["indicators"][ind], "time": idx["time"][t]}
            flat = 0
            for k, sz in zip(ids, size):
                flat = flat * sz + pos[k]
            vals[ind] = d["value"].get(str(flat))
        out[t] = round(vals["VALUE_IN_EUROS"] / (vals["QUANTITY_IN_100KG"] * 100), 3) if vals["VALUE_IN_EUROS"] and vals["QUANTITY_IN_100KG"] else None
    return out

def upd_eurostat(P):
    cache = {}
    for sid, (prod, part, flow) in EUROSTAT.items():
        s = P.series(sid)
        try:
            key = (prod, part, flow)
            if key not in cache:
                cache[key] = eurostat_series(prod, part, flow, "2026-06")
            es = cache[key]
        except Exception as e:
            log(sid, "kept", f"Eurostat fetch failed: {e}"); UNCHANGED[sid] = "Eurostat fetch failed"; continue
        changes = []; revised = 0
        for i, k in enumerate(P.months):
            v = es.get(k)
            if v is not None and s["d"][i] is not None and abs(s["d"][i] - v) > 0.0005 and plausible(s["d"][i], v, 0.6, 1.6):
                s["d"][i] = v; revised += 1
        for k in sorted(es):
            v = es.get(k)
            if v is None or k < "2026-10":
                continue
            if k > P.months[-1]:
                P.ensure_month(k)
            if k in P.months and s["d"][P.idx(k)] is None and plausible(last_value(s), v, 0.5, 2.0):
                s["d"][P.idx(k)] = v; changes.append(f"{mshort(k)} {v}")
        ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
        k = ks[-1]
        if set_latest(s, s["d"][P.idx(k)], f"{mshort(k)} (latest published month)", f"{mth(k)} (เดือนที่เผยแพร่ล่าสุด)"):
            changes.append(f"latest {mshort(k)}")
        if revised:
            changes.append(f"{revised} earlier months revised by Eurostat")
        set_cover(P, s, f"{mshort(P.months[0])} – {mshort(k)} (latest published month: {mshort(k)}).")
        UPDATED.add(sid)
        log(sid, "updated", "; ".join(changes) or "checked, no change")

def oae(product):
    url = "https://agriapi.nabc.go.th/api/monthly-prices/product?" + urllib.parse.urlencode({"product_name": product, "page": 1})
    out = {}
    page = 1
    while True:
        d = json.loads(fetch(url.rsplit("page=", 1)[0] + f"page={page}"))
        for r in d.get("data", []):
            if r.get("province_code") == "TH00" and int(r.get("week") or 0) == 0 and r.get("value") not in (None, ""):
                k = f"{int(r['year_th']) - 543}-{int(r['month']):02d}"
                out[k] = float(r["value"])
        pg = d.get("pagination") or {}
        total = pg.get("total", 0); limit = pg.get("limit", 100) or 100
        if page * limit >= total or page > 10:
            break
        page += 1
    if not out:
        raise RuntimeError("OAE: empty")
    return out

def upd_oae(P):
    spec = {"pine": ("สับปะรดโรงงาน", 1, 2), "coco": ("มะพร้าวแห้ง ใหญ่", 100, 2), "cassava": ("มันเส้น คละ", 1, 2)}
    for sid, (prod, div, dec) in spec.items():
        s = P.series(sid)
        try:
            o = oae(prod)
        except Exception as e:
            log(sid, "kept", f"OAE/NABC fetch failed: {e}"); UNCHANGED[sid] = "OAE fetch failed"; continue
        changes = []
        for k in sorted(o):
            if k < "2026-11":
                continue
            if k > P.months[-1]:
                P.ensure_month(k)
            if k not in P.months:
                continue
            v = round(o[k] / div, dec)
            old = s["d"][P.idx(k)]
            if plausible(old if old is not None else last_value(s), v, 0.4, 2.5):
                if set_point(P, s, k, v): changes.append(f"{mshort(k)} official monthly {v}")
        ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
        k = ks[-1]; v = s["d"][P.idx(k)]
        extra = f" ({round(o[k]):,} baht/100 nuts)" if sid == "coco" else ""
        extra_th = f" ({round(o[k]):,} บาท/100 ผล)" if sid == "coco" else ""
        if set_latest(s, v, f"{mshort(k)} official monthly{extra}", f"{mth(k)} รายเดือนทางการ{extra_th}", src="OAE / NABC monthly farm-gate price",
                      href={"pine": "https://catalog.oae.go.th/dataset/monthly_prices_pineapples", "coco": "https://catalog.oae.go.th/dataset/monthly_prices_coconut", "cassava": "https://catalog.oae.go.th/dataset/monthly_prices_cassava"}[sid]):
            changes.append(f"latest {mshort(k)} {v}")
        set_cover(P, s, f"{mshort(P.months[0])} – {mshort(k)} (latest official monthly figure: {mshort(k)}).")
        UPDATED.add(sid)
        log(sid, "updated", "; ".join(changes) or "checked, no change")

def xls_rows(b):
    import xlrd
    sh = xlrd.open_workbook(file_contents=b).sheet_by_index(0)
    return [sh.row_values(i) for i in range(sh.nrows)]

def eppo_monthly(rows, col, wt_avg=True):
    """Parse EPPO monthly tables: year row then '-MON' rows (P08) or '-MON (MIN)/(WT.AVG)/(MAX)' (P09)."""
    out = {}
    year = None
    abbr = {m.upper(): i + 1 for i, m in enumerate(MON)}
    cur_month = None
    for r in rows:
        c0 = r[0]
        if isinstance(c0, float) and 1990 < c0 < 2100:
            year = int(c0); continue
        if isinstance(c0, str) and re.match(r"\s*\d{4}\b", c0) and not c0.strip().startswith("-"):
            year = int(re.match(r"\s*(\d{4})", c0).group(1)); cur_month = None; continue
        if isinstance(c0, str) and year:
            m = re.match(r"\s*-\s*([A-Z]{3})", c0.upper())
            if m and m.group(1) in abbr:
                cur_month = abbr[m.group(1)]
            u = c0.upper()
            if cur_month is None:
                continue
            # P09 has MIN / WT.AVG / MAX rows per month: use the weighted average row.
            if wt_avg and "WT.AVG" not in u:
                continue
            if not wt_avg and ("MIN" in u or "MAX" in u or "AVG" in u):
                continue
            if True:
                v = r[col] if col < len(r) else None
                if isinstance(v, (int, float)) and v > 0:
                    out[f"{year}-{cur_month:02d}"] = float(v)
    return out

def upd_eppo(P):
    try:
        p09 = xls_rows(fetch("https://www.eppo.go.th/wp-content/uploads/2026/04/P09.xls", binary=True))
    except Exception as e:
        p09 = None; err09 = e
    try:
        p08 = xls_rows(fetch("https://www.eppo.go.th/wp-content/uploads/2026/04/P08.xls", binary=True))
    except Exception as e:
        p08 = None; err08 = e
    jobs = []
    if p09:
        jobs += [("diesel", eppo_monthly(p09, 8, True), "EPPO Table 9"), ("lpg", eppo_monthly(p09, 18, True), "EPPO Table 9")]
    else:
        for sid in ("diesel", "lpg"):
            log(sid, "kept", f"EPPO Table 9 fetch failed: {err09}"); UNCHANGED[sid] = "EPPO fetch failed"
    if p08:
        jobs += [("foa", eppo_monthly(p08, 15, False), "EPPO Table 8")]
    else:
        log("foa", "kept", f"EPPO Table 8 fetch failed: {err08}"); UNCHANGED["foa"] = "EPPO fetch failed"
    for sid, o, srcname in jobs:
        s = P.series(sid)
        if not o or max(o) < "2026-09":
            log(sid, "kept", f"{srcname}: could not parse recent months"); UNCHANGED[sid] = "parse failed"; continue
        changes = []
        for k in sorted(o):
            if k < "2026-09":
                continue
            if k > P.months[-1]:
                P.ensure_month(k)
            if k not in P.months:
                continue
            v = round(o[k], 2)
            old = s["d"][P.idx(k)]
            if plausible(old if old is not None else last_value(s), v, 0.5, 2.0):
                if old is None or abs(old - v) > 0.005:
                    s["d"][P.idx(k)] = v; changes.append(f"{mshort(k)} {v}")
        if sid != "diesel":
            ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
            k = ks[-1]
            if set_latest(s, s["d"][P.idx(k)], f"{mshort(k)} (latest published month)", f"{mth(k)} (เดือนที่เผยแพร่ล่าสุด)"):
                changes.append(f"latest {mshort(k)}")
            set_cover(P, s, f"{mshort(P.months[0])} – {mshort(k)} (latest published month: {mshort(k)}).")
        else:
            ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
            k = ks[-1]
            gaps = [mshort(m) for m in P.months if s["d"][P.idx(m)] is None]
            set_cover(P, s, f"{mshort(P.months[0])} – {mshort(k)}." + (f" Gaps: {', '.join(gaps)}." if gaps else ""))
        UPDATED.add(sid)
        log(sid, "updated (monthly table)", "; ".join(changes) or "checked, no change")

def upd_diesel_latest(P):
    sid = "diesel"; s = P.series(sid)
    try:
        page = fetch("https://www.eppo.go.th/data-energy-statistic/energy-price-th/%E0%B8%A3%E0%B8%B2%E0%B8%84%E0%B8%B2-ngv/")
        links = sorted(set(re.findall(r'https://www\.eppo\.go\.th/wp-content/uploads/\d{4}/\d{2}/pt-price-st-(\d{4}-\d{2}-\d{2})[^"\']*\.xlsx', page)))
        hrefs = sorted(set(re.findall(r'(https://www\.eppo\.go\.th/wp-content/uploads/\d{4}/\d{2}/pt-price-st-[^"\']+\.xlsx)', page)))
        if not hrefs:
            raise RuntimeError("no daily price-structure file linked")
        href = max(hrefs, key=lambda h: re.search(r'pt-price-st-(\d{4}-\d{2}-\d{2})', h).group(1))
        import openpyxl
        wb = openpyxl.load_workbook(io.BytesIO(fetch(href, binary=True)), data_only=True)
        ws = wb.worksheets[0]
        rows = list(ws.iter_rows(values_only=True))
        date = None
        for r in rows[:5]:
            for c in r:
                if isinstance(c, dt.datetime):
                    date = c.date()
        val = None
        for r in rows:
            lab = next((j for j, c in enumerate(r) if isinstance(c, str) and c.strip()), None)
            if lab is None:
                continue
            label = r[lab].strip().upper()
            if label.startswith(("H-DIESEL", "DIESEL")) and "B20" not in label and "MARGIN" not in label:
                nums = [c for c in r[lab + 1:] if isinstance(c, (int, float))]
                if nums:
                    val = nums[-1]
                break
        if date is None or val is None:
            raise RuntimeError("could not parse diesel retail price")
        if (TODAY - date).days > 7:
            raise RuntimeError(f"price structure dated {date} too old")
    except Exception as e:
        log(sid, "kept latest", f"EPPO daily price structure fetch failed: {e}"); return
    v = round(float(val), 2)
    if plausible(s["latest"].get("v"), v, 0.6, 1.6):
        if set_latest(s, v, f"{dshort(date)} (retail price in the EPPO price structure, Bangkok)", f"{dth(date)} (ราคาขายปลีกในโครงสร้างราคาน้ำมันของ สนพ. กรุงเทพฯ)",
                      src="EPPO retail price structure", href=href):
            log(sid, "updated (latest)", f"retail diesel {v} on {dshort(date)}")
        else:
            log(sid, "updated (latest)", "checked, no change")
        UPDATED.add(sid)

def upd_ngv(P):
    sid = "ngv"; s = P.series(sid)
    try:
        t = fetch("https://www.eppo.go.th/data-energy-statistic/energy-price-th/%E0%B8%A3%E0%B8%B2%E0%B8%84%E0%B8%B2-ngv/")
        txt = htmlmod.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", re.sub(r"(?s)<script.*?</script>|<style.*?</style>", " ", t))))
        o = {}
        for m in re.finditer(r"\((\d{4})\)\s+((?:[\d.,]+|–|-)\s+){11}(?:[\d.,]+|–|-)", txt):
            y = int(m.group(1))
            vals = m.group(0).split(")", 1)[1].split()
            for i, v in enumerate(vals[:12]):
                if re.fullmatch(r"[\d.,]+", v):
                    o[f"{y}-{i+1:02d}"] = float(v.replace(",", ""))
        if not o or max(o) < "2026-10":
            raise RuntimeError("NGV table not parsed")
    except Exception as e:
        log(sid, "kept", f"EPPO NGV fetch failed: {e}"); UNCHANGED[sid] = "NGV fetch failed"; return
    changes = []
    for k in sorted(o):
        if k < "2026-11":
            continue
        if k > P.months[-1]:
            P.ensure_month(k)
        if k in P.months and plausible(last_value(s), o[k], 0.5, 2):
            if s["d"][P.idx(k)] is None or abs(s["d"][P.idx(k)] - o[k]) > 0.001:
                s["d"][P.idx(k)] = o[k]; changes.append(f"{mshort(k)} {o[k]}")
    ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
    k = ks[-1]
    nxt = add_month(k, 1)
    tail = f" ({mshort(nxt)} not yet published)" if nxt <= mkey(TODAY) or True else ""
    if set_latest(s, s["d"][P.idx(k)], f"{mshort(k)} · EPPO official monthly table{tail}", f"{mth(k)} · ตารางรายเดือนทางการของ สนพ.{(' (' + mth(nxt) + ' ยังไม่เผยแพร่)')}"):
        changes.append(f"latest {mshort(k)}")
    set_cover(P, s, f"{mshort(P.months[0])} – {mshort(k)} (latest published month: {mshort(k)}).")
    UPDATED.add(sid)
    log(sid, "updated", "; ".join(changes) or "checked, no change")

def upd_lng(P):
    sid = "lng"; s = P.series(sid)
    try:
        import openpyxl
        b = fetch("https://thedocs.worldbank.org/en/doc/74e8be41ceb20fa0da750cda2f6b9e4e-0050012026/related/CMO-Historical-Data-Monthly.xlsx", binary=True)
        wb = openpyxl.load_workbook(io.BytesIO(b), read_only=True, data_only=True)
        rows = list(wb["Monthly Prices"].iter_rows(values_only=True))
        hdr = rows[4]
        col = [i for i, h in enumerate(hdr) if h and "Liquefied natural gas, Japan" in str(h)][0]
        upd = str(rows[3][0] or "")
        o = {}
        for r in rows[6:]:
            if r[0] and re.fullmatch(r"\d{4}M\d{2}", str(r[0])) and isinstance(r[col], (int, float)):
                o[str(r[0]).replace("M", "-")] = float(r[col])
        if not o:
            raise RuntimeError("Pink Sheet LNG not parsed")
    except Exception as e:
        log(sid, "kept", f"World Bank Pink Sheet fetch failed: {e}"); UNCHANGED[sid] = "Pink Sheet fetch failed"; return
    changes = []
    for k in sorted(o):
        if k < "2026-10":
            continue
        if k > P.months[-1]:
            P.ensure_month(k)
        if k in P.months and plausible(last_value(s), o[k], 0.4, 2.5):
            if s["d"][P.idx(k)] is None or abs(s["d"][P.idx(k)] - o[k]) > 0.001:
                s["d"][P.idx(k)] = round(o[k], 2); changes.append(f"{mshort(k)} {round(o[k],2)}")
    ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
    k = ks[-1]
    m = re.search(r"Updated on (\w+ \d+, \d{4})", upd)
    ub = ""
    if m:
        ud = dt.datetime.strptime(m.group(1), "%B %d, %Y").date()
        ub = f" (workbook updated {dshort(ud)})"
    if set_latest(s, s["d"][P.idx(k)], f"{mshort(k)} · World Bank Pink Sheet{ub}", f"{mth(k)} · World Bank Pink Sheet{ub}"):
        changes.append(f"latest {mshort(k)}")
    set_cover(P, s, f"{mshort(P.months[0])} – {mshort(k)} (latest published month: {mshort(k)}).")
    UPDATED.add(sid)
    log(sid, "updated", "; ".join(changes) or "checked, no change")

def upd_smp(P):
    sid = "smp_gdt"; s = P.series(sid)
    try:
        import tempfile
        b = fetch("https://agriculture.ec.europa.eu/document/download/413a6600-3082-4a9a-82a0-b9f6048b5449_en?filename=eu-dairy-commodity-prices_en.pdf", binary=True)
        with tempfile.NamedTemporaryFile(suffix=".pdf") as f:
            f.write(b); f.flush()
            txt = subprocess.run(["pdftotext", "-layout", f.name, "-"], capture_output=True, timeout=60).stdout.decode("utf-8", "replace")
        wk = {}
        for m in re.finditer(r"^\s+(\d{2}/\d{2}/\d{4})\s+([\d ]+)$", txt, re.M):
            nums = m.group(2).split()
            if len(nums) >= 3:
                d = dt.datetime.strptime(m.group(1), "%d/%m/%Y").date()
                wk[d] = float(nums[1])  # BUTTER, SMP, WMP, ...
        if len(wk) < 20:
            raise RuntimeError("weekly SMP table not parsed")
    except Exception as e:
        log(sid, "kept", f"EU dairy prices PDF fetch failed: {e}"); UNCHANGED[sid] = "EU MMO fetch failed"; return
    changes = []
    lastw = max(wk)
    for k in sorted({mkey(d) for d in wk if d >= dt.date(2026, 11, 1)}):
        if k > P.months[-1]:
            P.ensure_month(k)
        if k not in P.months:
            continue
        vals = [v for d, v in wk.items() if mkey(d) == k]
        avg = sum(vals) / len(vals) / 100
        complete = TODAY > month_end(k) and max(d for d in wk if mkey(d) == k) >= month_end(k) - dt.timedelta(days=6)
        old = s["d"][P.idx(k)]
        if not plausible(old if old is not None else last_value(s), avg, 0.5, 2):
            continue
        if complete:
            if set_point(P, s, k, round(avg, 3)): changes.append(f"{mshort(k)} avg {round(avg,3)} ({len(vals)} weeks)")
        else:
            if set_point(P, s, k, round(avg, 3), f"month to date, {len(vals)} weekly prices to {dshort(max(d for d in wk if mkey(d) == k))}"):
                changes.append(f"{mshort(k)} month-to-date avg {round(avg,3)} ({len(vals)} weeks)")
    v = round(wk[lastw] / 100, 2)
    if set_latest(s, v, f"Week to {dshort(lastw)} (weekly EU average, €{int(wk[lastw])}/100 kg)", f"สัปดาห์ถึง {dth(lastw)} (ค่าเฉลี่ย EU รายสัปดาห์ €{int(wk[lastw])}/100 กก.)"):
        changes.append(f"latest week to {dshort(lastw)} {v}")
    first_m, last_m = P.months[0], P.months[-1]
    set_cover(P, s, f"{mshort(first_m)} – {mshort(last_m)}. Weekly EU averages, averaged by month." + (f" {mshort(last_m)} is month to date." if last_m in (s.get('partial') or {}) else ""))
    UPDATED.add(sid)
    log(sid, "updated", "; ".join(changes) or "checked, no change")

WP_GRADES = {
    "wp_ccA": r"กระดาษแข็งกล่องน้ำตาล\(A\)",
    "wp_milk": r"กระดาษกล่องนม\s*/\s*กล่องน้ำผลไม้",
    "wp_pet": r"No\.1 ขวดน้ำ PET ใส",
    "wp_can": r"^กระป๋อง$",
    "wp_ubc": r"อลูมิเนียมกระป๋องโค้ก",
    "wp_pe": r"^พลาสติกPE$",
    "wp_pp": r"^พลาสติกPP$",
}
TH_MONTHS = {"มกราคม": 1, "กุมภาพันธ์": 2, "มีนาคม": 3, "เมษายน": 4, "พฤษภาคม": 5, "มิถุนายน": 6, "กรกฎาคม": 7, "สิงหาคม": 8, "กันยายน": 9, "ตุลาคม": 10, "พฤศจิกายน": 11, "ธันวาคม": 12}

def wp_parse_list(page_html):
    rows = []
    for tr in re.findall(r"<tr[^>]*>(.*?)</tr>", page_html, re.S):
        cells = [htmlmod.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", c))).strip() for c in re.findall(r"<td[^>]*>(.*?)</td>", tr, re.S)]
        if cells:
            rows.append(cells)
    return rows

def wp_grade_price(rows, pattern):
    for cells in rows:
        for j, c in enumerate(cells):
            if re.search(pattern, c):
                for nxt in cells[j + 1:j + 3]:
                    m = re.match(r"(\d[\d,]*(?:\.\d+)?)", nxt.strip())
                    if m:
                        return float(m.group(1).replace(",", ""))
    return None

def upd_wongpanit(P):
    try:
        lists = []  # (date, print_url)
        for pg in ("", "/10", "/20"):
            t = fetch("https://wongpanit.com/list_history_price" + pg)
            for tr in re.findall(r"<tr[^>]*>(.*?)</tr>", t, re.S):
                txt = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", tr))
                m = re.search(r"(\d{1,2})\s+(\S+)\s+(25\d\d)", txt)
                link = re.search(r'href="(https://wongpanit\.com/print_history_price/\d+)"', tr)
                if m and link and m.group(2) in TH_MONTHS:
                    lists.append((dt.date(int(m.group(3)) - 543, TH_MONTHS[m.group(2)], int(m.group(1))), link.group(1)))
        lists = sorted(set(lists))
        if not lists:
            raise RuntimeError("history list not parsed")
        home = fetch("https://wongpanit.com/")
        home_rows = wp_parse_list(home)
        hm = re.search(r"ราคากลางรับซื้อขยะวันนี้\s*</[^>]+>.*?(\d{1,2})\s+(\S+)\s+(25\d\d)", home, re.S)
        if not hm:
            txt = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", home))
            hm = re.search(r"ราคากลางรับซื้อขยะวันนี้ \|? ?วัน \S+ ที่ (\d{1,2}) (\S+) (25\d\d)", txt)
        home_date = dt.date(int(hm.group(3)) - 543, TH_MONTHS[hm.group(2)], int(hm.group(1))) if hm else lists[-1][0]
    except Exception as e:
        for sid in list(WP_GRADES) + ["wongpanit"]:
            log(sid, "kept", f"Wongpanit fetch failed: {e}"); UNCHANGED[sid] = "Wongpanit fetch failed"
        return
    cache = {}
    def rows_for(url):
        if url not in cache:
            cache[url] = wp_parse_list(fetch(url))
        return cache[url]
    # The print pages are a short "retail" sheet that lists only some grades, so the monthly
    # history points are left as previously published; only the latest quote (homepage) is refreshed.
    lists = []
    latest_list_date = None
    months_needed = sorted({mkey(d) for d, _ in lists if mkey(d) >= "2026-11"})
    for sid, pat in WP_GRADES.items():
        s = P.series(sid); changes = []
        try:
            for k in months_needed:
                ml = [(d, u) for d, u in lists if mkey(d) == k]
                target = dt.date(int(k[:4]), int(k[5:]), 15)
                d, u = min(ml, key=lambda x: (abs((x[0] - target).days), x[0]))
                month_over = TODAY > month_end(k)
                if not month_over and d < dt.date(int(k[:4]), int(k[5:]), 13):
                    continue  # month still running and no list near the 15th yet
                v = wp_grade_price(rows_for(u), pat)
                if v is None or v <= 0:
                    continue
                if k > P.months[-1]:
                    P.ensure_month(k)
                if k not in P.months:
                    continue
                old = s["d"][P.idx(k)]
                if not plausible(old if old is not None else last_value(s), v, 0.4, 2.5):
                    continue
                if month_over:
                    if set_point(P, s, k, v): changes.append(f"{mshort(k)} list of {dshort(d)}: {v}")
                    cov = s.get("cover", "")
                    if d.isoformat() not in cov:
                        s["cover"] = cov.rstrip(".") + f", {d.isoformat()}."
                else:
                    if set_point(P, s, k, v, f"list of {dshort(d)}"): changes.append(f"{mshort(k)} list of {dshort(d)}: {v}")
            # latest quote = newest official list
            lv = wp_grade_price(home_rows, pat)
            paused = False
            for cells in home_rows:
                for j, c in enumerate(cells):
                    if re.search(pat, c) and any("งดชั่วคราว" in x for x in cells[j + 1:j + 3]):
                        paused = True
            if lv is not None and lv > 0:
                ks = [k for k in P.months if s["d"][P.idx(k)] is not None]
                ref = s["d"][P.idx(ks[-2])] if len(ks) > 1 else None
                if plausible(ref, lv, 0.4, 2.5):
                    w = f"Official list of {dshort(home_date)}" + (" (buying temporarily paused)" if paused else "")
                    wth = f"ตารางทางการวันที่ {dth(home_date)}" + (" (งดรับซื้อชั่วคราว)" if paused else "")
                    if set_latest(s, lv, w, wth): changes.append(f"latest list {dshort(home_date)}: {lv}")
            UPDATED.add(sid)
            log(sid, "updated", "; ".join(changes) or "checked, no change")
        except Exception as e:
            log(sid, "kept", f"Wongpanit grade parse failed: {e}"); UNCHANGED[sid] = "parse failed"
    # table card
    s = P.series("wongpanit")
    try:
        table_pat = [r"กระดาษแข็งกล่องน้ำตาล\(A\)", r"กระดาษแข็งกล่องน้ำตาล\(B\)", r"กระดาษกล่องนม\s*/\s*กล่องน้ำผลไม้", r"No\.1 ขวดน้ำ PET ใส",
                     r"ขวดน้ำขาว-ขุ่น \(HDPE\)", r"^กระป๋อง$", r"อลูมิเนียมกระทะผัด", r"^พลาสติกPE$", r"^พลาสติกPP$"]
        changed = []
        if s.get("table") and len(s["table"]) == len(table_pat):
            for row, pat in zip(s["table"], table_pat):
                v = wp_grade_price(home_rows, pat)
                paused = False
                for cells in home_rows:
                    for j, c in enumerate(cells):
                        if re.search(pat, c) and any("งดชั่วคราว" in x for x in cells[j + 1:j + 3]):
                            paused = True
                if v is None or v <= 0:
                    continue
                nv = f"{v:.2f}"
                if row[1] != nv:
                    changed.append(f"{row[0][:30]}: {row[1]} -> {nv}"); row[1] = nv
                unit = "THB/kg (paused)" if paused else "THB/kg"
                if ("paused" in row[2]) != paused:
                    row[2] = unit; changed.append(f"{row[0][:30]} unit {unit}")
                if pat == r"^พลาสติกPE$" or pat == r"^พลาสติกPP$":
                    base = row[0].split(" — ")[0]
                    row[0] = base + (" — buying temporarily paused" if paused else "")
        lab = f"Wongpanit, ราคากลางรับซื้อขยะวันนี้, {dlong(home_date)} (Buddhist {home_date.day} {MONTHS_FULL[home_date.month-1][:3]} {home_date.year + 543}),"
        s["msrc"]["label"] = lab
        s["cover"] = f"Latest official list ({dshort(home_date)}). Monthly history for the main grades is in the charts on this tab (one real list per month)."
        if s.get("facts"):
            s["facts"][0][0] = f"Official list dated {home_date.strftime('%A')} {dlong(home_date)}, checked from the public Wongpanit homepage."
        UPDATED.add("wongpanit")
        log("wongpanit", "updated", "; ".join(changed) or f"checked list of {dshort(home_date)}, no change")
    except Exception as e:
        log("wongpanit", "kept", f"table update failed: {e}")

NEWS_QUERIES = [
    ("Sugar", "raw sugar price ICE when:10d", "en"),
    ("Orange", "orange juice futures price when:10d", "en"),
    ("Brent", "Brent crude oil price when:7d", "en"),
    ("Dairy", "Global Dairy Trade auction when:14d", "en"),
    ("Aluminium · Tin", "LME aluminium tin price when:10d", "en"),
    ("Diesel", "ราคาน้ำมันดีเซล when:7d", "th"),
    ("USD/THB", "ค่าเงินบาท ดอลลาร์ when:7d", "th"),
    ("Fruits", "ราคามะพร้าว สับปะรด สศก. when:21d", "th"),
    ("Packaging", "ราคากระดาษลัง พลาสติก PET บรรจุภัณฑ์ when:14d", "th"),
]
PREFERRED = ["reuters", "bangkok post", "nation", "khaosod", "thairath", "prachachat", "thaipbs", "thai pbs", "bangkok biz", "krungsri", "kasikorn", "nz herald", "farmers weekly",
             "rnz", "business recorder", "cnbc", "bloomberg", "dow jones", "morningstar", "investing", "the standard", "ฐานเศรษฐกิจ", "กรุงเทพธุรกิจ", "ประชาชาติ", "thansettakij", "dailynews", "matichon"]

def upd_news(P):
    import email.utils
    items = []
    ok = 0
    for tag, q, lang in NEWS_QUERIES:
        params = {"q": q, "hl": "th" if lang == "th" else "en-US", "gl": "TH" if lang == "th" else "US", "ceid": "TH:th" if lang == "th" else "US:en"}
        try:
            x = fetch("https://news.google.com/rss/search?" + urllib.parse.urlencode(params))
            import xml.etree.ElementTree as ET
            root = ET.fromstring(x)
            ok += 1
        except Exception as e:
            log("news", "note", f"Google News query failed ({tag}): {e}"); continue
        cands = []
        for it in root.findall(".//item"):
            title = (it.findtext("title") or "").strip()
            src = it.find("source")
            srcname = (src.text or "").strip() if src is not None else ""
            link = (it.findtext("link") or "").strip()
            try:
                pub = email.utils.parsedate_to_datetime(it.findtext("pubDate")).astimezone(BKK)
            except Exception:
                continue
            if srcname and title.endswith(" - " + srcname):
                title = title[: -(len(srcname) + 3)].strip()
            if (NOW - pub).days > 21 or not title or not link:
                continue
            pref = any(p in srcname.lower() for p in PREFERRED)
            cands.append((pref, pub, title, srcname, link, lang))
        cands.sort(key=lambda c: (c[0], c[1]), reverse=True)
        # newest first, preferred sources first
        cands.sort(key=lambda c: c[1], reverse=True)
        cands.sort(key=lambda c: not c[0])
        for c in cands[:2]:
            items.append((tag,) + c)
    if ok == 0 or len(items) < 5:
        log("news", "kept", f"only {len(items)} headlines from {ok} queries; previous news kept"); UNCHANGED["news"] = "news fetch failed"; return
    seen = set(); news = []; nth = []
    for tag, pref, pub, title, srcname, link, lang in sorted(items, key=lambda c: c[2], reverse=True):
        key = title.lower()
        if key in seen:
            continue
        seen.add(key)
        news.append([pub.date().isoformat(), tag, title, (srcname or "Google News") + " (via Google News)", link])
        nth.append([None, title] if lang == "th" else ["en", title])
    P.NEWS = news
    P.NEWS_TH = nth
    dates = sorted(n[0] for n in news)
    d0, d1 = dt.date.fromisoformat(dates[0]), dt.date.fromisoformat(dates[-1])
    lead_en = f"Recent headlines ({dshort(d0)} to {dshort(d1)}) on the commodities above, from Google News. Each link opens the original article (via Google News)."
    lead_th = f"พาดหัวข่าวล่าสุด ({dth(d0)} ถึง {dth(d1)}) เกี่ยวกับสินค้าข้างต้น จาก Google News แต่ละลิงก์เปิดบทความต้นฉบับ (ผ่าน Google News)"
    t = P.text
    m = re.search(r'(<p class="lead">)Recent headlines \([^)]*\) on the commodities above\.[^<]*(</p>)', "\n".join(P.lines))
    joined = "\n".join(P.lines)
    if m:
        old = m.group(0)
        joined = joined.replace(old, m.group(1) + lead_en + m.group(2), 1)
        P.tr(lead_en, lead_th)
    m2 = re.search(r'<p class="note">Headlines were opened and checked on [^<]*</p>', joined)
    if m2:
        note_en = f"Headlines refreshed automatically from Google News on {dshort(TODAY)} (Asia/Bangkok). Some sites may ask you to accept cookies or subscribe."
        note_th = f"พาดหัวข่าวรีเฟรชอัตโนมัติจาก Google News เมื่อ {dth(TODAY)} (เวลาประเทศไทย) บางเว็บไซต์อาจขอให้ยอมรับคุกกี้หรือสมัครสมาชิก"
        joined = joined.replace(m2.group(0), f'<p class="note">{note_en}</p>', 1)
        P.tr(note_en, note_th)
    P.lines = joined.split("\n")
    UPDATED.add("news")
    log("news", "updated", f"{len(news)} headlines, {dshort(d0)} to {dshort(d1)}")

def pct(a, b):
    return None if (a is None or b in (None, 0)) else (a / b - 1) * 100
def fp(x):
    return "n/a" if x is None else ("+" if x > 0 else ("−" if x < 0 else "")) + f"{abs(x):.1f}%"

def upd_alerts(P):
    months = P.months
    rows = []
    for s in P.CW["series"] + P.EXTRA:
        if s.get("empty") or not isinstance(s.get("d"), list):
            continue
        li = -1
        for i in range(len(s["d"]) - 1, -1, -1):
            if s["d"][i] is not None and not (s.get("partial") or {}).get(months[i]):
                li = i; break
        if li < 0:
            continue
        g = lambda n: pct(s["d"][li], s["d"][li - n]) if li - n >= 0 else None
        m1, m3, m12 = g(1), g(3), g(12)
        cls = None
        if (m1 is not None and m1 >= 10) or (m12 is not None and m12 >= 15):
            cls = "red"
        elif m3 is not None and m3 >= 8:
            cls = "amber"
        if cls:
            rows.append((cls, s, months[li], m1, m3, m12, li))
    if not rows:
        log("alerts", "kept", "no rule triggered"); return
    order = {"red": 0, "amber": 1}
    rows.sort(key=lambda r: (order[r[0]], -(r[5] or 0)))
    alerts = []
    for cls, s, k, m1, m3, m12, li in rows[:10]:
        name = s["name"]; unit = s["unit"]; dec = s.get("dec", 2)
        v = s["d"][li]
        tag = "Red (price rule)" if cls == "red" else "Amber (3-month rule)"
        title = f"{name}: {fp(m1)} in 1 month, {fp(m12)} in 12 months"
        body = (f"Latest full month {mshort(k)}: {v:,.{dec}f} {unit}. Change: 1M {fp(m1)}, 3M {fp(m3)}, 12M {fp(m12)}. "
                f"Rule: red if 1M ≥ +10% or 12M ≥ +15%; amber if 3M ≥ +8%. A rise adds cost. Source on the card.")
        alerts.append({"cls": cls, "tag": tag, "title": title, "body": body})
        P.tr(tag, "แดง (เกณฑ์ราคา)" if cls == "red" else "เหลือง (เกณฑ์ 3 เดือน)")
        P.tr(title, f"{P.D.get(name, name)}: 1 เดือน {fp(m1)}, 12 เดือน {fp(m12)}")
        P.tr(body, (f"เดือนเต็มล่าสุด {mth(k)}: {v:,.{dec}f} {unit}. การเปลี่ยนแปลง: 1 เดือน {fp(m1)}, 3 เดือน {fp(m3)}, 12 เดือน {fp(m12)}. "
                    f"เกณฑ์: แดงเมื่อ 1 เดือน ≥ +10% หรือ 12 เดือน ≥ +15%; เหลืองเมื่อ 3 เดือน ≥ +8% ราคาขึ้นหมายถึงต้นทุนเพิ่ม แหล่งที่มาอยู่บนการ์ด."))
    joined = "\n".join(P.lines)
    m = re.search(r"  const alerts = \[\n.*?\n  \];\n", joined, re.S)
    if not m:
        log("alerts", "kept", "alerts block not found"); return
    block = "  const alerts = [\n" + ",\n".join("    " + json.dumps(a, ensure_ascii=False) for a in alerts) + "\n  ];\n"
    joined = joined[:m.start()] + block + joined[m.end():]
    P.lines = joined.split("\n")
    UPDATED.add("alerts")
    log("alerts", "updated", f"{len(alerts)} rule-based alerts: " + "; ".join(a["title"] for a in alerts))

def upd_oni(P):
    try:
        t = fetch("https://www.cpc.ncep.noaa.gov/data/indices/oni.ascii.txt")
        rows = [l.split() for l in t.strip().splitlines()[1:] if len(l.split()) == 4]
        seas, yr, _, anom = rows[-1]
        yr = int(yr); val = float(anom)
    except Exception as e:
        log("oni", "kept", f"NOAA ONI fetch failed: {e}"); return
    names = {"DJF": "December–February", "JFM": "January–March", "FMA": "February–April", "MAM": "March–May", "AMJ": "April–June", "MJJ": "May–July",
             "JJA": "June–August", "JAS": "July–September", "ASO": "August–October", "SON": "September–November", "OND": "October–December", "NDJ": "November–January"}
    joined = "\n".join(P.lines)
    m = re.search(r'(<div class="kicker">Latest ONI \(observed\)</div>\s*<div class="big">)([^<]*)(</div>\s*<div class="unit">)([^<]*)(</div>)', joined)
    if not m:
        log("oni", "kept", "ONI card not found"); return
    new_big = ("+" if val >= 0 else "−") + f"{abs(val):.2f}°C"
    new_unit = f"{names.get(seas, seas)} {yr} ({seas})"
    joined = joined[:m.start()] + m.group(1) + new_big + m.group(3) + new_unit + m.group(5) + joined[m.end():]
    old_unit = m.group(4)
    if old_unit != new_unit:
        P.tr(new_unit, new_unit)
    # published-status sentence
    joined = re.sub(r" SON 2026 has not been published yet\.", "" if seas != "ASO" or yr != 2026 else " SON 2026 has not been published yet.", joined, count=1)
    joined = re.sub(r'(NOAA CPC ONI v5 ascii</a> · )retrieved [^·<]+ · through [A-Z]{3} \d{4}', lambda mm: mm.group(1) + f"retrieved {dshort(TODAY)} · through {seas} {yr}", joined, count=1)
    P.lines = joined.split("\n")
    UPDATED.add("oni")
    log("oni", "updated", f"latest ONI {seas} {yr}: {new_big}")

def upd_dates(P, any_updated):
    joined = "\n".join(P.lines)
    if not any_updated:
        return
    badge_en = f"Updated {dshort(TODAY)} · real public data, sources on each card"
    badge_th = f"อัปเดต {dth(TODAY)} · ข้อมูลสาธารณะจริง แหล่งที่มาอยู่บนแต่ละการ์ด"
    joined = re.sub(r'(<span class="updbadge">)[^<]*(</span>)', lambda m: m.group(1) + badge_en + m.group(2), joined, count=1)
    P.tr(badge_en, badge_th)
    # 3-year window button follows the number of months on the page
    joined = re.sub(r'(<button data-m=")\d+(" class="on">3 years</button>)', lambda m: m.group(1) + str(len(P.months)) + m.group(2), joined, count=1)
    note_en = (f"Daily automatic refresh: a scheduled GitHub Actions job checks the public sources every morning (Bangkok time). "
               f"Last refresh with new data: {dlong(TODAY)} (Asia/Bangkok). Market prices, FX, GDT, diesel, Wongpanit, news and rule-based alerts are refreshed automatically; "
               f"official monthly series keep their last published month, shown on each card. If a source cannot be reached, its previous value and date stay on the page. "
               f"Futures curves in the look-ahead keep their own dates.")
    note_th = (f"รีเฟรชอัตโนมัติรายวัน: งานตั้งเวลาบน GitHub Actions ตรวจสอบแหล่งข้อมูลสาธารณะทุกเช้า (เวลาประเทศไทย) "
               f"รีเฟรชครั้งล่าสุดที่ได้ข้อมูลใหม่: {TODAY.day} {THMON_FULL[TODAY.month-1]} {TODAY.year} (เวลาประเทศไทย) ราคาตลาด อัตราแลกเปลี่ยน GDT ดีเซล วงษ์พาณิชย์ ข่าว และการแจ้งเตือนตามเกณฑ์รีเฟรชอัตโนมัติ "
               f"ชุดข้อมูลรายเดือนทางการคงเดือนล่าสุดที่เผยแพร่ ซึ่งแสดงบนแต่ละการ์ด หากเข้าถึงแหล่งข้อมูลไม่ได้ หน้านี้จะคงค่าและวันที่เดิมไว้ "
               f"เส้นราคาฟิวเจอร์สในส่วนแนวโน้มยังคงวันที่ของตัวเอง")
    if 'id="auto-refresh-note"' in joined:
        joined = re.sub(r'<p class="note" id="auto-refresh-note">.*?</p>', f'<p class="note" id="auto-refresh-note">{note_en}</p>', joined, count=1, flags=re.S)
    else:
        joined = joined.replace('<details id="refresh-notes">', f'<p class="note" id="auto-refresh-note">{note_en}</p>\n      <details id="refresh-notes">', 1)
    P.tr(note_en, note_th)
    old1 = "This page is a static snapshot. It does not refresh itself; the figures are as of the dates shown."
    new1 = "This page refreshes automatically every day from public sources; each figure is as of the date shown on its card."
    if old1 in joined:
        joined = joined.replace(old1, new1)
    P.tr(new1, "หน้านี้รีเฟรชอัตโนมัติทุกวันจากแหล่งข้อมูลสาธารณะ ตัวเลขแต่ละรายการเป็นข้อมูล ณ วันที่ที่แสดงบนการ์ด")
    old2 = "This file is a static mock-up for discussion. It is not a live data feed and will not update itself."
    new2 = "This page is a mock-up for discussion, refreshed automatically every day from public sources; it is not trading advice."
    if old2 in joined:
        joined = joined.replace(old2, new2)
    P.tr(new2, "หน้านี้เป็นต้นแบบสำหรับการหารือ รีเฟรชอัตโนมัติทุกวันจากแหล่งข้อมูลสาธารณะ ไม่ใช่คำแนะนำด้านการซื้อขาย")
    P.lines = joined.split("\n")

RUN_LIMIT = 1500   # seconds: hard overall limit for the whole run

def _alarm(signum, frame):
    print("[abort] whole-run time limit reached; page left unchanged", flush=True)
    os._exit(3)

def main():
    # never run two refreshes at once
    global _LOCK
    _LOCK = open("/tmp/cw_daily_refresh.lock", "w")
    try:
        fcntl.flock(_LOCK, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        print("[abort] another daily_refresh run is in progress", flush=True)
        return 2
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(RUN_LIMIT)
    dry = "--dry-run" in sys.argv
    original = open(PAGE, encoding="utf-8").read()
    P = Page(original)
    upd_futures(P, "orange", "Orange+Juice", "FCOJ", 1)
    upd_futures(P, "sugar", "Sugar+%2311", "Sugar", 2)
    upd_brent(P)
    upd_lme(P, "tin", "Sn")
    upd_lme(P, "alum", "Al")
    upd_fx_fred(P)
    upd_fx_ecb(P)
    upd_gdt(P)
    upd_ppi(P)
    upd_eurostat(P)
    upd_oae(P)
    upd_eppo(P)
    upd_diesel_latest(P)
    upd_ngv(P)
    upd_lng(P)
    upd_smp(P)
    upd_wongpanit(P)
    upd_news(P)
    upd_oni(P)
    data_updates = UPDATED - {"oni"}
    if data_updates:
        upd_alerts(P)
    # Ft and procurement series stay as they are
    for sid in ("ft",):
        log(sid, "kept", "ERC Ft is set every four months; previous official value and date kept")
    upd_dates(P, bool(data_updates))
    # Thai labels for refreshed "latest quote" dates on the cards
    for s_ in P.CW["series"] + P.EXTRA:
        lat = s_.get("latest") or {}
        if lat.get("when") and lat.get("when_th"):
            P.tr(lat["when"], lat["when_th"])
    P.tr("ECB reference rates", "อัตราอ้างอิงของ ECB")
    P.tr("ECB euro reference rates, crossed through the US dollar", "อัตราอ้างอิงของ ECB เทียบผ่านดอลลาร์สหรัฐ")
    out = P.dump()
    # sanity checks: data arrays aligned, no empty series introduced
    Q = Page(out)
    n = len(Q.months)
    for s in Q.CW["series"] + Q.EXTRA:
        if isinstance(s.get("d"), list) and len(s["d"]) != n:
            raise RuntimeError(f"length mismatch for {s.get('id')}")
    if "How to read this page</h2>" in out:
        raise RuntimeError("removed section reappeared")
    status = {"run_bangkok": NOW.strftime("%Y-%m-%d %H:%M"), "updated": sorted(UPDATED), "kept": UNCHANGED, "log": LOG}
    if dry:
        open("/tmp/cw_dry.html", "w", encoding="utf-8").write(out)
        print("dry run: wrote /tmp/cw_dry.html")
    else:
        if out != original:
            open(PAGE, "w", encoding="utf-8").write(out)
        open(STATUS, "w", encoding="utf-8").write(json.dumps(status, ensure_ascii=False, indent=1) + "\n")
    print(json.dumps({"updated": sorted(UPDATED), "kept": UNCHANGED}, ensure_ascii=False))
    if not data_updates:
        print("WARNING: no data source could be refreshed; page dates left unchanged")

if __name__ == "__main__":
    sys.exit(main() or 0)
