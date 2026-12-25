"""Plan incremental literature scans and reconcile version keys without network calls."""

import argparse
from datetime import date, datetime, timedelta, timezone
import hashlib
from pathlib import Path
import re
import sys

if __package__:
    from . import daily
else:
    sys.path.insert(0, str(Path(__file__).absolute().parent))
    import daily

ROOT = daily.ROOT
TAG = re.compile(r"^\[window ([a-f0-9]{16}) ([0-9-]{10})\.\.([0-9-]{10})\] (.+)$")


def today():
    return datetime.now(timezone(timedelta(hours=8))).date()


def parse(value):
    return date.fromisoformat(daily.day(value))


def watch():
    cfg = daily.read(ROOT / "references/watch.json")
    daily.require(set(cfg["sources"]) == set(daily.HOSTS)
                  and all(daily.text(v) for v in cfg["sources"].values()), "查新范围与平台不一致")
    daily.require(type(cfg["overlap_days"]) is int and 1 <= cfg["overlap_days"] <= 30, "重叠天数应在 1 至 30")
    parse(cfg["start"])
    return cfg


def fingerprint(cfg, site):
    body = "\n".join([site, cfg["start"], cfg["sources"][site]])
    return hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]


def cursors(rows, cfg):
    # Only a completed contiguous interval counts. A one-off lookup is not a scan.
    first = parse(cfg["start"])
    ranges = {site: [] for site in cfg["sources"]}
    for row in rows:
        if not row.get("query", "").startswith("[window "):
            continue
        match = TAG.fullmatch(row["query"])
        daily.require(match, "增量回执的时间区间无效")
        sig, start, end, _ = match.groups()
        a, b = parse(start), parse(end)
        daily.require(a <= b <= parse(row["date"]) <= today(), "查新区间倒置、超出回执日期或来自未来")
        site = row["site"]
        if sig == fingerprint(cfg, site) and row["outcome"] in ("none", "found"):
            ranges[site].append((a, b))
    result = {}
    for site, windows in ranges.items():
        end = None
        for a,b in sorted(windows):
            if a > start_for(cfg, end):
                break
            if b >= first:
                end = max(end, b) if end else b
        result[site] = end
    return result


def start_for(cfg, end):
    first = parse(cfg["start"])
    return max(first, end - timedelta(days=cfg["overlap_days"]-1)) if end else first


def old_sources():
    # A card's date is not the revision date of a live task or discussion.
    # Keep those as unversioned hints unless the URL identifies a reply.
    prefix = r"(?<![a-z0-9_./@=-])(?:https?://)?(?:www\.)?"
    end = r"(?![a-z0-9_-]|\.[a-z0-9])"
    patterns = (
        (r"arxiv\.org/(?:abs|pdf)/([0-9]{4}\.[0-9]{4,5}|[a-z.-]+/[0-9]{7})v([1-9][0-9]*)(?:\.pdf)?",
         r"arxiv:\1@v\2"),
        (r"hexagonmath\.org/(?:abs/|pdf/)?([0-9]{4}\.[0-9]{4,5})v([1-9][0-9]*)(?:\.pdf)?", r"hexagon:\1@v\2"),
        (r"zenodo\.org/(?:api/)?records/([0-9]+)", r"zenodo:\1@record"),
        (r"goldbach\.tech/api/v1/tasks/([a-z0-9][a-z0-9_-]*)", r"desk:\1"),
        (r"github\.com/cgandgameenginelearner/goldbach-proofs/discussions/([0-9]+)/?(?:#discussioncomment-([0-9]+))?",
         r"forum:\1@\2"),
        (r"github\.com/([a-z0-9-]+/[a-z0-9._-]+)/(?:commit|blob|tree)/([0-9a-f]{7,40})", r"github:\1@\2"),
    )
    index = {}
    for doc in sorted(daily.checked(ROOT / "references", ROOT).glob("*.md")):
        body = daily.checked(doc, ROOT).read_text(encoding="utf-8-sig").lower()
        for regex, fmt in patterns:
            for m in re.finditer(prefix + regex + end, body):
                index.setdefault(m.expand(fmt).rstrip("@"), doc.name)
    return index


def compare(keys, index, old):
    known = {s.partition("@")[0] for s in (*index, *old)}
    commits = [s for s in (*index, *old) if re.fullmatch(r"github:[^@]+@[0-9a-f]{7,40}", s)]
    seen = set()
    for key in keys:
        daily.require(re.fullmatch(r"[a-z]+:[a-z0-9][a-z0-9._/-]*@[a-z0-9][a-z0-9.-]*", key)
                      and daily.site_of(key) in daily.HOSTS, "使用 平台:编号@版本 格式")
        if key in seen:
            continue
        seen.add(key)
        base, _, version = key.partition("@")
        if key in index:
            row = index[key]
            yield "已收录", key, row["id"], row["card"]
        elif key in old:
            yield "旧卡提及，先复核", key, old[key]
        elif base in old and (base.startswith("desk:") or re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", version)):
            yield "旧卡提及，版本待核", key, old[base]
        elif (base.startswith("github:") and re.fullmatch("[0-9a-f]{7,40}", version)
              and any(s.startswith(key) or key.startswith(s) for s in commits)):
            yield "短提交号匹配，核对完整提交号", key
        elif base in known:
            yield "版本有别，核差异", key
        else:
            yield "待核新来源", key


def main():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest="cmd", required=True)
    plan = commands.add_parser("plan", help="按北京时间列出每个来源还需覆盖的日期")
    plan.add_argument("--site", choices=daily.HOSTS)
    commands.add_parser("check")
    diff = commands.add_parser("diff", help="按版本键去重，先与旧卡交叉核对")
    diff.add_argument("keys", nargs="*", help="平台:编号@版本，可用 - 从标准输入逐行读取")
    done = commands.add_parser("record", help="追加一个真实查询窗口的回执，不抓取、不推送")
    done.add_argument("site", choices=daily.HOSTS)
    done.add_argument("outcome", choices=daily.OUTCOMES)
    done.add_argument("--who", required=True)
    done.add_argument("--start", required=True)
    done.add_argument("--through", required=True)
    done.add_argument("--query", required=True, help="实际检索式、覆盖和分页，或失败原因")
    done.add_argument("--hits", nargs="+", default=[])
    args = p.parse_args()
    cfg = watch()
    _, rows, index, _ = daily.load()
    cursor = cursors(rows, cfg)
    if args.cmd == "check":
        print(f"增量检查通过。{len(cursor)} 个来源，{sum(bool(v) for v in cursor.values())} 个有连续覆盖。")
    elif args.cmd == "plan":
        for site, last in cursor.items():
            if not args.site or site == args.site:
                print(site, "已连续查至", last or "未登记", "本次", start_for(cfg, last), "至", today())
                print(" ", cfg["sources"][site])
    elif args.cmd == "diff":
        keys = [k for k in args.keys if k != "-"]
        if "-" in args.keys:
            keys.extend(s.strip() for s in sys.stdin if s.strip())
        daily.require(keys, "请提供版本键")
        for line in compare(keys, index, old_sources()):
            print(*line)
    else:
        start, end = parse(args.start), parse(args.through)
        daily.require(start <= end <= today(), "日期范围无效，不能预报完成")
        daily.require(daily.text(args.query), "请写实际检索与覆盖范围")
        if args.outcome != "unavailable":
            daily.require(start <= start_for(cfg, cursor[args.site]), "不能跳过未查日期或约定的重叠期")
        query = f"[window {fingerprint(cfg,args.site)} {start}..{end}] {args.query}"
        row = dict(date=today().isoformat(), who=args.who, site=args.site,
                   outcome=args.outcome, query=query, hits=sorted(set(args.hits)))
        _, _, _, dest = daily.load(row)
        if not dest:
            print("记录相同，已跳过")
            return
        daily.save(dest, row)
        print(dest.relative_to(ROOT).as_posix(), "本地记录。合入 main 后其他成员才能接续。")


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError) as exc:
        sys.exit(f"增量检查停止。{exc}")
