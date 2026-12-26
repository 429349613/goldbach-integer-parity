"""离线维护公开查新记录，不下载资料或执行来源代码。"""
import argparse
from datetime import date
import hashlib
import json
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit

ROOT = Path(__file__).absolute().parents[1]
if __package__:
    from .archive_rules import GID_PATTERN, is_link, ordinary_path, valid_login
else:  # Standalone script, including python -I.
    sys.path.insert(0, str(ROOT / "tools"))
    from archive_rules import GID_PATTERN, is_link, ordinary_path, valid_login

PLACEHOLDER = re.compile(r"^(?:TODO|TBD|FIXME)(?:\b|[:：\s-])|^(?:待填|待补|占位)", re.I)

UPDATES = ROOT / "references" / "updates"
HOSTS = {"arxiv": "arxiv.org", "hexagon": "hexagonmath.org", "zenodo": "zenodo.org",
         "desk": "goldbach.tech", "forum": "github.com", "github": "github.com"}
OUTCOMES = {"found": "有发现", "none": "范围内无更新", "unavailable": "来源不可用"}
SOURCE = set("date who id url aliases title authors published depth card scope delta impact event previous".split())
RECEIPT = set("date who site outcome query hits".split())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fields(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "JSON 字段重复")
    return obj


def checked(path, root=None):
    require(ordinary_path(path, ROOT if root is None else root), f"路径中不能有链接或目录联接 {path}")
    return path


def read(path, *, allow_external=False):
    if path == "-":
        raw = sys.stdin.buffer.read()
    else:
        p = Path(path)
        if allow_external:
            require(not is_link(p), f"草稿文件不能是链接 {path}")
            # A repo-local junction may redirect a draft outside the repository.
            if p.absolute().is_relative_to(ROOT) or p.resolve().is_relative_to(ROOT.resolve()):
                raw = checked(p).read_bytes()
            else:
                require(p.is_file(), f"草稿文件不存在或非普通文件 {path}")
                raw = p.read_bytes()
        else:
            raw = checked(p).read_bytes()
    return json.loads(raw.decode("utf-8-sig"), object_pairs_hook=fields)


def update_files(folder):
    # glob/rglob may omit symlinked directories or descend into a junction.
    if not checked(folder).exists():
        return
    for path in folder.iterdir():
        if checked(path).is_dir():
            yield from update_files(path)
        elif path.suffix.lower() == ".json":
            yield path


def save(target, row):
    checked(target).parent.mkdir(exist_ok=True, parents=True)
    with checked(target).open("x", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(row, ensure_ascii=False, indent=2) + "\n")


def text(value):
    return isinstance(value, str) and value and value == value.strip() and value.isprintable()


def day(value):
    require(text(value) and date.fromisoformat(value).isoformat() == value, "日期应为 YYYY-MM-DD")
    return value


def site_of(key):
    return key.partition(":")[0]


def source_key(key, url):
    require(text(key) and re.fullmatch(r"[a-z]+:[a-z0-9][a-z0-9._/-]*@[a-z0-9][a-z0-9.-]*", key)
            and len(key) <= 150, f"来源键无效 {key}")
    site = site_of(key)
    ident, version = key.split(":")[1].split("@")
    require(not {"", ".", ".."}.intersection(ident.split("/")), "来源编号无效")
    require(site in HOSTS and text(url), f"未知平台或链接无效 {key}")
    parts = urlsplit(url)
    require(parts.scheme == "https" and parts.netloc in (HOSTS[site], "www." + HOSTS[site])
            and not parts.query and not any(c.isspace() for c in url), f"请使用对应站点的公开固定链接 {key}")
    path = parts.path.lower().rstrip("/")
    if version.startswith("withdrawn-"):
        day(version.removeprefix("withdrawn-"))
        version = ""
    if site in ("arxiv", "hexagon"):
        require(re.fullmatch(r"[0-9]{4}\.[0-9]{4,5}|[a-z.-]+/[0-9]{7}", ident)
                and (not version or re.fullmatch(r"v[1-9][0-9]*", version)), f"须明确稿号和版本 {key}")
        require(path.removesuffix(".pdf") in {p + ident + version for p in ("/", "/abs/", "/pdf/")},
                f"固定链接与稿号或版本不符 {key}")
    elif site == "zenodo":
        require(ident.isdigit() and version in ("record", "") and path == "/records/" + ident,
                f"Zenodo 以版本记录号为准 {key}")
    elif site == "desk":
        require(path == "/api/v1/tasks/" + ident, f"题号不符 {key}")
    elif site == "forum":
        require(ident.isdigit() and path == "/cgandgameenginelearner/goldbach-proofs/discussions/" + ident,
                f"讨论号不符 {key}")
    else:
        require(re.fullmatch("[a-z0-9._-]+/[a-z0-9._-]+", ident)
                and (path + "/").startswith("/" + ident + "/"), f"仓库不符 {key}")


def not_placeholder(value):
    return text(value) and not PLACEHOLDER.search(value)


def validate(row, gaps):
    require(isinstance(row, dict), "每份记录应为一个 JSON 对象")
    receipt = "site" in row
    expected = RECEIPT if receipt else SOURCE
    require(row.keys() == expected, f"字段缺失或多余 {sorted(row.keys() ^ expected)}")
    for field in expected - {"hits", "aliases", "impact", "previous", "published"}:
        require(text(row[field]), f"{field} 应为非空单行文字")
    day(row["date"])
    require(valid_login(row["who"]), "请用 1 至 39 位 GitHub 登录名，仅限英文字母、数字和中间单个连字符")
    if receipt:
        hits = row["hits"]
        require(row["site"] in HOSTS and row["outcome"] in OUTCOMES, "站点或结果无效")
        require(isinstance(hits, list) and all(text(k) for k in hits) and len(hits) == len(set(hits))
                and bool(hits) == (row["outcome"] == "found"), "仅 found 须列出命中的来源键，不能重复")
        digest = hashlib.sha256(json.dumps(row, sort_keys=True).encode()).hexdigest()[:16]
        return f"receipt-{row['site']}-{row['who']}-{digest}.json"

    source_key(row["id"], row["url"])
    require(isinstance(row["aliases"], dict) and row["id"] not in row["aliases"], "别名应为其他来源键到网址的映射")
    for key, url in row["aliases"].items():
        source_key(key, url)
    require(row["published"] is None or day(row["published"]) <= row["date"], "首发日期晚于收录")
    require(row["depth"] in ("card", "metadata", "abstract", "statement", "proof", "reproduced"), "核查深度无效")
    require(row["event"] in ("entry", "revision", "withdrawal") and
            (row["previous"] is None if row["event"] == "entry" else text(row["previous"])),
            "首次收录 previous 为 null，修订或撤回须指向旧键")
    require(("@withdrawn-" in row["id"]) == (row["event"] == "withdrawal"), "撤回须使用 @withdrawn-日期")
    if row["event"] == "withdrawal":
        require(row["id"].split("@withdrawn-")[1] <= row["date"], "撤回日期晚于收录")
    for field in ("title", "authors", "scope", "delta"):
        require(not_placeholder(row[field]), f"{field} 不能保留 TODO/待填占位符")
    card = ROOT / row["card"]
    require(re.fullmatch(r"references/[^/\\:]+\.md", row["card"]) and checked(card).is_file(),
            "须引用公开资料卡 references/*.md")
    require(isinstance(row["impact"], dict) and row["impact"] and
            all(g in gaps and not_placeholder(note) for g, note in row["impact"].items()),
            "缺口编号未知、未写具体影响或仍含 TODO 占位符")
    return row["id"].replace(":", "-").replace("/", "~") + ".json"


def load(extra=None):
    gaps = set()
    idea_dirs = [checked(ROOT / "notes" / "ideas")]
    archive_dir = ROOT / "notes" / "ideas" / "archive"
    if archive_dir.exists():
        idea_dirs.append(checked(archive_dir))
    for folder in idea_dirs:
        for p in folder.glob("*.md"):
            if p.stem == "README":
                continue
            checked(p)
            gaps.add(p.stem)
            match = re.search(rf"^关联编号 `({GID_PATTERN})`$", p.read_text("utf-8-sig"), re.M)
            if match:
                require(match[1] not in gaps, f"重复的关联编号 {match[1]}")
                gaps.add(match[1])
    ledger = checked(ROOT / "ledger" / "records.jsonl")
    if ledger.is_file():
        gaps.update(json.loads(line)["id"] for line in ledger.read_text("utf-8-sig").splitlines() if line.strip())
    gaps.add("general")
    rows, index = [], {}
    target = None
    paths = sorted(update_files(UPDATES))
    if extra is not None:
        paths.append(None)
    for path in paths:
        try:
            row = read(path) if path else extra
            name = validate(row, gaps)
            expected = UPDATES / row["date"] / name
            if path:
                require(path.relative_to(UPDATES).parts == (row["date"], name), "日期目录或文件名不匹配")
            elif row in rows:
                continue
            else:
                target = checked(expected)
                require(not target.exists(), "记录冲突，请核对版本")
            if "id" in row:
                for key in (row["id"], *row["aliases"]):
                    require(key not in index, f"来源版本或别名冲突 {key}")
                    index[key] = row
            rows.append(row)
        except (ValueError, OSError) as exc:
            raise ValueError(f"{path.relative_to(ROOT) if path else '新增记录'} {exc}") from exc
    for row in rows:
        if "hits" in row:
            for key in row["hits"]:
                require(key in index and site_of(key) == row["site"] and index[key]["date"] <= row["date"],
                        f"回执须引用当日或更早的本站记录 {key}")
        else:
            seen = {row["id"]}
            while key := row["previous"]:
                require(key in index and index[key]["date"] <= row["date"], f"前版缺失或日期倒置 {key}")
                if site_of(row["id"]) in ("arxiv", "hexagon", "desk", "forum"):
                    previous_keys = [index[key]["id"], *index[key]["aliases"]]
                    require(row["id"].partition("@")[0] in {k.partition("@")[0] for k in previous_keys},
                            f"前版不是同一来源编号或已核别名 {key}")
                row = index[key]
                require(row["id"] not in seen, f"版本循环 {key}")
                seen.add(row["id"])
    return gaps, rows, index, target


def show(args, rows, index):
    start = day(args.since) if args.since else ""
    dates = {day(args.date)} if args.date else {r["date"] for r in rows if r["date"] >= start}
    for stamp in sorted(dates):
        covered = set()
        for row in rows:
            if row["date"] != stamp or (args.who and row["who"] != args.who):
                continue
            if "hits" in row:
                site = row["site"]
                if args.site and site != args.site:
                    continue
                covered.add(site)
                if args.gap and not any(args.gap in index[k]["impact"] for k in row["hits"]):
                    continue
                print(stamp, row["who"], site, OUTCOMES[row["outcome"]], row["query"])
                for key in row["hits"]:
                    print("  ", key, index[key]["title"], *index[key]["impact"])
            else:
                if args.site and not any(site_of(k) == args.site for k in [row["id"], *row["aliases"]]):
                    continue
                if args.gap and args.gap not in row["impact"]:
                    continue
                print(stamp, row["who"], row["id"], row["event"], row["previous"] or "", row["depth"], row["title"])
                print("  ", row["authors"], "首发", row["published"] or "未知", row["url"], row["card"], *row["aliases"])
                print("  ", row["scope"], row["delta"])
                for gap, note in row["impact"].items():
                    print("  ", gap, note)
        missing = ({args.site} if args.site else set(HOSTS)) - covered
        if missing and not args.gap:
            print(stamp, "无回执", *sorted(missing))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="cmd", required=True)
    commands.add_parser("check")
    ls = commands.add_parser("list")
    dates = ls.add_mutually_exclusive_group()
    dates.add_argument("--since")
    dates.add_argument("--date")
    ls.add_argument("--gap")
    ls.add_argument("--who")
    ls.add_argument("--site", choices=HOSTS)
    commands.add_parser("add").add_argument("file", help="UTF-8 JSON 文件或 - 读标准输入")
    receipt = commands.add_parser("receipt")
    receipt.add_argument("date")
    receipt.add_argument("who")
    receipt.add_argument("site", choices=HOSTS)
    receipt.add_argument("outcome", choices=OUTCOMES)
    receipt.add_argument("query")
    receipt.add_argument("hits", nargs="*")
    args = parser.parse_args()
    try:
        extra = None
        if args.cmd == "add":
            extra = read(args.file, allow_external=True)
            require(isinstance(extra, dict), "须提供一份 JSON 对象")
        elif args.cmd == "receipt":
            extra = {k: vars(args)[k] for k in sorted(RECEIPT)}
        if extra and isinstance(extra.get("query"), str):
            require(not extra["query"].startswith("[window "), "完整查新区间须用 increment.py record 登记")
        gaps, rows, index, target = load(extra)
        if target:
            save(target, extra)
            print(target.relative_to(ROOT).as_posix())
        elif extra is not None:
            print("记录相同，已跳过")
        elif args.cmd == "list":
            require(not args.gap or args.gap in gaps, "缺口编号未知")
            show(args, rows, index)
        else:
            count = sum("id" in row for row in rows)
            print(f"查新记录通过，来源版本 {count}，回执 {len(rows) - count}")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")
    main()
