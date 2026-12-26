"""Offline search and validation for the integer Goldbach parity ledger."""

import argparse
from collections import Counter
import csv
import hashlib
import json
import os
from pathlib import Path
from urllib.parse import unquote
import re
import stat
import sys
import tempfile
import unicodedata


ROOT = Path(__file__).resolve().parent
LEDGER = "ledger/records.jsonl"
SECTIONS = ("notes", "obstructions", "studies", "references")
ROOT_DOCS = ("FRONTIER.md", "SURVEY.md", "METHOD.md", "RESEARCH_LOG.md")
ARCHIVE_PREFIX = "notes/ideas/archive/"
FIELDS = ("id", "idea", "status", "reason", "evidence")
ID = re.compile(r"[A-Z][A-Z0-9]*-[0-9]{2,}")
CACHE = ROOT / ".cache" / "research-v1.idx"
ALIASES = (
    ("哥德巴赫", "哥猜", "goldbach"),
    ("奇偶", "parity"),
    ("筛法", "sieve"),
    ("莫比乌斯", "默比乌斯", "möbius", "mobius", "moebius", "μ", r"\mu"),
    ("刘维尔", "柳维尔", "liouville", "lambda", "λ", r"\lambda"),
    ("冯·曼戈尔特", "芒戈尔特", "mangoldt", "Λ", r"\Lambda"),
    ("布赫斯塔布", "布赫施塔布", "buchstab"),
    ("狄利克雷", "dirichlet"),
    ("半素数", "semiprime"),
    ("反射", "reflection", "reflected"),
    ("反模型", "countermodel", "counterexample", "反例"),
    ("对手", "adversary", "adversarial"),
    ("傅里叶", "傅立叶", "fourier", "全频", "所有频率", "all frequencies"),
    ("例外", "例外集", "稀疏富零点", "孤洞", "稀疏零点", "exceptional set"),
    ("塞尔伯格", "塞尔贝格", "selberg"),
    ("贝尔林", "伯林", "beurling"),
    ("粗糙", "rough"),
    ("线性规划", "linear programming", "lp"),
    ("type ii", "type 2", "typeii", "type2", "二型", "第二类和"),
    ("bv", "bombieri-vinogradov", "bombieri vinogradov"),
    ("grh", "广义黎曼假设", "generalized riemann hypothesis"),
    ("ν", r"\nu", "nu"),
    ("ζ", r"\zeta", "zeta"),
    ("ω", r"\omega", "omega"),
    ("θ", r"\theta", "theta"),
    ("π", r"\pi", "pi"),
)


def normalize(text):
    text = unicodedata.normalize("NFKC", text)
    # Preserve uppercase von Mangoldt Λ separately from Liouville λ.
    text = text.replace(r"\Lambda", "Λ").replace("Λ", "mangoldt")
    text = text.replace("‐", "-").replace("‑", "-").replace("–", "-").replace("−", "-")
    return " ".join(text.casefold().split())


GROUPS = [tuple(map(normalize, group)) for group in ALIASES]
SYNONYMS = {term: group for group in GROUPS for term in group}


def is_link(path):
    info = path.lstat()
    return stat.S_ISLNK(info.st_mode) or bool(
        getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
    )


def local_file(relative):
    """Accept existing, ordinary files addressed by repository-relative POSIX paths."""
    if not isinstance(relative, str) or re.search(r"[:\\\x00-\x1f]", relative):
        raise ValueError("引用须为仓库内的相对路径")
    path = ROOT
    for part in relative.split("/"):
        if not part or part.startswith(".") or part.endswith((" ", ".")):
            raise ValueError(f"引用越界或含隐藏路径 {relative!r}")
        path = path / part
        if is_link(path):
            raise ValueError(f"引用不能经过链接 {relative!r}")
    if not path.is_file() or not path.resolve().is_relative_to(ROOT):
        raise ValueError(f"引用不是仓库内的文件 {relative!r}")
    return path


def renames():
    """Published relative paths, without consulting a local checkout's Git history."""
    with local_file("ledger/renames.tsv").open(encoding="utf-8", newline="") as fh:
        rows = csv.reader(fh, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows, None) != ["原路径", "现路径", "日期依据"]:
            raise ValueError("旧路径索引缺少表头")
        paths = {}
        for old, new, source in rows:
            if (not source or old in paths or old == new or
                    any(not part or part.startswith(".") or "\\" in part or ":" in part
                        for s in (old, new) for part in s.split("/"))):
                raise ValueError(f"旧路径索引有重复或无效记录 {old}")
            paths[old] = new
    return paths


def locate(path):
    key = unquote(path.split("#", 1)[0]).replace("\\", "/").removeprefix("./").rstrip("/")
    paths = renames()
    if key in paths:
        return [paths[key]]
    found = sorted({new for old, new in paths.items()
                    if key in (new, Path(old).name, Path(old).stem)})
    if not found:
        raise ValueError(f"旧路径索引中没有 {key}，可用 search 按主题查询")
    return found


def read_ledger():
    raw = local_file(LEDGER).read_bytes()
    records, checked = {}, set()
    for n, line in enumerate(raw.decode("utf-8-sig").splitlines(), 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
            if not isinstance(row, dict):
                raise ValueError("每行应为 JSON 对象")
            for field in FIELDS:
                if not isinstance(row.get(field), str) or not row[field].strip():
                    raise ValueError(f"{field} 应为非空字符串")
            key = row["id"]
            if not ID.fullmatch(key):
                raise ValueError(f"ID 格式错误 {key!r}")
            if key in records:
                raise ValueError(f"重复 ID {key}")
            refs = row.get("refs", [])
            if not isinstance(refs, list):
                raise ValueError("refs 应为路径列表")
            for ref in refs:
                if not isinstance(ref, str):
                    raise ValueError("引用应为字符串")
                if ref not in checked:
                    try:
                        local_file(ref)
                    except OSError as exc:
                        raise ValueError(f"引用文件缺失或不可读 {ref!r}") from exc
                    checked.add(ref)
            records[key] = {field: row[field] for field in FIELDS} | {"refs": refs}
        except ValueError as exc:
            raise ValueError(f"{LEDGER} 第 {n} 行，{exc}") from exc
    if not records:
        raise ValueError("总账为空")
    return raw, records


def documents(directory, include_archive=False):
    """Do not descend into hidden folders, symlinks or Windows junctions."""
    if not directory.exists() or is_link(directory) or not directory.is_dir():
        return
    for path in sorted(directory.iterdir(), key=lambda p: p.name):
        if path.name.startswith(".") or is_link(path):
            continue
        if path.is_dir():
            rel_dir = path.relative_to(ROOT).as_posix() + "/"
            if not include_archive and rel_dir == ARCHIVE_PREFIX:
                continue
            yield from documents(path, include_archive=include_archive)
        elif path.suffix.lower() == ".md" and path.is_file():
            yield path.relative_to(ROOT).as_posix(), path.read_bytes()


def cache_path():
    folder = CACHE.parent
    if folder.exists() and (is_link(folder) or not folder.is_dir()):
        raise ValueError(".cache 必须是仓库内的普通目录")
    folder.mkdir(exist_ok=True)
    if folder.resolve() != ROOT / ".cache" or is_link(folder):
        raise ValueError(".cache 不可指向其他位置")
    if CACHE.exists() and (is_link(CACHE) or not CACHE.is_file()):
        raise ValueError("索引位置不可为链接或目录")
    return CACHE


def write_index(path, data):
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    temp = tempfile.NamedTemporaryFile(dir=path.parent, prefix="research-", delete=False)
    try:
        with temp:
            temp.write(hashlib.sha256(payload).hexdigest().encode() + b"\n" + payload)
            temp.flush()
            os.fsync(temp.fileno())
        os.replace(temp.name, path)
    finally:
        Path(temp.name).unlink(missing_ok=True)


def index(raw, records, rebuild=False):
    # Include paths and bytes to catch renames and edits preserving size and mtime.
    docs = {k: v for section in SECTIONS for k, v in documents(ROOT / section)}
    for name in ROOT_DOCS:
        path = ROOT / name
        if path.is_file() and not is_link(path):
            docs[name] = path.read_bytes()
    digest = hashlib.sha256(Path(__file__).read_bytes())
    digest.update(hashlib.sha256(raw).digest())
    for relative, content in docs.items():
        digest.update(relative.encode("utf-8") + b"\0" + hashlib.sha256(content).digest())
    revision = digest.hexdigest()
    cache = cache_path()
    if not rebuild:
        try:
            checksum, payload = cache.read_bytes().split(b"\n", 1)
            if checksum == hashlib.sha256(payload).hexdigest().encode():
                data = json.loads(payload)
                if (data["revision"] == revision and isinstance(data["text"], dict)
                        and data["text"].keys() == records.keys() | docs.keys()):
                    return data["text"], False
        except (OSError, ValueError, KeyError, TypeError):
            pass

    text = {}
    for key, row in records.items():
        lines = [row[field] for field in FIELDS[1:]] + row["refs"]
        text[key] = [(line, normalize(line)) for line in lines]
    for path, content in docs.items():
        text[path] = [(line.strip(), normalize(line)) for line in content.decode("utf-8-sig").splitlines()]
    write_index(cache, {"revision": revision, "text": text})
    return text, True


def doc_rank(path):
    """Prefer frontier board, verified studies, obstructions, and formal notes over unverified ideas."""
    if path == "FRONTIER.md" or path.startswith("studies/"):
        return 0
    if path.startswith("obstructions/"):
        return 1
    if path.startswith("notes/ideas/archive/"):
        return 6
    if path.startswith("notes/ideas/"):
        return 5
    if path.startswith("notes/"):
        return 2
    if path.startswith("references/"):
        return 3
    return 4


def scope_matches(scope, kind, key):
    if scope == "all":
        return True
    if scope in ("records", "docs"):
        return kind == scope
    if kind != "docs":
        return False
    if scope == "studies":
        return key.startswith("studies/")
    if scope == "ideas":
        return key.startswith("notes/ideas/")
    return False


def with_archive(text):
    archive_dir = ROOT / "notes" / "ideas" / "archive"
    if not archive_dir.is_dir() or is_link(archive_dir):
        return text
    extra = {}
    for path, content in documents(archive_dir, include_archive=True):
        extra[path] = [(line.strip(), normalize(line)) for line in content.decode("utf-8-sig").splitlines()]
    if not extra:
        return text
    return {**text, **extra}


def related_obstructions(key, records):
    """Return sorted IP-* obstruction/errata IDs whose ledger entry cites `key`."""
    pat = re.compile(rf"(?<![A-Z0-9-]){re.escape(key)}(?![A-Z0-9-])")
    hits = []
    for cid, row in records.items():
        if cid == key or not cid.startswith("IP-"):
            continue
        if pat.search(row["idea"]) or pat.search(row["reason"]):
            hits.append(cid)
    return sorted(hits)


def ref_ledger_map(records):
    """Map repository-relative doc paths (and study dirs) to current ledger IDs."""
    by_path = {}
    for cid, row in records.items():
        for ref in row["refs"]:
            by_path.setdefault(ref, []).append(cid)
    return by_path


def search(text, records, terms, scope, limit):
    terms = [normalize(term) for term in terms]
    if not all(terms):
        raise ValueError("关键词不能为空")
    by_path = ref_ledger_map(records)
    # Short Latin abbreviations must not match inside e.g. "alpha" or "number".
    def pattern(term):
        parts = []
        for word in SYNONYMS.get(term, (term,)):
            part = re.escape(word)
            if re.fullmatch("[a-z]{1,3}", word):
                part = r"(?<![a-z])" + part + r"(?![a-z])"
            elif word.startswith("\\"):
                part += r"(?![a-z])"
            parts.append(part)
        return re.compile("|".join(parts))

    queries = [pattern(term) for term in terms]
    hits = []
    for key, lines in text.items():
        kind = "records" if key in records else "docs"
        if not scope_matches(scope, kind, key):
            continue
        title = records[key]["idea"] if kind == "records" else key
        head = normalize(key + " " + title)
        corpus = head + "\n" + "\n".join(s for _, s in lines)
        if not all(q.search(corpus) for q in queries):
            continue
        score = sum(bool(q.search(head)) for q in queries)
        hit = {"kind": kind, "title": title}
        if kind == "records":
            hit.update(id=key, status=records[key]["status"])
            rel = related_obstructions(key, records)
            if rel:
                hit["related_obstructions"] = rel
        else:
            hit["path"] = key
            cids = by_path.get(key)
            if cids:
                hit["ledger_ids"] = sorted(set(cids))
                rel = sorted({obs for cid in cids for obs in related_obstructions(cid, records)})
                if rel:
                    hit["related_obstructions"] = rel
        for n, (line, folded) in enumerate(lines, 1):
            offsets = [m.start() for q in queries if (m := q.search(folded))]
            if offsets:
                start = max(0, min(offsets) - 45)
                hit["snippet"] = line[start:start + 180]
                if kind == "docs":
                    hit["line"] = n
                break
        exact = normalize(key) in terms
        tier = doc_rank(key) if kind == "docs" else 0
        hits.append(((kind != "records", not exact, -score, tier, key), hit))
    return {"total": len(hits), "results": [hit for _, hit in sorted(hits)[:limit]]}


def display(command, result):
    if command == "next":
        print(result["suggestion"], "仅按本地总账提示，未预约。同步主线后请再确认。")
    elif command == "locate":
        print(*result["paths"], sep="\n")
    elif command == "show":
        print(result["id"], result["idea"])
        for field, label in (("status", "状态"), ("reason", "依据"), ("evidence", "证据")):
            print(f"{label}　{result[field]}")
        if result.get("related_obstructions"):
            print("关联勘误/障碍　" + ", ".join(result["related_obstructions"]))
        for ref in result["refs"]:
            print("  ", ref)
    elif command == "search":
        print(f"共 {result['total']} 项，显示 {len(result['results'])} 项")
        if not result["total"]:
            print("可以试试更短的关键词，或减少需要同时匹配的条件（AND）。")
            print("查相近思路和公开快照可运行 research.py prior 加上原问题。")
        for hit in result["results"]:
            rel_tag = ""
            if hit.get("related_obstructions"):
                rel_tag = f" [勘误/障碍: {', '.join(hit['related_obstructions'])}]"
            if "id" in hit:
                print(f"{hit['id']} [{hit['status']}] {hit['title']}{rel_tag}")
            else:
                line = f"#{hit['line']}" if "line" in hit else ""
                lid_tag = f" [总账: {', '.join(hit['ledger_ids'])}]" if hit.get("ledger_ids") else ""
                print(hit["path"] + line + lid_tag + rel_tag)
            if "snippet" in hit and hit["snippet"] != hit["title"]:
                print("  ", hit["snippet"])
    elif command == "stats":
        print("记录数", result["records"])
        for key, counts in (("分组", result["by_prefix"]), ("状态", result["by_status"])):
            print(key)
            for name, count in sorted(counts.items()):
                print(f"  {name}  {count}")
    elif command == "index":
        print("已重建" if result["rebuilt"] else "索引有效", f"记录 {result['records']}，文档 {result['docs']}")
    else:
        print(f"检查通过，{result['records']} 条记录，{result['refs']} 条文件引用")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command", required=True)
    find = subs.add_parser("search", help="检索全部关键词，优先显示总账、成果与正式笔记")
    find.add_argument("terms", nargs="+")
    find.add_argument("--scope", choices=("all", "records", "docs", "studies", "ideas"), default="all")
    find.add_argument("--include-archive", action="store_true", help="包含 notes/ideas/archive/ 历史耦合矩阵归档")
    find.add_argument("-n", "--limit", type=int, default=10)
    prior = subs.add_parser("prior", help="用问题查相近研究，含本机公开讨论、题录和已索引原文")
    prior.add_argument("terms", nargs="+")
    prior.add_argument("-n", "--limit", type=int, choices=range(1, 11), default=3, help="每类最多显示的来源数")
    prior.add_argument("--repo-only", action="store_true", help="仅查主仓，跳过本机资料快照")
    prior.add_argument("--include-archive", action="store_true", help="在脑洞桶中包含 notes/ideas/archive/ 归档")
    subs.add_parser("show", help="显示单条记录").add_argument("id")
    subs.add_parser("locate", help="按旧路径或旧文件名找迁移后的材料").add_argument("path")
    subs.add_parser("index", help="更新索引").add_argument("--rebuild", action="store_true")
    subs.add_parser("check", help="验证总账及文件引用")
    subs.add_parser("stats", help="按编号和状态计数")
    subs.add_parser("next", help="只读提示本地该类下一个编号，不预约").add_argument("prefix")
    for sub in [parser, *subs.choices.values()]:
        sub.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="输出 JSON")
    args = parser.parse_args()
    as_json = getattr(args, "json", False)
    try:
        raw, records = read_ledger()
        result = {"records": len(records)}
        if args.command == "check":
            result.update(ok=True, refs=sum(len(row["refs"]) for row in records.values()))
        elif args.command == "prior":
            if str(ROOT) not in sys.path:
                sys.path.insert(0, str(ROOT))
            from tools import precedents
            result = precedents.lookup(
                " ".join(args.terms), records, args.limit, args.repo_only, args.include_archive
            )
        elif args.command == "locate":
            result = {"paths": locate(args.path)}
        elif args.command == "stats":
            result.update(by_prefix=Counter(key.partition("-")[0] for key in records),
                          by_status=Counter(row["status"] for row in records.values()))
        elif args.command == "next":
            prefix = args.prefix.strip().upper()
            if not re.fullmatch(r"[A-Z][A-Z0-9]*", prefix):
                raise ValueError("请输入编号前缀，例如 SV")
            numbers = [int(key.partition("-")[2]) for key in records if key.startswith(prefix + "-")]
            result = {"suggestion": f"{prefix}-{max(numbers, default=0)+1:02d}", "reserved": False}
        elif args.command == "show":
            key = args.id.strip().upper()
            if key not in records:
                raise ValueError(f"无此记录 {key}")
            result = dict(records[key])
            rel = related_obstructions(key, records)
            if rel:
                result["related_obstructions"] = rel
        else:
            if args.command == "search" and args.limit < 1:
                raise ValueError("--limit 应为正数")
            text, rebuilt = index(raw, records, getattr(args, "rebuild", False))
            if args.command == "index":
                result.update(rebuilt=rebuilt, docs=len(text) - len(records))
            else:
                if getattr(args, "include_archive", False):
                    text = with_archive(text)
                result = search(text, records, args.terms, args.scope, args.limit)
        if as_json:
            print(json.dumps(result, ensure_ascii=False))
        elif args.command == "prior":
            precedents.display(result)
        else:
            display(args.command, result)
    except (ValueError, OSError) as exc:
        message = exc.strerror if isinstance(exc, OSError) else str(exc)
        if as_json:
            print(json.dumps({"error": message}, ensure_ascii=False))
        else:
            print(message, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    sys.exit(main())
