"""Structured metadata validation, filtering, and README auto-index for notes/ideas."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if __package__:
    from .archive_rules import GID_PATTERN, ordinary_path, valid_gid, valid_login
else:
    sys.path.insert(0, str(ROOT / "tools"))
    from archive_rules import GID_PATTERN, ordinary_path, valid_gid, valid_login

IDEAS_DIR = ROOT / "notes" / "ideas"
ARCHIVE_DIR = IDEAS_DIR / "archive"
README_PATH = IDEAS_DIR / "README.md"

VALID_STATUS = ("open", "adopted", "parked", "killed")
VALID_TIER = ("A", "B", "C")
STATUS_ORDER = {s: i for i, s in enumerate(VALID_STATUS)}
TIER_ORDER = {t: i for i, t in enumerate(VALID_TIER)}
WIP_SOFT_LIMIT = 10

START_MARKER = "<!-- AUTO-INDEX:START -->"
END_MARKER = "<!-- AUTO-INDEX:END -->"

GID_DEF = re.compile(rf"^关联编号\s+`({GID_PATTERN})`\s*$", re.M)
GID_REF = re.compile(rf"`({GID_PATTERN})`")
RETIRED_ROW = re.compile(rf'^\| <a id="({GID_PATTERN})"></a>`\1` \| `[^`/\\|]+\.md` \|$')
IGNORED_GID_TERMS = {"g-id"}
FENCE_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
META_RE = {
    "status": re.compile(r"^- 状态：`([^`\n]+)`\s*$", re.M),
    "tier": re.compile(r"^- 层级：`([^`\n]+)`\s*$", re.M),
    "target": re.compile(r"^- 目标：`([^`\n]+)`\s*$", re.M),
    "script": re.compile(r"^- 复算脚本：`([^`\n]+)`\s*$", re.M),
}
NAME_RE = re.compile(r"^(\d{8})-([A-Za-z0-9-]+)-(.+)\.md$")


def strip_code_blocks(text: str) -> str:
    """Remove fenced and indented code blocks so example placeholders are not scanned as g-ids."""
    out = []
    fence = None
    may_indent = True
    for line in text.splitlines():
        fm = FENCE_RE.match(line)
        if fence:
            if fm and fm.group(1).startswith(fence) and not fm.group(2).strip():
                fence = None
                may_indent = True
            continue
        if may_indent and line.startswith(("    ", "\t")):
            continue
        may_indent = not line.strip()
        if fm and (fm.group(1)[0] == "~" or "`" not in fm.group(2)):
            fence = fm.group(1)
            continue
        out.append(line)
    return "\n".join(out)


def iter_md(folder: Path):
    if not folder.exists():
        return
    if not ordinary_path(folder, ROOT) or not folder.is_dir():
        raise ValueError(f"脑洞目录不可为链接或非目录：{folder}")
    for path in sorted(folder.iterdir(), key=lambda p: p.name):
        if path.name.startswith(".") or path.name == "README.md" or path.is_dir():
            continue
        if not ordinary_path(path, ROOT):
            raise ValueError(f"脑洞文件不可为链接：{path}")
        if path.suffix.lower() == ".md" and path.is_file():
            yield path


def parse_idea(path: Path, require_meta: bool):
    text = path.read_text(encoding="utf-8-sig")
    m_name = NAME_RE.fullmatch(path.name)
    if not m_name:
        raise ValueError(f"脑洞文件名格式错误：{path.name}")
    date_str, author, topic = m_name.groups()
    if not valid_login(author):
        raise ValueError(f"脑洞文件名署名非法：{path.name}")
    title = text.splitlines()[0].lstrip("# ").strip() if text.splitlines() else topic
    prose = strip_code_blocks(text)

    m_gid = GID_DEF.search(prose)
    if not m_gid:
        if require_meta:
            raise ValueError(f"{path.relative_to(ROOT).as_posix()} 缺少合法 `关联编号 `g-...`` 行")
        gid = None
    else:
        gid = m_gid.group(1)
        if not valid_gid(gid):
            raise ValueError(f"{path.name}: 无效关联编号 {gid!r}")

    meta = {}
    for key, pat in META_RE.items():
        m = pat.search(prose)
        if m:
            meta[key] = m.group(1).strip()
        elif require_meta:
            raise ValueError(f"{path.relative_to(ROOT).as_posix()} 缺少必需元数据行：{key}")

    if require_meta:
        if meta["status"] not in VALID_STATUS:
            raise ValueError(f"{path.name}: 无效状态 {meta['status']!r}，可选 {VALID_STATUS}")
        if meta["tier"] not in VALID_TIER:
            raise ValueError(f"{path.name}: 无效层级 {meta['tier']!r}，可选 {VALID_TIER}")
        if not meta["target"] or len(meta["target"]) > 120:
            raise ValueError(f"{path.name}: 目标字段为空或过长")
        if meta["script"] != "none":
            parts = [s.strip() for s in meta["script"].split(",")]
            if not parts or any(not raw for raw in parts):
                raise ValueError(f"{path.name}: 复算脚本不能为空或含多余逗号：{meta['script']!r}")
            root_resolved = ROOT.resolve()
            for raw in parts:
                segs = raw.split("/")
                if (":" in raw or "\\" in raw or raw.startswith(("/", "."))
                        or any(not seg or seg in (".", "..") or seg.startswith(".") for seg in segs)):
                    raise ValueError(f"{path.name}: 复算脚本须为仓库内安全相对路径：{raw!r}")
                target_path = ROOT / raw
                if (not ordinary_path(target_path, ROOT)
                        or not target_path.is_file()
                        or not target_path.resolve().is_relative_to(root_resolved)
                        or target_path.suffix != ".py"):
                    raise ValueError(f"{path.name}: 复算脚本不存在或非仓库内 .py 文件：{raw!r}")

    refs = {tok for tok in GID_REF.findall(prose) if tok not in IGNORED_GID_TERMS}
    if gid:
        refs.discard(gid)

    row = {
        "path": path.relative_to(ROOT).as_posix(),
        "name": path.name,
        "date": date_str,
        "author": author,
        "topic": topic,
        "title": title,
        "gid": gid,
        "status": meta.get("status"),
        "tier": meta.get("tier"),
        "target": meta.get("target"),
        "script": meta.get("script"),
        "gid_refs": sorted(refs),
    }
    if not require_meta:
        # Only explicit rows in archive prose can reserve retired IDs.
        retired = []
        for line in prose.splitlines():
            if line.startswith('| <a id="g-'):
                match = RETIRED_ROW.fullmatch(line)
                if not match:
                    raise ValueError(f"{path.name}: 退役编号、锚点或原文件名格式错误：{line}")
                retired.append(match[1])
        row["retired_gids"] = retired
        row["gid_refs"] = sorted(refs.difference(retired))
    return row


def scan():
    active = [parse_idea(p, require_meta=True) for p in iter_md(IDEAS_DIR)]
    archived = [parse_idea(p, require_meta=False) for p in iter_md(ARCHIVE_DIR)]
    return active, archived


def archived_idea_count(archived):
    """Count individual ideas, including those indexed in a retained wave report."""
    return sum(bool(r["gid"]) + len(r.get("retired_gids", ())) for r in archived)


def validate():
    active, archived = scan()
    defined = {}
    for row in (*active, *archived):
        gids = [row["gid"]] if row["gid"] else []
        for gid in gids + row.get("retired_gids", []):
            if gid in defined:
                raise ValueError(f"重复关联编号 {gid}: {defined[gid]} 与 {row['path']}")
            defined[gid] = row["path"]

    dangling = []
    for row in (*active, *archived):
        for ref in row["gid_refs"]:
            if ref not in defined:
                dangling.append(f"{row['path']} -> `{ref}`")
    if dangling:
        sample = "; ".join(dangling[:10])
        raise ValueError(f"存在 {len(dangling)} 处悬空脑洞关联编号：{sample}")

    expected_block = render_index_block(active, archived)
    readme_text = README_PATH.read_text(encoding="utf-8-sig")
    current_block = extract_index_block(readme_text)
    if current_block is None:
        raise ValueError("notes/ideas/README.md 缺少 AUTO-INDEX 标记区间")
    if current_block.strip() != expected_block.strip():
        raise ValueError("notes/ideas/README.md 活跃索引已过期，请运行 python -I -B tools/ideas_index.py build")

    return active, archived


def render_index_block(active, archived):
    by_status = Counter(r["status"] for r in active)
    by_tier = Counter(r["tier"] for r in active)
    summary = (
        f"当前活跃 **{len(active)}** 篇（`open` {by_status['open']} · `adopted` {by_status['adopted']} · "
        f"`parked` {by_status['parked']} · `killed` {by_status['killed']}；"
        f"`A` 层 {by_tier['A']} · `B` 层 {by_tier['B']} · `C` 层 {by_tier['C']}），"
        f"[历史归档](archive/README.md)登记 **{archived_idea_count(archived)}** 个编号。"
    )
    rows = sorted(
        active,
        key=lambda r: (
            STATUS_ORDER.get(r["status"], 9),
            TIER_ORDER.get(r["tier"], 9),
            -int(r["date"]),
            r["name"],
        ),
    )
    lines = [
        START_MARKER,
        summary,
        "",
        "| 状态 | 层级 | 目标 | 作者 | 脚本 | 脑洞 |",
        "|---|---|---|---|---|---|",
    ]
    for r in rows:
        sc = "有" if r["script"] and r["script"] != "none" else "—"
        target = r["target"].replace("|", "\\|")
        topic = r["topic"].replace("|", "\\|")
        lines.append(
            f"| `{r['status']}` | `{r['tier']}` | `{target}` | `{r['author']}` | {sc} | [{topic}]({r['name']}) |"
        )
    lines.append(END_MARKER)
    return "\n".join(lines)


def extract_index_block(text: str):
    start = text.find(START_MARKER)
    end = text.find(END_MARKER)
    if start < 0 or end < 0 or end < start:
        return None
    return text[start:end + len(END_MARKER)]


def build_readme():
    active, archived = scan()
    readme_text = README_PATH.read_text(encoding="utf-8-sig")
    current = extract_index_block(readme_text)
    if current is None:
        raise ValueError("notes/ideas/README.md 缺少 AUTO-INDEX 标记区间")
    block = render_index_block(active, archived)
    updated = readme_text.replace(current, block, 1)
    README_PATH.write_text(updated, encoding="utf-8", newline="\n")
    return len(active), archived_idea_count(archived)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command", required=True)
    subs.add_parser("check", help="校验活跃脑洞元数据、关联编号及 README 索引同步")
    subs.add_parser("build", help="重建 notes/ideas/README.md 中的活跃脑洞索引表")
    ls = subs.add_parser("list", help="按状态/层级/作者/目标筛选活跃脑洞")
    ls.add_argument("--status", choices=VALID_STATUS)
    ls.add_argument("--tier", choices=VALID_TIER)
    ls.add_argument("--author")
    ls.add_argument("--target", help="目标子串过滤（忽略大小写）")
    ls.add_argument("--with-script", action="store_true", help="仅显示附带仓内复算脚本的条目")
    ls.add_argument("--json", action="store_true")
    st = subs.add_parser("stats", help="统计活跃与归档脑洞数量及 WIP 预警")
    st.add_argument("--json", action="store_true")
    args = parser.parse_args()

    try:
        if args.command == "build":
            n_act, n_arch = build_readme()
            print(f"已更新 notes/ideas/README.md：活跃 {n_act} 篇，归档编号 {n_arch} 个。")
        elif args.command == "check":
            active, archived = validate()
            arch_ideas = archived_idea_count(archived)
            print(f"脑洞索引检查通过：活跃 {len(active)} 篇，归档编号 {arch_ideas} 个，关联编号无重复无悬空。")
        elif args.command == "stats":
            active, archived = scan()
            open_by_author = Counter(r["author"] for r in active if r["status"] == "open")
            warnings = [
                f"{author} 当前有 {count} 条 open 脑洞（超过单人建议软上限 {WIP_SOFT_LIMIT}）"
                for author, count in sorted(open_by_author.items())
                if count > WIP_SOFT_LIMIT
            ]
            data = {
                "active": len(active),
                "archived_ideas": archived_idea_count(archived),
                "by_status": dict(Counter(r["status"] for r in active)),
                "by_tier": dict(Counter(r["tier"] for r in active)),
                "open_by_author": dict(open_by_author),
                "wip_warnings": warnings,
            }
            if args.json:
                print(json.dumps(data, ensure_ascii=False, indent=2))
            else:
                print(f"活跃脑洞 {data['active']} 篇，归档编号 {data['archived_ideas']} 个")
                print("状态：", data["by_status"])
                print("层级：", data["by_tier"])
                print("各作者 open 数量：", data["open_by_author"])
                for w in warnings:
                    print("WIP 提醒：", w)
        else:
            active, _ = scan()
            rows = []
            for r in active:
                if args.status and r["status"] != args.status:
                    continue
                if args.tier and r["tier"] != args.tier:
                    continue
                if args.author and r["author"] != args.author:
                    continue
                if args.target and args.target.casefold() not in r["target"].casefold():
                    continue
                if args.with_script and (not r["script"] or r["script"] == "none"):
                    continue
                rows.append(r)
            rows.sort(key=lambda r: (STATUS_ORDER[r["status"]], TIER_ORDER[r["tier"]], -int(r["date"]), r["name"]))
            if args.json:
                print(json.dumps(rows, ensure_ascii=False, indent=2))
            else:
                print(f"匹配 {len(rows)} 篇活跃脑洞")
                for r in rows:
                    print(f"[{r['status']:7s}][{r['tier']}] {r['target']} | {r['author']} | script={r['script']} | {r['path']}")
    except (OSError, ValueError) as exc:
        print(f"脑洞索引失败：{exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    sys.exit(main())
