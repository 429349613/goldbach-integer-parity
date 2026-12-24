"""Read-only check of local Markdown links in project skill or supplied evidence."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from re import compile as pattern, sub
from urllib.parse import unquote, urlsplit
import json
import sys

ROOT = Path(__file__).resolve().parents[4]
SKILL = ROOT / ".agents" / "skills" / "integer-goldbach-parity"
LINK = pattern(r"(?<!!)\]\((?:<([^>\n]+)>|([^\s)\n]+))(?:[ \t]+\"[^\"\n]*\")?\)")
HEADING = pattern(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$")
FENCE = pattern(r"^ {0,3}([~\x60]{3,})")
MATH = pattern(r"(?<!\\)\$\$.*?(?<!\\)\$\$|(?<!\\)\$(?!\$).*?(?<!\\)\$|\\\(.*?\\\)")

def checked_path(path):
    result = path.resolve()
    if not result.is_relative_to(ROOT):
        raise ValueError(f"目标越出项目：{path}")
    return result

def prose(path):
    fence = display = None
    for i, raw in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        found = FENCE.match(raw)
        if found:
            if fence is None:
                fence = found[1]
            elif found[1].startswith(fence) and raw.strip() == found[1]:
                fence = None
            continue
        if fence is not None:
            continue
        if display is not None:
            if raw.strip().endswith(display):
                display = None
            continue
        ends = (("\\[", "\\]"), ("$", "$"))
        for start, end in ends:
            if raw.strip().startswith(start) and not raw.strip()[len(start):].endswith(end):
                display = end
                break
        if display is None:
            yield i, MATH.sub("", raw)

def anchors(path):
    seen = Counter()
    out = set()
    for _, line in prose(path):
        m = HEADING.match(line)
        if m:
            title = sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", m[1]).casefold()
            slug = "".join(c for c in title if c.isalnum() or c in "_- \t")
            slug = sub(r"\s", "-", slug.strip())
            seen[slug] += 1
            out.add(slug if seen[slug] == 1 else f"{slug}-{seen[slug] - 1}")
        out.update(pattern(r"<a\s+(?:id|name)=\"([^\"]+)\"").findall(line))
    return out

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", help="本项目内 Markdowns 或其目录；缺省检查 AGENTS.md 与整数 Skill")
    args = parser.parse_args()
    paths = [checked_path(Path(p)) for p in args.paths] if args.paths else [ROOT / "AGENTS.md", SKILL]
    files = set()
    for path in paths:
        if path.is_dir():
            files.update(checked_path(f) for f in path.rglob("*.md"))
        elif path.is_file() and path.suffix.lower() == ".md":
            files.add(path)
        else:
            raise ValueError(f"不是存在的 Markdown 或目录：{path}")
    errors, anchor_cache = [], {}
    counts = Counter()
    for path in sorted(files):
        for i, line in prose(path):
            for match in LINK.finditer(line):
                ref = match[1] or match[2]
                where = f"{path.relative_to(ROOT).as_posix()}:{i}"
                try:
                    u = urlsplit(ref)
                    if u.scheme or u.netloc:
                        counts["external_unchecked"] += 1
                        continue
                    counts["local"] += 1
                    target = checked_path(path.parent / unquote(u.path)) if u.path else path
                    if not target.exists():
                        errors.append(f"{where}: {ref} (目标不存在)")
                    elif u.fragment and target.is_file() and target.suffix.lower() == ".md":
                        if target not in anchor_cache:
                            anchor_cache[target] = anchors(target)
                        if unquote(u.fragment) not in anchor_cache[target]:
                            errors.append(f"{where}: {ref} (标题锚不存在)")
                except (OSError, ValueError) as e:
                    errors.append(f"{where}: {ref} ({e})")
    print(json.dumps(dict(files=len(files), local=counts["local"],
                          external_unchecked=counts["external_unchecked"],
                          broken=len(errors), errors=errors), ensure_ascii=False, indent=2))
    return int(bool(errors))

if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
