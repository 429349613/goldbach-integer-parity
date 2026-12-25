"""Offline check of Markdown links, images and local headings in project documents."""
from argparse import ArgumentParser
from collections import Counter
from html import unescape
import json
from pathlib import Path, PureWindowsPath
import re
import stat
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[4]
SKILL = ROOT / ".agents" / "skills" / "integer-goldbach-parity"
AREAS = {"notes", "obstructions", "references", "studies", "certificates", "tools",
         "tests", "ledger", "lean", ".github"}
SKIP = {".local", ".git", ".lake", ".cache", ".venv", ".pytest_cache", ".ruff_cache",
        "__pycache__", "node_modules", "build", "dist", "private", "scratch"}
# Match the destination after a closing bracket, including images and linked badges.
LINK = re.compile(r"""\]\([ \t]*(?:<([^>\n]+)>|((?:[^\s()<>\\]|\\.|\([^()\n]*\))+))"""
                  r"""(?:[ \t]+(?:"[^"\n]*"|'[^'\n]*'|\([^()\n]*\)))?[ \t]*\)""")
HEADING = re.compile(r"^ {0,3}#{1,6}[ \t]+(.*)$")
HTML_ID = re.compile(r"""<a\b[^>]*?\s(?:id|name)\s*=\s*["']([^"']+)["']""", re.I)
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
CODE = re.compile(r"(?<![\\`])(`+)(?!`)(.*?)(?<!`)\1(?!`)")
MATH = re.compile(r"(?<!\\)\$\$.*?(?<!\\)\$\$|(?<![\\$])\$(?!\$).*?(?<!\\)\$(?!\$)"
                  r"|\\\(.*?\\\)|\\\[.*?\\\]")


def checked_path(path):
    result = path.resolve()
    if not result.is_relative_to(ROOT):
        raise ValueError(f"目标越出项目：{path}")
    return result


def public(path):
    """Mirror the repository's published areas without requiring Git in an export."""
    parts = path.relative_to(ROOT).parts
    if not parts:
        return True
    if SKIP.intersection(parts):
        return False
    if parts[0] == ".agents":
        return path in SKILL.parents or path.is_relative_to(SKILL)
    return parts[0] in AREAS or (len(parts) == 1 and path.is_file())


def documents(folder, public_only):
    for path in folder.iterdir():
        if path.name in SKIP or (public_only and not public(path)):
            continue
        info = path.lstat()
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT:
            raise ValueError(f"不遍历链接：{path}")
        if path.is_dir():
            yield from documents(path, public_only)
        elif path.suffix.lower() == ".md":
            yield path


def prose(path, errors=None):
    r"""Keep source line numbers. Only $$ and \[ can start a multiline display."""
    fence = display = None
    may_indent = True
    for i, raw in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        if display:
            if display not in raw:
                continue
            raw = raw.partition(display)[2]
            display = None
        found = FENCE.match(raw)
        if fence:
            if found and found[1].startswith(fence) and not found[2].strip():
                fence = None
                may_indent = True
            continue
        if may_indent and raw.startswith(("    ", "\t")):
            continue
        may_indent = not raw.strip()
        if found and (found[1][0] == "~" or "`" not in found[2]):
            fence, start_line = found[1], i
            continue
        line = MATH.sub(" ", CODE.sub(" ", raw))
        for start, end in (("$$", "$$"), (r"\[", r"\]")):
            if line.lstrip().startswith(start):
                display, start_line = end, i
                break
        if display is None:
            yield i, line
    if fence or display:
        message = f"{path.relative_to(ROOT).as_posix()}:{start_line}: 未闭合的代码或公式块，缺少 {fence or display}"
        if errors is None:
            raise ValueError(message)
        errors.append(message)


def anchors(path):
    used = set()
    out = set()
    source = path.read_text(encoding="utf-8-sig").splitlines()
    previous = None
    for i, line in prose(path):
        out.update(HTML_ID.findall(line))
        if HEADING.match(line) and (heading := HEADING.match(source[i - 1])):
            title = heading[1]
            title = re.sub(r"[ \t]+#+[ \t]*$", "", title)
        elif previous == i - 1 and re.fullmatch(r" {0,3}(?:=+|-+)[ \t]*", line):
            title = source[i - 2]
        else:
            previous = i if line.strip() else None
            continue
        previous = None
        # Keep the visible text of inline code, emphasis and Markdown links.
        title = re.sub(r"!?\[([^\]]*)\]\([^)]+\)", r"\1", title)
        title = unescape(re.sub(r"<[^>]+>", "", title)).strip().lower()
        base = "".join(c for c in title if c.isalnum() or c in "_- ").replace(" ", "-")
        slug, suffix = base, 0
        while slug in used:
            suffix += 1
            slug = f"{base}-{suffix}"
        used.add(slug)
        out.add(slug)
    return out


def links(line):
    depth = 0
    for token in re.finditer(r"(?<!\\)[\[\]]", line):
        if token[0] == "[":
            depth += 1
        elif depth:
            depth -= 1
            match = LINK.match(line, token.start())
            if match:
                yield re.sub(r"\\([()])", r"\1", match[1] or match[2])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", help="项目内 Markdown 或目录；. 检查公开文件，缺省检查 AGENTS.md 与整数 Skill")
    args = parser.parse_args()
    paths = [checked_path(Path(p)) for p in args.paths] if args.paths else [ROOT / "AGENTS.md", SKILL]
    files = set()
    for path in paths:
        if path.is_dir():
            files.update(documents(path, public(path)))
        elif path.is_file() and path.suffix.lower() == ".md":
            files.add(path)
        else:
            raise ValueError(f"不是存在的 Markdown 或目录：{path}")
    errors, anchor_cache = [], {}
    counts = Counter()
    for path in sorted(files):
        for i, line in prose(path, errors):
            for ref in links(line):
                where = f"{path.relative_to(ROOT).as_posix()}:{i}"
                try:
                    u = urlsplit(ref)
                    if u.scheme == "file" or len(u.scheme) == 1:
                        raise ValueError("需要项目相对路径")
                    if u.scheme or u.netloc:
                        counts["external_unchecked"] += 1
                        continue
                    counts["local"] += 1
                    relative = unquote(u.path)
                    if PureWindowsPath(relative).anchor:
                        raise ValueError("需要项目相对路径")
                    target = checked_path(path.parent / relative) if relative else path
                    if not target.exists():
                        errors.append(f"{where}: {ref} (目标不存在)")
                    elif public(path) and not public(target):
                        errors.append(f"{where}: {ref} (目标不在公开目录)")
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
