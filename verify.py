"""Portable, offline integrity and reproduction checks for this research collection."""
from __future__ import annotations

import argparse
from datetime import datetime
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

from research import ROOT, is_link, read_ledger, renames
from desk import load_tasks

LINK = re.compile(r"!?\[([^\]\n]+)\]\((?:<([^>\n]+)>|((?:[^()\n]|\([^()\n]*\))*))\)")
AREAS = ("notes", "obstructions", "references", "studies", "certificates", "tools", "tests", "ledger", "lean", ".agents")
STUDIES = (
    "20261212-429349613-莫比乌斯扭转和的阿贝尔三角短窗估计",
    "20261212-429349613-固定和的反射约束与平衡卷积",
    "20261212-429349613-平衡窗口中的素数对包络与孤立漏点",
    "20261212-429349613-相对均值分布与零密度和集",
    "20261224-429349613-固定反射下素数对的中心化亏损",
    "20261212-429349613-合数的乘法覆盖与素数对缺失",
    "20261224-429349613-固定偶数的整片双标记相消",
    "20261212-429349613-有限替换与素数模余类约束",
    "20261224-429349613-半程除数权的单侧相消与双合数恢复",
    "20261224-429349613-粗糙分母的整数逆元分数联合四次矩",
    "20261212-429349613-反射耦合与傅里叶逼近",
    "20261212-429349613-粗糙集合的熵与标签互补",
    "20261212-429349613-整数贝尔林乘积的刚性",
    "20261212-429349613-非目标偶数的主项与稀疏例外",
    "20261224-429349613-双侧奇偶的全窗检验",
)


def files(folder):
    if is_link(folder):
        raise ValueError(f"unexpected link: {folder}")
    for path in folder.iterdir():
        if path.name in {".lake", ".cache", "__pycache__", ".venv", ".git"}:
            continue
        if is_link(path):
            raise ValueError(f"unexpected link: {path}")
        if path.is_dir():
            yield from files(path)
        else:
            yield path


def check_name(stem):
    """Allow hyphenated author handles. The last hyphen starts the topic."""
    stamp, _, rest = stem.partition("-")
    author, _, topic = rest.rpartition("-")
    if not (re.fullmatch(r"[0-9]{8}", stamp)
            and re.fullmatch(r"[\w]+(?:-[\w]+)*", author) and len(author) <= 39
            and re.fullmatch(r"[A-Za-z0-9α-ωΑ-Ω一-鿿]{1,40}", topic)
            and re.search(r"[一-鿿]", topic)):
        raise ValueError(f"请按 YYYYMMDD-署名-中文主题 命名 {stem}")
    datetime.strptime(stamp, "%Y%m%d")


def check_archive(paths):
    names = set()
    for name in paths:
        parts = name.split("/")
        if len(parts) < 2 or parts[0] not in ("notes", "obstructions", "studies", "references"):
            continue
        if parts[0] == "studies" and len(parts) > 2:
            names.add(parts[1])
        if parts[-1] != "README.md" and parts[-1].endswith(".md"):
            names.add(parts[-1][:-3])
    for stem in sorted(names):
        check_name(stem)
    for old, target in renames().items():
        if old in paths or target not in paths:
            raise ValueError(f"路径迁移未完成 {old} -> {target}")


def integrity():
    _, records = read_ledger()
    tasks = load_tasks()
    sources = list(ROOT.glob("*.md")) + list(ROOT.glob("*.py"))
    for area in AREAS:
        sources.extend(files(ROOT / area))
    paths = {p.relative_to(ROOT).as_posix() for p in sources}
    paths.update(parent.as_posix() for p in sources for parent in p.relative_to(ROOT).parents)
    check_archive(paths)
    docs = links = programs = 0
    for path in sources:
        if path.suffix == ".py":
            compile(path.read_bytes(), str(path), "exec")
            programs += 1
        if path.suffix != ".md":
            continue
        docs += 1
        text = path.read_text(encoding="utf-8")
        if len(re.findall(r"^\s*```", text, re.M)) % 2:
            raise ValueError(f"unbalanced code fence in {path}")
        for match in LINK.finditer(text):
            target = (match[2] or match[3]).strip().split("#", 1)[0]
            if not target or target.startswith(("https://", "http://")):
                continue
            full = Path(os.path.normpath(path.parent / unquote(target)))
            if not full.is_relative_to(ROOT) or full.relative_to(ROOT).as_posix() not in paths:
                raise ValueError(f"broken link: {path.relative_to(ROOT)} -> {target}")
            links += 1
    print(f"Checked {len(records)} records, {len(tasks)} public task mappings, {docs} Markdown files, "
          f"{links} local links, {programs} Python sources.", flush=True)


def run(folder, *args):
    print("Checking", folder, *args, flush=True)
    subprocess.run([sys.executable, "-E", "-S", "-B", "-X", "utf8", *args],
                   cwd=ROOT / folder, check=True, timeout=180)


def reproduce():
    run(".", "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py")
    run(".", "theory.py", "check")
    run("certificates", "-m", "unittest", "discover")
    for study in STUDIES:
        run("studies/" + study, "verify.py")
    run("tools/spectral", "check_parity_scout.py")
    run("tools/spectral", "check_halfweight_transfer.py")
    run("tools/spectral", "check_cofactor_band.py")
    run("studies/20261212-429349613-固定和的反射约束与平衡卷积", "arc_control.py")
    run("studies/20261212-429349613-粗糙集合的熵与标签互补", "replay_swaps.py")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reproduce", action="store_true", help="also run the standard-library checks")
    options = parser.parse_args()
    integrity()
    run("tools", "daily.py", "check")
    run("tools", "increment.py", "check")
    if options.reproduce:
        reproduce()
    print("Checks passed.")
