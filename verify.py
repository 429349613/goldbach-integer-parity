"""Portable, offline integrity and reproduction checks for this research collection."""
from __future__ import annotations

import argparse
from datetime import datetime
from pathlib import Path
import re
import subprocess
import sys

if sys.flags.isolated or getattr(sys.flags, "safe_path", False):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from research import ROOT, is_link, read_ledger, renames
from desk import load_tasks
from tools.archive_rules import valid_login

SKILL = ".agents/skills/integer-goldbach-parity"
AREAS = ("notes", "obstructions", "references", "studies", "certificates", "tools", "tests",
         "ledger", "lean", SKILL)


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
            and valid_login(author)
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
    docs = programs = 0
    for path in sources:
        if path.suffix == ".py":
            compile(path.read_bytes(), str(path), "exec")
            programs += 1
        if path.suffix != ".md":
            continue
        docs += 1
    print(f"Checked {len(records)} records, {len(tasks)} public task mappings, {docs} Markdown files, "
          f"{programs} Python sources.", flush=True)
    run(".", SKILL + "/scripts/check_links.py", ".")


def run(folder, *args):
    print("Checking", folder, *args, flush=True)
    subprocess.run([sys.executable, "-E", "-S", "-B", "-X", "utf8", *args],
                   cwd=ROOT / folder, check=True, timeout=180)


def discovered_checks(root):
    """Only designated, argument-free checks in the public research tree."""
    for pattern in ("studies/*/verify.py", "tools/spectral/check_*.py"):
        for script in sorted(root.glob(pattern)):
            if script.parent.name.startswith("."):
                continue
            if is_link(script.parent) or is_link(script) or not script.is_file():
                raise ValueError(f"not an ordinary check: {script}")
            yield script.parent.relative_to(root).as_posix(), script.name


def reproduce():
    run(".", "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py")
    run(".", "theory.py", "check")
    run("certificates", "-m", "unittest", "discover")
    for folder, script in discovered_checks(ROOT):
        run(folder, script)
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
