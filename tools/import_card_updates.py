"""Extract candidate references/updates JSON drafts from any references/*.md card."""
from __future__ import annotations

import argparse
from datetime import date
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if __package__:
    from . import daily
    from .archive_rules import ordinary_path, valid_login
else:
    sys.path.insert(0, str(ROOT / "tools"))
    import daily
    from archive_rules import ordinary_path, valid_login

PATTERNS = (
    ("arxiv", re.compile(r"\barXiv:(\d{4}\.\d{4,5})v(\d+)\b", re.I),
     lambda m: (f"arxiv:{m.group(1)}@v{m.group(2)}", f"https://arxiv.org/abs/{m.group(1)}v{m.group(2)}")),
    ("arxiv", re.compile(r"https?://arxiv\.org/(?:abs|pdf)/(\d{4}\.\d{4,5})v(\d+)(?:\.pdf)?"),
     lambda m: (f"arxiv:{m.group(1)}@v{m.group(2)}", f"https://arxiv.org/abs/{m.group(1)}v{m.group(2)}")),
    ("hexagon", re.compile(r"\bhexagon:(\d{4}\.\d{4,5})v(\d+)\b", re.I),
     lambda m: (f"hexagon:{m.group(1)}@v{m.group(2)}", f"https://hexagonmath.org/{m.group(1)}v{m.group(2)}")),
    ("hexagon", re.compile(r"https?://hexagonmath\.org/(?:abs/|pdf/)?(\d{4}\.\d{4,5})v(\d+)"),
     lambda m: (f"hexagon:{m.group(1)}@v{m.group(2)}", f"https://hexagonmath.org/{m.group(1)}v{m.group(2)}")),
    ("zenodo", re.compile(r"\bzenodo:(\d+)\b", re.I),
     lambda m: (f"zenodo:{m.group(1)}@record", f"https://zenodo.org/records/{m.group(1)}")),
    ("zenodo", re.compile(r"https?://zenodo\.org/records/(\d+)"),
     lambda m: (f"zenodo:{m.group(1)}@record", f"https://zenodo.org/records/{m.group(1)}")),
    ("forum", re.compile(r"https?://github\.com/CGandGameEngineLearner/goldbach-proofs/discussions/(\d+)#discussioncomment-(\d+)"),
     lambda m: (f"forum:{m.group(1)}@{m.group(2)}", m.group(0))),
)


def extract_keys(text: str):
    found = {}
    for _, pat, builder in PATTERNS:
        for m in pat.finditer(text):
            key, url = builder(m)
            found.setdefault(key, url)
    return found


def drafts_for_card(card_path: Path, who: str, day_str: str):
    if not ordinary_path(card_path) or not card_path.is_file():
        raise ValueError(f"文献卡不存在或含链接：{card_path}")
    resolved = card_path.resolve()
    if not resolved.is_relative_to(ROOT / "references"):
        raise ValueError("仅支持从 references/ 目录下的文献卡提取")
    if not valid_login(who):
        raise ValueError(f"署名须为合法 GitHub 登录名：{who!r}")
    date.fromisoformat(day_str)

    rel_card = resolved.relative_to(ROOT).as_posix()
    text = resolved.read_text(encoding="utf-8-sig")
    candidates = extract_keys(text)
    _, _, existing, _ = daily.load()

    skipped = []
    drafts = []
    for key, url in sorted(candidates.items()):
        if key in existing:
            skipped.append(key)
            continue
        drafts.append({
            "date": day_str,
            "who": who,
            "id": key,
            "url": url,
            "aliases": {},
            "title": "TODO: 原文标题",
            "authors": "TODO: 原作者",
            "published": None,
            "depth": "statement",
            "card": rel_card,
            "scope": "TODO: 假设、量词与核查边界",
            "delta": "TODO: 与既有输入的差异或失效位置",
            "impact": {"general": "TODO: 复用接口或排除范围"},
            "event": "entry",
            "previous": None,
        })
    return drafts, skipped


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("card", help="references/ 下的 Markdown 文献卡路径")
    parser.add_argument("--who", default="429349613", help="录入者 GitHub 登录名")
    parser.add_argument("--date", default=date.today().isoformat(), help="收录日期 YYYY-MM-DD")
    parser.add_argument("--json", action="store_true", help="输出待补全 JSON 数组")
    args = parser.parse_args()

    try:
        card = Path(args.card)
        if not card.is_absolute():
            card = ROOT / card
        drafts, skipped = drafts_for_card(card, args.who, args.date)
        if args.json:
            print(json.dumps({"drafts": drafts, "skipped": skipped}, ensure_ascii=False, indent=2))
        else:
            print(f"扫描完成：新增待录入 {len(drafts)} 条，已收录跳过 {len(skipped)} 条。")
            if skipped:
                print("已跳过：", ", ".join(skipped))
            for row in drafts:
                print("\n--- 草稿（补全 TODO 后传给 python -I -B tools/daily.py add -）---")
                print(json.dumps(row, ensure_ascii=False, indent=2))
    except (OSError, ValueError) as exc:
        print(f"提取失败：{exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    sys.exit(main())
