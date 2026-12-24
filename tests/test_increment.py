"""Offline regression tests for independent per-source coverage, gaps and dedup."""
import importlib.util
import json
from datetime import date
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("increment", ROOT / "tools/increment.py")
inc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inc)


class Windows(unittest.TestCase):
    def setUp(self):
        self.cfg = dict(start="2025-01-02", overlap_days=2,
                        sources={"arxiv": "test", "desk": "test2"})

    def row(self, site, outcome, start, end):
        sig = inc.fingerprint(self.cfg, site)
        return dict(site=site, outcome=outcome, date="2025-02-01",
                    query=f"[window {sig} 2025-01-{start:02}..2025-01-{end:02}] example")

    def test_partial_failure_revisit_and_late_pages(self):
        rows = [self.row("arxiv","none",2,7), self.row("arxiv","unavailable",6,8),
                self.row("arxiv","found",8,11), self.row("desk","found",2,4),
                {"site": "desk", "query": "one item", "outcome": "none"}]
        out = inc.cursors(rows, self.cfg)
        self.assertEqual(out["arxiv"], date(2025,1,7))
        self.assertEqual(inc.start_for(self.cfg, out["arxiv"]), date(2025,1,6))
        self.assertEqual(out["desk"], date(2025,1,4))
        rows.append(self.row("arxiv","none",6,9))
        self.assertEqual(inc.cursors(rows, self.cfg)["arxiv"], date(2025,1,11))
        self.cfg["sources"]["arxiv"] += " changed"
        out = inc.cursors(rows, self.cfg)
        self.assertIsNone(out["arxiv"])
        self.assertEqual(out["desk"], date(2025,1,4))

    def test_no_partial_or_inverted_windows(self):
        future = self.row("desk","found",2,5) | {"date":"9999-12-31"}
        for bad in (future, self.row("arxiv","none",7,2), {"query":"[window incomplete"}):
            with self.assertRaises(ValueError):
                inc.cursors([bad], self.cfg)

    def test_alias_revision_and_legacy(self):
        paper = dict(id="hexagon:2612.00001@v2", card="test")
        records = {paper["id"]:paper, "zenodo:123@record":paper}
        keys = ["zenodo:123@record", "zenodo:123@record", "hexagon:2612.00001@v3",
                "arxiv:2501.00001@v2", "arxiv:2501.00002@v1"]
        out = list(inc.compare(keys, records, {keys[-2]:"ref"}))
        self.assertEqual([x[0] for x in out], ["已收录","版本有别，核差异","旧卡提及，先复核","待核新来源"])

    def test_legacy_urls_and_unversioned_task_hints(self):
        forum = "https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/"
        urls = [
            "https://arxiv.org/pdf/math/0101234v2.pdf#page=1",
            "https://hexagonmath.org/abs/2612.1234v1",
            "https://hexagonmath.org/pdf/2612.12345v10#page=2",
            "https://zenodo.org/records/123/files/test.pdf",
            "https://www.goldbach.tech/api/v1/tasks/L-Test",
            forum + "42", forum + "43#discussioncomment-123",
            "https://github.com/Some-Owner/Repo/blob/ABCDEF1/proof.lean",
            "https://github.com/group/repo/tree/" + "b" * 40,
            # Unrelated forum, spoofed host, malformed version and branch names.
            "https://github.com/other/repo/discussions/42#discussioncomment-456",
            "https://fake.goldbach.tech/api/v1/tasks/L-not-real",
            "https://nothexagonmath.org/2612.0001v2",
            "https://hexagonmath.org/2612.1234v1draft",
            "https://github.com/group/repo/commit/" + "b" * 41,
            "https://github.com/group/repo/tree/abcdef1-fix",
            "https://github.com/group/repo/blob/abcdef/test",
        ]
        with tempfile.TemporaryDirectory() as name, patch.object(inc, "ROOT", Path(name)):
            card = Path(name) / "references/20261224-reader-test.md"
            card.parent.mkdir()
            card.write_text("\n".join(urls), encoding="utf-8")
            old = inc.old_sources()
        self.assertEqual(set(old), {"arxiv:math/0101234@v2", "hexagon:2612.1234@v1",
                                   "hexagon:2612.12345@v10", "zenodo:123@record", "desk:l-test",
                                   "forum:42", "forum:43@123", "github:some-owner/repo@abcdef1",
                                   "github:group/repo@" + "b" * 40})
        keys = ["desk:l-test@2026-12-24", "forum:42@2026-12-24", "forum:42@456",
                "forum:43@123", "forum:43@124", "github:some-owner/repo@abcdef1",
                "github:some-owner/repo@abcdef1" + "a" * 33, "github:group/repo@bbbbbbb"]
        self.assertEqual([row[0] for row in inc.compare(keys, {}, old)], [
            "旧卡提及，版本待核", "旧卡提及，版本待核", "版本有别，核差异",
            "旧卡提及，先复核", "版本有别，核差异", "旧卡提及，先复核",
            "短提交号匹配，核对完整提交号", "短提交号匹配，核对完整提交号"])

    def test_github_prefix_is_never_an_exact_match(self):
        old = {"github:org/repo@abcdef1" + c * 33: c for c in ("0", "1")}
        keys = ["github:org/repo@abcdef1", "github:org/other@abcdef1", "github:org/repo@abcdef2"]
        result = list(inc.compare(keys, {}, old))
        self.assertEqual([row[0] for row in result],
                         ["短提交号匹配，核对完整提交号", "待核新来源", "版本有别，核差异"])

    def test_real_receipt_roundtrip(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            updates = root / "references/updates"
            updates.mkdir(parents=True)
            (root / "notes/ideas").mkdir(parents=True)
            (root / "notes/ideas/g-test.md").write_text("test", encoding="utf-8")
            w = self.cfg | {"sources": {key:key for key in inc.daily.HOSTS}}
            (root / "references/watch.json").write_text(json.dumps(w),encoding="utf-8")
            args = ["increment.py","record","arxiv","none","--who","alice","--start",
                    "2025-01-02","--through","2025-01-10","--query","full scan"]
            with patch.object(inc,"ROOT",root), patch.object(inc.daily,"ROOT",root), \
                 patch.object(inc.daily,"UPDATES",updates), patch.object(inc,"today",return_value=date(2025,2,1)), \
                 patch("sys.argv",args), patch.object(Path, "resolve", side_effect=AssertionError(
                     "Windows 8.3 path spelling can change on resolve")):
                (root / "references/test.md").write_text("test", encoding="utf-8")
                self.assertEqual(inc.old_sources(), {})
                inc.main()
                inc.main()
                self.assertEqual(len(list(updates.rglob("*.json"))),1)
                args[7] = "2025-01-13"
                args[9] = "2025-01-17"
                with self.assertRaises(ValueError):
                    inc.main()
                args[3] = "unavailable"
                inc.main()
                _,rows,_,_ = inc.daily.load()
                self.assertEqual(inc.cursors(rows,w)["arxiv"], date(2025,1,10))


if __name__ == "__main__":
    unittest.main()
