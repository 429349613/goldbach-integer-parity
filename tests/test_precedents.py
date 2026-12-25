"""Offline checks. No user snapshots, network or generated indices required."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import precedents as search


class Precedents(unittest.TestCase):
    def test_cross_language_and_buckets(self):
        rows = [
            ("讨论", "a", "A question", "Negative-part mass. Dropping the positive terms loses too much."),
            ("讨论", "b", "Other", "Nothing here"),
            ("反例", "c", "一个反例", "全部舍弃正项后再估计异号总量。"),
        ]
        data = search.rank("把正项扔掉以后负贡献还有多大", rows, 1)
        self.assertEqual(data["coverage"], {"讨论": 2, "反例": 1})
        self.assertEqual(data["results"]["讨论"][0]["source"], "a")
        self.assertEqual(data["results"]["反例"][0]["source"], "c")

    def test_formulae_and_open_terms(self):
        terms = search.features("N − p 及 p + aq = N 的 xyzeta，Λ 或 λ")
        for key in ("n-p", "p+aq=n", "xyzeta", "冯·曼戈尔特", "刘维尔"):
            self.assertIn(key, terms)
        self.assertNotIn("λ", terms["冯·曼戈尔特"])
        self.assertTrue(search.rank("xyzeta", [("文献", "a", "test", "XyZeta")], 1)["results"]["文献"])
        with self.assertRaises(ValueError):
            search.rank("", [], 1)

    def test_snapshot_is_optional_and_filtered(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            with patch.object(search.intake, "HOME", root):
                self.assertEqual(search.public_snapshots(), [])
                (root / "2026-12-24").mkdir()
                bases = search.public_snapshots()
                urls = ["https://arxiv.org/pdf/1234.56789#page=3", "https://arxiv.org.example/paper"]
                with patch.object(search.intake, "papers", return_value=[("T", url, "body") for url in urls]) as pdf:
                    self.assertEqual(list(search.snapshot_rows([], [])), [])
                    pdf.assert_not_called()
                    self.assertEqual([row[1] for row in search.snapshot_rows(bases, [])], urls[:1])

    def test_keep_best_reply_and_group_before_limit(self):
        rows = [("讨论", "a", "同题", "带号反射"),
                ("讨论", "a#1", "同题", "反射的带号双侧四次矩"),
                ("讨论", "b", "另一题", "反射双侧四次矩"),
                ("原文", "p#page=1", "一篇", "反射双侧"),
                ("原文", "p#page=3", "一篇", "双侧反射四次矩")]
        result = search.rank("反射 带号 双侧 四次矩", rows, 2)["results"]
        self.assertEqual([r["source"] for r in result["讨论"]], ["a#1", "b"])
        self.assertEqual(result["讨论"][0]["also"], ["a"])
        self.assertEqual([r["source"] for r in result["原文"]], ["p#page=3"])

    def test_distinguish_numerical_scope(self):
        for query, real, unrelated in [("5/8", r"\frac{5}{8}", "15/8"), ("1+1", "1 + 1", "1+1.9"),
                                       ("SV-57", "SV-57", "SV-570"), ("#8014", "#8014", "#80140")]:
            rows = [("文献", "a", "title", real), ("文献", "b", "title", unrelated)]
            self.assertEqual([r["source"] for r in search.rank(query, rows, 2)["results"]["文献"]], ["a"])

    def test_newest_version_of_same_url_but_keep_other_dates(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            new, old = root / "2026-12-24", root / "2026-12-20"
            new.mkdir()
            old.mkdir()
            (new / "hexagon.json").write_text(json.dumps({"entries": [
                ["/2612.01234v2", "Latest"], ["/2612.01234v1", "Edited title"]]}))
            (old / "hexagon.json").write_text(json.dumps({"entries": [
                ["/2612.01234v1", "Superseded title"], ["/2612.99999v1", "Other"]]}))
            extra = new / "reflection-search"
            extra.mkdir()
            (extra / "Z9876.meta.json").write_text("NOT A CATALOGUE")
            (extra / "a0.json").write_text('{"results":[["arXiv:2411.12345","First"]]}')
            (new / "arxiv.json").write_text('{"entries":[["http://arxiv.org/abs/2411.12345","Same"]]}')
            warnings = []
            with patch.object(search.intake, "HOME", root):
                rows = list(search.snapshot_rows(search.public_snapshots(), warnings))
            self.assertEqual(warnings, [])
            self.assertEqual([r[2] for r in rows], ["Same", "Latest", "Edited title", "Other"])
            (old / "arxiv.json").write_text("invalid")
            warnings = []
            list(search.snapshot_rows([old], warnings))
            self.assertTrue(warnings)

    def test_project_cli_and_revision_links(self):
        raw = subprocess.check_output([sys.executable, "-I", "-B", str(ROOT / "research.py"), "prior",
                                       "2612.04274v2", "--repo-only", "--json"])
        result = json.loads(raw)
        self.assertFalse(result["snapshots"])
        self.assertNotIn("讨论", result["coverage"])
        entry = result["results"]["增量"][0]
        self.assertEqual(entry["source"], "hexagon:2612.04274@v2")
        self.assertEqual(entry["previous"], "hexagon:2612.04274@v1")
        self.assertIn("zenodo:25596036@record", entry["aliases"])

    def test_archived_query_regressions(self):
        _, records = search.research.read_ledger()
        def lookup(question):
            return search.lookup(question, records, 3, repo_only=True)["results"]
        def values(results, kind):
            return [r["source"] for r in results[kind]]
        results = lookup("N−p 最小素因子在六次根到四次根这段，只筛余因子能保住 5/8 吗")
        self.assertIn("forum:8014@20685130", values(results, "增量"))
        results = lookup("短除数计数换成对数占比，用互补除数恢复素数指示能破奇偶吗")
        self.assertIn("SV-57", values(results, "总账"))
        results = lookup("短区间里能找到一个素数，就能把区间里几乎所有偶数都能写成两个素数之和的指数也往下降吗？")
        self.assertTrue(any("SV-28" in s["records"] for s in results["笔记"]))

    def test_buckets_separate_studies_notes_and_ideas(self):
        _, records = search.research.read_ledger()
        res = search.lookup("六标记 陈氏 2H 素数对", records, 3, repo_only=True)
        self.assertIn("成果", res["results"])
        self.assertTrue(any("20261225-nap-六标记陈氏上筛与超2H里程碑" in r["source"] for r in res["results"]["成果"]))
        self.assertTrue(all(not r["source"].startswith("notes/ideas/") for r in res["results"].get("笔记", [])))
        self.assertTrue(all(not r["source"].startswith("notes/ideas/archive/") for r in res["results"].get("脑洞", [])))
        with_arch = search.lookup("斯科罗霍德 哈里森 莱曼 排队", records, 3, repo_only=True, include_archive=True)
        self.assertTrue(any(r["source"].startswith("notes/ideas/archive/") for r in with_arch["results"].get("脑洞", [])))

    def test_missing_local_snapshot_emits_single_concise_warning(self):
        _, records = search.research.read_ledger()
        with patch.object(search, "public_snapshots", return_value=[]):
            res = search.lookup("半程除数", records, 2, repo_only=False)
        self.assertEqual(res["warnings"], ["仅查主仓；未检测到可选本机快照"])


if __name__ == "__main__":
    unittest.main()
