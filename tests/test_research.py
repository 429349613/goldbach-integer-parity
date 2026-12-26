"""Integration tests against a disposable, independent miniature repository."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "research.py"


class ResearchTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name) / "sample"
        self.root.mkdir()
        self.script = self.root / "research.py"
        self.script.write_bytes(SCRIPT.read_bytes())
        self.ledger = self.root / "ledger" / "records.jsonl"
        self.ledger.parent.mkdir()
        self.doc = self.root / "notes" / "筛法.md"
        self.doc.parent.mkdir()
        self.doc.write_text("# 奇偶问题\n讨论刘维尔函数及其反射。", encoding="utf-8")
        self.rows = [
            dict(id="SP-31", idea="反射 λ", status="问题", evidence="纸面",
                 reason="未控制同余误差", refs=["notes/筛法.md"], extra="unused-field"),
            dict(id="IP-14", idea="μ 的平均", status="检验", evidence="数值",
                 reason="只在有限样本使用 Type II", refs=[]),
        ]
        self.save()

    def save(self):
        text = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in self.rows)
        self.ledger.write_text(text, encoding="utf-8")

    def cli(self, *args, ok=True):
        proc = subprocess.run(
            [sys.executable, "-B", str(self.script), *args, "--json"],
            cwd=self.root.parent, capture_output=True, encoding="utf-8", timeout=15,
        )
        self.assertEqual(proc.returncode, 0 if ok else 2, proc.stderr or proc.stdout)
        value = json.loads(proc.stdout)
        if not ok:
            self.assertIn("error", value)
        return value

    def test_show_check_stats_are_read_only(self):
        self.assertEqual(self.cli("check"), {"ok": True, "records": 2, "refs": 1})
        self.assertEqual(self.cli("show", "sp-31")["reason"], self.rows[0]["reason"])
        self.cli("show", "SP-00", ok=False)
        self.assertEqual(self.cli("stats")["by_prefix"], {"SP": 1, "IP": 1})
        self.assertFalse((self.root / ".cache").exists())

    def test_next_number_is_local_read_only_and_refreshes(self):
        before = self.ledger.read_bytes()
        self.assertEqual(self.cli("next", "sp"), {"suggestion": "SP-32", "reserved": False})
        self.assertEqual(self.cli("next", "Z9")["suggestion"], "Z9-01")
        self.cli("next", "SP-31", ok=False)
        self.assertEqual(self.ledger.read_bytes(), before)
        self.rows.append(dict(self.rows[0], id="SP-102"))
        self.save()
        self.assertEqual(self.cli("next", "SP")["suggestion"], "SP-103")

    def test_aliases_order_and_scope(self):
        results = self.cli("search", "Liouville", "反射")["results"]
        self.assertEqual(results[0]["id"], "SP-31")
        self.assertEqual(results[1]["path"], "notes/筛法.md")
        self.assertEqual(results[1]["line"], 2)
        self.assertEqual(self.cli("search", "λ", "--scope", "docs")["total"], 1)
        self.assertEqual(self.cli("search", "λ", "--scope", "records")["total"], 1)
        self.assertEqual(self.cli("search", "Möbius", "Type Ⅱ")["results"][0]["id"], "IP-14")
        self.assertEqual(self.cli("search", "Λ")["total"], 0)
        self.assertEqual(self.cli("search", "sp-31")["results"][0]["id"], "SP-31")
        self.assertEqual(len(self.cli("search", "λ", "--limit", "1")["results"]), 1)
        self.cli("search", "λ", "--limit", "0", ok=False)
        self.cli("search", "  ", ok=False)

    def test_frequency_and_exception_aliases(self):
        self.rows[1]["idea"] = "所有频率的傅里叶估计与稀疏富零点"
        self.save()
        for first, second in (("全频", "例外"), ("Fourier", "孤洞"),
                              ("所有频率", "exceptional set"), ("傅立叶", "稀疏零点")):
            with self.subTest(first=first, second=second):
                hits = self.cli("search", first, second, "--scope", "records")
                self.assertEqual([hit["id"] for hit in hits["results"]], ["IP-14"])

    def test_optional_root_documents(self):
        self.assertEqual(self.cli("index")["docs"], 1)
        survey = self.root / "SURVEY.md"
        survey.write_text("# 文献\nPintz–Althöfer", encoding="utf-8")
        (self.root / "METHOD.md").write_text("有限模型校准", encoding="utf-8")
        hits = self.cli("search", "Pintz-Althöfer", "--scope", "docs")
        self.assertEqual(hits["results"][0]["path"], "SURVEY.md")
        self.assertEqual(hits["results"][0]["line"], 2)
        self.assertEqual(self.cli("search", "校准")["results"][0]["path"], "METHOD.md")
        survey.unlink()
        self.assertEqual(self.cli("search", "Pintz–Althöfer")["total"], 0)

    def test_empty_search_hint_is_text_only(self):
        self.assertEqual(self.cli("search", "missing"), {"total": 0, "results": []})
        proc = subprocess.run(
            [sys.executable, "-B", str(self.script), "search", "missing"],
            cwd=self.root.parent, capture_output=True, encoding="utf-8", timeout=15, check=True,
        )
        self.assertIn("更短的关键词", proc.stdout)
        self.assertIn("AND", proc.stdout)

    def test_content_change_addition_and_deletion(self):
        self.assertTrue(self.cli("index")["rebuilt"])
        self.assertFalse(self.cli("index")["rebuilt"])
        before = self.doc.stat()
        old = self.doc.read_text(encoding="utf-8")
        self.doc.write_text(old.replace("反射", "平移"), encoding="utf-8")
        os.utime(self.doc, ns=(before.st_atime_ns, before.st_mtime_ns))
        self.assertEqual(self.doc.stat().st_size, before.st_size)
        self.assertEqual(self.cli("search", "平移")["total"], 1)
        new = self.root / "studies" / "demo" / "REPORT.md"
        new.parent.mkdir(parents=True)
        new.write_text("new material", encoding="utf-8")
        self.assertEqual(self.cli("search", "material")["total"], 1)
        new.unlink()
        self.assertEqual(self.cli("search", "material")["total"], 0)
        self.rows[1]["idea"] = "换位构造"
        self.save()
        self.assertEqual(self.cli("search", "换位")["results"][0]["id"], "IP-14")
        self.rows.pop()
        self.save()
        self.assertEqual(self.cli("search", "换位")["total"], 0)

    def test_corrupted_cache_and_allowlist(self):
        (self.root / "outside.md").write_text("not-indexed", encoding="utf-8")
        (self.doc.parent / ".omitted.md").write_text("not-indexed", encoding="utf-8")
        (self.doc.parent / "data.json").write_text("not-indexed", encoding="utf-8")
        self.assertEqual(self.cli("search", "not-indexed")["total"], 0)
        cache, = (self.root / ".cache").iterdir()
        self.assertNotIn(b"unused-field", cache.read_bytes())
        cache.write_bytes(b"broken\n{}")
        self.assertTrue(self.cli("index")["rebuilt"])
        self.assertFalse(self.cli("index")["rebuilt"])
        self.assertTrue(self.cli("index", "--rebuild")["rebuilt"])
        self.assertEqual(list(cache.parent.iterdir()), [cache])

    def test_invalid_ledger_never_reuses_an_index(self):
        self.cli("index")
        self.rows.append(self.rows[0])
        self.save()
        self.cli("search", "λ", ok=False)
        self.rows.pop()
        for field, value in (("id", "AB-1"), ("idea", " "), ("reason", 1),
                             ("evidence", None), ("status", []), ("refs", "notes/筛法.md")):
            with self.subTest(field=field):
                previous = self.rows[0][field]
                self.rows[0][field] = value
                self.save()
                self.cli("check", ok=False)
                self.rows[0][field] = previous
        self.ledger.write_bytes(b"{")
        self.cli("check", ok=False)

    def test_bad_paths(self):
        self.cli("index")
        outside = self.root.parent / "other.md"
        outside.write_text("outside", encoding="utf-8")
        for ref in ("notes/missing.md", "../other.md", str(outside), "notes",
                    outside.as_posix(), "..\\other.md", "notes/../research.py", ".cache/research-v1.idx"):
            with self.subTest(ref=ref):
                self.rows[0]["refs"] = [ref]
                self.save()
                self.cli("index", ok=False)

    def test_links_cannot_escape(self):
        outside = self.root.parent / "other"
        outside.mkdir()
        (outside / "sample.md").write_text("external-doc", encoding="utf-8")
        try:
            (self.doc.parent / "link").symlink_to(outside, target_is_directory=True)
        except (OSError, NotImplementedError):
            self.skipTest("Directory symlinks unavailable")
        location = self.root / ".cache"
        location.symlink_to(outside, target_is_directory=True)
        self.cli("index", ok=False)
        self.assertEqual([p.name for p in outside.iterdir()], ["sample.md"])
        location.unlink()
        (self.root / "SURVEY.md").symlink_to(outside / "sample.md")
        self.assertEqual(self.cli("search", "external-doc")["total"], 0)
        self.rows[0]["refs"] = ["notes/link/sample.md"]
        self.save()
        self.cli("check", ok=False)

    def test_archive_isolation_scopes_and_tier_ranking(self):
        study = self.root / "studies" / "demo" / "README.md"
        study.parent.mkdir(parents=True)
        study.write_text("# 成果\n测试唯一词 alphaomega。", encoding="utf-8")
        idea = self.root / "notes" / "ideas" / "20261225-alice-活跃设想.md"
        idea.parent.mkdir(parents=True)
        idea.write_text("# 脑洞\n测试唯一词 alphaomega。", encoding="utf-8")
        archived = self.root / "notes" / "ideas" / "archive" / "20261225-alice-归档设想.md"
        archived.parent.mkdir(parents=True)
        archived.write_text("# 归档\n测试唯一词 alphaomega 以及 archiveonly。", encoding="utf-8")

        hits = self.cli("search", "alphaomega", "--scope", "docs")
        self.assertEqual([r["path"] for r in hits["results"]], [
            "studies/demo/README.md",
            "notes/ideas/20261225-alice-活跃设想.md",
        ])
        self.assertEqual(self.cli("search", "archiveonly")["total"], 0)
        with_arch = self.cli("search", "archiveonly", "--include-archive")
        self.assertEqual([r["path"] for r in with_arch["results"]], [
            "notes/ideas/archive/20261225-alice-归档设想.md",
        ])
        self.assertEqual(
            [r["path"] for r in self.cli("search", "alphaomega", "--scope", "studies")["results"]],
            ["studies/demo/README.md"],
        )
        self.assertEqual(
            [r["path"] for r in self.cli("search", "alphaomega", "--scope", "ideas")["results"]],
            ["notes/ideas/20261225-alice-活跃设想.md"],
        )

    def test_errata_cross_links_in_show_and_search(self):
        self.rows.append(dict(
            id="IP-37", idea="SP-31 勘误", status="障碍", evidence="复算",
            reason="修正 SP-31 的误差条件", refs=[],
        ))
        self.save()
        shown = self.cli("show", "SP-31")
        self.assertEqual(shown["related_obstructions"], ["IP-37"])
        hits = self.cli("search", "刘维尔", "--scope", "docs")["results"]
        self.assertEqual(hits[0]["ledger_ids"], ["SP-31"])
        self.assertEqual(hits[0]["related_obstructions"], ["IP-37"])


if __name__ == "__main__":
    unittest.main()
