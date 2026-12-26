"""查新工具的独立离线样本。"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "daily.py"
DAY = "2026-12-24"
KEY = "arxiv:2612.00001@v1"
ALIAS = "zenodo:123@record"
GAP = "g-test"


class DailyTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.script = self.root / "tools" / "daily.py"
        self.script.parent.mkdir()
        self.script.write_bytes(SCRIPT.read_bytes())
        rules = SCRIPT.with_name("archive_rules.py")
        (self.script.parent / rules.name).write_bytes(rules.read_bytes())
        self.folder = self.root / "references" / "updates"
        self.folder.mkdir(parents=True)
        (self.folder.parent / "test.md").write_text("测试", encoding="utf-8")
        gaps = self.root / "notes" / "ideas"
        gaps.mkdir(parents=True)
        (gaps / "g-test.md").write_text("test", encoding="utf-8")
        self.row = dict(date=DAY, who="reader", id=KEY, url="https://arxiv.org/abs/2612.00001v1",
                        aliases={ALIAS: "https://zenodo.org/records/123"}, title="测试文献", authors="示例",
                        published=None, depth="abstract", card="references/test.md", scope="均值",
                        delta="只给均值", impact={GAP: "逐点仍缺"}, event="entry", previous=None)

    def cli(self, *args, ok=True, data=None):
        result = subprocess.run([sys.executable, "-I", "-B", str(self.script), *args],
                                input=data, capture_output=True, timeout=15, encoding="utf-8")
        self.assertEqual(result.returncode, 0 if ok else 2, result.stderr + result.stdout)
        return result.stdout if ok else result.stderr

    def add(self, ok=True, **updates):
        return self.cli("add", "-", data=json.dumps(self.row | updates, ensure_ascii=False), ok=ok)

    def test_replay_and_conflicts(self):
        path = self.root / self.add().strip()
        before = path.read_bytes()
        self.assertIn("跳过", self.add())
        self.assertIn("冲突", self.add(False, delta="覆盖"))
        self.add(False, date="2026-12-25")
        self.add(False, id=ALIAS, aliases={}, url=self.row["aliases"][ALIAS])
        self.assertEqual(path.read_bytes(), before)
        self.assertIn("回执 0", self.cli("check"))
        self.assertIn("无回执", self.cli("list", "--date", DAY))
        self.assertEqual(self.cli("list", "--since", "2026-12-25"), "")

    def test_github_login_for_cards_and_receipts(self):
        self.add(who="A-1" + "b" * 36)
        self.cli("receipt", DAY, "z", "desk", "none", "测试")
        for name in ["a" * 40, "李", "a.b", "a_b", "a--b", "a-", "-a", "Ａ"]:
            with self.subTest(name=name):
                self.assertIn("GitHub", self.add(False, who=name))
        self.cli("receipt", DAY, "a.b", "desk", "none", "测试", ok=False)

    def link_directory(self, link, target):
        if sys.platform == "win32":
            # Junctions do not need the Windows developer-mode symlink privilege.
            import _winapi
            _winapi.CreateJunction(str(target), str(link))
            self.addCleanup(link.rmdir)
        else:
            link.symlink_to(target, target_is_directory=True)
            self.addCleanup(link.unlink)

    def test_redirected_ancestor_is_rejected_before_reading(self):
        notes = self.root / "notes"
        other = self.root / "other"
        notes.rename(other)
        self.link_directory(notes, other)
        self.assertIn("链接", self.cli("check", ok=False))

    def test_redirected_date_is_rejected_before_writing(self):
        other = self.root / "other"
        other.mkdir()
        self.link_directory(self.folder / DAY, other)
        self.assertIn("链接", self.add(False))
        self.assertFalse(list(other.iterdir()))

    def test_receipts(self):
        self.add()
        args = ("receipt", DAY, "peer", "zenodo", "found", "近两日反射", ALIAS)
        self.cli(*args)
        self.assertIn("跳过", self.cli(*args))
        self.cli("receipt", DAY, "peer", "forum", "none", "关键词")
        self.cli("receipt", DAY, "peer", "desk", "unavailable", "超时")
        self.assertIn("回执 3", self.cli("check"))
        data = self.cli("list", "--who", "peer")
        for token in ("范围内无更新", "来源不可用", "无回执", ALIAS, GAP):
            self.assertIn(token, data)
        data = self.cli("list", "--gap", GAP, "--site", "zenodo")
        self.assertIn("逐点仍缺", data)
        self.assertIn("有发现", data)
        self.assertNotIn("超时", data)
        for outcome, hits in [("found", []), ("found", [KEY]), ("none", [ALIAS]), ("found", [ALIAS, ALIAS])]:
            self.cli("receipt", DAY, "peer", "zenodo", outcome, "检索", *hits, ok=False)
        self.cli("receipt", "2026-12-23", "peer", "arxiv", "found", "检索", KEY, ok=False)

    def test_one_off_receipt_cannot_claim_a_scan_window(self):
        query = "[window 0123456789abcdef 2026-12-24..2026-12-24] example"
        self.cli("receipt", DAY, "reader", "desk", "none", query, ok=False)
        draft = dict(date=DAY, who="reader", site="desk", outcome="none", query=query, hits=[])
        self.cli("add", "-", data=json.dumps(draft), ok=False)
        self.assertFalse(list(self.folder.iterdir()))

    def test_versions_and_withdrawal(self):
        self.add()
        version = dict(id="arxiv:2612.00001@v2", aliases={}, url="https://arxiv.org/pdf/2612.00001v2",
                       event="revision", previous=ALIAS)
        self.add(False, **(version | {"previous": "missing"}))
        self.add(False, **(version | {"previous": version["id"]}))
        self.add(False, **(version | {"id":"arxiv:2612.00002@v2",
                                      "url":"https://arxiv.org/pdf/2612.00002v2"}))
        self.add(**version)
        self.add(id="arxiv:2612.00001@withdrawn-2026-12-24", aliases={}, url="https://arxiv.org/abs/2612.00001",
                 event="withdrawal", previous=version["id"])
        self.assertIn("withdrawal", self.cli("list", "--gap", GAP))
        self.assertIn("来源版本 3", self.cli("check"))

    def test_invalid_data(self):
        for changes in [dict(date="2026-02-30"), dict(published="2026-12-25"), dict(impact={"g-x": "错"}),
                        dict(card="references/../references/test.md"), dict(card="references/missing.md"),
                        dict(url="https://hexagonmath.org/2612.00001v1"), dict(url=self.row["url"] + "?key=abc"),
                        dict(id="../x"), dict(depth=""), dict(extra="无关")]:
            self.add(False, **changes)
        self.cli("add", "-", data='{"id":"a","id":"b"}', ok=False)
        self.cli("list", "--gap", "g-missing", ok=False)
        self.assertFalse(list(self.folder.iterdir()))
        path = self.root / self.add().strip()
        path.rename(path.with_name("wrong.json"))
        self.cli("check", ok=False)

    def test_site_keys_do_not_collide(self):
        self.add()
        for key, url in [
            ("hexagon:2612.00001@v1", "https://hexagonmath.org/pdf/2612.00001v1"),
            ("desk:l-test@2026-12-24", "https://www.goldbach.tech/api/v1/tasks/L-test"),
            ("forum:42@2026-12-24", "https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/42"),
            ("github:group/repo@abcdef1", "https://github.com/group/repo/commit/abcdef1"),
        ]:
            self.add(id=key, url=url, aliases={})
        self.assertIn("来源版本 5", self.cli("check"))

    def test_rejects_todo_placeholders_and_accepts_bom(self):
        for bad in [
            dict(title="TODO: 原文标题"),
            dict(authors="TBD"),
            dict(scope="待填假设"),
            dict(delta="占位说明"),
            dict(impact={GAP: "TODO: 补全影响"}),
        ]:
            with self.subTest(bad=bad):
                self.assertIn("占位符", self.add(False, **bad))
        ledger = self.root / "ledger" / "records.jsonl"
        ledger.parent.mkdir(parents=True, exist_ok=True)
        ledger.write_text("\ufeff" + json.dumps({"id": "SV-99"}) + "\n", encoding="utf-8")
        idea_bom = self.root / "notes" / "ideas" / "20261224-alice-含BOM脑洞.md"
        idea_bom.write_text("\ufeff# 含BOM\n\n关联编号 `g-bom-ok`\n", encoding="utf-8")
        self.add(impact={"SV-99": "经 BOM 账本核对", "g-bom-ok": "经 BOM 脑洞核对"})
        self.assertIn("来源版本 1", self.cli("check"))

    def test_add_accepts_external_draft_file(self):
        with tempfile.TemporaryDirectory() as external_dir:
            draft = Path(external_dir) / "draft.json"
            draft.write_text(json.dumps(self.row, ensure_ascii=False) + "\n", encoding="utf-8")
            out = self.cli("add", str(draft))
            self.assertIn("references/updates/", out)
            self.assertIn("来源版本 1", self.cli("check"))

    def test_add_rejects_repo_link_to_external_draft(self):
        external = tempfile.TemporaryDirectory()
        self.addCleanup(external.cleanup)
        draft = Path(external.name) / "draft.json"
        draft.write_text(json.dumps(self.row), encoding="utf-8")
        linked_dir = self.root / "outbound"
        self.link_directory(linked_dir, draft.parent)
        self.assertIn("链接", self.cli("add", str(linked_dir / draft.name), ok=False))
        self.assertFalse(list(self.folder.iterdir()))

    def test_add_rejects_redirected_draft_inside_repo_and_handles_resolved_root(self):
        other = self.root / "other"
        other.mkdir()
        draft = other / "draft.json"
        draft.write_text(json.dumps(self.row, ensure_ascii=False) + "\n", encoding="utf-8")
        linked_dir = self.root / "linked"
        self.link_directory(linked_dir, other)
        self.assertIn("链接", self.cli("add", str(linked_dir / "draft.json"), ok=False))
        sys.path.insert(0, str(SCRIPT.parent))
        from archive_rules import ordinary_path
        self.assertTrue(ordinary_path(self.root / "notes" / "ideas" / "g-test.md", self.root.resolve()))
        self.assertFalse(ordinary_path(linked_dir / "draft.json", self.root.resolve()))


if __name__ == "__main__":
    unittest.main()
