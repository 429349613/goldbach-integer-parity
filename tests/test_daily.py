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
        self.folder = self.root / "references" / "updates"
        self.folder.mkdir(parents=True)
        (self.folder.parent / "test.md").write_text("测试", encoding="utf-8")
        gaps = self.root / "team" / "gaps"
        gaps.mkdir(parents=True)
        (gaps / "g-test.json").write_text(json.dumps({"id": GAP}), encoding="utf-8")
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


if __name__ == "__main__":
    unittest.main()
