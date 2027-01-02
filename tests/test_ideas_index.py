"""Unit tests for tools/ideas_index.py metadata, g-id integrity, path safety, and README sync."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import archive_rules, ideas_index


class IdeasIndexTests(unittest.TestCase):
    def test_archived_report_reserves_only_explicit_ids(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            archive = root / "notes" / "ideas" / "archive"
            archive.mkdir(parents=True)
            report = archive / "20261225-alice-汇总.md"
            readme = archive.parent / "README.md"
            readme.write_text("<!-- AUTO-INDEX:START -->\n<!-- AUTO-INDEX:END -->\n", encoding="utf-8")
            row = '| <a id="g-old"></a>`g-old` | `20261224-alice-原稿.md` |\n'
            with patch.multiple(ideas_index, ROOT=root, IDEAS_DIR=archive.parent,
                                ARCHIVE_DIR=archive, README_PATH=readme):
                report.write_text("正文引用 `g-old`\n" + row, encoding="utf-8")
                self.assertEqual(ideas_index.build_readme(), (0, 1))
                ideas_index.validate()
                report.write_text(row + row, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "重复关联编号"):
                    ideas_index.validate()
                report.write_text(row.replace('id="g-old"', 'id="g-other"'), encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "退役编号"):
                    ideas_index.validate()
                report.write_text("正文引用 `g-old`\n~~~\n" + row + "~~~\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "悬空"):
                    ideas_index.validate()

    def test_live_repository_passes(self):
        active, archived = ideas_index.validate()
        self.assertGreater(len(active), 0)
        self.assertGreater(len(archived), 0)

    def test_ordinary_path_ignores_ancestor_links_outside_root(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            real_ws = base / "real_ws"
            real_ws.mkdir()
            link_ws = base / "link_ws"
            if sys.platform == "win32":
                import _winapi
                _winapi.CreateJunction(str(real_ws), str(link_ws))
            else:
                link_ws.symlink_to(real_ws, target_is_directory=True)
            try:
                repo = link_ws / "repo"
                target = repo / "notes" / "ideas" / "demo.md"
                target.parent.mkdir(parents=True)
                target.write_text("ok", encoding="utf-8")
                self.assertTrue(archive_rules.ordinary_path(target, repo))
                self.assertFalse(archive_rules.ordinary_path(base / "outside.md", repo))
            finally:
                if sys.platform == "win32":
                    link_ws.rmdir()
                else:
                    link_ws.unlink()

    def test_validation_catches_security_and_syntax_edge_cases(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            outside = root.parent / "escape_outside.py"
            outside.write_text("print(0)\n", encoding="utf-8")
            self.addCleanup(lambda: outside.unlink(missing_ok=True))

            ideas = root / "notes" / "ideas"
            archive = ideas / "archive"
            archive.mkdir(parents=True)
            readme = ideas / "README.md"
            readme.write_text("# 脑洞库\n\n<!-- AUTO-INDEX:START -->\n<!-- AUTO-INDEX:END -->\n", encoding="utf-8")
            script = root / "tools" / "ok.py"
            script.parent.mkdir(parents=True)
            script.write_text("print(1)\n", encoding="utf-8")

            good = ideas / "20261225-alice-测试活跃设想.md"
            base_text = (
                "# 测试活跃设想\n\n关联编号 `g-test-good`\n\n"
                "- 状态：`open`\n- 层级：`A`\n- 目标：`SV-69`\n- 复算脚本：`tools/ok.py`\n\n"
                "正文中提及 `g-id` 概念词，以及代码块示例：\n"
                "```markdown\n关联编号 `g-example-in-code-block`\n```\n"
            )
            good.write_text(base_text, encoding="utf-8")
            with patch.object(ideas_index, "ROOT", root), \
                 patch.object(ideas_index, "IDEAS_DIR", ideas), \
                 patch.object(ideas_index, "ARCHIVE_DIR", archive), \
                 patch.object(ideas_index, "README_PATH", readme):
                with self.assertRaises(ValueError):
                    ideas_index.validate()
                ideas_index.build_readme()
                ideas_index.validate()

                # Dangling g-id in prose fails
                good.write_text(base_text + "\n引用 `g-missing-id`。\n", encoding="utf-8")
                with self.assertRaises(ValueError):
                    ideas_index.validate()

                # Path traversal via .. fails
                good.write_text(base_text.replace("tools/ok.py", f"tools/../../{outside.name}"), encoding="utf-8")
                with self.assertRaises(ValueError):
                    ideas_index.validate()

                # Empty comma / whitespace bypass fails
                for bad_script in (", ", "tools/ok.py, ", " ,tools/ok.py"):
                    good.write_text(base_text.replace("tools/ok.py", bad_script), encoding="utf-8")
                    with self.assertRaises(ValueError):
                        ideas_index.validate()

                # Malformed g-id (double hyphen / trailing hyphen) fails
                for bad_gid in ("g--bad", "g-bad-"):
                    good.write_text(base_text.replace("g-test-good", bad_gid), encoding="utf-8")
                    with self.assertRaises(ValueError):
                        ideas_index.validate()

                # Non-existent script fails
                good.write_text(base_text.replace("tools/ok.py", "tools/missing.py"), encoding="utf-8")
                with self.assertRaises(ValueError):
                    ideas_index.validate()


if __name__ == "__main__":
    unittest.main()
