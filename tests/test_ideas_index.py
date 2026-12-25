"""Unit tests for tools/ideas_index.py metadata, g-id integrity, and README sync."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ideas_index


class IdeasIndexTests(unittest.TestCase):
    def test_live_repository_passes(self):
        active, archived = ideas_index.validate()
        self.assertGreater(len(active), 0)
        self.assertGreater(len(archived), 0)

    def test_validation_catches_missing_meta_dangling_gid_and_bad_script(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            ideas = root / "notes" / "ideas"
            archive = ideas / "archive"
            archive.mkdir(parents=True)
            readme = ideas / "README.md"
            readme.write_text("# 脑洞库\n\n<!-- AUTO-INDEX:START -->\n<!-- AUTO-INDEX:END -->\n", encoding="utf-8")
            script = root / "tools" / "ok.py"
            script.parent.mkdir(parents=True)
            script.write_text("print(1)\n", encoding="utf-8")

            good = ideas / "20261225-alice-测试活跃设想.md"
            good.write_text(
                "# 测试活跃设想\n\n关联编号 `g-test-good`\n\n"
                "- 状态：`open`\n- 层级：`A`\n- 目标：`SV-69`\n- 复算脚本：`tools/ok.py`\n",
                encoding="utf-8",
            )
            with patch.object(ideas_index, "ROOT", root), \
                 patch.object(ideas_index, "IDEAS_DIR", ideas), \
                 patch.object(ideas_index, "ARCHIVE_DIR", archive), \
                 patch.object(ideas_index, "README_PATH", readme):
                # Stale README fails check until build
                with self.assertRaises(ValueError):
                    ideas_index.validate()
                ideas_index.build_readme()
                ideas_index.validate()

                # Dangling g-id fails
                good.write_text(good.read_text(encoding="utf-8") + "\n引用 `g-missing-id`。\n", encoding="utf-8")
                with self.assertRaises(ValueError):
                    ideas_index.validate()

                # Non-existent script fails
                good.write_text(
                    "# 测试活跃设想\n\n关联编号 `g-test-good`\n\n"
                    "- 状态：`open`\n- 层级：`A`\n- 目标：`SV-69`\n- 复算脚本：`tools/missing.py`\n",
                    encoding="utf-8",
                )
                with self.assertRaises(ValueError):
                    ideas_index.validate()


if __name__ == "__main__":
    unittest.main()
