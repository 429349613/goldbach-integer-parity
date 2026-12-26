"""Unit tests for tools/import_card_updates.py."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import import_card_updates as imp


class ImportCardUpdatesTests(unittest.TestCase):
    def test_extract_keys_across_all_six_platforms(self):
        sample = (
            "参见 `hexagon:2612.07344v1`、`arXiv:2612.04863v1`、`arXiv:math/0501234v2`、"
            "https://arXiv.org/abs/2407.14368v1、`zenodo:25568515`、"
            "https://zenodo.org/api/records/25596036、"
            "https://www.goldbach.tech/api/v1/tasks/L-goldbach-b22-separated-short-factor-residual、"
            "https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8014#discussioncomment-20685130、"
            "https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11283、"
            "https://github.com/429349613/goldbach-integer-parity/commit/221274e、"
            "https://github.com/429349613/goldbach-integer-parity/blob/4d1b317/README.md"
        )
        found = imp.extract_keys(sample, day_str="2026-12-25")
        self.assertEqual(found["hexagon:2612.07344@v1"], "https://hexagonmath.org/2612.07344v1")
        self.assertEqual(found["arxiv:2612.04863@v1"], "https://arxiv.org/abs/2612.04863v1")
        self.assertEqual(found["arxiv:math/0501234@v2"], "https://arxiv.org/abs/math/0501234v2")
        self.assertEqual(found["arxiv:2407.14368@v1"], "https://arxiv.org/abs/2407.14368v1")
        self.assertEqual(found["zenodo:25568515@record"], "https://zenodo.org/records/25568515")
        self.assertEqual(found["zenodo:25596036@record"], "https://zenodo.org/records/25596036")
        self.assertIn("desk:l-goldbach-b22-separated-short-factor-residual@2026-12-25", found)
        self.assertIn("forum:8014@20685130", found)
        self.assertIn("forum:11283@2026-12-25", found)
        self.assertIn("github:429349613/goldbach-integer-parity@221274e", found)
        self.assertIn("github:429349613/goldbach-integer-parity@4d1b317", found)

    def test_live_nap_card_skips_recorded_and_provides_context(self):
        card = ROOT / "references" / "20261225-nap-近期四篇预印本原文复核与研究台奇偶抓虫.md"
        drafts, skipped, contexts = imp.drafts_for_card(card, "nap", "2026-12-25")
        for key in ("zenodo:25568515@record", "hexagon:2612.07344@v1", "hexagon:2612.07146@v1", "hexagon:2612.05348@v2"):
            self.assertIn(key, skipped)
        for row in drafts:
            self.assertEqual(row["who"], "nap")
            self.assertIn(row["id"], contexts)

    def test_requires_who_and_rejects_nested_card_path(self):
        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(ROOT / "tools" / "import_card_updates.py"),
             "references/20261225-nap-近期四篇预印本原文复核与研究台奇偶抓虫.md"],
            cwd=ROOT, capture_output=True, encoding="utf-8", timeout=10,
        )
        self.assertNotEqual(proc.returncode, 0)
        with self.assertRaises(ValueError):
            imp.drafts_for_card(ROOT / "references" / "updates" / "README.md", "nap", "2026-12-25")


if __name__ == "__main__":
    unittest.main()
