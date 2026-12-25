"""Unit tests for tools/import_card_updates.py."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import import_card_updates as imp


class ImportCardUpdatesTests(unittest.TestCase):
    def test_extract_keys_across_platforms(self):
        sample = (
            "参见 `hexagon:2612.07344v1`、`arXiv:2612.04863v1`、`zenodo:25568515` "
            "及 https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8014#discussioncomment-20685130"
        )
        found = imp.extract_keys(sample)
        self.assertEqual(found["hexagon:2612.07344@v1"], "https://hexagonmath.org/2612.07344v1")
        self.assertEqual(found["arxiv:2612.04863@v1"], "https://arxiv.org/abs/2612.04863v1")
        self.assertEqual(found["zenodo:25568515@record"], "https://zenodo.org/records/25568515")
        self.assertIn("forum:8014@20685130", found)

    def test_live_nap_card_skips_already_recorded(self):
        card = ROOT / "references" / "20261225-nap-近期四篇预印本原文复核与研究台奇偶抓虫.md"
        drafts, skipped = imp.drafts_for_card(card, "429349613", "2026-12-25")
        self.assertIn("zenodo:25568515@record", skipped)


if __name__ == "__main__":
    unittest.main()
