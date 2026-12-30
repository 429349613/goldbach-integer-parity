"""Public check discovery, portable filenames and the optional workspace boundary."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify


class Verification(unittest.TestCase):
    def test_finite_discovery_checks_only_named_public_entries(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.assertEqual(list(verify.finite_checks(root)), [])
            base = root / "certificates" / "finite"
            for name in ("first/check.py", "first/search.py", "later/check.py",
                         ".scratch/check.py", "lib/helpers/check.py", "README.md"):
                f = base / name
                f.parent.mkdir(parents=True, exist_ok=True)
                f.touch()
            self.assertEqual(list(verify.finite_checks(root)), [
                ("certificates/finite/first", "check.py"),
                ("certificates/finite/later", "check.py"),
            ])
            (base / "bad/check.py").mkdir(parents=True)
            with self.assertRaises(ValueError):
                list(verify.finite_checks(root))

    def test_finite_replays_are_discovered(self):
        entries = set(verify.finite_checks(ROOT))
        for name in ("b22", "chen", "geometry", "ideas", "ip36", "ip40", "literature",
                     "locks", "rigidity", "shift", "sv85", "sv86", "sv89", "sv90"):
            self.assertIn(("certificates/finite/" + name, "check.py"), entries)
        for folder, script in verify.EXTRA_STUDY_CHECKS:
            self.assertTrue((ROOT / folder / script).is_file())

    def test_shared_login_and_topic(self):
        for login in ("429349613", "alice-wu", "a"*39):
            verify.check_name(f"20261224-{login}-固定反射TypeII")
        for login in ("", "中文名", "a.b", "a_b", "a--b", "x"*40, "-abc", "abc-"):
            with self.subTest(login=login), self.assertRaises(ValueError):
                verify.check_name(f"20261224-{login}-固定反射")
        with self.assertRaises(ValueError):
            verify.check_name("20261224-alice-固定反射Type-II")

    def test_new_checks_are_automatic(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("studies/new/verify.py", "tools/spectral/check_new.py",
                         "tools/models/check_model.py", "tools/models/helper.py",
                         "tools/spectral/notes.py", "studies/new/other.py",
                         "studies/.scratch/verify.py", ".local/private/verify.py"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            self.assertEqual(list(verify.discovered_checks(root)), [
                ("studies/new", "verify.py"),
                ("tools/spectral", "check_new.py"),
                ("tools/models", "check_model.py"),
            ])
        scripts = set(verify.discovered_checks(ROOT))
        self.assertIn(("tools/spectral", "check_ip54_boundaries.py"), verify.DEFAULT_STUDY_CHECKS)
        self.assertTrue(set(verify.DEFAULT_STUDY_CHECKS) <= scripts)
        self.assertTrue(scripts.isdisjoint(verify.EXTRA_STUDY_CHECKS))
        for folder, name in (
            ("tools/spectral", "check_free_weights.py"),
            ("tools/spectral", "check_signed_groups.py"),
            ("tools/spectral", "check_flip_rigidity_barriers.py"),
            ("tools/spectral", "check_adjacent_reflection_linear_floor.py"),
            ("tools/models", "check_frey_selmer_key.py"),
            ("tools/models", "check_mult_circle_hadamard.py"),
            ("tools/models", "check_signed_expander_key.py"),
        ):
            self.assertIn((folder, name), scripts)
        self.assertTrue(any(folder.startswith("studies/") for folder, script in scripts))
        for folder, name in verify.EXTRA_FAST_CHECKS:
            self.assertTrue((ROOT / folder / name).is_file())


if __name__ == "__main__":
    unittest.main()
