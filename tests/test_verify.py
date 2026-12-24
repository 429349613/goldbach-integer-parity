"""Public check discovery, portable filenames and the optional workspace boundary."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify


class Verification(unittest.TestCase):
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
                         "tools/spectral/notes.py", "studies/new/other.py",
                         "studies/.scratch/verify.py", ".local/private/verify.py"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            self.assertEqual(list(verify.discovered_checks(root)), [
                ("studies/new", "verify.py"), ("tools/spectral", "check_new.py")])
        scripts = set(verify.discovered_checks(ROOT))
        for name in ("check_free_weights.py", "check_signed_groups.py"):
            self.assertIn(("tools/spectral", name), scripts)
        self.assertTrue(any(folder.startswith("studies/") for folder, script in scripts))


if __name__ == "__main__":
    unittest.main()
