"""Exercise the offline link checker in an exported tree, without a Git index."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SKILL = Path(".agents/skills/integer-goldbach-parity")
SCRIPT = SKILL / "scripts/check_links.py"


class CheckLinks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / SCRIPT.parent).mkdir(parents=True)
        shutil.copyfile(ROOT / SCRIPT, self.root / SCRIPT)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def check(self, *paths, broken=0):
        proc = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(SCRIPT), *paths],
                              cwd=self.root, capture_output=True, encoding="utf-8", timeout=10)
        self.assertEqual(proc.returncode, int(bool(broken)), proc.stderr + proc.stdout)
        result = json.loads(proc.stdout)
        self.assertEqual(result["broken"], broken, result)
        return result

    def test_math_only_masks_formula_text(self):
        self.write("README.md", r"""$N$ is fixed. [one](missing.md)
[two](missing.md)
$$
[example](ignore.md)
$$ [three](missing.md)
\[
[example](ignore.md)
\]
$$[example](ignore.md)$$ [four](missing.md)
$[example](ignore.md)$ \([example](ignore.md)\) [five](missing.md)
""")
        report = self.check(".", broken=5)
        self.assertEqual([e.split(":")[1] for e in report["errors"]], ["1", "2", "5", "9", "10"])

    def test_inline_and_fenced_code(self):
        self.write("README.md", """`[example](bad)` ``a ` [example](bad) `` [`check`](README.md)
```[another example](bad)``` [outside](README.md)
````md
```
[not prose](bad)
````
~~~python
![image](bad)
~~~

    [code](bad)

[last](missing.md)
""")
        report = self.check(".", broken=1)
        self.assertEqual(report["local"], 3)
        self.assertIn("missing.md", report["errors"][0])

    def test_images_titles_and_external_links(self):
        self.write("image (1).png", "fixture")
        self.write("README.md", """[![alt](<image (1).png> "ok")](README.md)
![](image%20(1).png) ![bad](absent.svg) ![web](https://example.org/a.png)
""")
        report = self.check(".", broken=1)
        self.assertEqual((report["local"], report["external_unchecked"]), (4, 1))
        self.assertIn("absent.svg", report["errors"][0])

    def test_headings_custom_anchors_and_duplicate_slugs(self):
        self.write("notes/a.md", """# 一、核验 `CLI`
## Topic
## Topic-1
## Topic
<a name='explicit'></a>
Section
===
~~~
## Hidden
~~~
[self](#topic-2) [custom](#explicit) [setext](#section)
""")
        self.write("README.md", """[valid](notes/a.md#一核验-cli)
[valid](notes/a.md#%74opic) [bad](notes/a.md#hidden) [missing](#absent)
""")
        report = self.check(".", broken=2)
        self.assertEqual(report["local"], 7)
        self.assertTrue(all("标题锚不存在" in item for item in report["errors"]))

    def test_public_scope_and_explicit_evidence(self):
        self.write("AGENTS.md", "[skill](.agents/skills/integer-goldbach-parity/SKILL.md)")
        self.write(SKILL / "SKILL.md", "[bad](broken.md)")
        evidence = ".local/theory/private.md"
        for name in (evidence, ".git/config.md", "lean/.lake/pkg.md", ".cache/temp.md",
                     ".agents/skills/first-kill-check/SKILL.md", "private/secret.md"):
            self.write(name, "[hidden](unavailable.md)")
        for paths in ((), (".",)):
            report = self.check(*paths, broken=1)
            self.assertEqual(report["files"], 2)
            self.assertIn("broken.md", report["errors"][0])
        for path in (evidence, ".local/theory"):
            self.assertIn(evidence, self.check(path, broken=1)["errors"][0])
        self.write("README.md", "[private](.local/theory/private.md) [outside](%2e%2e/other)")
        self.check("README.md", broken=2)

    def test_unclosed_blocks_fail_loudly(self):
        self.write("README.md", "~~~\n[example](missing.md)")
        self.write("notes/a.md", "$$\n[example](missing.md)")
        report = self.check(".", broken=2)
        self.assertTrue(all("未闭合" in e for e in report["errors"]))


if __name__ == "__main__":
    unittest.main()
