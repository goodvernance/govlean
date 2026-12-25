"""The command-line programs print what they printed when their output was last reviewed (examples/)."""
import json, re, subprocess, unittest
from questions import ROOT


class Programs(unittest.TestCase):
    maxDiff = None

    def assert_prints(self, command, saved):
        program, *arguments = command
        out = subprocess.run([ROOT / ".lake/build/bin" / program, *arguments], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(out.stdout, (ROOT / "examples" / saved).read_text(), out.stderr)

    def test_compare(self):
        self.assert_prints(["compare", "examples/acme.json"], "acme.txt")

    def test_corporate_questions(self):
        self.assert_prints(["corporate-questions"], "corporate-questions.txt")

    def test_check(self):
        self.assert_prints(["check", "option-grant", "examples/grant.json"], "grant.txt")

    def test_version(self):
        printed = json.loads(subprocess.run([ROOT / ".lake/build/bin/check", "--version"], capture_output=True, text=True).stdout)
        self.assertEqual(printed["govlean"], re.search(r'^version = "(.+)"', (ROOT / "lakefile.toml").read_text(), re.M)[1])
        self.assertEqual({printed["enacted_as_of"]}, {s["enacted_as_of"] for s in json.loads((ROOT / "sources/manifest.json").read_text())})

    def test_spec_is_up_to_date(self):
        out = subprocess.run([ROOT / ".lake/build/bin/audit", "--spec"], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(out.returncode, 0, out.stderr)


if __name__ == "__main__":
    unittest.main()
