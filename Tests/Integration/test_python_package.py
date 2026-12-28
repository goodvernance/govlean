"""The Python package gives the program's answers, unchanged."""
import datetime, html, json, os, re, subprocess, sys, unittest
from dataclasses import asdict
from unittest import mock
import govlean
from questions import ROOT, load

GRANT = json.loads((ROOT / "examples/grant.json").read_text())
FORMS = ["bank/forms.jsonl", "cases/forms.jsonl", "cases/decided_2026_forms.jsonl", "cases/online_forms.jsonl"]


def filled_in(d):
    """Without what is null or empty: the program leaves some of it out, and Python always shows it."""
    if isinstance(d, dict):
        return {k: filled_in(v) for k, v in d.items() if v not in (None, [])}
    return [filled_in(x) for x in d] if isinstance(d, list) else d


class PythonPackage(unittest.TestCase):
    def test_same_answers_as_the_program(self):
        asked = [c for path in FORMS for f in load(path) for c in f.get("checks", [])]
        lines = "".join(json.dumps({"check": c["check"], "facts": c["facts"]}) + "\n" for c in asked)
        out = subprocess.run([ROOT / ".lake/build/bin/check", "--lines", "-"], input=lines, capture_output=True, text=True, check=True).stdout
        for reply, answer in zip(out.strip().split("\n"), govlean.check_many((c["check"], c["facts"]) for c in asked), strict=True):
            self.assertEqual(filled_in(json.loads(json.dumps(asdict(answer)))), filled_in(json.loads(reply)))

    def test_checks_and_forms(self):
        self.assertEqual(govlean.checks()["option-grant"], "Option grants")
        self.assertIn("157b.board-first", govlean.form("option-grant")["rules"])
        self.assertEqual(set(govlean.version()), {"govlean", "law", "enacted_as_of"})

    def test_days_can_be_python_dates(self):
        day = datetime.date.fromisoformat(GRANT["grantedOn"])
        self.assertEqual(govlean.check("option-grant", GRANT | {"grantedOn": day}), govlean.check("option-grant", GRANT))

    def test_an_unknown_fact(self):
        answer = govlean.check("option-grant", GRANT | {"grantedOn": GRANT["resolved"], "alreadyIssued": "unknown"})
        self.assertEqual((answer.answer, [r.needs for r in answer.reasons]), ("open", [("alreadyIssued",)]))

    def test_refused_facts(self):
        for name, facts, says in ("option-grant", GRANT | {"colour": 1}, "unknown field"), ("option-grant", {}, "missing"), ("nope", {}, "no check called"):
            with self.subTest(says), self.assertRaisesRegex(govlean.FactsError, says):
                govlean.check(name, facts)
        with self.assertRaisesRegex(govlean.FactsError, "no check called"):
            govlean.form("nope")

    def test_one_refusal_does_not_stop_the_others(self):
        refused, answer = govlean.check_many([("nope", {}), ("option-grant", GRANT)])
        self.assertIsInstance(refused, govlean.FactsError)
        self.assertEqual(answer.answer, "no")
        self.assertEqual(govlean.check_many([]), [])

    def test_an_answer_is_not_a_truth_value(self):
        with self.assertRaises(TypeError):
            bool(govlean.check("option-grant", GRANT))

    def test_the_example_and_its_picture(self):
        printed = (ROOT / "examples/board_approval.txt").read_text()
        out = subprocess.run([sys.executable, ROOT / "examples/board_approval.py"], capture_output=True, encoding="utf-8")
        self.assertEqual(out.stdout, printed, out.stderr)
        picture = " ".join(html.unescape(re.sub("<[^>]+>", " ", (ROOT / "docs/images/board-approval.svg").read_text())).split())
        self.assertIn(" ".join(printed.split()), picture)

    def test_program_not_found(self):
        with mock.patch.dict(os.environ, {"GOVLEAN_CHECK": "/nowhere"}), self.assertRaisesRegex(RuntimeError, "lake build check"):
            govlean.version()


if __name__ == "__main__":
    unittest.main()
