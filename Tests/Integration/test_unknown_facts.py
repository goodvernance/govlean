"""A fact that nobody knows is entered as "unknown". The answer is then firm only if no value of that fact changes it."""
import collections, datetime, json, re, subprocess, unittest
from concurrent.futures import ThreadPoolExecutor
from questions import ROOT, load

FORMS = ["bank/forms.jsonl", "cases/forms.jsonl", "cases/decided_2026_forms.jsonl", "cases/online_forms.jsonl"]
GRANT = json.loads((ROOT / "examples/grant.json").read_text())
IN_TIME = GRANT | {"grantedOn": GRANT["resolved"]}
DAY = re.compile(r"\d{4}-\d\d-\d\d")


def ask(questions):
    lines = "".join(json.dumps({"check": name, "facts": facts}) + "\n" for name, facts in questions)
    out = subprocess.run([ROOT / ".lake/build/bin/check", "--lines", "-"], input=lines, capture_output=True, text=True, check=True).stdout
    return [json.loads(line) for line in out.split("\n") if line]


def places(facts, path=()):
    """Every fact, with its path: also whole records, lists, and what is inside them."""
    if path:
        yield path, facts
    if not (isinstance(facts, dict) and "one_of" in facts):
        for k, v in facts.items() if isinstance(facts, dict) else enumerate(facts) if isinstance(facts, list) else ():
            yield from places(v, path + (k,))


def put(facts, path, value):
    if not path:
        return value
    copy = facts.copy()
    copy[path[0]] = put(facts[path[0]], path[1:], value)
    return copy


def other_values(value, facts):
    """Values worth trying: near every day or number of the same facts, where the limits are, and far from them."""
    every = [v for _, v in places(facts)]
    if isinstance(value, bool):
        return [True, False]
    if isinstance(value, int):
        return sorted({max(0, n + d) for n in every if type(n) is int for d in (-1, 0, 1)} | {0, 10**9})
    if isinstance(value, str) and DAY.fullmatch(value):
        days = {datetime.date.fromisoformat(v) for v in every if isinstance(v, str) and DAY.fullmatch(v)}
        near = {(d + datetime.timedelta(n)).isoformat() for d in days for n in (-61, -11, -1, 0, 1, 11, 61)}
        return sorted(near | {"1950-01-01", "2090-01-01"})
    return [value]


def ask_in_parts(questions, parts=4):
    """The same as `ask`, faster: several programs at a time."""
    with ThreadPoolExecutor(parts) as pool:
        answers = [None] * len(questions)
        for i, some in enumerate(pool.map(ask, [questions[i::parts] for i in range(parts)])):
            answers[i::parts] = some
    return answers


class UnknownFacts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.asked = [(c["check"], c["facts"]) for path in FORMS for f in load(path) for c in f.get("checks", [])]

    def test_no_value_contradicts_a_firm_answer(self):
        cases = [(name, facts, path, value) for name, facts in self.asked for path, value in places(facts)]
        unknown = ask_in_parts([(name, put(facts, path, "unknown")) for name, facts, path, _ in cases])
        tried = ask_in_parts([(name, put(facts, path, {"one_of": other_values(value, facts)})) for name, facts, path, value in cases])
        firm = collections.Counter()
        for (name, _, path, _), u, t in zip(cases, unknown, tried, strict=True):
            self.assertNotIn("error", u, (name, path))
            # A value that the form does not accept says nothing about the answer.
            if u["answer"] != "open" and "error" not in t:
                firm[u["answer"]] += 1
                self.assertEqual({u["answer"]}, {t["answer"]} | {v["answer"] for v in t.get("versions", [])}, (name, path))
        self.assertGreater(firm["yes"], 100)
        self.assertGreater(firm["no"], 1000)

    def test_an_open_point_names_the_unknown_facts_it_needs(self):
        number, broken, two = ask([("option-grant", IN_TIME | {"alreadyIssued": "unknown"}), ("option-grant", GRANT | {"alreadyIssued": "unknown"}),
                                   ("option-grant", IN_TIME | {"alreadyIssued": "unknown", "recipient": "unknown"})])
        self.assertEqual([(r["rule"], r["needs"]) for r in number["reasons"]], [("157.enough-shares", ["alreadyIssued"])])
        self.assertEqual((broken["answer"], [r["rule"] for r in broken["reasons"]]), ("no", ["157b.board-first"]))
        self.assertEqual({r["rule"]: r["needs"] for r in two["reasons"]}, {"157c.no-self-grant": ["recipient"], "157.enough-shares": ["alreadyIssued"]})

    def test_a_broken_rule_needs_nothing_more(self):
        # Two of three signed: that is not enough, whether or not the bylaws restrict consents.
        [answer] = ask([("board-act", {"total": 3, "inOffice": 3, "consentRestricted": "unknown", "form": {"writtenConsent": {"signed": 2}}})])
        self.assertEqual((answer["answer"], [(r["rule"], "needs" in r) for r in answer["reasons"]]), ("no", [("141f.consent", False)]))

    def test_an_unknown_fact_is_not_a_fact_left_out(self):
        [answer] = ask([("option-grant", IN_TIME | {"treasury": "unknown"})])
        self.assertNotIn("treasury", [n["fact"] for n in answer["not_given"]])

    def test_every_fact_can_be_unknown_at_once(self):
        asked = [(name, {k: "unknown" for k in facts}) for name, facts in dict(self.asked).items() if facts]
        for (name, _), answer in zip(asked, ask(asked), strict=True):
            self.assertEqual(answer.get("answer"), "open", (name, answer))

    def test_a_fact_left_out_is_not_unknown(self):
        [answer] = ask([("option-grant", {k: v for k, v in GRANT.items() if k != "alreadyIssued"})])
        self.assertIn('if nobody knows, enter "unknown"', answer["error"])


if __name__ == "__main__":
    unittest.main()
