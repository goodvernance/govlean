"""`mutate.py --changed` must not leave out a rule that a change affects. Tried on a small invented library."""
import unittest
from changed_rules import changed_rules

CORE = "def check (r : Rule) := r.met\n"
RULES = '''import GovLean.Core.Rule

def Enough (n : Nat) : Prop := 5 ≤ n

def voteRules : List Rule := [
  -- a comment
  .dec "1.enough" (fun v => Enough v.yes),
  .dec "1.dated" (·.dated)
]

def noticeRules : List Rule := [
  .dec "2.sent" (·.sent)
]
'''
TESTS = '''import GovLean.Rules

def early := { sent := false }

example : check noticeRules early = no := by decide
example : ¬ Enough 4 := by decide
'''
ALL = {"1.enough", "1.dated", "2.sent"}


def library(core=CORE, rules=RULES, tests=TESTS):
    return {"GovLean/Core/Rule.lean": core, "GovLean/Rules.lean": rules, "Tests/Rules.lean": tests}


class ChangedRules(unittest.TestCase):
    def assert_affected(self, expected, **changed):
        self.assertEqual(changed_rules(library(), library(**changed), ALL), expected)

    def test_nothing(self):
        self.assert_affected(set())
        self.assert_affected(set(), rules=RULES.replace("a comment", "another comment"))

    def test_one_rule(self):
        self.assert_affected({"1.dated"}, rules=RULES.replace("(·.dated)", "(¬ ·.dated)"))

    def test_definition_that_a_rule_uses(self):
        self.assert_affected({"1.enough"}, rules=RULES.replace("5 ≤ n", "6 ≤ n"))

    def test_same_name_elsewhere(self):
        old = library() | {"GovLean/Other.lean": "def Enough := 1\n"}
        self.assertEqual(changed_rules(old, library() | {"GovLean/Other.lean": "def Enough := 2\n"}, ALL), set())

    def test_first_line_of_a_list(self):
        self.assert_affected({"1.enough", "1.dated"}, rules=RULES.replace("voteRules : List Rule", "voteRules : List (Rule)"))

    def test_deleted_test(self):
        self.assert_affected({"2.sent"}, tests=TESTS.replace("example : check noticeRules early = no := by decide\n", ""))
        self.assert_affected({"1.enough"}, tests=TESTS.replace("example : ¬ Enough 4 := by decide\n", ""))

    def test_facts_that_a_test_uses(self):
        self.assert_affected({"2.sent"}, tests=TESTS.replace("sent := false", "sent := true"))

    def test_new_test(self):
        self.assert_affected(set(), tests=TESTS + "example : Enough 5 := by decide\n")

    def test_core(self):
        self.assert_affected(ALL, core=CORE.replace("r.met", "true"))
        self.assert_affected(set(), core=CORE + "def new := 1\n")


if __name__ == "__main__":
    unittest.main()
