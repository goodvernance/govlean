#!/usr/bin/env python3
"""Run the question bank and print how the program's answers compare with the expected ones.

bank/questions.jsonl holds the expected answers, bank/forms.jsonl the facts of each question as JSON. Tests/Integration/test_question_bank.py checks both.
"""
import collections
from questions import ANSWERS, ask, bank, load


def main():
    questions = bank()
    got, refused = ask(load("bank/forms.jsonl"))
    table = collections.Counter((q["answer"], got.get(q["id"], "no form")) for q in questions)
    print("expected     yes    no  open  no form   (the program's answer)")
    for expected in ANSWERS:
        print(f"{expected:8}" + "".join(f"{table[expected, a]:>{w}}" for a, w in (("yes", 8), ("no", 6), ("open", 6), ("no form", 9))))
    same = sum(got.get(q["id"]) == q["answer"] for q in questions)
    print(f"{same} of {len(got)} answers as expected; {len(got) - same} differ, for the reasons in bank/forms.jsonl; {len(questions) - len(got)} questions have no form")
    print(*refused, sep="\n", end="\n" if refused else "")


if __name__ == "__main__":
    main()
