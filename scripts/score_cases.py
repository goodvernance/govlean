#!/usr/bin/env python3
"""The trap cases and the questions that courts decided, in cases/: run the program on them, or score the answers of anybody else.

    python3 scripts/score_cases.py                   # run the program and compare
    python3 scripts/score_cases.py --questions       # stories and questions only, one case per line, without the answers
    python3 scripts/score_cases.py --answers FILE    # score answers: one {"id": "s-01.1", "answer": "yes" | "no" | "open"} per line

Tests/Integration/test_trap_cases.py and test_decided_cases.py check the files and the program's answers.
"""
import argparse, collections, json, pathlib
from questions import CASE_SETS, ask, load


def table(rows):
    """rows: (name, set, {id: answer}, {id: question})"""
    print(f"{'':14}{'':14}{'answered':>9}{'right':>12}{'reversed':>10}{'too sure':>10}{'too careful':>13}{'fell for trap':>15}")
    for name, group, answers, key in rows:
        ids = [i for i in key if answers.get(i)]
        n = collections.Counter()
        for i in ids:
            want, a = key[i]["answer"], answers[i]
            n["right" if a == want else "careful" if a == "open" else "sure" if want == "open" else "reversed"] += 1
            n["trap"] += a == key[i].get("tempting")
        share = f"{n['right']} ({100 * n['right'] / max(len(ids), 1):.0f}%)"
        print(f"{name:14}{group:14}{len(ids):9}{share:>12}{n['reversed']:10}{n['sure']:10}{n['careful']:13}{n['trap']:15}")


def print_questions(cases):
    for c in cases:
        print(json.dumps({"id": c["id"], "story": c["story"], "questions": [{"id": q["id"], "question": q["question"]} for q in c["questions"]]}, ensure_ascii=False))


def score_answers(path, keys):
    answers = {x["id"]: x["answer"] for x in load(pathlib.Path(path).absolute())}
    table([("answers", name, answers, key) for name, key in keys.items()])
    for key in keys.values():
        for i, q in key.items():
            if answers.get(i) != q["answer"]:
                print(f"{i}: {answers.get(i, 'no answer')}, expected {q['answer']}. {q['why']}")


def run_program(keys):
    got, refused = ask(load("cases/forms.jsonl") + load("cases/decided_2026_forms.jsonl"))
    table([("govlean", name, got, key) for name, key in keys.items()])
    print(f"{sum(map(len, keys.values()))} questions; {len(got)} have a form")
    print(*refused, sep="\n", end="\n" if refused else "")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--questions", action="store_true")
    mode.add_argument("--answers", metavar="FILE")
    o = p.parse_args()
    cases = {name: load(path) for name, path in CASE_SETS.items()}
    keys = {name: {q["id"]: q for c in cs for q in c["questions"]} for name, cs in cases.items()}
    decided = load("cases/decided_2026.jsonl")
    keys["decided 2026"] = {q["id"]: q for q in decided}
    if o.questions:
        print_questions([c for cs in cases.values() for c in cs] + [dict(q, questions=[q]) for q in decided])
    elif o.answers:
        score_answers(o.answers, keys)
    else:
        run_program(keys)


if __name__ == "__main__":
    main()
