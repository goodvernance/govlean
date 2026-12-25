"""What the question bank (bank/) and the trap cases (cases/) share: reading them, asking the program, and finding what is wrong with them."""
import collections, json, pathlib, re, subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
ANSWERS = ("yes", "no", "open")
CASE_SETS = {"made up": "cases/synthetic.jsonl", "from rulings": "cases/rulings.jsonl"}


def load(path):
    """The lines of a JSONL file; a relative path starts at the root of the repository."""
    return [json.loads(line) for line in (ROOT / path).read_text().splitlines() if line.strip()]


def bank():
    return load("bank/questions.jsonl")


def case_questions():
    return [q for path in CASE_SETS.values() for case in load(path) for q in case["questions"]]


def ask(forms):
    """The program's answer to each question that has a form, as {id: answer}, and a line for each form that it refused."""
    asked = [(f["id"], c) for f in forms for c in f.get("checks", [])]
    lines = "".join(json.dumps({"check": c["check"], "facts": c["facts"]}) + "\n" for _, c in asked)
    out = subprocess.run([ROOT / ".lake/build/bin/check", "--lines", "/dev/stdin"], input=lines, capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(out) == len(asked)
    got, refused = collections.defaultdict(list), []
    for (i, c), line in zip(asked, out):
        reply = json.loads(line)
        if "error" in reply:
            refused.append(f"{i}: form refused: {reply['error']}")
            continue
        # What "met" (for a duty) or "yes" says about the question: "Can I back out?" is the reverse of "Is the buyer bound?".
        good = c.get("met_answers") or c.get("yes_answers") or "yes"
        bad = "no" if good == "yes" else "yes"
        got[i].append({"met": good, "yes": good, "missed": bad, "no": bad}.get(reply["answer"], reply["answer"]))
    return {i: next((a for a in ("no", "open") if a in answers), "yes") for i, answers in got.items()}, refused


def entry_problems(questions, fields):
    """Missing fields, ids used twice, unknown answers, and open questions that do not say what is missing."""
    for i, n in collections.Counter(q.get("id") for q in questions).items():
        if n > 1:
            yield f"{i}: id used {n} times"
    for q in questions:
        for k in fields:
            if not q.get(k):
                yield f"{q.get('id')}: no {k}"
        if q["answer"] not in ANSWERS:
            yield f"{q['id']}: answer {q['answer']!r}"
        if (q["answer"] == "open") != bool(q.get("missing")):
            yield f"{q['id']}: 'missing' belongs to open questions, and to all of them"


def form_problems(questions, forms):
    """Every question has one line in forms.jsonl, with either a form or the reason for having none."""
    for i in {q["id"] for q in questions} ^ {f["id"] for f in forms}:
        yield f"{i}: not in both files"
    for f in forms:
        if bool(f.get("checks")) == bool(f.get("no_form")):
            yield f"{f['id']}: needs either a form or a reason for having none"


def answer_problems(questions, forms, got):
    """Answers that differ from the expected one without a reason on file ("differs"), and reasons that no longer apply."""
    form = {f["id"]: f for f in forms}
    for q in questions:
        i = q["id"]
        if i in got and (got[i] != q["answer"]) != bool(form[i].get("differs")):
            yield f"{i}: expected {q['answer']}, got {got[i]}" + (", but a reason to differ is on file" if form[i].get("differs") else ", and no reason is on file")


def quote_problems(questions):
    """Quotes that are not in the statute word for word. Needs the text: scripts/fetch_sources.py."""
    words = lambda s: " ".join(s.split())
    for q in questions:
        text = ROOT / f"sources/raw/us-de/sections/{re.match(r'[0-9]+', q['section'])[0]}.txt"
        if words(q["quote"]) not in words(text.read_text()):
            yield f"{q['id']}: quote not found in section {q['section']}"
