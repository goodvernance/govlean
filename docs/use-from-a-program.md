# Asking from another program

Facts go in as JSON and the answer comes out as JSON, so any language can use the library. For Python there is [a package](../python/README.md) that does not need Lean, with a server for AI assistants.
The commands on this page need [Lean](https://lean-lang.org/install/).

```
$ lake exe check option-grant examples/grant.json
{"check": "option-grant",
 "answer": "no",
 "rules_checked": 17,
 "reasons": [{"rule": "157b.board-first", "status": "not met",
              "requirement": "The board resolution came before the grant.",
              "section": "157(b)", "quote": "Rights and options may be issued ..."}],
 "meaning": "The law does not allow this as described, or a required step is missing.",
 "not_given": [{"fact": "treasury", "read_as": null}, ...]}
```

| Command | What it does |
|---|---|
| `lake exe check --list` | Names the checks, one per kind of act, claim or duty |
| `lake exe check --form option-grant` | Prints the facts that a check needs, as a JSON Schema |
| `lake exe check option-grant FACTS.json` | Answers. `-` instead of a file reads standard input |
| `lake exe check --lines FILE.jsonl` | Answers many: one `{"id": ..., "check": ..., "facts": {...}}` per line |
| `lake exe check --version` | The version of the library, and of the law behind the rules |

A reason that comes from a [court ruling](rulings.md) has the field `ruling` in place of `section`.

The answer is `yes`, `no` or `open`. For a duty it is `met`, `missed` or `open`. An unknown field or a missing required fact is an error, never a guess.

If nobody knows a fact, enter `"unknown"` in its place, whatever the fact is: a yes/no, a number, a day, a name, a list or a whole record. The answer is then firm only if it is the same for every value.
If not, it is `open`, and each open point names in `needs` the unknown facts that it depends on:

```
{"answer": "open",
 "reasons": [{"rule": "157.enough-shares", "status": "to settle", "needs": ["alreadyIssued"], ...}]}
```

A yes/no fact is tried both ways. For any other fact, the program knows which rules use it, and leaves only those open. [This is proved](testing.md), so the worst case is an `open` too many.

`null` is not the same: it usually means "there is none", such as no par value. The form says what each fact means. A thing that never happened is not unknown either: where the form asks when something happened, write the day or `"never"`.

If you know a fact only in part, give the values it can have, anywhere in the form: `{"one_of": [1, 2]}`, `{"one_of": [true, false]}`, or for days and whole numbers
`{"one_of": {"from": "2026-05-01", "to": "2026-05-07"}}`. The program tries every combination (up to 1,000). If all give the same answer, that is the answer. If not, it is `open`, and
`versions` shows which values lead to which answer.

`not_given` lists the optional facts that nobody entered and what the rules read instead. Each one that is true or false is also tried both ways, alone:

```
{"fact": "securityApproved", "read_as": null, "answer_if_true": "yes", "answer_if_false": "no",
 "means": "The board approved the security, if there is one."}
```

So an answer that rests on a blank says so. Missing numbers and dates are listed, but their effect is not tried.

After `lake build check`, the program `.lake/build/bin/check` runs without Lean.

The library does not read plain English. Something else, a person or a language model, has to turn a question into the form.
