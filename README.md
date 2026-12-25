# GovLean

GovLean is Delaware corporate law, codified as rules that a computer can check. It is written in [Lean](https://lean-lang.org), a programming language made for mathematical proofs.

**Work in progress, built in public.** You can use the rules and the tests today. Names of checks and fields can still change, and some rules are missing or wrong: see the [known limits](#known-limits).
If you find one, [tell us](CONTRIBUTING.md).

The goal is simple: a deterministic engine to verify corporate actions and "what if" scenarios. You describe what a company did, or wants to do: grant options, remove a director, change its
charter, sell itself. GovLean answers **yes**, **no** or **open**, and shows the words of the law behind every "no" and every open point.

```
Can I give our new VP 1%?

   All three directors signed the grant on 2 March, at $0.50 a share.
   → YES (17 rules checked)

   The options are dated 2 February, like the offer letter. The board signed on 2 March.
   → NO
     Not met: The board resolution came before the grant.
     §157(b): "Rights and options may be issued in 1 or more transactions, in the numbers, at the times and
     for the consideration as set forth in a resolution of the board of directors."

   Nobody checked whether the investors have a veto in the charter.
   → OPEN
     To settle: Someone read the charter, and nothing in it stops the grant, such as a veto of the preferred stock.
```

**This is not legal advice.** "Yes" means that the encoded rules are met, not that the act is safe.

## Why not just ask an LLM?

You can. The problem is what you get: an opinion. It starts from zero every time. It reads, interprets and answers, and you have to trust that it read the right sentence, or read it all again yourself.
Nobody can review an interpretation that is made again for each question.

We think the rules should be established once. Each condition of the statute is written as code, next to the sentence it comes from, and everybody can review it. From then on:

- **It is deterministic.** Same facts, same answer. No model is called.
- **It is traceable.** Every "no" quotes the statute or a court ruling, word for word. If you disagree, you know exactly with what.
- **It says when it does not know.** If a fact is missing, or the law leaves the point to a judge, the answer is "open".
- **A correction stays.** When a rule is wrong, it is fixed once, for everybody, with a test.

The two are made to work together. A model, or a person, turns a story into facts. GovLean applies the rules, and anybody can check both steps.

We want this to be a good base for others to build upon.

## What you can do with it

- Check a corporate act, before or after it happens.
- Ask "what if": change one fact and see if the answer changes.
- Check bylaws against the statute, or find where a charter and its bylaws contradict each other.
- Prove something about every Delaware company at once. For example: half the votes never remove a director, unless a class elects that seat by itself. [What we proved so far](docs/theorems.md).
- Use our questions to test your own tool: [309 short ones](bank/README.md), [68 trap cases and 67 from recent court decisions](cases/README.md).

## Try it

[Install Lean](https://lean-lang.org/install/). Then, in this folder:

```
lake exe corporate-questions                         # ten questions from startups and other companies, with answers
lake exe check --list                                # the 355 checks
lake exe check option-grant examples/grant.json      # your own facts, as JSON
lake exe compare examples/acme.json                  # charter against bylaws against the statute
```

The first run builds the library, so it takes longer. More: [the ten corporate questions](docs/corporate-questions.md), [using it from another program](docs/use-from-a-program.md),
[comparing a charter, bylaws and the statute](docs/compare-documents.md).

## How it is built

| Layer | What it is | Example |
|---|---|---|
| **Citation** | The words of the law, one sentence at most, with the section | §157(b): "Rights and options may be issued …" |
| **Rule** | One condition taken from these words, and its test | The board resolution came before the grant |
| **Check** | All the rules for one kind of act | `option-grant`: 17 rules |
| **Theorem** | Something that follows from the rules, for every company | Nobody can grant options to themself under a delegation |

Rules come from two sources, and we keep them apart:

- **The statute**, the Delaware General Corporation Law. The core is a faithful mapping of its text. We do not add a condition that it does not have.
- **Case law.** Sometimes a court adds a condition that is not in the statute. 22 rules come from such rulings. Their names start with `case.`, and [each one names its ruling](docs/rulings.md).

If neither settles a point, we do not make up a rule. The answer is "open".

Delaware is the first state. The core knows nothing about it, so other states can be added beside it and share the same entry point.

## How far you can trust it

1,381 rules, 355 checks. Four questions, and they are not the same:

| Question | Answer |
|---|---|
| **Coverage**: how much of the statute is there? | 163 of its 204 sections have something to check. All 163 have rules, and we judge each to be mostly covered. [`COVERAGE.md`](COVERAGE.md) lists what is left out, section by section. |
| **Soundness**: does the program apply its rules correctly? | Yes, and this is proved in Lean. It never says "yes" when an encoded rule is broken, and never "no" when all are met. |
| **Faithfulness**: does each rule say what the law says? | No machine can prove this. We compare every quote with the official text, and AI readers compared the rules with the statute. They can miss things, so expect that some rules are still wrong. [`SPEC.md`](SPEC.md) puts each rule next to its quote, so that you can check for yourself. |
| **Accuracy**: is it right on questions that it never saw? | On 67 questions from court decisions of 2026: 49 right, 13 without a check, 3 open, 2 wrong. These are disputes that reached a judge, not everyday questions. |

[How we test it](docs/testing.md), with the figures and what they do not show.

## Known limits

- **Some common disputes have no check yet.** On questions that courts decided in 2026, that is one in five.
- **The answer is only as good as the facts you enter.** GovLean does not read plain English or documents. Somebody has to say what a clause means.
- **Not all of corporate law is in the statute.** Directors' duties, fairness and takeover defences are mostly decided by courts, case by case. We cover only a small part of that.
- **Only 22 rules from rulings.** Many rulings are missing.
- **Delaware corporate law only.** Contracts, tax and securities law are outside.
- **One version of the law**, with all acts enacted as of 1 October 2026. There is no history of earlier versions.
- **Some readings can be argued.** Where we saw it, the answer is "open".

[The full list](docs/limits.md), topic by topic.

## What comes next

1. **More court rulings.** This is where help matters most, and [there is a method for it](CONTRIBUTING.md#add-a-court-ruling).
2. **A Python package**, to use the checks without knowing Lean.
3. **An MCP server** (Model Context Protocol, the way AI assistants call outside tools). The assistant fills in the facts, GovLean applies the rules.
4. **Other states.**

The Python package and the MCP server do not exist yet.

## Contributing

We are open to criticism, and we need it. The most useful thing you can send is a wrong answer: the facts, what GovLean said, what it should say, and the words of the law that show it. You do not need to know Lean for that.

[`CONTRIBUTING.md`](CONTRIBUTING.md) explains how to report a wrong answer, fix a rule, add a ruling, or start another state.

## Licence

[Apache 2.0](LICENSE): you can use, change and sell it, if you keep the notices. It covers our code and text, not the words of the statute or of the rulings.

The full statute is not in this repository (8 Del. C. § 397). `python3 scripts/fetch_sources.py` downloads it from the official site. You only need it to check the quotes.
