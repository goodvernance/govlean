# GovLean

GovLean is Delaware corporate law, codified as rules that a computer can check.

You describe what a company did, or wants to do: grant options, remove a director, change its charter, sell itself. GovLean answers **yes**, **no** or **open**, and shows the words of the law behind
every "no" and every open point. You can call it from Python, or let your AI assistant call it.

**Work in progress, built in public.** You can use the rules and the tests today. Names of checks and fields can still change, and some rules are missing or wrong: see the [known limits](#known-limits).
If you find one, [tell us](CONTRIBUTING.md).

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

## Why GovLean

Everybody who checks a corporate act reads the same law, and interprets it again. We think this should be done once, in the open, and in one standard form that any program or LLM can call.

- **Consistent.** Same facts, same answer, every time and for everybody.
- **Traceable.** Every "no" quotes the statute or a court ruling, word for word. If you disagree, you know exactly with what.
- **Clear about what is missing.** If a fact is unknown, or the law leaves the point to a judge, the answer is "open".
- **Verified in the open.** Each rule stands next to the sentence it comes from, so everybody can review it. When a rule is wrong, it is fixed once, for everybody, with a test.

**Our mission.** The team behind GovLean is building the open-source foundation for a world where software can automatically check any corporate decision against the law and the company's own governance rules.

## What you can do with it

- **Check a corporate act**, before or after it happens. There are 355 checks: stock and options, dividends, board and stockholder votes, written consents, charter amendments, mergers, dissolution and more.
- **Ask "what if".** Change one fact and see if the answer changes.
- **See what is missing.** An open answer lists what you still have to find out.
- **Compare documents.** Check bylaws against the statute, or [find where a charter and its bylaws contradict each other](docs/compare-documents.md).
- **Test your own tool** with our questions: [309 short ones](bank/README.md), [68 trap cases and 67 from recent court decisions](cases/README.md).

## Install

```
pip install "govlean[mcp]"
```

The package is [on PyPI](https://pypi.org/project/govlean/). You need Python 3.11 or later, on a Mac with an Apple chip (macOS 15 or later) or on Linux with an Intel or AMD processor. Leave out `[mcp]` if you do not need the server for AI assistants.
On another system you can [build it yourself](python/README.md#build-it-yourself).

## Use it from Python

A stockholder with 55% of the votes signs a written consent to remove a director. Is the director out?

```python
import govlean

facts = {
    "route": {"consent": {"firstDelivered": "2026-12-14", "sufficientOn": "2026-12-14",
                          "charterForbids": False, "noticeToOthers": True}},
    "poll": {"outstanding": 100, "yes": 55, "no": 0},
    "classified": False,        # the board has no staggered terms
    "cause": False,
}
govlean.check("director-removal", facts).answer             # "yes"
```

What if the board has staggered terms?

```python
answer = govlean.check("director-removal", facts | {"classified": True})
answer.answer                   # "no"
answer.reasons[0].section       # "141(k)(1)"
answer.reasons[0].quote         # "Unless the certificate of incorporation otherwise provides, in the case of a corporation
                                #  whose board is classified ..., stockholders may effect such removal only for cause"
```

And if nobody knows?

```python
govlean.check("director-removal", facts | {"classified": {"one_of": [True, False]}}).answer     # "open"
```

`govlean.checks()` lists all checks, and `govlean.form("director-removal")` says which facts one of them needs. [More about the Python package](python/README.md).

## Use it from an AI assistant

GovLean has a server for MCP (Model Context Protocol), the way AI assistants call outside tools. Add it to the settings of your assistant:

```json
{"mcpServers": {"govlean": {"command": "/full/path/to/govlean-mcp"}}}
```

`which govlean-mcp` prints the path. Then ask in plain English, for example: "Our biggest investor holds 55% and signed a consent that removes our chairman. Does it work? Use GovLean."

1. The assistant picks the checks that fit, and reads which facts they need.
2. It fills in what you said, and lists the facts that it assumed. The list can be incomplete.
3. GovLean applies the rules, and the assistant shows you the answer with the words of the law.

The server runs on your computer, and nothing is sent to us. Your assistant does see the facts. Always look at the facts it entered, also those that it did not list: the answer is only as good as they are. [More about the server](python/README.md#use-it-from-an-ai-assistant).

Any other language: [facts go in as JSON, and the answer comes out as JSON](docs/use-from-a-program.md).

## How far you can trust it

1,381 rules, 355 checks. Four questions, and they are not the same:

| Question | Answer |
|---|---|
| **Coverage**: how much of the statute is there? | 163 of its 204 sections have something to check. All 163 have rules, and we judge each to be mostly covered. [`COVERAGE.md`](COVERAGE.md) lists what is left out, section by section. |
| **Soundness**: does the program apply its rules correctly? | Yes, and this is mathematically proved. It never says "yes" when an encoded rule is broken, and never "no" when all are met. |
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

1. **Improve what is there.** More court rulings, and checks for the common disputes that have none. Rulings are where help matters most, and
   [there is a method for it](CONTRIBUTING.md#add-a-court-ruling).
2. **More states.** The corporate law of other US states, beside Delaware.
3. **A hosted MCP server** (coming soon), so that you can use GovLean from an AI assistant with nothing to install.

## Contributing

We are open to criticism, and we need it. The most useful thing you can send is a wrong answer: the facts, what GovLean said, what it should say, and the words of the law that show it. You do not need to know Lean for that.

[`CONTRIBUTING.md`](CONTRIBUTING.md) explains how to report a wrong answer, fix a rule, add a ruling, or start another state.

## Under the hood

The rules are written in [Lean](https://lean-lang.org), a programming language made for mathematical proofs. You do not need to know it to use GovLean.

- **The statute.** The core is a faithful mapping of its text. We do not add a condition that it does not have.
- **Case law.** Sometimes a court adds a condition that is not in the statute. 22 rules come from such rulings. Their names start with `case.`, and [each one names its ruling](docs/rulings.md).
- **Proofs.** Lean can also prove something about every Delaware company at once. For example: half the votes never remove a director, unless a class elects that seat by itself.
  [What we proved so far](docs/theorems.md).

With Lean installed, `lake exe corporate-questions` answers [ten questions from startups and other companies](docs/corporate-questions.md), and `lake exe check --list` lists the checks.
To build on the rules themselves, see [`docs/extend.md`](docs/extend.md).

## Licence

[Apache 2.0](LICENSE): you can use, change and sell it, if you keep the notices. It covers our code and text, not the words of the statute or of the rulings.

The full statute is not in this repository (8 Del. C. § 397). `python3 scripts/fetch_sources.py` downloads it from the official site. You only need it to check the quotes.
