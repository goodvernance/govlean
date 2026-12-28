# GovLean for Python

Delaware corporate law, as code. You enter the facts of a corporate act, and GovLean answers **yes**, **no** or **open**, with the words of the law behind it.
The rules are written in [Lean](https://lean-lang.org), and you do not need to know it.

**Work in progress.** Names of checks and fields can still change, and some rules are missing or wrong.

**This is not legal advice.** "Yes" means that the encoded rules are met, not that the act is safe.

## Install

```
pip install "govlean[mcp]"              # without [mcp] if you do not need the server for AI assistants
```

You need Python 3.11 or later, on a Mac with an Apple chip (macOS 15 or later) or on Linux with an Intel or AMD processor.

## Use it

```python
import govlean

govlean.checks()                    # {"option-grant": "Option grants", ...}: the 355 checks
govlean.form("board-act")           # the facts that this check needs, as a JSON Schema, and the rules it applies

# Two of the three directors signed by email. Did the board approve?
answer = govlean.check("board-act", {
    "total": 3,                                  # the board has three seats
    "inOffice": 3,                               # all three are filled
    "consentRestricted": False,                  # the charter and bylaws do not limit approval without a meeting
    "form": {"writtenConsent": {"signed": 2}},   # there was no meeting: two directors signed
})
answer.answer                       # "no". It can be "yes", "no" or "open"; for a duty "met", "missed" or "open"
for reason in answer.reasons:       # the rules that are not met or still open
    print(reason.status, reason.requirement, reason.section or reason.ruling, reason.quote)
answer.not_given                    # the facts you left out, and what the rules read instead
```

- **A fact that nobody knows** is `"unknown"`, whatever the fact is: a yes/no, a number, a day, a name, a list or a whole record. The answer is then firm only if it is the same for every value. If not, it is "open",
  and `reason.needs` names the unknown facts that the open point depends on. Never guess.
- **`None` usually means "there is none"**, such as no par value. The form says what each fact means.
- **A fact that you know in part** is `{"one_of": [1, 2]}`, or `{"one_of": {"from": "2026-05-01", "to": "2026-05-07"}}`. `answer.versions` then shows which values lead to which answer.
- **A day** is a `datetime.date` or `"2026-05-01"`.
- **Facts that the form does not accept** raise `govlean.FactsError`, which says what is wrong.
- `govlean.check_many([(name, facts), ...])` answers many at once. A refused question gives its `FactsError` in the list, and the others still get an answer.
- `govlean.version()` gives the version of the library and of the law. Keep it next to an answer that you store.

The facts stay on your computer: the package makes no network calls.

## Use it from an AI assistant

The package contains a server for MCP (Model Context Protocol), the way AI assistants call outside tools. The assistant fills in the facts, GovLean applies the rules, and you can check both.
It has three tools: `list_checks`, `get_form` and `check`. [Install the package](#install) with the option `mcp`, then add the server to the settings of your assistant:

```json
{"mcpServers": {"govlean": {"command": "/full/path/to/govlean-mcp"}}}
```

`which govlean-mcp` prints the path. The place of the settings depends on the assistant.

- **The server runs on your computer** and sends nothing out. Your assistant does see the facts, and may send them to the company that runs it.
- **Look at the facts that the assistant entered.** With every question it must list the facts that it assumed, and the list comes back with the answer. But only the assistant knows what it assumed, and it can leave something out.
- **A hosted server is coming soon**, for those who do not want to install anything. The facts will then go through that server. This one stays.

## Build it yourself

You need [Lean](https://lean-lang.org/install/). Then, from the root of [the repository](https://github.com/goodvernance/govlean):

```
pip install "./python[mcp]"
```

A built package works only on the kind of system that built it.

To use a program that you built yourself, set `GOVLEAN_CHECK` to the path of `check`.

## Licence

GovLean is under the Apache 2.0 licence. The program in the package also contains libraries that Lean links into it, each under its own licence: see `govlean/licenses` in the installed package.
