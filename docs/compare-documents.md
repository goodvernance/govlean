# Comparing a charter, bylaws and the statute

With [Lean](https://lean-lang.org/install/) installed:

```
lake exe compare examples/acme.json
```

```
  A vote to remove a director for cause: of 1000 votes, 301 are for and 299 against, 400 are absent. Is the director removed?
    charter: no
    bylaws: yes
```

Nobody tells the checker that two texts conflict. You enter what each one says, and it looks for a situation on which they
give opposite answers. Every scenario it prints is proved to be a real contradiction between the two texts as entered. If it finds none, it says
"no conflict" only when it can also prove that no situation at all separates the charter from the bylaws; otherwise it leaves the question open.
Against the statute, only the situations it tries are covered.

[`examples/acme.json`](../examples/acme.json) shows the format. Each document has these fields, all optional; a missing field means that the document is silent.

| Field | Values |
|---|---|
| `removal` | `vote`; `without_cause`: `false` if directors can be removed only for cause |
| `yearly_elections` | `value`: `false` if the board is divided into classes |
| `written_consent`, `board_amends_bylaws`, `stockholders_fill_vacancies` | `allowed` |
| `special_meetings` | `board`, `chair`, `ceo`, `president`: `true` or `false`; `holders`: `"1/10"` or `"never"` |
| `stockholders_amend_bylaws` | `vote` |
| `cumulative_voting` | `true` or `false` |
| `unclear` | topics that the document addresses, but whose answer turns on a fact you do not have; a question, never a conflict |

A `vote` is `"outstanding 2/3"`, `"present 1/2"`, `"cast 1/2"` or `"never"`; `1/2` means more than half. Any topic can carry a `quote`, and
`"yields": ["law"]` or `["charter"]` if its clause gives way ("except as otherwise required by law"). Such words avoid the conflict; the difference is then listed apart, because someone who reads only the lower text would be misled. `"charter": null` means that nobody read it.
`--lines FILE.jsonl` takes one company per line and prints JSON. Reading the documents is up to you: this tool starts from what they say.
