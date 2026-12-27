# Do your charter and your bylaws agree?

A company has a charter, filed with the state, and bylaws, its internal rules. They are often written years apart, by different people. A contradiction between them may go unnoticed until a vote is contested.

Take an invented company, Acme. Its two documents say:

| | On removing a director | On calling a special meeting |
|---|---|---|
| **Charter** | "a majority of the outstanding shares" | "by the board of directors and by no other person" |
| **Bylaws** | "a majority of the shares present at a meeting" | "at the request of holders of one tenth of the shares" |

Each clause is clear when it is read alone. GovLean looks for situations where the two give opposite answers. Here it finds:

| The situation | Charter | Bylaws |
|---|---|---|
| Of 1,000 votes, 301 are for removing a director, 299 are against and 400 are absent. Is the director out? | No | Yes |
| Holders of 100 votes out of 1,000 ask for a special meeting. Do they get it? | No | Yes |

It compares the bylaws with the law in the same way. Acme's bylaws say that stockholders "may act only at a meeting". The law lets them act by written consent, unless the charter says otherwise, and Acme's charter does not.

The comparison covers eight topics: removing directors, yearly elections, written consents, special meetings, whether the board can change the bylaws, whether the stockholders can, whether the stockholders can fill an empty seat, and cumulative voting.
A clause on something else is not seen. GovLean does not read the documents: a person, or an AI assistant, enters what each one says.

## For developers

With [Lean](https://lean-lang.org/install/) installed, `lake exe compare examples/acme.json` prints [the full result](../examples/acme.txt).

Every scenario it prints is proved to be a real contradiction between the two texts as entered. If it finds none, it says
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
