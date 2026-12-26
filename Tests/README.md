# The tests

Three groups that do not depend on each other. Run one with `scripts/verify.sh unit`, or all of them with `scripts/verify.sh`.

| Group | What it tests | Internet |
|---|---|---|
| `Unit/` | One rule at a time, in Lean: a lawful case, a broken one, both sides of each limit. They run while Lean builds, together with every proof. Also `lake test` | No |
| `Integration/` | The programs as a user runs them: their printed output, the [question bank](../bank/README.md), the [trap cases and the questions that courts decided](../cases/README.md), the [Python package](../python/README.md), its MCP server (needs `pip install "mcp>=2.4,<3"`, skipped without it), and whether `SPEC.md` is up to date | No |
| `Statute/` | Every quote against the official text, word for word; whether our text is the version in the manifest; whether `COVERAGE.md` is up to date | Downloads about 1 MB the first time |

GitHub runs them on every pull request, in two jobs: the first two groups together, and `Statute` alone. `Statute` can fail for a reason that has nothing to do with a change: the official site is down, or
Delaware amended the law. In the second case the rules of the sections it names need a review. It also runs every Monday, to notice an amendment early.

A release also runs `scripts/test_wheel.sh`: it installs the built Python package on a machine without Lean, and asks it the questions of `bank/` and `cases/`.

Where to add a test:

- **A rule:** `Unit/<file of the rule>.lean`, and a wrong version of the rule in `scripts/mutants/`.
- **A program or an output format:** `Integration/`, with the expected output in `examples/`.
- **A quote in a new place:** `Statute/test_quotes.py`.

`scripts/mutate.py` tests the tests: it makes one small error at a time in a rule and expects the build to fail. It is slow, so it is run by hand: `--changed` after changing a rule or a
test runs only the errors that the change affects, and all of them take about an hour.
