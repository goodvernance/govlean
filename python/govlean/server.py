"""GovLean as an MCP server: three tools for an AI assistant, which fills in the facts and lets the program apply the rules.

`main` runs it on the user's own computer. The server keeps nothing between two calls, so the same `server` can also be hosted.
"""
import logging
from dataclasses import asdict
from typing import Any

import govlean
from mcp.server import MCPServer
from mcp.server.mcpserver.exceptions import ToolError
from mcp_types import ToolAnnotations

VERSION = govlean.version()
INSTRUCTIONS = f"""\
GovLean applies the rules of the {VERSION["law"]}, with all acts enacted as of {VERSION["enacted_as_of"]}, to the facts of a corporate act. You supply the facts, GovLean applies the rules.

1. `list_checks`: pick every check that fits the question. If none fits, say that GovLean has no check for it, and do not present your own view as GovLean's.
2. `get_form`: read what each fact means before you fill it in.
3. If a fact that matters is missing, ask the user first.
4. `check`: enter what the user or their documents say.
   - For a fact that nobody can tell you, enter "unknown" in its place, whatever the fact is: a yes/no, a number, a day, a name, a list or a whole record. Do not pick a value. The answer is then firm only if it is the same for every value.
   - null, or leaving a fact out, usually means "there is none", such as no par value or no greater vote in the charter. Do that only if you know it. If not, enter "unknown".
   - For a fact known in part, enter {{"one_of": [<value>, <value>]}}.
   Name in `assumed` every fact that you picked, or took to be none, without being told. A usual or likely value is an assumption too, and so is a "one_of" that leaves out possible values. A fact entered as "unknown" is not an assumption.
5. Report the answer as GovLean gives it. Quote the law word for word, with its section or ruling. Say which facts were assumed and which are still missing. An answer with assumed facts is a "what if", not an answer about the user's company.

"open" is an answer: say what would settle it. `needs` names the unknown facts behind an open point: these are the questions to ask next. "yes" means that the encoded rules are met, not that the act is safe. This is not legal advice."""

# Below WARNING the library logs the text of refused calls, and that can contain the user's facts. Set here, so that it holds wherever the server runs.
logging.getLogger("mcp").setLevel(logging.WARNING)

server = MCPServer("govlean", title="GovLean", version=VERSION["govlean"], instructions=INSTRUCTIONS)
READS_ONLY = ToolAnnotations(read_only_hint=True, idempotent_hint=True, open_world_hint=False)


@server.tool(annotations=READS_ONLY)
def list_checks() -> str:
    """Names and titles of all checks, one per kind of corporate act, claim or duty. Several can fit one question."""
    return "\n".join(f"{name}: {title}" for name, title in govlean.checks().items())


@server.tool(annotations=READS_ONLY, structured_output=False)
def get_form(name: str) -> dict[str, Any]:
    """The facts that a check needs, as a JSON Schema with the meaning of each fact, and the answers it can give."""
    try:
        return govlean.form(name)
    except govlean.FactsError as e:
        raise ToolError(str(e)) from None


@server.tool(annotations=READS_ONLY, structured_output=False)
def check(name: str, facts: dict[str, Any], assumed: list[str]) -> dict[str, Any]:
    """Apply a check to facts in the shape that `get_form` gives. A fact that nobody knows is "unknown", whatever the fact is.
    null, or leaving a fact out, usually means "there is none": do not use it for a fact that nobody knows.

    `assumed` names every fact that you picked, or took to be none, without the user or a document saying so, such as "board.total". Give [] only if there is none.

    `reasons` are the rules not met or still open, with the words of the law, and in `needs` the unknown facts that would settle them. `not_given` are the facts left out, and what the rules read instead."""
    try:
        return {"assumed": assumed} | asdict(govlean.check(name, facts))
    except govlean.FactsError as e:
        raise ToolError(str(e)) from None


def main() -> None:
    server.run()
