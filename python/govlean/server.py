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
3. If the form requires a fact that the user did not give, ask the user first.
4. `check`: enter what the user or their documents say. For what nobody can tell you:
   - A yes/no fact, or a day that can also be "never": null, or {{"one_of": [true, false]}} where null is not allowed.
   - Any other fact: null, or leaving it out, usually means "there is none", such as no par value or no greater vote in the charter. Do that only if you know it. If not, enter {{"one_of": [null, <a possible value>]}}.
   - At most 1,000 combinations of "one_of" are tried, so you may have to pick a value, such as the size of the board.
   Name in `assumed` every fact that you picked, or took to be none, without being told. A usual or likely value is an assumption too, and so is a "one_of" that leaves out possible values.
5. Report the answer as GovLean gives it. Quote the law word for word, with its section or ruling. Say which facts were assumed and which are still missing. An answer with assumed facts is a "what if", not an answer about the user's company.

"open" is an answer: say what would settle it. "yes" means that the encoded rules are met, not that the act is safe. This is not legal advice."""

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
    """Apply a check to facts in the shape that `get_form` gives. A yes/no fact that nobody knows is null, or {"one_of": [true, false]} where null is not allowed.
    For most other facts null means "there is none": if nobody knows, enter {"one_of": [null, <a possible value>]}.

    `assumed` names every fact that you picked, or took to be none, without the user or a document saying so, such as "board.total". Give [] only if there is none.

    `reasons` are the rules not met or still open, with the words of the law. `not_given` are the facts left out, and what the rules read instead."""
    try:
        return {"assumed": assumed} | asdict(govlean.check(name, facts))
    except govlean.FactsError as e:
        raise ToolError(str(e)) from None


def main() -> None:
    server.run()
