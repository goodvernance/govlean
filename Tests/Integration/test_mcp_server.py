"""The MCP server, as an assistant sees it. Needs the library `mcp` (`pip install "mcp>=2.4,<3"`), and is skipped without it."""
import asyncio, importlib.util, json, unittest
from dataclasses import asdict
import govlean
from questions import ROOT

GRANT = json.loads((ROOT / "examples/grant.json").read_text())


@unittest.skipUnless(importlib.util.find_spec("mcp"), "the library mcp is not installed")
class McpServer(unittest.TestCase):
    def call(self, tool, **arguments):
        from govlean.server import server
        from mcp import Client

        async def ask():
            async with Client(server) as client:
                return await client.call_tool(tool, arguments)
        return asyncio.run(ask())

    def test_lists_every_check(self):
        self.assertEqual(len(self.call("list_checks").content[0].text.split("\n")), len(govlean.checks()))

    def test_form(self):
        self.assertEqual(json.loads(self.call("get_form", name="option-grant").content[0].text), govlean.form("option-grant"))

    def test_same_answer_as_the_package(self):
        got = json.loads(self.call("check", name="option-grant", facts=GRANT, assumed=["board.total"]).content[0].text)
        self.assertEqual(got, {"assumed": ["board.total"]} | json.loads(json.dumps(asdict(govlean.check("option-grant", GRANT)))))

    def test_an_unknown_fact_is_named(self):
        facts = GRANT | {"grantedOn": GRANT["resolved"], "alreadyIssued": "unknown"}
        got = json.loads(self.call("check", name="option-grant", facts=facts, assumed=[]).content[0].text)
        self.assertEqual((got["answer"], [r["needs"] for r in got["reasons"]]), ("open", [["alreadyIssued"]]))

    def test_assumptions_must_be_stated(self):
        self.assertTrue(self.call("check", name="option-grant", facts=GRANT).is_error)

    def test_a_refusal_says_why_and_no_fact_is_logged(self):
        with self.assertNoLogs(level="INFO"):  # as on a host that logs everything from INFO up
            refused = self.call("check", name="option-grant", facts=GRANT | {"grantedOn": "soon"}, assumed=[])
        self.assertTrue(refused.is_error)
        self.assertIn("not a date", refused.content[0].text)


if __name__ == "__main__":
    unittest.main()
