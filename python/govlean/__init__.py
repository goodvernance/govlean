"""Delaware corporate law, as code.

The rules are in the program `check`, written in Lean. This module hands it the facts and reads the answer; it knows nothing about the law.
"""
import json, os, pathlib, subprocess
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from datetime import date
from typing import Any

__all__ = ["Answer", "FactsError", "NotGiven", "Reason", "check", "check_many", "checks", "form", "version"]


class FactsError(ValueError):
    """The program refused the question: no such check, an unknown fact, or a required one that is missing."""


@dataclass(frozen=True)
class Reason:
    """A rule that is not met, or that the facts leave open."""
    rule: str
    status: str  # "not met" or "to settle"
    requirement: str
    quote: str
    section: str | None = None  # a rule comes from the statute (section) or from a court (ruling)
    ruling: str | None = None
    needs: tuple[str, ...] = ()  # for an open point: the facts entered as "unknown" that the rule uses


@dataclass(frozen=True)
class NotGiven:
    """An optional fact that nobody entered, and what the rules read instead."""
    fact: str
    read_as: Any
    means: str | None = None
    answer_if_true: str | None = None  # only where filling in this fact alone was tried
    answer_if_false: str | None = None


@dataclass(frozen=True)
class Answer:
    check: str
    answer: str  # "yes", "no" or "open"; for a duty "met", "missed" or "open"
    meaning: str
    rules_checked: int
    reasons: tuple[Reason, ...]
    not_given: tuple[NotGiven, ...]
    versions: tuple[dict, ...] = ()  # for facts entered as {"one_of": ...}: which values lead to which answer

    def __bool__(self):
        raise TypeError('an answer can be open, so it is not true or false: compare .answer with "yes"')


def version() -> dict[str, str]:
    """The version of the library, and the version of the law behind the rules."""
    return json.loads(_run("--version"))


def checks() -> dict[str, str]:
    """The name and title of every check."""
    return {c["name"]: c["title"] for c in map(json.loads, _lines(_run("--forms")))}


def form(name: str) -> dict[str, Any]:
    """What a check needs: `facts` is a JSON Schema, `rules` the rules it applies, `answers` what it can answer."""
    return json.loads(_run("--form", name))


def check(name: str, facts: Mapping[str, Any]) -> Answer:
    """Apply a check to the facts. Raises FactsError if the program refuses them."""
    [answer] = check_many([(name, facts)])
    if isinstance(answer, FactsError):
        raise answer
    return answer


def check_many(questions: Iterable[tuple[str, Mapping[str, Any]]]) -> list[Answer | FactsError]:
    """Apply many checks in one go, in order. A refused question gives its FactsError in the list, so that the others still get an answer."""
    lines = [json.dumps({"check": name, "facts": facts}, default=_day, allow_nan=False) for name, facts in questions]
    replies = _lines(_run("--lines", "-", input="\n".join(lines)))
    assert len(replies) == len(lines)
    return [_answer(json.loads(r)) for r in replies]


def _answer(reply: dict[str, Any]) -> Answer | FactsError:
    if "error" in reply:
        return FactsError(reply["error"])
    return Answer(**reply | {
        "reasons": tuple(Reason(**r | {"needs": tuple(r.get("needs", ()))}) for r in reply["reasons"]),
        "not_given": tuple(NotGiven(**n) for n in reply["not_given"]),
        "versions": tuple(reply.get("versions", ()))})


def _day(value: Any) -> str:
    if isinstance(value, date):
        return value.isoformat()
    raise TypeError(f"{value!r} cannot be written as JSON")


def _lines(text: str) -> list[str]:
    return [line for line in text.split("\n") if line]  # not splitlines(): it also splits on characters that can be inside a quote


def _run(*arguments: str, input: str = "") -> str:
    program = os.environ.get("GOVLEAN_CHECK") or pathlib.Path(__file__).parent / "bin" / "check"
    try:
        out = subprocess.run([program, *arguments], input=input, capture_output=True, encoding="utf-8")
    except FileNotFoundError:
        raise RuntimeError(f"{program} not found. Build it with `lake build check` and set GOVLEAN_CHECK to its path") from None
    if out.returncode:
        raise FactsError(out.stderr.strip())
    return out.stdout
