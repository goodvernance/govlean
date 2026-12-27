"""Two of our three directors said yes. Did the board approve? It depends on how they said it."""
import textwrap
import govlean

BOARD = {
    "total": 3,                  # the board has three seats
    "inOffice": 3,               # all three are filled
    "consentRestricted": False,  # the charter and bylaws do not limit approval without a meeting
}


def show(what_happened, form):
    answer = govlean.check("board-act", BOARD | {"form": form})
    if answer.answer == "yes":
        why = f"{answer.rules_checked} rules checked, all met"
    elif answer.versions:  # a fact that is known only in part: the answer for each value
        why = " ".join(f"If {v['first']['form.writtenConsent.signed']} signed: {v['answer']}." for v in answer.versions)
    else:
        why = " ".join(f'§{r.section}: "{r.quote}"' for r in answer.reasons)
    print(f"\n{what_happened}")
    print(textwrap.fill(why, 64, initial_indent=f"  {answer.answer.upper():6}", subsequent_indent=" " * 8))


print("Two of our three directors said yes. Did the board approve?")
show("They signed by email.", {"writtenConsent": {"signed": 2}})
show("They signed by email. Perhaps the third director did too.", {"writtenConsent": {"signed": {"one_of": [2, 3]}}})
show("They held a meeting, and both voted yes.", {"meeting": {"present": 2, "yes": 2}})
