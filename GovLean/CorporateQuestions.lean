import GovLean.Registry
import GovLean.Theorems

/-!
# Ten corporate questions, from startups and other companies

Each question comes with facts about an invented company, then the same facts with one thing changed. `lake exe corporate-questions`
prints the answers. Only the question and the facts are written by hand: the yes or no, the reason and the quote all
come from the rules. To ask about your own company, change the numbers.
-/

namespace GovLean.CorporateQuestions
open GovLean.US.DE

structure Ask where
  /-- The facts in words. Nothing checks them against the record, so keep the two in step. -/
  facts : String
  verdict : Verdict
  /-- The rules behind a "no" or an open question. -/
  because : List Entry
  rules : Nat

def ask {α : Type} (facts : String) (rs : List (Rule α)) (a : α) : Ask where
  facts := facts
  verdict := check rs a
  because := match check rs a with
    | .valid => []
    | .defective ids | .deferToCounsel ids => (rs.filter (fun r => ids.contains r.id)).map Rule.entry
  rules := rs.length

structure Question where
  title : String
  asks : List Ask
  /-- What holds for every company, with the theorem that proves it. -/
  always : Option String := none
  /-- What the rules do not see. -/
  outside : String

/-! ## The company: three directors, 10,000,000 shares authorized, 8,000,000 issued, 1,000,000 promised -/

def allSigned : BoardAct := { total := 3, inOffice := 3, form := .writtenConsent 3, consentRestricted := false }

def vpGrant : OptionGrant where
  board := allSigned
  resolved := .ymd 2026 3 2
  grantedOn := .ymd 2026 3 2
  shares := 90000
  strike := 5000
  exercise := (.ymd 2026 3 2, some (.ymd 2036 3 1))
  termsStated := true
  par := some 1
  authorized := 10000000
  alreadyIssued := 8000000
  committed := 1000000
  charterAllows := some true
  recipient := "VP"
  authority := .board { shares := 90000, usedBefore := 0, period := (.ymd 2026 3 2, .ymd 2026 3 31) }

def vp : Question where
  title := "Can I give our new VP 1%?"
  asks := [
    ask "1% of the 9,000,000 shares issued or promised is 90,000 options. All three directors signed the grant on 2 March, at $0.50 a share."
      optionRules vpGrant,
    ask "The options are dated 2 February, like the offer letter. The board signed on 2 March."
      optionRules { vpGrant with grantedOn := .ymd 2026 2 2,
                                 authority := .board { shares := 90000, usedBefore := 0, period := (.ymd 2026 2 2, .ymd 2026 3 31) } },
    ask "Nobody checked whether the investors have a veto in the charter."
      optionRules { vpGrant with charterAllows := none },
    ask "1,950,000 shares are already promised, so only 50,000 are left."
      optionRules { vpGrant with committed := 1950000 }]
  outside := "the size of your option plan, the 409A valuation, securities law"

def ceoLimits : GrantDelegation where
  maxShares := some 500000
  grantPeriod := some (.ymd 2026 1 1, .ymd 2026 12 31)
  exercisePeriod := some (.ymd 2026 1 1, .ymd 2036 12 31)
  minStrike := some 5000
  delegate := "CEO"
  limitsSetByDelegate := false
  usedBefore := 100000

def ceoGrant : OptionGrant := { vpGrant with
  resolved := .ymd 2026 1 1, shares := 40000, recipient := "Engineer", recipientInBody := some false,
  authority := .delegated ceoLimits }

def ceo : Question where
  title := "Can our CEO grant options without going back to the board each time?"
  asks := [
    ask "The board let the CEO grant up to 500,000 options during 2026, at $0.50 or more. 100,000 are used. An engineer gets 40,000."
      optionRules ceoGrant,
    ask "The CEO grants the 40,000 to themself."
      optionRules { ceoGrant with recipient := "CEO" },
    ask "The board's resolution sets no maximum number."
      optionRules { ceoGrant with authority := .delegated { ceoLimits with maxShares := none } }]
  always := some "no grant by a delegate to themself ever passes, whatever the numbers (delegate_never_grants_to_self)"
  outside := "the limits in your option plan"

def silent : Question where
  title := "One of our three directors is not answering. Can the other two approve something by email?"
  asks := [
    ask "Two of the three directors sign by email."
      boardRules { allSigned with form := .writtenConsent 2 },
    ask "The same two hold a meeting instead, and both vote yes."
      boardRules { allSigned with form := .meeting 2 2 }]
  outside := "the notice that your bylaws ask for before a board meeting"

def twoFounders : BoardAct := { total := 2, inOffice := 2, form := .meeting 2 1, consentRestricted := false }

def deadlock : Question where
  title := "My co-founder and I are the whole board, and we disagree. Can one of us decide?"
  asks := [
    ask "Both attend. One votes yes, one votes no." boardRules twoFounders,
    ask "One stays away. The other holds the meeting alone and votes yes."
      boardRules { twoFounders with form := .meeting 1 1 }]
  always := some "a board split in half can pass nothing, whatever its size (even_split_board_deadlocks)"
  outside := "a casting vote or tie-breaker in your charter, and asking a court to appoint a custodian"

def alone : Question where
  title := "The other two directors quit. Can I act alone until we replace them?"
  asks := [
    ask "One director is left on a board of three seats, and signs a board consent."
      boardRules { allSigned with inOffice := 1, form := .writtenConsent 1 },
    ask "The same director uses the consent only to fill an empty seat."
      vacancyRules { classSeat := false, electorsInOffice := 1, yes := 1, otherwiseProvided := false },
    ask "With that seat filled, both directors sign."
      boardRules { allSigned with inOffice := 2, form := .writtenConsent 2 }]
  always := some "with half the seats or more empty and the usual quorum, a board can approve nothing by meeting or by consent, except filling seats (no_board_action_below_quorum)"
  outside := "seats that an investor or a class of stock has the right to fill"

def advisorShares : Issuance where
  board := allSigned
  resolved := .ymd 2026 3 2
  issuedOn := .ymd 2026 3 2
  shares := 20000
  price := 0
  par := some 1
  authorized := 10000000
  alreadyIssued := 8000000
  committed := 1000000
  recipient := "Advisor"
  authority := .board { shares := 20000, usedBefore := 0, period := (.ymd 2026 3 2, .ymd 2026 3 31), price := 0 }

def advisor : Question where
  title := "Can I give an advisor shares for free?"
  asks := [
    ask "20,000 shares with a par value of $0.0001, for nothing. The board signed." issuanceRules advisorShares,
    ask "The advisor pays par value: $2 in all."
      issuanceRules { advisorShares with
        price := 1
        authority := .board { shares := 20000, usedBefore := 0, period := (.ymd 2026 3 2, .ymd 2026 3 31), price := 1 } }]
  outside := "tax on shares sold below their value, securities law. Work already done can count as payment, if the board says so"

/-- 8,000,000 common votes and 2,000,000 preferred. One holder has 5,500,000 of the common. -/
def moreShares : Amendment where
  board := allSigned
  resolved := .ymd 2026 3 2
  setsForthAmendment := true
  declaresAdvisable := true
  noticeSetsForthAmendment := false
  route := .consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 3, charterForbids := false,
                      noticeToOthers := some true }
  electorate := ⟨10000000, 5500000, 0, 0⟩
  classes := [{ name := "Common", poll := ⟨8000000, 5500000, 0, 0⟩, changesAuthorized := true, changesPar := false,
                adverse := some false }]
  classesComplete := some true
  charterVote := none
  charterClassVotes := []
  protections := []
  filed := .ymd 2026 3 4

/-- The amendment rules, and the duty to tell the holders who did not sign. -/
def amendmentAndNotice : List (Rule Amendment) :=
  amendmentRules ++ consentDuties.map (·.onSome (·.route.consent?))

def authorize : Question where
  title := "We are running out of shares. I hold 55% of the votes. Can I authorize more by signing alone?"
  asks := [
    ask "The board resolved first. I signed for 5,500,000 of 10,000,000 votes (8,000,000 common, 2,000,000 preferred) to add common stock, and we told the others."
      amendmentAndNotice moreShares,
    ask "We told nobody."
      amendmentAndNotice { moreShares with
        route := .consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 3, charterForbids := false,
                            noticeToOthers := some false } },
    ask "The amendment adds preferred stock too, and no preferred holder signed."
      amendmentAndNotice { moreShares with
        classes := moreShares.classes ++ [{ name := "Preferred", poll := ⟨2000000, 0, 0, 0⟩, changesAuthorized := true,
                                            changesPar := false, adverse := some false }] },
    ask "I signed before the board resolved."
      amendmentAndNotice { moreShares with resolved := .ymd 2026 3 4 }]
  outside := "investor vetoes outside the charter. Not telling the others breaks the law, but the statute does not say that it undoes the vote"

def cofounder : DirectorRemoval where
  poll := ⟨10000000, 6000000, 0, 0⟩
  cause := some false
  classified := false
  route := .consent { firstDelivered := .ymd 2026 3 2, sufficientOn := .ymd 2026 3 2, charterForbids := false }

def remove : Question where
  title := "Can I vote my co-founder off the board?"
  asks := [
    ask "I hold 60% of the votes and sign a consent. No cause given." removalRules cofounder,
    ask "I hold exactly 50%."
      removalRules { cofounder with poll := ⟨10000000, 5000000, 0, 0⟩ },
    ask "The seat belongs to a class of stock that my co-founder controls."
      removalRules { cofounder with classPoll := some ⟨2000000, 0, 0, 0⟩ },
    ask "The board has staggered terms."
      removalRules { cofounder with classified := true }]
  always := some "half the votes are never enough, unless a class of stock elects that seat by itself (half_never_removes)"
  outside := "a voting agreement that promises the seat. Losing the seat does not take away the job or the shares"

def lateFix : Ratification where
  board := allSigned
  resolved := .ymd 2026 3 2
  statesAct := true
  statesDate := true
  statesShares := none
  statesFailure := true
  statesApproval := true
  stockholderVoteNeeded := false
  noValidStock := false
  route := none
  groups := []
  groupsComplete := none
  metOlderBoardRules := some true

def forgot : Question where
  title := "We granted options last year and the board never approved them. Can we fix it?"
  asks := [
    ask "The grant as it stands: 40,000 options given on 3 February 2025, first approved by the board on 2 March 2026."
      optionRules { vpGrant with shares := 40000, grantedOn := .ymd 2025 2 3,
                                 authority := .board { shares := 40000, usedBefore := 0,
                                                       period := (.ymd 2025 2 3, .ymd 2026 3 31) } },
    ask "The board ratifies the old grant. Its resolution states the grant, its date, what went wrong and that it approves."
      ratificationRules lateFix,
    ask "The resolution does not say what went wrong."
      ratificationRules { lateFix with statesFailure := false },
    ask "The mistake was a different one: shares issued beyond the authorized number. The stockholders were not asked."
      ratificationRules { lateFix with statesShares := some true, stockholderVoteNeeded := true, groupsComplete := some true }]
  outside := "the notice of the ratification that must go to stockholders (§204(g)), the filing in Delaware that some cases need, tax"

def sale : Merger where
  board := allSigned
  resolved := .ymd 2026 3 2
  declaresAdvisable := true
  agreementFinal := some true
  noticeHasAgreementOrSummary := false
  route := .consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 3, charterForbids := false }
  electorate := ⟨10000000, 6000000, 0, 0⟩
  charterVote := none
  charterClassVotes := []
  filed := .ymd 2026 3 20

def sell : Question where
  title := "Can we sell the company if 60% of the stockholders agree?"
  asks := [
    ask "A merger. The board approved the final agreement, then holders of 60% signed." mergerRules sale,
    ask "The charter also asks for a majority of the preferred, and 40% of it agreed."
      mergerRules { sale with charterClassVotes := [{ needed := .majority, poll := ⟨2000000, 800000, 0, 0⟩ }] },
    ask "The board approved a term sheet. The agreement was written afterwards, and the board never ratified it."
      mergerRules { sale with agreementFinal := some false, ratifiedBeforeEffective := some false }]
  outside := "fairness and conflicts of interest, appraisal rights and notices to the other 40%, drag-along agreements"

def questions : List Question :=
  [vp, ceo, silent, deadlock, alone, advisor, authorize, remove, forgot, sell]

def answers (q : Question) : List Verdict := q.asks.map (·.verdict)

end GovLean.CorporateQuestions
