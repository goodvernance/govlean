import GovLean.Theorems

/-!
# Controls

Lawful acts that must be accepted, and one-fact changes that must each trip exactly one rule.
Without these, a rule list that rejected everything would still satisfy every "must fail" replay.
All facts here are invented.
-/

namespace GovLean.Tests
open GovLean.US.DE

def goodBoard : BoardAct := { total := 5, inOffice := 5, form := .meeting 4 3, consentRestricted := false }

example : check boardRules goodBoard = .valid := by decide
example : check boardRules { goodBoard with form := .meeting 2 2 } = .defective ["141b.quorum"] := by decide
example : check boardRules { goodBoard with form := .meeting 4 2 } = .defective ["141b.vote"] := by decide
example : check boardRules { goodBoard with form := .writtenConsent 4 } =
    .defective ["141f.consent"] := by decide
example : check boardRules { goodBoard with form := .meeting 1 1, quorum := some (.atLeast 1 5) } =
    .defective ["141b.quorum-floor"] := by decide

def goodAmendment : Amendment where
  board := goodBoard
  resolved := .ymd 2026 3 2
  route := .meeting { recordFixed := some (.ymd 2026 3 2, .ymd 2026 4 1),
                      noticeGiven := .ymd 2026 4 10, held := .ymd 2026 5 12,
                      special := true, purposeStated := true }
  setsForthAmendment := true
  declaresAdvisable := true
  noticeSetsForthAmendment := true
  classesComplete := some true
  charterVote := none
  charterClassVotes := []
  protections := []
  electorate := ⟨1000, 600, 100, 50⟩
  classes := [{ name := "Series A", poll := ⟨200, 150, 0, 0⟩, changesAuthorized := true,
                changesPar := false, adverse := some false }]
  filed := .ymd 2026 5 13

example : check amendmentRules goodAmendment = .valid := by decide
example : check amendmentRules { goodAmendment with electorate := ⟨1000, 500, 100, 50⟩ } =
    .defective ["242b1.majority"] := by decide
example : check amendmentRules { goodAmendment with filed := .ymd 2026 5 11 } =
    .defective ["242b1.order"] := by decide
example : check amendmentRules { goodAmendment with protections := [.stock (.atLeast 2 3)] } =
    .defective ["242b4.supermajority"] := by decide
example : check amendmentRules { goodAmendment with
    classes := [{ name := "Series A", poll := ⟨200, 90, 0, 0⟩, changesAuthorized := false,
                  changesPar := false, adverse := none }] } =
    .deferToCounsel ["242b2.class-vote"] := by decide
/-- The same amendment by written consent. -/
example : check amendmentRules { goodAmendment with
    route := .consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 5 2, charterForbids := false } } = .valid := by
  decide
example : check amendmentRules { goodAmendment with
    route := .consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 5 3, charterForbids := false } } =
    .defective ["228c.sixty-days"] := by decide

def goodMerger : Merger where
  board := goodBoard
  resolved := .ymd 2026 3 2
  declaresAdvisable := true
  noticeHasAgreementOrSummary := true
  charterVote := none
  charterClassVotes := []
  agreementFinal := some true
  route := goodAmendment.route
  electorate := ⟨1000, 501, 499, 0⟩
  filed := .ymd 2026 6 1

example : check mergerRules goodMerger = .valid := by decide
/-- Fifteen days' notice is enough for an ordinary meeting but not for a merger. -/
example : check mergerRules { goodMerger with
    route := .meeting { recordFixed := none, noticeGiven := .ymd 2026 4 27,
                         held := .ymd 2026 5 12, special := true, purposeStated := true } } =
    .defective ["251c.twenty-days"] := by decide

def goodIssuance : Issuance where
  board := goodBoard
  resolved := .ymd 2026 1 5
  issuedOn := .ymd 2026 2 1
  shares := 1000
  price := 50000
  par := some 1
  authorized := 10000000
  alreadyIssued := 8000000
  committed := 500000
  recipient := "Employee"
  recipientInBody := some false
  authority := .delegated { maxShares := some 50000, period := some (.ymd 2026 1 5, .ymd 2026 12 31),
                            minPrice := some 40000, delegate := "CEO", limitsSetByDelegate := false,
                            usedBefore := 0 }

example : check issuanceRules goodIssuance = .valid := by decide
/-- A committee decides, and the recipient sits on it. -/
example : check issuanceRules { goodIssuance with recipientInBody := some true } = .deferToCounsel ["152b.no-self-issue"] := by decide
example : check issuanceRules { goodIssuance with recipientInBody := none } = .deferToCounsel ["152b.no-self-issue"] := by decide
example : check issuanceRules { goodIssuance with recipient := "CEO" } =
    .defective ["152b.no-self-issue"] := by decide
example : check issuanceRules { goodIssuance with alreadyIssued := 10000000 } =
    .defective ["161.authorized"] := by decide
example : check issuanceRules { goodIssuance with 
    authority := .delegated { maxShares := some 50000, period := none, minPrice := some 40000,
                              delegate := "CEO", limitsSetByDelegate := false, usedBefore := 0 } } =
    .defective ["152b.limits-fixed"] := by decide

def goodCombination : Combination where
  becameInterested := .ymd 2025 1 10
  combination := .ymd 2026 1 10
  priorBoardApproval := false
  votingStock := 1000
  ownedOnCrossing := 200
  boardApproved := true
  atMeeting := true
  othersOutstanding := 800
  othersYes := 534
  exempt := some false

example : check combinationRules goodCombination = .valid := by decide
example : check combinationRules { goodCombination with othersYes := 533 } =
    .defective ["203a.moratorium"] := by decide
example : check combinationRules { goodCombination with atMeeting := false } =
    .defective ["203a.moratorium"] := by decide

/-- 82 of 100, and an employee plan holds 5: without the plan, more than 85%. It turns on what the employees can decide. -/
def tendered (plan : Option Nat) (confidential : Option Bool) : Combination :=
  { goodCombination with atMeeting := false, votingStock := 100, ownedOnCrossing := 82, planShares := plan, planConfidential := confidential }
example : check combinationRules (tendered (some 5) none) = .deferToCounsel ["203a.moratorium"] := by decide
example : check combinationRules (tendered (some 5) (some false)) = .valid := by decide
example : check combinationRules (tendered (some 5) (some true)) = .defective ["203a.moratorium"] := by decide
example : check combinationRules (tendered (some 3) none) = .defective ["203a.moratorium"] := by decide
/-- Nobody said how much the plan holds: it matters only if its employees cannot decide. -/
example : check combinationRules (tendered none (some false)) = .deferToCounsel ["203a.moratorium"] := by decide
example : check combinationRules (tendered none (some true)) = .defective ["203a.moratorium"] := by decide
/-- No plan. -/
example : check combinationRules (tendered none none) = .defective ["203a.moratorium"] := by decide
example : check combinationRules (tendered (some 0) (some false)) = .defective ["203a.moratorium"] := by decide

def goodRatification : Ratification where
  board := goodBoard
  resolved := .ymd 2026 3 2
  statesAct := true
  statesDate := true
  statesShares := some true
  statesFailure := true
  statesApproval := true
  stockholderVoteNeeded := true
  noValidStock := false
  route := some (.meeting { recordFixed := none, noticeGiven := .ymd 2026 3 10, held := .ymd 2026 4 1,
                            special := true, purposeStated := true })
  groups := [{ poll := ⟨1000, 600, 0, 0⟩, needed := .ofOutstanding .majority }]
  groupsComplete := some true
  metOlderBoardRules := some true
  pastHoldersTold := some true
  presentHoldersTold := some true
  noticeComplete := some true

example : check ratificationRules goodRatification = .valid := by decide
/-- The bylaws of that time asked for four of five directors, and three voted. -/
example : check ratificationRules { goodRatification with metOlderBoardRules := some false } = .defective ["204b1.older-rules"] := by decide
example : check ratificationRules { goodRatification with metOlderBoardRules := none } = .deferToCounsel ["204b1.older-rules"] := by decide
example : check ratificationRules { goodRatification with pastHoldersTold := some false } = .defective ["204d2.past-holders"] := by decide
/-- A meeting that nobody had to hold: who was told of it does not matter. -/
example : check ratificationRules { goodRatification with stockholderVoteNeeded := false, pastHoldersTold := some false } = .valid := by decide
example : check ratificationRules { goodRatification with stockholderVoteNeeded := false, route := none, pastHoldersTold := none } = .valid := by
  decide
/-- Only the voting common stock was told, or the 120 days were not mentioned. -/
example : check ratificationRules { goodRatification with presentHoldersTold := some false } = .defective ["204d1.recipients"] := by decide
example : check ratificationRules { goodRatification with noticeComplete := some false } = .defective ["204d3.contents"] := by decide
example : check ratificationRules { goodRatification with presentHoldersTold := none, noticeComplete := none } =
    .deferToCounsel ["204d1.recipients", "204d3.contents"] := by decide
/-- Nobody has to be told of a meeting whose notice everybody waived. -/
example : check ratificationRules { goodRatification with
    route := some (.meeting { recordFixed := none, noticeGiven := .ymd 2026 3 31, held := .ymd 2026 4 1, special := true, purposeStated := true, waivedByAll := true })
    pastHoldersTold := none, presentHoldersTold := none, noticeComplete := none } = .valid := by decide
/-- The election of a director: 300 of 600 present is a plurality, and not enough. -/
def ratifiedElection (yes : Nat) : Ratification := { goodRatification with
  ofDirectorElection := true, groups := [{ poll := ⟨1000, yes, 600 - yes, 0⟩, needed := .atMeeting .majority (.ofPresent (.atLeast 1 100)) }] }
example : check ratificationRules (ratifiedElection 301) = .valid := by decide
example : check ratificationRules (ratifiedElection 300) = .defective ["204d4b.election"] := by decide
/-- By consent it takes more than half of all the shares. A class without shares does not count. -/
def electionByConsent (yes : Nat) : Ratification := { ratifiedElection yes with
  route := some (.consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5, charterForbids := false })
  groups := [{ poll := ⟨1000, yes, 0, 0⟩, needed := .atMeeting .majority (.ofPresent (.atLeast 1 100)) },
             { poll := ⟨0, 0, 0, 0⟩, needed := .ofOutstanding .majority }] }
example : check ratificationRules (electionByConsent 501) = .valid := by decide
example : check ratificationRules (electionByConsent 500) = .defective ["204d4b.election"] := by decide
example : check ratificationRules { goodRatification with route := none, groups := [] } =
    .defective ["204c.submit"] := by decide

/-! ## Points that are easy to get wrong -/

def listed (e c : Poll) : ListedAmendment where
  base := { goodAmendment with electorate := e, classes := [], classesComplete := none }
  listed := true
  meetsHolderMinimum := true
  charterRequiresMore := false
  change := .authorizedNumber
  classPoll := c
  authorizedOptOut := false

/-- Two votes out of a million do not amend a charter: the quorum still applies. -/
example : check listedAmendmentRules (listed ⟨1000000, 2, 1, 0⟩ ⟨1000000, 2, 1, 0⟩) =
    .defective ["242d2B.quorum"] := by decide
/-- With a quorum, more for than against is enough, even far below a majority of the outstanding. -/
example : check listedAmendmentRules (listed ⟨1000, 300, 250, 0⟩ ⟨1000, 300, 250, 0⟩) = .valid := by decide

/-- Resolved after notice went out. -/
example : check amendmentRules { goodAmendment with resolved := .ymd 2026 4 20,
                                                    route := .meeting { recordFixed := none, noticeGiven := .ymd 2026 4 10, held := .ymd 2026 5 12,
                                                                        special := true, purposeStated := true } } =
    .defective ["242b1.order"] := by decide
/-- An unlisted class is a question for counsel, not a pass. -/
example : check amendmentRules { goodAmendment with classes := [], classesComplete := none } =
    .deferToCounsel ["242b2.classes-complete"] := by decide
/-- A class with no shares outstanding has nobody to vote. -/
example : check amendmentRules { goodAmendment with
    classes := [{ name := "Series B", poll := ⟨0, 0, 0, 0⟩, changesAuthorized := true,
                  changesPar := false, adverse := none }] } = .valid := by decide
example : check amendmentRules { goodAmendment with charterVote := some (.atLeast 2 3) } =
    .defective ["102b4.charter-vote"] := by decide
/-- A board-level supermajority clause is protected too: 3 of 5 directors are not 4 of 5. -/
example : check amendmentRules { goodAmendment with protections := [.board (.atLeast 4 5)] } =
    .defective ["242b4.supermajority"] := by decide
/-- No notice at all, but everyone waived it (§229). -/
example : check amendmentRules { goodAmendment with noticeSetsForthAmendment := false,
                                                    route := .meeting { recordFixed := none, noticeGiven := .ymd 2026 5 12, held := .ymd 2026 5 12,
                                                                        special := true, purposeStated := false, waivedByAll := true } } = .valid := by
  decide

def rename : BoardOnlyAmendment where
  board := goodBoard
  resolved := .ymd 2026 3 2
  filed := .ymd 2026 3 3
  setsForthAmendment := true
  declaresAdvisable := true
  change := .nameOrCleanup
  charterRequiresVote := false

example : check boardOnlyRules rename = .valid := by decide
example : check boardOnlyRules { rename with change := .forwardSplit true false true } = .valid := by decide
example : check boardOnlyRules { rename with change := .forwardSplit false false true } =
    .defective ["242d1.kind"] := by decide

/-- A merger voted at an annual meeting still needs its purpose stated. -/
example : check mergerRules { goodMerger with
    route := .meeting { recordFixed := none, noticeGiven := .ymd 2026 4 10, held := .ymd 2026 5 12,
                        special := false, purposeStated := false } } =
    .defective ["251c.purpose"] := by decide
example : check mergerRules { goodMerger with charterVote := some (.atLeast 2 3) } =
    .defective ["102b4.merger-vote"] := by decide

def shell : SmallMerger where
  board := goodBoard
  resolved := .ymd 2026 3 2
  filed := .ymd 2026 3 3
  declaresAdvisable := true
  agreementFinal := some true
  noSharesIssued := true
  amendsCharter := true
  sharesUnchanged := false
  commonOutstandingBefore := 0
  commonIssued := 100
  charterRequiresVote := false
  survives := none

example : check smallMergerRules shell = .valid := by decide
example : check smallMergerRules { shell with noSharesIssued := false, survives := some true } =
    .defective ["251f.1", "251f.2", "251f.3"] := by decide

/-- Shares reserved for options are not available. -/
example : check issuanceRules { goodIssuance with committed := 2000000 } =
    .defective ["161.authorized"] := by decide
/-- The board resolved 1,000 shares; 2,000 were issued. -/
example : check issuanceRules { goodIssuance with
    shares := 2000
    authority := .board { shares := 1000, usedBefore := 0, period := (.ymd 2026 1 5, .ymd 2026 3 1), price := 50000 } } =
    .defective ["152a.terms"] := by decide
/-- A minimum price of zero for stock with par value. -/
example : check issuanceRules { goodIssuance with
    authority := .delegated { maxShares := some 50000, minPrice := some 0,
                              period := some (.ymd 2026 1 5, .ymd 2026 12 31), delegate := "CEO", limitsSetByDelegate := false, usedBefore := 0 } } =
    .defective ["152e.minimum"] := by decide

example : check consentElectionRules { outstanding := 100, signed := 0, directorships := 5, vacant := 5,
                                       filled := 5, charterForbids := false,
                                        cumulativeVoting := false, higherVote := none } = .defective ["211b.enough-votes"] := by decide
example : check consentElectionRules { outstanding := 100, signed := 40, directorships := 5, vacant := 5,
                                       filled := 5, charterForbids := false,
                                        cumulativeVoting := false, higherVote := none } = .deferToCounsel ["211b.enough-votes"] := by decide
/-- The only director elected by the class fills that class's seat alone. -/
example : check vacancyRules { classSeat := true, electorsInOffice := 1, yes := 1,
                               otherwiseProvided := false } = .valid := by decide

/-- A quorum of "0/0" is not a quorum. -/
example : check boardRules { goodBoard with form := .meeting 1 1, quorum := some ⟨0, 0, false⟩ } =
    .defective ["141b.quorum-floor", "141b.quorum"] := by decide
/-- An older corporation under (c)(1) is a gap, not a breach. -/
example : check committeeRules { under_c2 := false, matter := .stockholderMatter, authorized := true } =
    .deferToCounsel ["141c2.regime"] := by decide
/-- Holders present who may not vote on the matter count for the quorum only. -/
example : check ordinaryVoteRules { poll := ⟨100, 20, 11, 0⟩, presentNotEntitled := 20 } = .valid := by
  decide

example : check combinationRules { goodCombination with combination := .ymd 2025 1 9, othersYes := 0 } =
    .valid := by decide
example : check combinationRules { goodCombination with combination := .ymd 2028 1 11, othersYes := 0 } =
    .valid := by decide
example : check combinationRules { goodCombination with votingStock := 0, ownedOnCrossing := 0,
                                                        othersYes := 0 } = .defective ["203a.moratorium"] := by decide

/-- Ratifying by written consent (§204(g)). There is no notice of a meeting that former holders could get. -/
example : check ratificationRules { goodRatification with pastHoldersTold := none, route := some (.consent
    { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5, charterForbids := false }) } =
    .valid := by decide
/-- An act that needed only a majority of those present, such as electing a director. -/
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 300, 250, 0⟩, needed := .atMeeting .majority (.ofPresent .majority) }] } = .valid := by
  decide
/-- A missing class vote is not cured by the combined vote. -/
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 600, 0, 0⟩, needed := .ofOutstanding .majority },
               { poll := ⟨200, 50, 0, 0⟩, needed := .ofOutstanding .majority }] } =
    .defective ["204d4.vote"] := by decide
example : check ratificationRules { goodRatification with resolved := .ymd 2026 3 31 } =
    .defective ["204d.order"] := by decide

/-! Second reading: errors introduced by the first round of fixes. -/

def listedOk : ListedAmendment := listed ⟨1000, 300, 250, 0⟩ ⟨1000, 300, 250, 0⟩

example : check listedAmendmentRules { listedOk with
    base := { listedOk.base with charterVote := some (.atLeast 2 3) } } =
    .defective ["102b4.charter-vote"] := by decide
example : check listedAmendmentRules { listedOk with
    base := { listedOk.base with protections := [.stock (.atLeast 2 3)] } } =
    .deferToCounsel ["242d2.other-votes"] := by decide
example : check listedAmendmentRules { listedOk with change := .other } =
    .defective ["242d2.kind"] := by decide

/-! ## Electing directors -/

/-- Three seats, three nominees, 800 of 1,000 votes present. -/
def directorVote : Election where
  outstanding := 1000
  present := 800
  seats := 3
  candidates := [{ yes := 700, no := 100 }, { yes := 650, no := 150 }, { yes := 300, no := 500 }]
  meetingInOrder := some true

/-- The third nominee has more votes withheld than for, and is elected all the same. -/
example : check electionRules directorVote = .valid := by decide
/-- Under a bylaw that asks for a majority of the votes cast, the same nominee is not. -/
example : check electionRules { directorVote with required := some (.ofCast .majority) } =
    .defective ["216.elected"] := by decide
example : check electionRules { directorVote with
    required := some (.ofCast .majority)
    candidates := [{ yes := 700, no := 100 }, { yes := 650, no := 150 },
                   { yes := 300, no := 500, declared := false }] } = .valid := by decide
/-- A contest: four candidates for two seats. The two with the most votes win, though one is far from a majority. -/
def contest : Election := { directorVote with
  seats := 2
  candidates := [{ yes := 500 }, { yes := 350 }, { yes := 340, declared := false }, { yes := 300, declared := false }] }
example : check electionRules contest = .valid := by decide
/-- Declaring the wrong winner breaks both rules: one lost and was declared, one won and was not. -/
example : check electionRules { contest with
    candidates := [{ yes := 500 }, { yes := 350, declared := false }, { yes := 340 }, { yes := 300, declared := false }] } =
    .defective ["216.elected", "216.not-elected"] := by decide
/-- Holders of 300 of 800 votes cumulate them on one of three seats and win it; the other 500 can take only two. -/
def cumulated : Election := { directorVote with
  cumulative := true
  charterCumulative := true
  candidates := [{ yes := 900 }, { yes := 750 }, { yes := 740 }, { yes := 10, declared := false }] }
example : check electionRules cumulated = .valid := by decide
example : check electionRules { cumulated with charterCumulative := false } = .defective ["214.charter"] := by decide
/-- A majority bylaw with cumulated votes is a question for counsel. -/
example : check electionRules { cumulated with required := some (.ofCast .majority) } =
    .deferToCounsel ["216.elected", "216.not-elected"] := by decide
example : check electionRules { directorVote with boardChangedVotersBylaw := true } =
    .defective ["216.voters-bylaw"] := by decide
example : check electionRules { directorVote with meetingInOrder := some false } = .defective ["211b.in-order"] := by decide
example : check electionRules { directorVote with meetingInOrder := none } = .deferToCounsel ["211b.in-order"] := by decide
example : check electionRules { directorVote with outstanding := 1700 } = .defective ["216.quorum"] := by decide

/-- By consent, a vote of those present is measured against all shares: 340 of 1000 is not enough. -/
example : check ratificationRules { goodRatification with
    route := some (.consent { firstDelivered := .ymd 2026 3 3, sufficientOn := .ymd 2026 3 5,
                              charterForbids := false })
    groups := [{ poll := ⟨1000, 340, 0, 0⟩, needed := .atMeeting (.atLeast 1 3) (.ofPresent .majority) }] } =
    .defective ["204d4.vote"] := by decide
example : check ratificationRules { goodRatification with
    groups := [{ poll := ⟨1000, 10, 0, 0⟩, needed := .atMeeting (.atLeast 1 100) (.ofPresent .majority) }] } =
    .defective ["204d4.vote"] := by decide
/-- A class with no shares left need not approve. -/
example : check ratificationRules { goodRatification with
    groups := goodRatification.groups ++ [{ poll := ⟨0, 0, 0, 0⟩, needed := .ofOutstanding .majority }] } =
    .valid := by decide
/-- An incomplete record is a question, not a breach. -/
example : check ratificationRules { goodRatification with groupsComplete := some false } =
    .deferToCounsel ["204d4.groups-complete"] := by decide
example : check amendmentRules { goodAmendment with classesComplete := some false } =
    .deferToCounsel ["242b2.classes-complete"] := by decide

/-- Fits only by using shares promised to others. -/
example : check issuanceRules { goodIssuance with alreadyIssued := 9000000, committed := 999500 } =
    .deferToCounsel ["161.authorized"] := by decide
/-- Two issuances under one resolution share its limit. -/
example : check issuanceRules { goodIssuance with
    authority := .board { shares := 1000, usedBefore := 1000, period := (.ymd 2026 1 5, .ymd 2026 3 1),
                          price := 50000 } } = .defective ["152a.terms"] := by decide

example : check smallMergerRules { shell with charterRequiresVote := true } = .valid := by decide
example : check smallMergerRules { shell with agreementFinal := none } =
    .deferToCounsel ["251f.final-form"] := by decide
/-- A class vote on mergers required by the charter. -/
example : check mergerRules { goodMerger with
    charterClassVotes := [{ needed := .majority, poll := ⟨200, 80, 0, 0⟩ }] } =
    .defective ["102b4.merger-vote"] := by decide
example : check consentElectionRules
    { outstanding := 100, signed := 51, directorships := 5, vacant := 5, filled := 5,
      charterForbids := false, cumulativeVoting := true, higherVote := none } =
    .deferToCounsel ["211b.enough-votes"] := by decide

end GovLean.Tests
