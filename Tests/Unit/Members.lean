import GovLean.US.DE.DGCL.Members

namespace GovLean.Tests.Members
open GovLean GovLean.US.DE

/-! ## §102(a)(4): who is a member -/

/-- The bylaws say that whoever pays the yearly fee is a member. -/
example : check memberStandingRules { criteriaStated := some true, meetsCriteria := some true } = .valid := by decide
example : check memberStandingRules { criteriaStated := some true, meetsCriteria := some false } = .defective ["102a4.who-is-member"] := by decide
example : check memberStandingRules { criteriaStated := some true, electsGoverningBody := some true } =
    .deferToCounsel ["102a4.who-is-member"] := by decide
/-- Without such a rule, those who elect the governing body are the members. -/
example : check memberStandingRules { criteriaStated := some false, electsGoverningBody := some true } = .valid := by decide
example : check memberStandingRules { criteriaStated := some false, electsGoverningBody := some false, meetsCriteria := some true } =
    .defective ["102a4.who-is-member"] := by decide
example : check memberStandingRules { criteriaStated := some false, meetsCriteria := some true } =
    .deferToCounsel ["102a4.who-is-member"] := by decide
example : check memberStandingRules { criteriaStated := none, meetsCriteria := some true, electsGoverningBody := some true } =
    .deferToCounsel ["102a4.who-is-member"] := by decide

example : check membershipDuties ⟨some true, some true⟩ = .valid := by decide
example : check membershipDuties ⟨some false, some true⟩ = .defective ["102a4.member-terms"] := by decide
example : check membershipDuties ⟨none, some true⟩ = .deferToCounsel ["102a4.member-terms"] := by decide
example : check membershipDuties ⟨some true, some false⟩ = .defective ["102a4.has-members"] := by decide
example : check membershipDuties ⟨some true, none⟩ = .deferToCounsel ["102a4.has-members"] := by decide

/-! ## §215: members vote -/

/-- 120 members. 40 come, which is a third, and 21 vote yes. -/
def assembly : MemberVote := { poll := ⟨120, 21, 19, 0⟩, lawAsksMore := some false }
example : check memberVoteRules assembly = .valid := by decide
example : check memberVoteRules { assembly with poll := ⟨120, 21, 18, 0⟩ } = .defective ["215c.quorum"] := by decide
example : check memberVoteRules { assembly with poll := ⟨120, 20, 20, 0⟩ } = .defective ["215c.vote"] := by decide
example : check memberVoteRules { assembly with poll := ⟨120, 100, 21, 0⟩ } = .defective ["215b.count"] := by decide
example : check memberVoteRules { assembly with separateGroup := true } = .defective ["215c.quorum"] := by decide
example : check memberVoteRules { assembly with separateGroup := true, poll := ⟨120, 61, 0, 0⟩ } = .valid := by decide
example : check memberVoteRules { assembly with separateGroup := true, poll := ⟨120, 60, 0, 0⟩ } = .defective ["215c.quorum"] := by decide
example : check memberVoteRules { assembly with quorum := some (.atLeast 1 2) } = .defective ["215c.quorum"] := by decide
example : check memberVoteRules { assembly with required := some (.ofOutstanding .majority) } = .defective ["215c.vote"] := by decide
/-- A sale of all the assets takes a majority of all members (§271), not of those who came. -/
example : check memberVoteRules { assembly with lawAsksMore := some true } = .deferToCounsel ["215c.no-larger-vote"] := by decide
example : check memberVoteRules { assembly with lawAsksMore := none } = .deferToCounsel ["215c.no-larger-vote"] := by decide
/-- One member with 10 votes against two with one each: as votes it passes, as members it does not. -/
def unequal : MemberVote := { assembly with poll := ⟨12, 10, 2, 0⟩, unequalVotes := true, votesSetInPapers := some true }
example : check memberVoteRules unequal = .deferToCounsel ["215c.quorum", "215c.vote"] := by decide
example : check memberVoteRules { unequal with quorum := some .majority, required := some (.ofPresent .majority) } = .valid := by decide
/-- Members without a vote on the matter count for the usual quorum: 10 of 90 is too few, 30 of 90 is enough. -/
example : check memberVoteRules { assembly with poll := ⟨30, 8, 2, 0⟩, votesSetInPapers := some true, notEntitled := 60 } = .defective ["215c.quorum"] := by decide
example : check memberVoteRules { assembly with poll := ⟨30, 8, 2, 0⟩, votesSetInPapers := some true, notEntitled := 60, notEntitledPresent := 20 } = .valid := by decide
example : check memberVoteRules { assembly with votesSetInPapers := some true, notEntitled := 1, notEntitledPresent := 2 } = .defective ["215b.count"] := by decide
/-- Who may vote, and with how many votes, is for the charter or the bylaws. -/
example : check memberVoteRules { unequal with quorum := some .majority, required := some (.ofPresent .majority), votesSetInPapers := some false } =
    .defective ["102a4.member-votes"] := by decide
example : check memberVoteRules { assembly with notEntitled := 1, notEntitledPresent := 1 } = .deferToCounsel ["102a4.member-votes"] := by decide
example : check memberVoteRules { assembly with votesSetInPapers := some false } = .valid := by decide

/-- Dated 10 May 2023: the last day is 10 May 2026. -/
def delegate : MemberProxy := { dated := .ymd 2023 5 10, votedOn := .ymd 2026 5 10, term := .silent, form := .signed, documentsDiffer := some false }
example : check memberProxyRules delegate = .valid := by decide
example : check memberProxyRules { delegate with votedOn := .ymd 2026 5 11 } = .defective ["215b.proxy"] := by decide
example : check memberProxyRules { delegate with votedOn := .ymd 2026 5 11, term := .until (.ymd 2027 1 1) } = .valid := by decide
example : check memberProxyRules { delegate with votedOn := .ymd 2026 5 11, term := .openEnded } = .deferToCounsel ["215b.proxy"] := by decide
example : check memberProxyRules { delegate with votedOn := .ymd 2023 5 9 } = .defective ["215b.proxy"] := by decide
example : check memberProxyRules { delegate with votedOn := .ymd 2026 5 11, documentsDiffer := none } = .deferToCounsel ["215b.proxy", "215b.documents"] := by decide
example : check memberProxyRules { delegate with documentsDiffer := some true } = .deferToCounsel ["215b.documents"] := by decide
example : check memberProxyRules { delegate with form := .electronic false } = .defective ["215a.proxy-form"] := by decide
example : check memberProxyRules { delegate with revokedOn := .on (.ymd 2026 5 9) } = .defective ["215a.proxy-revoked"] := by decide

/-- A photo of the last page only. -/
example : check memberProxyRules { delegate with handedIn := .copy (some false) } = .defective ["215a.proxy-copy"] := by decide
example : check memberProxyRules { delegate with handedIn := .copy none } = .deferToCounsel ["215a.proxy-copy"] := by decide

/-- Resolution of 1 June: the members of 5 June count for a meeting on 20 June. -/
def cutOff : MemberRecordDate :=
  { fixed := some (.ymd 2026 6 1, .ymd 2026 6 5), documentsSet := some false, event := .ymd 2026 6 20, listDay := .ymd 2026 6 5 }
example : check memberRecordDateRules cutOff = .valid := by decide
example : check memberRecordDateRules { cutOff with fixed := some (.ymd 2026 6 5, .ymd 2026 6 5) } = .valid := by decide
example : check memberRecordDateRules { cutOff with fixed := some (.ymd 2026 6 6, .ymd 2026 6 5) } = .defective ["215f.not-backdated"] := by decide
example : check memberRecordDateRules { cutOff with listDay := .ymd 2026 6 20 } = .defective ["215f.right-list"] := by decide
example : check memberRecordDateRules { cutOff with fixed := none, listDay := .ymd 2026 6 20 } = .valid := by decide
example : check memberRecordDateRules { cutOff with fixed := none } = .defective ["215f.right-list"] := by decide
example : check memberRecordDateRules { cutOff with fixed := none, documentsSet := none } = .deferToCounsel ["215f.right-list"] := by decide
example : check memberRecordDateRules { cutOff with fixed := none, documentsSet := some true } = .deferToCounsel ["215f.right-list"] := by decide
/-- The bylaws set a day too, or nobody has looked: which one counts? -/
example : check memberRecordDateRules { cutOff with documentsSet := some true } = .deferToCounsel ["215f.right-list"] := by decide
example : check memberRecordDateRules { cutOff with documentsSet := none } = .deferToCounsel ["215f.right-list"] := by decide

/-- 90 members, 30 come, and two of three candidates win. -/
def clubElection : MemberElection :=
  { members := 90, present := 30, seats := 2, candidates := [{ yes := 20 }, { yes := 18 }, { yes := 9, declared := false }] }
example : check memberElectionRules clubElection = .valid := by decide
example : check memberElectionRules { clubElection with present := 29 } = .defective ["215c3.quorum"] := by decide
example : check memberElectionRules { clubElection with present := 29, quorum := some (.atLeast 1 4) } = .valid := by decide
example : check memberElectionRules { clubElection with notEntitled := 3 } = .defective ["215c3.quorum"] := by decide
example : check memberElectionRules { clubElection with notEntitled := 3, notEntitledPresent := 1 } = .valid := by decide
example : check memberElectionRules { clubElection with members := 29 } = .defective ["215c3.quorum"] := by decide
/-- A class that elects its own seats needs more than half of its members, and only of its own. -/
example : check memberElectionRules { clubElection with separateGroup := true } = .defective ["215c3.quorum"] := by decide
example : check memberElectionRules { clubElection with separateGroup := true, members := 60 } = .defective ["215c3.quorum"] := by decide
example : check memberElectionRules { clubElection with separateGroup := true, members := 59, notEntitled := 400 } = .valid := by decide
example : check memberElectionRules { clubElection with unequalVotes := true } = .deferToCounsel ["215c3.quorum", "215b.ballots"] := by decide
example : check memberElectionRules { clubElection with candidates := [{ yes := 20 }, { yes := 18, declared := false }, { yes := 9 }] } =
    .defective ["215c3.plurality"] := by decide
example : check memberElectionRules { clubElection with candidates := [{ yes := 31 }, { yes := 18 }] } = .defective ["215b.ballots"] := by decide
example : check memberElectionRules { clubElection with ballot := .usedElectronic true (some true) } = .valid := by decide
example : check memberElectionRules { clubElection with ballot := .usedElectronic true none } = .deferToCounsel ["215e.ballot"] := by decide
example : check memberElectionRules { clubElection with ballot := .usedElectronic true (some false) } = .defective ["215e.ballot"] := by decide
example : check memberElectionRules { clubElection with ballot := .usedElectronic false (some true) } = .defective ["215e.ballot"] := by decide
example : check memberElectionRules { clubElection with ballot := .notUsed } = .defective ["215e.ballot"] := by decide

/-- The bylaws name 1 May. Today is 2 May, and nobody was elected. -/
def skipped : MissedMemberElection := { designated := some (.ymd 2026 5 1), held := .never, asSoonAsConvenient := some false, today := .ymd 2026 5 2 }
example : check missedMemberElectionDuties skipped = .defective ["215d.late"] := by decide
example : check missedMemberElectionDuties { skipped with asSoonAsConvenient := some true } = .valid := by decide
example : check missedMemberElectionDuties { skipped with asSoonAsConvenient := none } = .deferToCounsel ["215d.late"] := by decide
example : check missedMemberElectionDuties { skipped with held := .on (.ymd 2026 5 1) } = .valid := by decide
example : check missedMemberElectionDuties { skipped with today := .ymd 2026 4 30 } = .valid := by decide
example : check missedMemberElectionDuties { skipped with held := .unknown } = .deferToCounsel ["215d.late"] := by decide
example : check missedMemberElectionDuties { skipped with designated := none } = .deferToCounsel ["215d.late"] := by decide

example : check memberElectionSuitRules ⟨skipped, true⟩ = .valid := by decide
example : check memberElectionSuitRules ⟨skipped, false⟩ = .defective ["215d.member"] := by decide
example : check memberElectionSuitRules ⟨{ skipped with today := .ymd 2026 5 1 }, true⟩ = .deferToCounsel ["215d.missed"] := by decide
example : check memberElectionSuitRules ⟨{ skipped with today := .ymd 2026 4 30 }, true⟩ = .defective ["215d.missed"] := by decide
example : check memberElectionSuitRules ⟨{ skipped with held := .on (.ymd 2026 5 2) }, true⟩ = .defective ["215d.missed"] := by decide
example : check memberElectionSuitRules ⟨{ skipped with held := .on (.ymd 2026 5 3) }, true⟩ = .valid := by decide

example : check orderedMemberElectionRules ⟨true, 1⟩ = .valid := by decide
example : check orderedMemberElectionRules ⟨true, 0⟩ = .defective ["215d.quorum"] := by decide
example : check orderedMemberElectionRules ⟨false, 5⟩ = .deferToCounsel ["215d.quorum"] := by decide

end GovLean.Tests.Members
