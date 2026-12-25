import GovLean.US.DE.DGCL.Papers

namespace GovLean.Tests.Papers
open GovLean GovLean.US.DE

/-- Each kind of paper has its own rule, and no other rule speaks about it. -/
example : ∀ p ∈ [(StatePaper.endByCharterDate, "275f.contents"), (.dissolutionUndone, "311a4.contents"), (.revival, "312d.contents"),
      (.bankruptcyStep, "303c.contents"), (.agentResigns, "136a.contents"), (.conversionIntoCorporation, "265c.contents"),
      (.domestication, "388c.contents"), (.foreignAdmission, "371b.contents"), (.foreignChange, "372a.contents"),
      (.foreignAnnualReport, "374.contents"), (.foreignNewAgent, "377a.contents"), (.foreignReinstatement, "377d.contents"),
      (.foreignWithdrawal, "381a.contents"), (.foreignMerger, "372b.certificate"), (.charterAmendment, "242b1.certificate"),
      (.mergerCertificate, "251c.certificate"), (.mixedMergerCertificate, "252c.certificate"), (.mergerAgreement, "251c.certified"),
      (.parentMerger, "253a.certificate"), (.parentEntityMerger, "267a.certificate"), (.conversionAway, "266c.contents"),
      (.transferAbroad, "390b.contents"), (.closingBeforeStart, "274.contents"), (.filedPaperChanged, "103d.change-contents")],
    check paperContentRules ⟨p.1, some true, [], none⟩ = .valid ∧
    check paperContentRules ⟨p.1, some false, [], none⟩ = .defective [p.2] := by decide

/-- What is special about the approval is said in the paper too. -/
example : ∀ n ∈ [(ApprovalNote.writtenConsent, "228e.certificate"), (.noticeSkipped, "230a.certificate"), (.inPlanOfArrival, "388m.statement")],
    check paperContentRules ⟨.charterAmendment, some true, [n.1], some true⟩ = .valid ∧
    check paperContentRules ⟨.charterAmendment, some true, [n.1], some false⟩ = .defective [n.2] ∧
    check paperContentRules ⟨.charterAmendment, some true, [n.1], none⟩ = .deferToCounsel [n.2] := by decide

end GovLean.Tests.Papers
