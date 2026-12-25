import GovLean.US.DE.DGCL.CloseCorporations

namespace GovLean.Tests.CloseCorporations
open GovLean GovLean.US.DE

/-! ## §344: before stock is paid for -/

/-- Two of three directors decide at a meeting. No share is outstanding. -/
def startClose : EarlyCloseElection where
  amendment :=
    { stockPaidFor := false
      decision := { hasDirectors := true, decider := .directors, number := 3, inFavor := 2 }
      atMeeting := true
      certificateSaysUnpaid := true
      certificateSetsOutAmendment := true }
  charter :=
    { headingSaysClose := true, maxHolders := some 30, sharesCertificated := true, transfersRestricted := true, barsPublicOffering := true }
  electsInWords := some true
example : check earlyCloseElectionRules startClose = .valid := by decide
example : check earlyCloseElectionRules { startClose with electsInWords := some false } = .defective ["344.early-statement"] := by decide
example : check earlyCloseElectionRules { startClose with electsInWords := none } = .deferToCounsel ["344.early-statement"] := by decide
/-- Shares are out, but nobody has paid for them yet. -/
example : check earlyCloseElectionRules { startClose with classShares := [⟨90, 60, 0, 0⟩] } = .valid := by decide
example : check earlyCloseElectionRules { startClose with classShares := [⟨90, 59, 0, 0⟩] } = .defective ["344.early-two-thirds"] := by decide
/-- The ordinary conditions still count. -/
example : check earlyCloseElectionRules { startClose with amendment := { startClose.amendment with stockPaidFor := true } } =
    .defective ["241a.unpaid"] := by decide
example : check earlyCloseElectionRules { startClose with charter := { startClose.charter with maxHolders := some 31 } } =
    .defective ["342a1.thirty"] := by decide

/-! ## §348(b): going to court for the status -/

/-- A stockholder is about to sell to a stranger. -/
def protect : CloseStatusSuit := { applicant := .stockholder, breaksCondition := some true, approvedAsExit := some false }
example : check closeStatusSuitRules protect = .valid := by decide
example : check closeStatusSuitRules { protect with applicant := .company } = .valid := by decide
example : check closeStatusSuitRules { protect with applicant := .somebodyElse } = .defective ["348b.applicant"] := by decide
example : check closeStatusSuitRules { protect with breaksCondition := some false } = .defective ["348b.act"] := by decide
example : check closeStatusSuitRules { protect with breaksCondition := none } = .deferToCounsel ["348b.act"] := by decide
example : check closeStatusSuitRules { protect with approvedAsExit := some true } = .defective ["348b.no-exit"] := by decide
example : check closeStatusSuitRules { protect with approvedAsExit := none } = .deferToCounsel ["348b.no-exit"] := by decide

/-! ## §350: directors bound by an agreement of the stockholders -/

example : check relievedDirectorsRules ⟨some true, some true⟩ = .valid := by decide
example : check relievedDirectorsRules ⟨some false, some true⟩ = .defective ["350.agreement"] := by decide
example : check relievedDirectorsRules ⟨none, some true⟩ = .deferToCounsel ["350.agreement"] := by decide
example : check relievedDirectorsRules ⟨some true, some false⟩ = .defective ["350.controlled"] := by decide
example : check relievedDirectorsRules ⟨some true, none⟩ = .deferToCounsel ["350.controlled"] := by decide

/-! ## §353(c): the provisional director -/

example : check provisionalDirectorRemovalRules { courtOrdered := true } = .valid := by decide
/-- The other directors voted the person out. -/
example : check provisionalDirectorRemovalRules { courtOrdered := false } = .defective ["353c.removal"] := by decide
def votedOut (yes : Nat) : ProvisionalDirectorRemoval := { courtOrdered := false, holders := some ⟨100, yes, 0, 0⟩ }
example : check provisionalDirectorRemovalRules (votedOut 51) = .valid := by decide
example : check provisionalDirectorRemovalRules (votedOut 50) = .defective ["353c.removal"] := by decide
example : check provisionalDirectorRemovalRules (votedOut 101) = .defective ["353c.removal"] := by decide
def votedOutByClass (yes : Nat) : ProvisionalDirectorRemoval := { courtOrdered := false, classThatAsked := some ⟨90, yes, 0, 0⟩ }
example : check provisionalDirectorRemovalRules (votedOutByClass 60) = .valid := by decide
example : check provisionalDirectorRemovalRules (votedOutByClass 59) = .defective ["353c.removal"] := by decide
example : check provisionalDirectorRemovalRules (votedOutByClass 91) = .defective ["353c.removal"] := by decide

example : check provisionalDirectorPayRules ⟨some true⟩ = .valid := by decide
example : check provisionalDirectorPayRules ⟨some false⟩ = .defective ["353c.pay"] := by decide
example : check provisionalDirectorPayRules ⟨none⟩ = .deferToCounsel ["353c.pay"] := by decide

end GovLean.Tests.CloseCorporations
