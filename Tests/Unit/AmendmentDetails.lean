import GovLean.US.DE.DGCL.AmendmentDetails

namespace GovLean.Tests.AmendmentDetails
open GovLean GovLean.US.DE

/-! ## §242(a), (b): the content of an amendment -/

/-- A new name for the company, by written consent. -/
def newName : AmendmentDetails := { lawfulInNewCharter := some true, stock := .nothing, vote := .noMeeting }
example : check amendmentDetailsRules newName = .valid := by decide
example : check amendmentDetailsRules { newName with lawfulInNewCharter := some false } = .defective ["242a.lawful-content"] := by decide
example : check amendmentDetailsRules { newName with lawfulInNewCharter := none } = .deferToCounsel ["242a.lawful-content"] := by decide
/-- A split that says its ratio, one that does not, and one that nobody has read. -/
example : check amendmentDetailsRules { newName with stock := .change (some true) } = .valid := by decide
example : check amendmentDetailsRules { newName with stock := .change (some false) } = .defective ["242a.effecting-provisions"] := by decide
example : check amendmentDetailsRules { newName with stock := .change none } = .deferToCounsel ["242a.effecting-provisions"] := by decide
example : check amendmentDetailsRules { newName with vote := .meeting (some true) } = .valid := by decide
example : check amendmentDetailsRules { newName with vote := .meeting (some false) } = .defective ["242b1.meeting-called"] := by decide
example : check amendmentDetailsRules { newName with vote := .meeting none } = .deferToCounsel ["242b1.meeting-called"] := by decide

/-- 5,000 shares of the class are outstanding. -/
def authorizing (n : Nat) (withoutClassVote : Bool) : AmendmentDetails := { newName with authorized := some ⟨n, 5000, withoutClassVote⟩ }
example : check amendmentDetailsRules (authorizing 5000 true) = .valid := by decide
example : check amendmentDetailsRules (authorizing 4999 true) = .defective ["242b2.floor"] := by decide
/-- With a class vote the section says nothing on this. -/
example : check amendmentDetailsRules (authorizing 4999 false) = .deferToCounsel ["242b2.floor"] := by decide
example : check amendmentDetailsRules (authorizing 5000 false) = .valid := by decide

/-! ## §241(b): from when an early change counts -/

/-- The charter is of 1 March, the change was filed on 1 June. -/
def reach (harmed : Option Bool) (asOf : Day) : EarlyAmendmentReach := ⟨.ymd 2026 3 1, .ymd 2026 6 1, harmed, asOf⟩
example : check earlyAmendmentReachRules (reach (some false) (.ymd 2026 3 1)) = .valid := by decide
example : check earlyAmendmentReachRules (reach (some false) (.ymd 2026 2 28)) = .defective ["241b.reach"] := by decide
example : check earlyAmendmentReachRules (reach (some true) (.ymd 2026 5 31)) = .defective ["241b.reach"] := by decide
example : check earlyAmendmentReachRules (reach (some true) (.ymd 2026 6 1)) = .valid := by decide
example : check earlyAmendmentReachRules (reach none (.ymd 2026 5 31)) = .deferToCounsel ["241b.reach"] := by decide
example : check earlyAmendmentReachRules (reach none (.ymd 2026 6 1)) = .valid := by decide
example : check earlyAmendmentReachRules (reach none (.ymd 2026 2 28)) = .defective ["241b.reach"] := by decide

end GovLean.Tests.AmendmentDetails
