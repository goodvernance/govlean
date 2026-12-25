import GovLean.US.DE.DGCL.MeetingSetup

namespace GovLean.Tests.MeetingSetup
open GovLean GovLean.US.DE

/-! ## §§211, 213(a): place, day and record date for voting -/

/-- An annual meeting at the place and on the day that the bylaws set. -/
def setup : MeetingSetup := { place := some .asDocumentsSay, kind := .annual (some true) }
example : check meetingSetupRules setup = .valid := by decide
/-- Whether the board may do without a place is for `remote-meeting`. -/
example : check meetingSetupRules { setup with place := some .onlineOnly } = .deferToCounsel ["211a1.place-chosen"] := by decide
example : check meetingSetupRules { setup with place := some (.byBoard (some true)) } = .valid := by decide
example : check meetingSetupRules { setup with place := some (.byBoard (some false)) } = .defective ["211a1.place-chosen"] := by decide
example : check meetingSetupRules { setup with place := some (.byBoard none) } = .deferToCounsel ["211a1.place-chosen"] := by decide
example : check meetingSetupRules { setup with place := some .bySomebodyElse } = .defective ["211a1.place-chosen"] := by decide
example : check meetingSetupRules { setup with place := none } = .deferToCounsel ["211a1.place-chosen"] := by decide
example : check meetingSetupRules { setup with kind := .annual (some false) } = .defective ["211b.date-set"] := by decide
example : check meetingSetupRules { setup with kind := .annual none } = .deferToCounsel ["211b.date-set"] := by decide
example : check meetingSetupRules { setup with kind := .special } = .valid := by decide

/-- The board separates the two record dates. The meeting is on 30 June. -/
def apart (forNotice forVoting : Day) (together : Option Bool := some true) : MeetingSetup :=
  { setup with votingDate := some ⟨forNotice, forVoting, .ymd 2026 6 30, together⟩ }
example : check meetingSetupRules (apart (.ymd 2026 5 10) (.ymd 2026 6 30)) = .valid := by decide
example : check meetingSetupRules (apart (.ymd 2026 5 10) (.ymd 2026 7 1)) = .defective ["213a.voting-date"] := by decide
example : check meetingSetupRules (apart (.ymd 2026 5 10) (.ymd 2026 5 10)) = .valid := by decide
example : check meetingSetupRules (apart (.ymd 2026 5 10) (.ymd 2026 5 9)) = .defective ["213a.voting-date"] := by decide
example : check meetingSetupRules (apart (.ymd 2026 5 10) (.ymd 2026 6 20) (some false)) = .defective ["213a.voting-date"] := by decide
example : check meetingSetupRules (apart (.ymd 2026 5 10) (.ymd 2026 6 20) none) = .deferToCounsel ["213a.voting-date"] := by decide

/-! ## §211(c): a court orders the annual meeting -/

/-- Never a meeting, and thirteen months have passed: today, then yesterday. -/
def suit (today : Day) : AnnualMeetingSuit := { clock := { organized := .ymd 2025 5 1, today }, by_ := .stockholder }
example : check annualMeetingSuitRules (suit (.ymd 2026 6 2)) = .valid := by decide
example : check annualMeetingSuitRules (suit (.ymd 2026 6 1)) = .defective ["211c.waited"] := by decide
example : check annualMeetingSuitRules { suit (.ymd 2026 6 2) with by_ := .director } = .valid := by decide
example : check annualMeetingSuitRules { suit (.ymd 2026 6 2) with by_ := .corporation } = .defective ["211c.applicant"] := by decide
example : check annualMeetingSuitRules { suit (.ymd 2026 6 2) with by_ := .someoneElse } = .defective ["211c.applicant"] := by decide
/-- A day was set for the meeting: thirty days after it, then thirty-one. -/
def setFor (d : Day) : AnnualMeetingSuit :=
  { suit (.ymd 2025 12 1) with clock := { organized := .ymd 2025 5 1, designated := some d, today := .ymd 2025 12 1 } }
example : check annualMeetingSuitRules (setFor (.ymd 2025 11 1)) = .defective ["211c.waited"] := by decide
example : check annualMeetingSuitRules (setFor (.ymd 2025 10 31)) = .valid := by decide
example : check annualMeetingSuitRules { suit (.ymd 2026 6 2) with clock := { organized := .ymd 2025 5 1, today := .ymd 2026 6 2, lastMeeting := .unknown } } =
    .deferToCounsel ["211c.waited"] := by decide
/-- A close corporation run by its stockholders needs no annual meeting (§351(1)). -/
def runBy (stockholders : Option Bool) : AnnualMeetingSuit :=
  { suit (.ymd 2026 6 2) with clock := { organized := .ymd 2025 5 1, today := .ymd 2026 6 2, runByStockholders := stockholders } }
example : check annualMeetingSuitRules (runBy (some true)) = .defective ["211c.waited"] := by decide
example : check annualMeetingSuitRules (runBy none) = .deferToCounsel ["211c.waited"] := by decide
/-- Thirteen months were over on 1 June 2026. A day set for 1 August: before that, or only afterwards? -/
def lateDay (setInTime : Option Bool) (today : Day) : AnnualMeetingSuit :=
  { suit today with clock := { organized := .ymd 2025 5 1, designated := some (.ymd 2026 8 1), designatedInTime := setInTime, today } }
example : check annualMeetingSuitRules (lateDay none (.ymd 2026 6 2)) = .deferToCounsel ["211c.waited"] := by decide
example : check annualMeetingSuitRules (lateDay (some false) (.ymd 2026 8 31)) = .deferToCounsel ["211c.waited"] := by decide
example : check annualMeetingSuitRules (lateDay (some true) (.ymd 2026 8 31)) = .defective ["211c.waited"] := by decide
/-- Too early under both limits, and too late under both. -/
example : check annualMeetingSuitRules (lateDay none (.ymd 2026 6 1)) = .defective ["211c.waited"] := by decide
example : check annualMeetingSuitRules (lateDay none (.ymd 2026 9 1)) = .valid := by decide
/-- A day within the thirteen months needs no such question. -/
example : check annualMeetingSuitRules { lateDay none (.ymd 2026 6 2) with
    clock := { organized := .ymd 2025 5 1, designated := some (.ymd 2026 6 1), today := .ymd 2026 6 2 } } = .defective ["211c.waited"] := by decide

/-! ## §228(a), (b): did enough people sign? -/

/-- Exactly half of 1,000 votes, then one more. -/
example : check consentVotesRules { signed := 500, outstanding := 1000 } = .defective ["228a.minimum-votes"] := by decide
example : check consentVotesRules { signed := 501, outstanding := 1000 } = .valid := by decide
/-- The charter asks for two thirds. -/
example : check consentVotesRules { signed := 666, outstanding := 999, required := some (.ofOutstanding (.atLeast 2 3)) } = .valid := by decide
example : check consentVotesRules { signed := 665, outstanding := 999, required := some (.ofOutstanding (.atLeast 2 3)) } = .defective ["228a.minimum-votes"] := by decide
/-- A vote counted among those present at a meeting is counted among all in a consent. -/
example : check consentVotesRules { signed := 665, outstanding := 999, required := some (.ofPresent (.atLeast 2 3)) } =
    .defective ["228a.minimum-votes"] := by decide
example : check consentVotesRules { signed := 1001, outstanding := 1000 } = .defective ["228a.minimum-votes"] := by decide
example : check consentVotesRules { signed := 0, outstanding := 0 } = .defective ["228a.minimum-votes"] := by decide

/-- 21 of the 40 members of a club sign within sixty days. -/
def club : MemberConsent :=
  { votes := { signed := 21, outstanding := 40 }, charterForbids := false, firstDelivered := ⟨0⟩, sufficientOn := ⟨60⟩ }
example : check memberConsentVoteRules club = .valid := by decide
example : check memberConsentVoteRules { club with votes := { signed := 20, outstanding := 40 } } = .defective ["228b.minimum-votes"] := by decide
example : check memberConsentVoteRules { club with sufficientOn := ⟨61⟩ } = .defective ["228c.sixty-days"] := by decide
example : check memberConsentVoteRules { club with charterForbids := true } = .defective ["228b.permitted"] := by decide

end GovLean.Tests.MeetingSetup
