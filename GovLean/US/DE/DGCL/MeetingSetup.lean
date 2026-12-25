import GovLean.US.DE.DGCL.Deals
import GovLean.US.DE.DGCL.Holders

/-!
# §§211, 213(a), 228(a) and (b): who fixes a stockholder meeting, who can have a court order one, and whether enough people signed

What `Meetings.lean` does not ask, in small checks of their own: `Meeting` and `Consent` are part of many other checks, whose forms should stay short.
-/

namespace GovLean.US.DE

/-! ## Place, day and record date for voting -/

inductive PlaceChoice where
  /-- The meeting takes place online only. See `remote-meeting`. -/
  | onlineOnly
  /-- The charter or the bylaws name the place, or say who chooses it, and this was followed. -/
  | asDocumentsSay
  /-- The board chose it, and no document says that it may: if the charter or the bylaws let the board choose, take `asDocumentsSay`. `documentsSilent`: they
  neither name a place nor say who chooses it. -/
  | byBoard (documentsSilent : Option Bool)
  /-- Somebody else chose it, such as an officer alone. -/
  | bySomebodyElse
deriving DecidableEq, Repr

inductive MeetingKind where
  /-- `dateAsBylawsSay`: its day and hour are in the bylaws, or were chosen the way the bylaws say. `null` if the bylaws say nothing. -/
  | annual (dateAsBylawsSay : Option Bool)
  | special
deriving DecidableEq, Repr

/-- One record date decides who gets notice, a later one who may vote. -/
structure VotingRecordDate where
  /-- The record date for notice. -/
  forNotice : Day
  /-- The record date for voting. -/
  forVoting : Day
  /-- Day of the meeting. -/
  held : Day
  /-- The board chose the date for voting when it fixed the date for notice, not later. -/
  chosenTogether : Option Bool
deriving DecidableEq, Repr

/-- Who fixed the place and the day of a stockholder meeting, and is a separate record date for voting in order? For notice and the usual record date
see `meeting`, for who may call a special meeting `special-meeting-call`. -/
structure MeetingSetup where
  place : Option PlaceChoice
  kind : MeetingKind
  /-- The board chose a separate record date for voting. Leave it out only if one date serves for both. -/
  votingDate : Option VotingRecordDate := none
deriving DecidableEq, Repr

def VotingRecordDate.InOrder (v : VotingRecordDate) : Prop := v.forNotice ≤ v.forVoting ∧ v.forVoting ≤ v.held
deriving Decidable

def meetingSetupRules : List (Rule MeetingSetup) := [
  .split "211a1.place-chosen" (dgcl "211" "(a)(1)"
      "as may be designated by or in the manner provided in the certificate of incorporation or bylaws, or if not so designated, as determined by the board of directors")
    "The place is the one that the charter or the bylaws provide for. Only if they provide for none does the board choose it. A meeting held only online: see `remote-meeting`."
    (fun m => m.place = some .asDocumentsSay ∨ m.place = some (.byBoard (some true)))
    (fun m => m.place = some .bySomebodyElse ∨ m.place = some (.byBoard (some false)))
    (by rintro m (h | h) (h' | h') <;> simp [h] at h'),
  (Rule.attested "211b.date-set" (dgcl "211" "(b)" "on a date and at a time designated by or in the manner provided in the bylaws")
    "The annual meeting is held on the day and at the hour that the bylaws set, or that were chosen the way they say."
    (fun m => match m.kind with | .annual d => d | .special => some true)),
  .split "213a.voting-date" (dgcl "213" "(a)"
      "unless the board of directors determines, at the time it fixes such record date, that a later date on or before the date of the meeting shall be the date for making such determination")
    "A separate record date for voting was chosen together with the one for notice, is not before it, and is not after the meeting."
    (fun m => ∀ v ∈ m.votingDate, v.chosenTogether = some true ∧ v.InOrder)
    (fun m => ∃ v ∈ m.votingDate, (v.chosenTogether = some false ∧ v.forNotice ≠ v.forVoting) ∨ ¬ v.InOrder)
    (by rintro m ⟨v, hv, h⟩ h'; have := h' v hv; rcases h with h | h <;> simp_all)
]

/-! ## §211(c): a court orders the annual meeting -/

/-- The annual meeting did not take place. May this person ask the Court of Chancery to order it? The court may; it need not. -/
structure AnnualMeetingSuit where
  clock : AnnualMeetingClock
  /-- Who asks. -/
  by_ : ChanceryApplicant
deriving DecidableEq, Repr

def annualMeetingSuitRules : List (Rule AnnualMeetingSuit) := [
  .dec "211c.applicant" (dgcl "211" "(c)" "the Court of Chancery may summarily order a meeting to be held upon the application of any stockholder or director")
    "A stockholder or a director asks." (fun s => s.by_ = .stockholder ∨ s.by_ = .director),
  (Rule.split "211c.waited" (dgcl "211" "(c)"
      "If there be a failure to hold the annual meeting or to take action by written consent to elect directors in lieu of an annual meeting for a period of 30 days after the date designated for the annual meeting")
    "More than 30 days have passed since the day set for the annual meeting or, if none was set, more than 13 months since the last one. A company that its stockholders run needs none (§351)."
    (fun s => s.clock.Late ∧ s.clock.runByStockholders = some false) (fun s => s.clock.InTime ∨ s.clock.runByStockholders = some true)
    (by rintro s (h | h) h' <;> simp_all [AnnualMeetingClock.Late])).dated (·.clock.lastMeeting) |>.dated (·.clock.lastConsent)
]

/-! ## §228(a), (b): did enough people sign? -/

/-- Did enough stockholders sign a written consent? For a matter that no other check counts, such as a stock plan or a bylaw. For electing directors see
`consent-election`; `amendment`, `merger` and others count the votes themselves. For the time limits see `consent`. One group of voters at a time: if a
class votes separately, run the check again for that class. -/
structure ConsentVotes where
  /-- Votes of those who signed. -/
  signed : Nat
  /-- All votes that may be cast on the matter, not only those of people who usually come. Leave aside shares of the company itself (§160(c)). -/
  outstanding : Nat
  /-- The vote that the law, the charter or the bylaws ask for. Leave it out only for the usual majority. -/
  required : Option VoteStandard := none
deriving DecidableEq, Repr

/-- Measured as if everybody had come and voted. -/
def ConsentVotes.Enough (c : ConsentVotes) : Prop :=
  0 < c.signed ∧ c.signed ≤ c.outstanding ∧ (c.required.getD (.ofPresent .majority)).ofAll.Met c.signed ⟨c.outstanding⟩
deriving Decidable

def consentVotesRules : List (Rule ConsentVotes) := [
  .dec "228a.minimum-votes" (dgcl "228" "(a)"
      "signed by the holders of outstanding stock having not less than the minimum number of votes that would be necessary to authorize or take such action at a meeting at which all shares entitled to vote thereon were present and voted")
    "Those who signed have the votes needed if every share came and voted: more than half of all votes, unless another vote is asked for." (·.Enough)
]

/-- The members of a corporation without stock act by written consent. For a merger see `nonstock-merger`. Not for electing the governing body: there the most
votes are enough (§215(c)(3)), and how to count them on paper is not said. -/
structure MemberConsent where
  /-- Count members, one vote each unless the charter or the bylaws say otherwise. -/
  votes : ConsentVotes
  /-- The certificate of incorporation prohibits action by consent. -/
  charterForbids : Bool
  /-- First day a consent was delivered to the corporation. -/
  firstDelivered : Day
  /-- Day the delivered consents reached the required number. -/
  sufficientOn : Day
deriving DecidableEq, Repr

def MemberConsent.asConsent (c : MemberConsent) : Consent where
  firstDelivered := c.firstDelivered
  sufficientOn := c.sufficientOn
  charterForbids := c.charterForbids

def memberConsentCore : List (Rule MemberConsent) := [
  .dec "228b.minimum-votes" (dgcl "228" "(b)"
      "signed by members having not less than the minimum number of votes that would be necessary to authorize or take such action at a meeting at which all members having a right to vote thereon were present and voted")
    "Those who signed have the votes needed if every member came and voted: more than half of all votes, unless another vote is asked for." (·.votes.Enough)
]

def memberConsentVoteRules : List (Rule MemberConsent) := memberConsentRules.map (·.on MemberConsent.asConsent) ++ memberConsentCore

end GovLean.US.DE
