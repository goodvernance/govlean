import GovLean.US.DE.DGCL.Basic

/-! # §§160(c), 211, 213, 216, 222, 223, 228: how stockholders act -/

namespace GovLean.US.DE

/-! ## §160(c): shares that cannot vote -/

/-- Who owns a block of shares, seen from the corporation holding the vote. -/
inductive Owner where
  | outsider
  | corporationItself
  | controlledEntity
  /-- Held by the corporation as a fiduciary: may vote. -/
  | fiduciary
deriving DecidableEq, Repr

structure Block where
  owner : Owner
  votes : Nat
deriving DecidableEq, Repr

def Block.eligible (b : Block) : Nat :=
  match b.owner with
  | .outsider | .fiduciary => b.votes
  | .corporationItself | .controlledEntity => 0

/-- Votes that count, both for the vote and for the quorum. -/
def eligibleVotes (bs : List Block) : Nat := (bs.map Block.eligible).sum

/-! ## Meetings -/

/-- Notice and record date of a stockholder meeting. Who fixed its place and its day, and a separate record date for voting: see `meeting-setup`. -/
structure Meeting where
  /-- `(day the resolution was adopted, record date)` if the board fixed one. -/
  recordFixed : Option (Day × Day)
  noticeGiven : Day
  held : Day
  special : Bool
  /-- The notice states the purpose (required for a special meeting). -/
  purposeStated : Bool
  /-- Everyone entitled to notice waived it in writing or attended without objecting (§229). A waiver has to name the business of the meeting only if
  the charter or the bylaws ask for that. -/
  waivedByAll : Bool := false
deriving DecidableEq, Repr

namespace Meeting

/-- The record date for notice: as fixed, or by default the day before notice is given (the day
before the meeting if notice is waived). -/
def recordDate (m : Meeting) : Day :=
  match m.recordFixed with
  | some (_, r) => r
  | none => if m.waivedByAll then ⟨m.held.n - 1⟩ else ⟨m.noticeGiven.n - 1⟩

end Meeting

def meetingRules : List (Rule Meeting) := [
  .dec "213a.not-backdated" (dgcl "213" "(a)"
      "which record date shall not precede the date upon which the resolution fixing the record date is adopted by the board of directors")
    "The record date is not earlier than the resolution that fixed it."
    (fun m => ∀ p ∈ m.recordFixed, p.1 ≤ p.2),
  .dec "213a.window" (dgcl "213" "(a)"
      "which record date shall not be more than 60 nor less than 10 days before the date of such meeting")
    "A fixed record date is 10 to 60 days before the meeting."
    (fun m => ∀ p ∈ m.recordFixed, p.2.Within m.held 10 60),
  .dec "222b.notice" (dgcl "222" "(b)"
      "the notice of any meeting shall be given not less than 10 nor more than 60 days before the date of the meeting")
    "Notice was given 10 to 60 days before the meeting, or everyone waived it (§229)."
    (fun m => m.waivedByAll = true ∨ m.noticeGiven.Within m.held 10 60),
  .dec "222a.purpose" (dgcl "222" "(a)"
      "in the case of a special meeting, the purpose or purposes for which the meeting is called")
    "Notice of a special meeting states its purpose, unless everyone waived notice (§229)."
    (fun m => m.special = true → m.waivedByAll = true ∨ m.purposeStated = true)
]

/-! ## §216: quorum and required vote -/

/-- A vote by one voting group on something other than electing directors, where no other
section sets the vote. -/
structure OrdinaryVote where
  poll : Poll
  /-- Votes present at the meeting but not entitled to vote on this matter. They count for the
  quorum (1) but not in the vote (2). -/
  presentNotEntitled : Nat := 0
  quorum : Option (Threshold .outstanding) := none
  /-- The vote required by charter or bylaws, if they specify one. They may measure it against the votes
  present, the votes cast or all votes outstanding. -/
  required : Option VoteStandard := none
deriving DecidableEq, Repr

namespace OrdinaryVote
def quorumRule (v : OrdinaryVote) : Threshold .outstanding := v.quorum.getD .majority
def voteRule (v : OrdinaryVote) : VoteStandard := v.required.getD (.ofPresent .majority)
end OrdinaryVote

def ordinaryVoteRules : List (Rule OrdinaryVote) := [
  .dec "216.count" (dgcl "216" ""
      "present in person or represented by proxy")
    "No more votes are present than exist."
    (fun v => v.poll.presentN + v.presentNotEntitled ≤ v.poll.outstanding),
  -- If a majority came, nothing turns on a clause that sets a lower quorum.
  (Rule.dec "216.quorum-floor" (dgcl "216" ""
      "in no event shall a quorum consist of less than 1/3 of the shares entitled to vote at the meeting")
    "A lower quorum set by charter or bylaws, if the vote needs it, is at least one third of the shares entitled to vote."
    (fun v => ∀ t ∈ v.quorum, 0 < t.den ∧ t.den ≤ 3 * t.num)).when
    (fun v => ¬ (Threshold.majority : Threshold .outstanding).Met (v.poll.presentN + v.presentNotEntitled) v.poll.out),
  .dec "216.quorum" (dgcl "216" "(1)"
      "A majority of the shares entitled to vote, present in person or represented by proxy, shall constitute a quorum at a meeting of stockholders")
    "A quorum was present." (fun v => v.quorumRule.Met (v.poll.presentN + v.presentNotEntitled) v.poll.out),
  -- The default. The first sentence of §216 lets the charter or bylaws specify another vote.
  .dec "216.vote" (dgcl "216" "(2)"
      "the affirmative vote of the majority of shares present in person or represented by proxy at the meeting and entitled to vote on the subject matter shall be the act of the stockholders")
    "The vote set by charter or bylaws was reached or, if they set none, a majority of the votes present (so abstentions count against)."
    (fun v => v.voteRule.Met v.poll)
]

/-! ## §228: written consent -/

/-- Form and time limits of a written consent. Whether enough votes signed is not asked here: see the check on the act itself, such as `amendment`, or
`consent-votes`. For members of a company without stock see `member-consent`. -/
structure Consent where
  /-- First day a consent was delivered to the corporation. -/
  firstDelivered : Day
  /-- Day the delivered consents reached the required number. -/
  sufficientOn : Day
  /-- The certificate of incorporation prohibits action by consent. -/
  charterForbids : Bool
  /-- `(day the resolution was adopted, record date)` if the board fixed one (§213(b)). -/
  recordFixed : Option (Day × Day) := none
  /-- Every holder entitled to vote consented, so nobody is owed notice. -/
  unanimous : Bool := false
  /-- Prompt notice went to the holders who did not consent (§228(e)). -/
  noticeToOthers : Option Bool := none
deriving DecidableEq, Repr

/-- These rules cover the form and timing of consents. Whether enough votes signed is checked by the
rule for the action itself, such as `242b1.majority`. -/
def consentRules : List (Rule Consent) := [
  .dec "213b.window" (dgcl "213" "(b)"
      "which date shall not be more than 10 days after the date upon which the resolution fixing the record date is adopted by the board of directors")
    "A record date fixed for consents falls 0 to 10 days after the resolution that fixed it."
    (fun c => ∀ p ∈ c.recordFixed, p.1 ≤ p.2 ∧ p.1.until p.2 ≤ 10),
  .dec "228a.permitted" (dgcl "228" "(a)"
      "Unless otherwise provided in the certificate of incorporation, any action required by this chapter to be taken at any annual or special meeting of stockholders")
    "The charter does not prohibit action by written consent." (·.charterForbids = false),
  .dec "228c.sixty-days" (dgcl "228" "(c)"
      "are delivered to the corporation in the manner required by this section within 60 days of the first date on which a consent is so delivered to the corporation")
    "Enough consents arrived within 60 days of the first one."
    (fun c => c.firstDelivered ≤ c.sufficientOn ∧ c.firstDelivered.until c.sufficientOn ≤ 60)
]

/-- Duties that follow a consent. The statute does not say that breaching them voids the
action, so they are kept out of the validity rules. -/
def consentDuties : List (Rule Consent) := [
  (Rule.attested "228e.notice" (dgcl "228" "(e)"
      "prompt notice of the taking of the action by consent shall be given to those stockholders or members as of the record date for the action by consent who have not consented")
    "Prompt notice was given to holders who did not consent." (·.noticeToOthers)).when
    (·.unanimous = false)
]

/-- §211(b): electing directors by consent instead of holding the annual meeting. -/
structure ConsentElection where
  outstanding : Nat
  signed : Nat
  directorships : Nat
  vacant : Nat
  filled : Nat
  /-- The certificate of incorporation prohibits electing directors by consent. -/
  charterForbids : Bool
  /-- The charter provides for cumulative voting (§214). -/
  cumulativeVoting : Bool
  /-- A higher vote to elect directors set by charter or bylaws (§216). -/
  higherVote : Option (Threshold .outstanding)
deriving DecidableEq, Repr

def consentElectionRules : List (Rule ConsentElection) := [
  .dec "211b.permitted" (dgcl "211" "(b)"
      "Stockholders may, unless the certificate of incorporation otherwise provides, act by written consent to elect directors")
    "The charter does not prohibit electing directors by consent." (·.charterForbids = false),
  .split "211b.enough-votes" (dgcl "228" "(a)"
      "the minimum number of votes that would be necessary to authorize or take such action at a meeting at which all shares entitled to vote thereon were present and voted")
    "A majority signed, and no cumulative or higher vote applies. Other cases are left to counsel."
    (fun e => e.signed ≤ e.outstanding ∧
      (Threshold.majority : Threshold .outstanding).Met e.signed ⟨e.outstanding⟩ ∧
      e.cumulativeVoting = false ∧ AlsoMeets e.higherVote e.signed ⟨e.outstanding⟩)
    (fun e => e.signed = 0 ∨ e.outstanding < e.signed)
    (fun e h ⟨h1, h2, _⟩ => by simp [Threshold.majority_met] at h2; omega),
  .dec "211b.in-lieu" (dgcl "211" "(b)"
      "if such consent is less than unanimous, such action by written consent may be in lieu of holding an annual meeting only if all of the directorships to which directors could be elected at an annual meeting held at the effective time of such action are vacant and are filled by such action")
    "The consent was unanimous, or every seat was vacant and all were filled."
    (fun e => e.signed = e.outstanding ∨
      (e.vacant = e.directorships ∧ e.filled = e.directorships))
]

/-! ## §223: filling vacancies -/

structure VacancyFill where
  /-- The seat belongs to a class or series that elects its own directors. -/
  classSeat : Bool
  /-- Directors in office who may fill the seat: all of them, or for a class seat only those
  elected by that class. `yes` counts the same directors. -/
  electorsInOffice : Nat
  yes : Nat
  /-- The charter or bylaws take this power away from the directors. -/
  otherwiseProvided : Bool
deriving DecidableEq, Repr

def VacancyFill.Carried (v : VacancyFill) : Prop :=
  v.yes ≤ v.electorsInOffice ∧
    (Threshold.majority : Threshold .inOffice).Met v.yes ⟨v.electorsInOffice⟩
deriving Decidable

def vacancyRules : List (Rule VacancyFill) := [
  .dec "223a.power" (dgcl "223" "(a)"
      "Unless otherwise provided in the certificate of incorporation or bylaws")
    "The charter and bylaws leave this power with the directors." (·.otherwiseProvided = false),
  (Rule.dec "223a1.vote" (dgcl "223" "(a)(1)"
      "may be filled by a majority of the directors then in office, although less than a quorum, or by a sole remaining director")
    "A majority of the directors in office voted yes; no quorum is needed."
    (·.Carried)).when (·.classSeat = false),
  (Rule.dec "223a2.vote" (dgcl "223" "(a)(2)"
      "may be filled by a majority of the directors elected by such class or classes or series thereof then in office, or by a sole remaining director so elected")
    "For a class seat, a majority of the directors elected by that class voted yes."
    (·.Carried)).when (·.classSeat = true)
]

end GovLean.US.DE
