import GovLean.US.DE.DGCL.S242

/-!
# §204: ratifying defective corporate acts

Covers the board resolutions, whether stockholders must approve, notice and the vote. In `Holders.lean`: ratifying the initial
board (b)(2), certificates of validation (e), notice of the ratification (g) and the time to challenge it.
-/

namespace GovLean.US.DE

/-- The vote that this type of act requires, then or now, whichever is greater (d)(4). -/
inductive VoteNeeded where
  | ofOutstanding (t : Threshold .outstanding)
  | atMeeting (quorum : Threshold .outstanding) (vote : VoteStandard)
deriving DecidableEq, Repr

/-- One group that had to approve: all voting stock, a class, or a series. Valid stock only; putative
stock is excluded by (d)(5). -/
structure GroupVote where
  poll : Poll
  needed : VoteNeeded
  /-- Votes present but not entitled to vote on this matter: they count for a quorum only. -/
  presentNotEntitled : Nat := 0
deriving DecidableEq, Repr

/-- Did the group approve? By consent (§228(a)) the vote is measured as if every share were present and voted, so
a fraction of those present or voting becomes a fraction of those outstanding. A group with no shares outstanding
is not required to approve (d)(4)(a). -/
def GroupVote.Carried (g : GroupVote) (byConsent : Bool) : Prop :=
  g.poll.outstanding = 0 ∨
    (g.poll.presentN + g.presentNotEntitled ≤ g.poll.outstanding ∧
      match g.needed, byConsent with
      | .ofOutstanding t, _ => t.Met g.poll.yes g.poll.out
      | .atMeeting _ v, true => v.ofAll.Met g.poll.yes g.poll.out
      | .atMeeting q v, false => q.den ≤ 3 * q.num ∧
          q.Met (g.poll.presentN + g.presentNotEntitled) g.poll.out ∧ v.Met g.poll)
instance (g : GroupVote) (b : Bool) : Decidable (g.Carried b) := by
  unfold GroupVote.Carried; cases g.needed <;> cases b <;> infer_instance

/-- Did the act fail because it broke §203, on deals with a holder of 15% or more? -/
inductive TakeoverFailure where
  | no
  /-- All votes that this holder does not own, and how many of them approved the ratification. -/
  | yes (others inFavor : Nat)
  | unknown
deriving DecidableEq, Repr

/-- Two thirds of the votes of the other holders, as §203(a)(3) asks. -/
def TakeoverFailure.Cured : TakeoverFailure → Prop
  | .no => True
  | .yes others inFavor => inFavor ≤ others ∧ 0 < others ∧ 2 * others ≤ 3 * inFavor
  | .unknown => False
instance (t : TakeoverFailure) : Decidable t.Cured := by unfold TakeoverFailure.Cured; split <;> infer_instance

/-- The board, and often the stockholders, repair a faulty act. Whether there is anything that can be repaired: see `ratifiable-act`. -/
structure Ratification where
  /-- The board's vote on these resolutions. It takes the quorum and the vote that this kind of act needs today. -/
  board : BoardAct
  /-- The charter, the bylaws, a contract or the statute, as they were on the day of the act, asked for a larger quorum or vote of the board or for
  the vote of certain directors: that was met now as well. True if they asked for no more than today, or only for directors chosen by a class with
  no shares left or by somebody who is no longer a stockholder. -/
  metOlderBoardRules : Option Bool := none
  resolved : Day
  /-- The five statements required by (b)(1)(A) to (E). -/
  statesAct : Bool
  statesDate : Bool
  /-- `none` if the act issued no putative stock. -/
  statesShares : Option Bool
  statesFailure : Bool
  statesApproval : Bool
  /-- (c)(1): the act needed a stockholder vote, then or now. For an act that broke §203 see `brokeTakeoverLaw`. For stock beyond the number that the charter allows this is a
  yes if more shares of the class are needed, because that takes a vote (§242(b)). It is a no if the board created the series and the class
  still has room, because then the board can enlarge the series alone (§151(g)). No ruling decides the point. -/
  stockholderVoteNeeded : Bool
  /-- (c)(2): no valid stock is outstanding and entitled to vote. -/
  noValidStock : Bool
  /-- The ratifying vote: a meeting, or written consent under §228 (see §204(g)). -/
  route : Option Route
  /-- Every group whose approval the act required. -/
  groups : List GroupVote
  /-- Someone has confirmed that `groups` leaves nobody out. -/
  groupsComplete : Option Bool
  brokeTakeoverLaw : TakeoverFailure := .no
  /-- For a meeting: notice also went to everybody who held stock, valid or not, at the time of the act (or on the record date of that act, if it had one), as
  far as the records show who and where they are. True also if a listed company put it in a public filing with the SEC. -/
  pastHoldersTold : Option Bool := none
  /-- For a meeting: notice also went to everybody who holds stock now, valid or in doubt, with or without a vote. True also if a listed company put it in a
  public filing with the SEC. -/
  presentHoldersTold : Option Bool := none
  /-- For a meeting: the notice has the board resolutions, or the five facts in them, and says that a challenge must be brought within 120 days from the time
  the ratification takes effect. -/
  noticeComplete : Option Bool := none
  /-- What is ratified is the election of a director. For the first board see `first-board-ratified`. -/
  ofDirectorElection : Bool := false
deriving DecidableEq, Repr

namespace Ratification
def BrokeTakeoverLaw (r : Ratification) : Bool := r.brokeTakeoverLaw matches .yes ..
/-- §204(c)(1) and (2). -/
def MustSubmit (r : Ratification) : Prop := (r.stockholderVoteNeeded = true ∨ r.BrokeTakeoverLaw = true) ∧ r.noValidStock = false
deriving Decidable
def meeting? (r : Ratification) : Option Meeting := r.route.bind Route.meeting?
def consent? (r : Ratification) : Option Consent := r.route.bind Route.consent?
/-- A meeting was needed, and not everybody waived its notice. -/
def NoticeOwed (r : Ratification) : Prop := r.MustSubmit ∧ ∃ m ∈ r.meeting?, m.waivedByAll = false
deriving Decidable
/-- (d)(4)b: more than half of the votes present and entitled to vote; by consent, of all votes. -/
def ElectionVote (r : Ratification) (p : Poll) : Prop :=
  p.outstanding = 0 ∨ if r.consent?.isSome then (Threshold.majority : Threshold .outstanding).Met p.yes p.out
    else (Threshold.majority : Threshold .present).Met p.yes p.present
deriving Decidable
end Ratification

def ratificationCore : List (Rule Ratification) := [
  .dec "204b1.contents" (dgcl "204" "(b)(1)"
      "the board of directors of the corporation shall adopt resolutions stating:")
    "The resolutions state the act, its date, any putative shares, the failure, and approval."
    (fun r => r.statesAct = true ∧ r.statesDate = true ∧ r.statesShares ≠ some false ∧
      r.statesFailure = true ∧ r.statesApproval = true),
  .attested "204b1.older-rules" (dgcl "204" "(b)(1)"
      "such larger number or portion of such directors or such specified directors shall be required for a quorum to be present or to adopt the resolutions")
    "If the rules at the time of the act asked more of the board than today's, the board met those too." (·.metOlderBoardRules),
  .dec "204c.submit" (dgcl "204" "(c)"
      "shall be submitted to stockholders for approval as provided in subsection (d) of this section, unless:")
    "If the act needed a stockholder vote, the ratification was put to one."
    (fun r => r.MustSubmit → r.route.isSome ∧ (r.stockholderVoteNeeded = true → r.groups ≠ [])),
  (Rule.dec "204d.order" (dgcl "204" "(d)(3)"
      "The notice shall contain a copy of the resolutions adopted by the board of directors")
    "The board adopted the resolutions before notice went out and before stockholders acted."
    (fun r => ∀ x ∈ r.route, ResolvedBeforeNotice r.resolved x ∧ r.resolved ≤ x.day)).when (·.MustSubmit),
  (Rule.dec "204d1.notice" (dgcl "204" "(d)(1)"
      "due notice of the time, place, if any, and purpose of the meeting shall be given at least 20 days before the date of the meeting to each holder of valid stock and putative stock, whether voting or nonvoting")
    "Notice stating the purpose went out at least 20 days ahead, or everyone waived it."
    (fun r => ∀ m ∈ r.meeting?, m.waivedByAll = true ∨
      (m.purposeStated = true ∧ 20 ≤ m.noticeGiven.until m.held))).when (·.MustSubmit),
  (Rule.attested "204d2.past-holders" (dgcl "204" "(d)(2)"
      "The notice shall also be given to the holders of record of valid stock and putative stock, whether voting or nonvoting, as of the time of the defective corporate act")
    "Notice of the meeting also went to those who held stock at the time of the act." (·.pastHoldersTold)).when (·.NoticeOwed),
  (Rule.attested "204d1.recipients" (dgcl "204" "(d)(1)"
      "to each holder of valid stock and putative stock, whether voting or nonvoting, at the address of such holder")
    "Notice of the meeting went to everybody who holds stock now, valid or in doubt, with or without a vote." (·.presentHoldersTold)).when (·.NoticeOwed),
  (Rule.attested "204d3.contents" (dgcl "204" "(d)(3)" "must be brought within 120 days from the applicable validation effective time")
    "The notice has the board resolutions, or the facts in them, and the 120-day limit for a challenge." (·.noticeComplete)).when (·.NoticeOwed),
  (Rule.confirmed "204d4.groups-complete" (dgcl "204" "(d)(4)a."
      "the presence or approval of such larger number or portion of stock or of such class or series thereof or of such specified stockholders shall be required")
    "Someone confirmed that every group whose approval the act required is listed."
    (·.groupsComplete)).when (fun r => r.stockholderVoteNeeded = true ∧ r.MustSubmit),
  (Rule.dec "204d4.vote" (dgcl "204" "(d)(4)"
      "the quorum and voting requirements applicable to ratification of such defective corporate act shall be the quorum and voting requirements applicable to the type of defective corporate act proposed to be ratified")
    "Every group listed approved the ratification by the vote that type of act requires."
    (fun r => ∀ g ∈ r.groups, g.Carried r.consent?.isSome)).when (·.MustSubmit),
  (Rule.dec "204d4b.election" (dgcl "204" "(d)(4)b"
      "shall require the affirmative vote of the majority of shares present at the meeting and entitled to vote on the election of such director")
    "To ratify the election of a director, a plurality is not enough: more than half of the shares present voted yes."
    (fun r => ∀ g ∈ r.groups, r.ElectionVote g.poll)).when (fun r => r.ofDirectorElection = true ∧ r.MustSubmit),
  (Rule.split "204d4c.takeover-vote" (dgcl "204" "(d)(4)c"
      "In the event of a failure of authorization resulting from failure to comply with the provisions of § 203 of this title, the ratification of the defective corporate act shall require the vote set forth in § 203(a)(3) of this title")
    "If the act broke §203, two thirds of the votes that the 15% holder does not own approved, at a meeting and not by written consent."
    (fun r => r.brokeTakeoverLaw = .no ∨ (r.brokeTakeoverLaw.Cured ∧ r.consent? = none))
    (fun r => r.brokeTakeoverLaw ≠ .unknown ∧ r.brokeTakeoverLaw ≠ .no ∧ (¬ r.brokeTakeoverLaw.Cured ∨ r.consent? ≠ none))
    (by rintro r ⟨_, h2, h3⟩ (h | ⟨h, h'⟩) <;> simp_all)).when (·.noValidStock = false)
]

def ratificationRules : List (Rule Ratification) :=
  boardRules.map (·.on Ratification.board) ++
  -- A vote that nobody had to hold cannot spoil the ratification (§204(c)).
  ((meetingRules.take 3).map (·.onSome Ratification.meeting?) ++ consentRules.map (·.onSome Ratification.consent?)).map (·.when (·.MustSubmit)) ++
  ratificationCore

/-- The meeting rules reused above. -/
example : (meetingRules.take 3).map (·.id) = ["213a.not-backdated", "213a.window", "222b.notice"] := by
  decide

end GovLean.US.DE
