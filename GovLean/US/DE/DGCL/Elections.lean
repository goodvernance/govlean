import GovLean.US.DE.DGCL.Meetings

/-!
# §§214, 216(3): electing directors at a meeting

One `Election` is one group of holders filling its seats: all voting stock, or a class that elects its own
directors (§141(d)), entered as a separate election with that class's votes.

Losing an election does not by itself remove a director: under §141(b) a director stays in office until a
successor is elected or the director resigns. These rules say who was elected, not who is in office.
-/

namespace GovLean.US.DE

structure Candidate where
  /-- Votes for. Under cumulative voting a holder may give one candidate several votes per share. -/
  yes : Nat
  /-- Votes against, or withheld. By default they have no effect; a bylaw can make them count. -/
  no : Nat := 0
  abstain : Nat := 0
  /-- The corporation declared this candidate elected. -/
  declared : Bool := true
deriving DecidableEq, Repr

/-- Not for a meeting that the court ordered: there those who come are a quorum (§211(c)), see `court-ordered-meeting`. -/
structure Election where
  /-- Votes outstanding and entitled to vote on these seats. -/
  outstanding : Nat
  /-- Votes present and entitled to vote on these seats, whether or not they were cast. -/
  present : Nat
  /-- Votes present but not entitled to vote on these seats. They count for the quorum only. -/
  presentNotEntitled : Nat := 0
  quorum : Option (Threshold .outstanding) := none
  /-- Directors to be elected. -/
  seats : Nat
  candidates : List Candidate
  /-- The vote that charter or bylaws require for each director, if they replace the plurality. -/
  required : Option VoteStandard := none
  /-- The votes were cast cumulatively (§214). -/
  cumulative : Bool := false
  /-- The certificate of incorporation provides for cumulative voting. A bylaw is not enough. -/
  charterCumulative : Bool := false
  /-- The board amended or repealed a bylaw, adopted by the stockholders, on the vote for directors. -/
  boardChangedVotersBylaw : Bool := false
  /-- The meeting was in order: called by somebody who may call it, at a place and on a day fixed the way the bylaws say, with proper notice and a proper
  record date. See `special-meeting-call`, `meeting-setup` and `meeting`. For an election by written consent: the consents were in order, see `consent`. -/
  meetingInOrder : Option Bool := none
deriving DecidableEq, Repr

namespace Election

/-- The candidate has the vote required, leaving the other candidates aside. By default one vote is enough. -/
def Qualified (e : Election) (c : Candidate) : Prop :=
  match e.required with
  | none => 0 < c.yes
  | some s => s.Met ⟨e.outstanding, c.yes, c.no, c.abstain⟩
instance (e : Election) (c : Candidate) : Decidable (e.Qualified c) := by
  unfold Qualified; cases e.required <;> infer_instance

/-- How many qualified candidates have at least as many votes as `c`, counting `c`. -/
def rank (e : Election) (c : Candidate) : Nat :=
  e.candidates.countP fun d => decide (e.Qualified d ∧ c.yes ≤ d.yes)

/-- Elected: qualified, with a seat for everyone who did as well or better. In a tie for the last seat
nobody takes it. -/
def Wins (e : Election) (c : Candidate) : Prop := e.Qualified c ∧ e.rank c ≤ e.seats
deriving Decidable

/-- No holder cast more than their votes allow: one per share for each seat, and under straight voting no
more than one per share on any candidate. -/
def BallotsFit (e : Election) : Prop :=
  (e.candidates.map (·.yes)).sum ≤ e.seats * e.present ∧
    (e.cumulative = false → ∀ c ∈ e.candidates, c.yes + c.no + c.abstain ≤ e.present)
instance (e : Election) : Decidable e.BallotsFit := by unfold BallotsFit; infer_instance

/-- How a bylaw such as "a majority of the votes cast" applies when votes are cumulated is not settled by the
statute. -/
def Unclear (e : Election) : Prop := e.cumulative = true ∧ e.required.isSome = true
deriving Decidable

/-- The attendance, for the quorum rules of §216. -/
def attendance (e : Election) : OrdinaryVote where
  poll := ⟨e.outstanding, e.present, 0, 0⟩
  presentNotEntitled := e.presentNotEntitled
  quorum := e.quorum

end Election

def electionCore : List (Rule Election) := [
  .attested "211b.in-order" (dgcl "211" "(b)" "on a date and at a time designated by or in the manner provided in the bylaws")
    "The meeting, or the written consent, at which the directors were elected was itself in order." (·.meetingInOrder),
  .dec "214.charter" (dgcl "214" "" "The certificate of incorporation of any corporation may provide that at all elections of directors of the corporation")
    "Votes were cumulated only if the charter provides for it."
    (fun e => e.cumulative = true → e.charterCumulative = true),
  .dec "216.ballots" (dgcl "216" "(3)"
      "the shares present in person or represented by proxy at the meeting and entitled to vote on the election of directors")
    "No more votes were cast than the shares present carry."
    (·.BallotsFit),
  .split "216.elected" (dgcl "216" "(3)"
      "Directors shall be elected by a plurality of the votes of the shares present in person or represented by proxy at the meeting and entitled to vote on the election of directors")
    "Everyone declared elected won a seat: by the vote set by charter or bylaws or, if they set none, by a plurality."
    (fun e => ¬ e.Unclear ∧ ∀ c ∈ e.candidates, c.declared = true → e.Wins c)
    (fun e => ¬ e.Unclear ∧ ¬ ∀ c ∈ e.candidates, c.declared = true → e.Wins c)
    (fun _ h h' => h.2 h'.2),
  .split "216.not-elected" (dgcl "216" "(3)" "Directors shall be elected by a plurality of the votes")
    "Nobody who won a seat was declared not elected."
    (fun e => ¬ e.Unclear ∧ ∀ c ∈ e.candidates, e.Wins c → c.declared = true)
    (fun e => ¬ e.Unclear ∧ ¬ ∀ c ∈ e.candidates, e.Wins c → c.declared = true)
    (fun _ h h' => h.2 h'.2),
  .dec "216.voters-bylaw" (dgcl "216" ""
      "A bylaw amendment adopted by stockholders which specifies the votes that shall be necessary for the election of directors shall not be further amended or repealed by the board of directors.")
    "The board did not change a bylaw on this vote that the stockholders had adopted."
    (·.boardChangedVotersBylaw = false)
]

def electionRules : List (Rule Election) :=
  (ordinaryVoteRules.take 3).map (·.on Election.attendance) ++ electionCore

/-- The quorum rules reused above. -/
example : (ordinaryVoteRules.take 3).map (·.id) = ["216.count", "216.quorum-floor", "216.quorum"] := by decide

/-! ## Consequences, for every election -/

/-- Never more winners than seats. -/
theorem winners_at_most_seats (e : Election) :
    e.candidates.countP (fun c => decide (e.Wins c)) ≤ e.seats := by
  -- The winner with the fewest votes is matched or beaten by every winner.
  have least : ∀ l : List Candidate, (∃ c ∈ l, e.Wins c) →
      ∃ c ∈ l, e.Wins c ∧ ∀ d ∈ l, e.Wins d → c.yes ≤ d.yes := by
    intro l
    induction l with
    | nil => rintro ⟨_, h, _⟩; simp at h
    | cons a l ih =>
      intro _
      by_cases hl : ∃ c ∈ l, e.Wins c
      · obtain ⟨c, hc, hw, hmin⟩ := ih hl
        by_cases ha : e.Wins a ∧ a.yes ≤ c.yes
        · refine ⟨a, by simp, ha.1, fun d hd hdw => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact Nat.le_refl _
          · exact Nat.le_trans ha.2 (hmin d hd hdw)
        · refine ⟨c, by simp [hc], hw, fun d hd hdw => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · have : ¬ d.yes ≤ c.yes := fun h => ha ⟨hdw, h⟩
            omega
          · exact hmin d hd hdw
      · rename_i h
        obtain ⟨c, hc, hw⟩ := h
        rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨c, by simp, hw, fun d hd hdw => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact Nat.le_refl _
          · exact absurd ⟨d, hd, hdw⟩ hl
        · exact absurd ⟨c, hc, hw⟩ hl
  by_cases h : ∃ c ∈ e.candidates, e.Wins c
  · obtain ⟨c, _, hw, hmin⟩ := least _ h
    refine Nat.le_trans (List.countP_mono_left fun d hd hdw => ?_) hw.2
    simp only [decide_eq_true_eq] at hdw ⊢
    exact ⟨hdw.1, hmin d hd hdw⟩
  · have : e.candidates.countP (fun c => decide (e.Wins c)) = 0 :=
      List.countP_eq_zero.mpr fun c hc => by simpa using fun hw => h ⟨c, hc, hw⟩
    omega

/-- **Under the default rule, one vote elects an unopposed nominee**, however many are withheld or cast against. -/
theorem one_vote_elects_the_unopposed {e : Election} {c : Candidate} (hr : e.required = none)
    (hseats : e.candidates.length ≤ e.seats) (hv : 0 < c.yes) : e.Wins c :=
  ⟨by simpa [Election.Qualified, hr] using hv, Nat.le_trans List.countP_le_length hseats⟩

/-- **Cumulative voting guarantees a minority a seat.** Holders of `x` votes who cumulate them on one candidate
elect that candidate if `x` is more than `1/(seats + 1)` of the votes present, whatever everyone else does. -/
theorem cumulative_minority_elects_one {e : Election} {c : Candidate} {x : Nat}
    (hr : e.required = none) (hs : 0 < e.seats)
    (hballots : e.BallotsFit) (hall : c.yes = e.seats * x) (hx : e.present < (e.seats + 1) * x) :
    e.Wins c := by
  have hxpos : 0 < x := Nat.pos_of_ne_zero fun h => by simp [h] at hx
  have hpos : 0 < c.yes := hall ▸ Nat.mul_pos hs hxpos
  -- Every other candidate who does as well uses up at least `c.yes` of the remaining votes.
  have bound : ∀ (p : Candidate → Bool) (l : List Candidate), (∀ d, p d = true → c.yes ≤ d.yes) →
      l.countP p * c.yes ≤ (l.map (·.yes)).sum := by
    intro p l hp
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : p a = true
      · have := hp a ha
        simp only [List.countP_cons, ha, ite_true, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]; omega
      · simp only [List.countP_cons, ha, List.map_cons, List.sum_cons]; simp; omega
  refine ⟨by simpa [Election.Qualified, hr] using hpos, Nat.le_of_not_lt fun hlt => ?_⟩
  have h1 := bound (fun d => decide (e.Qualified d ∧ c.yes ≤ d.yes)) e.candidates (by simp)
  have h2 : (e.seats + 1) * c.yes ≤ e.seats * e.present :=
    Nat.le_trans (Nat.mul_le_mul_right _ hlt) (Nat.le_trans h1 hballots.1)
  rw [hall, Nat.mul_left_comm] at h2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hx (Nat.le_of_mul_le_mul_left h2 hs))

end GovLean.US.DE
