import GovLean.US.DE.DGCL.S242

/-!
# §141(k): stockholders removing a director

Outside this file: voting agreements between stockholders, which may bind them to keep a director; what counts as
cause; and the notice and hearing that a removal for cause calls for.
-/

namespace GovLean.US.DE

structure DirectorRemoval where
  /-- All votes entitled to elect directors. Consents count as votes for removal. -/
  poll : Poll
  /-- The votes of the class or series that alone elects this director, if one does. -/
  classPoll : Option Poll := none
  /-- The removal is for cause. `none`: cause is claimed, and nobody has decided whether it exists. -/
  cause : Option Bool
  /-- For a removal for cause, even if the stockholders could have removed the director without one: before the vote the director was told the
  precise charges, in good time, and had a full chance to answer them. -/
  fairProcess : Option Bool := none
  /-- The board is divided into classes with staggered terms (§141(d)). -/
  classified : Bool
  /-- With a classified board: the charter allows removal without cause all the same. -/
  charterAllowsWithoutCause : Bool := false
  /-- Directors are elected by cumulative voting and only some are being removed: how many seats are elected together
  (the whole board, or this director's class). -/
  cumulativeSeats : Option Nat := none
  /-- A greater vote that the charter requires. -/
  charterVote : Option (Threshold .outstanding) := none
  route : Route
deriving DecidableEq, Repr

namespace DirectorRemoval

/-- Whose vote counts: for cause, all the voting stock; without cause, the class that elected the director. If cause
is not settled, both. -/
def polls (r : DirectorRemoval) : List Poll :=
  match r.cause, r.classPoll with
  | some false, some c => [c]
  | none, some c => [r.poll, c]
  | _, _ => [r.poll]

theorem polls_ne_nil (r : DirectorRemoval) : r.polls ≠ [] := by unfold polls; split <;> simp

def Majority (p : Poll) : Prop := p.WF ∧ (Threshold.majority : Threshold .outstanding).Met p.yes p.out
deriving Decidable

/-- The votes for keeping the director could elect one at the turnout there was, or could not even if everybody voted.
In between nobody can say. By consent nobody votes against, so those who did not sign are counted, and the answer is
never a certain "yes". `x` votes elect one of `n` directors when they are more than 1/(n + 1) of the votes. -/
def CannotKeep (r : DirectorRemoval) (n : Nat) (p : Poll) : Prop :=
  match r.route with
  | .meeting _ => p.no * (n + 1) ≤ p.yes + p.no
  | .consent _ => (p.outstanding - p.yes) * (n + 1) ≤ p.outstanding
def CanKeep (r : DirectorRemoval) (n : Nat) (p : Poll) : Prop :=
  match r.route with
  | .meeting _ => p.outstanding < p.no * (n + 1) ∧ p.yes + p.no < p.no * (n + 1)
  | .consent _ => False
instance (r : DirectorRemoval) (n : Nat) (p : Poll) : Decidable (r.CannotKeep n p) := by
  unfold CannotKeep; split <;> infer_instance
instance (r : DirectorRemoval) (n : Nat) (p : Poll) : Decidable (r.CanKeep n p) := by
  unfold CanKeep; split <;> infer_instance

end DirectorRemoval

open DirectorRemoval in
def removalCore : List (Rule DirectorRemoval) := [
  .split "141k.majority" (dgcl "141" "(k)"
      "may be removed, with or without cause, by the holders of a majority of the shares then entitled to vote at an election of directors")
    "A majority of all the votes entitled to elect directors was for removal. If one class elects this director, only its votes count for a removal without cause."
    (fun r => ∀ p ∈ r.polls, Majority p) (fun r => ∀ p ∈ r.polls, ¬ Majority p)
    (fun r h h' => by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ r.polls_ne_nil
      exact h p hp (h' p hp)),
  .split "141k.cause" (dgcl "141" "(k)(1)"
      "Unless the certificate of incorporation otherwise provides, in the case of a corporation whose board is classified as provided in subsection (d) of this section, stockholders may effect such removal only for cause")
    "If the board has staggered terms, there was cause, or the charter does not ask for it."
    (fun r => r.cause = some true ∨ r.classified = false ∨ r.charterAllowsWithoutCause = true)
    (fun r => r.cause = some false ∧ r.classified = true ∧ r.charterAllowsWithoutCause = false)
    (fun _ ⟨h1, h2, h3⟩ h => by simp [h1, h2, h3] at h),
  .split "141k.cumulative" (dgcl "141" "(k)(2)"
      "no director may be removed without cause if the votes cast against such director’s removal would be sufficient to elect such director if then cumulatively voted")
    "With cumulative voting and no cause, the votes against removal were too few to elect the director."
    (fun r => r.cause = some true ∨ ∀ n ∈ r.cumulativeSeats, ∀ p ∈ r.polls, r.CannotKeep n p)
    (fun r => r.cause = some false ∧ ∃ n ∈ r.cumulativeSeats, ∃ p ∈ r.polls, r.CanKeep n p)
    (fun r ⟨hc, n, hn, p, hp, h⟩ h' => by
      rcases h' with h' | h'
      · simp [hc] at h'
      · have h' := h' n hn p hp
        unfold CanKeep at h; unfold CannotKeep at h'
        split at h <;> simp_all <;> omega),
  .split "102b4.removal-vote" (dgcl "102" "(b)(4)"
      "Provisions requiring for any corporate action, the vote of a larger portion of the stock or of any class or series thereof")
    "Any greater vote that the charter requires was reached."
    (fun r => ∀ p ∈ r.polls, AlsoMeets r.charterVote p.yes p.out)
    (fun r => ∀ p ∈ r.polls, ¬ AlsoMeets r.charterVote p.yes p.out)
    (fun r h h' => by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ r.polls_ne_nil
      exact h p hp (h' p hp))
]

def removalRules : List (Rule DirectorRemoval) :=
  meetingRules.map (·.onSome (·.route.meeting?)) ++ consentRules.map (·.onSome (·.route.consent?)) ++ removalCore

end GovLean.US.DE
