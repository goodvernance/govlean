import GovLean.Core.Day
import GovLean.Core.Rule

/-! # Whether and when something happened

`Option Day` cannot tell "it never happened" from "nobody knows", and the two lead to different answers: a duty that was never done is missed, one that
nobody knows about is open. Use `Event` for what somebody did or received, and `Option Day` for a date that a document may or may not set.
-/

namespace GovLean

inductive Event where
  | on (d : Day)
  | never
  | unknown
deriving DecidableEq, Repr, Inhabited

namespace Event
/-- The day, if it happened and the day is known. In a rule that is `dated` by this event, `none` means `never`. -/
def day? : Event → Option Day
  | .on d => some d
  | _ => none

def known (e : Event) : Bool := e != .unknown
end Event

/-- A rule that turns on when something happened: open as long as nobody knows. -/
def Rule.dated {α : Type} (r : Rule α) (e : α → Event) : Rule α where
  id := r.id
  cite := r.cite
  summary := r.summary
  holds a := e a ≠ .unknown ∧ r.holds a
  eval a := if e a = .unknown then .gap else r.eval a
  sound a h := by
    by_cases he : e a = .unknown <;> simp only [he, ite_true, ite_false, reduceCtorEq] at h
    exact ⟨he, r.sound a h⟩
  refute a h := by
    by_cases he : e a = .unknown <;> simp only [he, ite_true, ite_false, reduceCtorEq] at h
    exact fun hh => r.refute a h hh.2

/-- Done, and no later than `last`. -/
def InTime (done : Event) (last : Day) : Prop := ∃ d ∈ done.day?, d ≤ last
deriving Decidable

/-- The last day has passed without it. Until then an act not yet done is an open question, not a breach. -/
def Missed (done : Event) (last today : Day) : Prop :=
  ¬ InTime done last ∧ done ≠ .unknown ∧ (last < today ∨ ∃ d ∈ done.day?, last < d)
deriving Decidable

end GovLean
