import GovLean.Core.Rule

/-!
# Texts of different rank

A corporation is governed by several texts at once: the statute, the charter, the bylaws. Each one settles some
questions and leaves others open, and the higher one prevails.

A `Source` is any text seen as the answers it gives to yes-or-no questions of some type `Q`. Nothing here is about one
country or one kind of document: pick a `Q`, say what each text answers, and you get

- `governs`: the answer in force, from the highest text that gives one;
- `clashes`: every tested question on which two texts give opposite answers, each one a concrete scenario;
- proofs that a lower text never prevails, that a reported clash is real, and that without clashes rank does not matter.
-/

namespace GovLean

/-- A text, seen as the answers it gives. `none`: it does not settle the question. -/
structure Source (Q : Type) where
  name : String
  says : Q → Option Bool

variable {Q : Type}

/-- Both texts settle the question, in opposite ways. -/
def Clash (a b : Source Q) (q : Q) : Prop := ∃ x, a.says q = some x ∧ b.says q = some (!x)

instance (a b : Source Q) (q : Q) : Decidable (Clash a b q) :=
  match ha : a.says q, hb : b.says q with
  | some x, some y =>
    if h : y = !x then .isTrue ⟨x, ha, by rw [hb, h]⟩
    else .isFalse (by rintro ⟨z, h1, h2⟩; simp_all)
  | none, _ => .isFalse (by rintro ⟨z, h1, _⟩; simp_all)
  | some _, none => .isFalse (by rintro ⟨z, _, h2⟩; simp_all)

theorem Clash.symm {a b : Source Q} {q : Q} (h : Clash a b q) : Clash b a q := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨!x, h2, by simpa using h1⟩

/-- The answer in force. The list goes from the highest text to the lowest; the first that settles the question decides. -/
def governs : List (Source Q) → Q → Option Bool
  | [], _ => none
  | s :: rest, q => match s.says q with
    | some x => some x
    | none => governs rest q

/-- **A lower text never prevails.** Once the highest text settles a question, nothing below it changes the answer. -/
theorem governs_of_highest {s : Source Q} {q : Q} {x : Bool} (h : s.says q = some x) (rest : List (Source Q)) :
    governs (s :: rest) q = some x := by simp [governs, h]

/-- A text that is silent leaves the question to those below. -/
theorem governs_of_silent {s : Source Q} {q : Q} (h : s.says q = none) (rest : List (Source Q)) :
    governs (s :: rest) q = governs rest q := by simp [governs, h]

/-- The answer in force always comes from one of the texts. -/
theorem governs_mem {l : List (Source Q)} {q : Q} {x : Bool} (h : governs l q = some x) :
    ∃ s ∈ l, s.says q = some x := by
  induction l with
  | nil => simp [governs] at h
  | cons s rest ih =>
    cases hs : s.says q with
    | some y => exact ⟨s, by simp, by simpa [governs, hs] using h⟩
    | none =>
      obtain ⟨t, ht, h'⟩ := ih (by simpa [governs, hs] using h)
      exact ⟨t, by simp [ht], h'⟩

/-- Without clashes, the answer in force is the answer of every text that gives one. -/
theorem governs_of_mem {l : List (Source Q)} {q : Q} (hc : ∀ a ∈ l, ∀ b ∈ l, ¬ Clash a b q)
    {s : Source Q} {x : Bool} (hs : s ∈ l) (h : s.says q = some x) : governs l q = some x := by
  induction l with
  | nil => simp at hs
  | cons t rest ih =>
    cases ht : t.says q with
    | some y =>
      have hn := hc t (by simp) s hs
      have : y = x := by
        cases x <;> cases y <;> simp_all [Clash]
      simp [governs, ht, this]
    | none =>
      have hs' : s ∈ rest := by
        rcases List.mem_cons.mp hs with rfl | h'
        · simp [h] at ht
        · exact h'
      simp only [governs, ht]
      exact ih (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb])) hs'

/-- **Rank matters only where texts clash.** If no two texts clash on a question, any ranking of them gives the same answer. -/
theorem rank_matters_only_in_a_clash {l l' : List (Source Q)} {q : Q} (hc : ∀ a ∈ l, ∀ b ∈ l, ¬ Clash a b q)
    (hp : ∀ s, s ∈ l ↔ s ∈ l') : governs l q = governs l' q := by
  have hc' : ∀ a ∈ l', ∀ b ∈ l', ¬ Clash a b q := fun a ha b hb => hc a ((hp a).mpr ha) b ((hp b).mpr hb)
  cases h : governs l q with
  | some x =>
    obtain ⟨s, hs, hx⟩ := governs_mem h
    exact (governs_of_mem hc' ((hp s).mp hs) hx).symm
  | none =>
    cases h' : governs l' q with
    | none => rfl
    | some x =>
      obtain ⟨s, hs, hx⟩ := governs_mem h'
      rw [governs_of_mem hc ((hp s).mpr hs) hx] at h
      simp at h

/-- The tested questions on which two texts clash. -/
def clashes (a b : Source Q) (qs : List Q) : List Q := qs.filter fun q => decide (Clash a b q)

/-- **Every reported clash is real**: both texts settle that very question, in opposite ways. -/
theorem clashes_sound {a b : Source Q} {qs : List Q} {q : Q} (h : q ∈ clashes a b qs) : Clash a b q := by
  simpa [clashes] using (List.mem_filter.mp h).2

/-- No tested question is missed. Questions outside the list are not covered. -/
theorem clashes_complete {a b : Source Q} {qs : List Q} {q : Q} (hq : q ∈ qs) (h : Clash a b q) : q ∈ clashes a b qs := by
  simp [clashes, hq, h]

end GovLean
