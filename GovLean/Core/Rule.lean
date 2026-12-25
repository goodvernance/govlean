/-!
# Rules, gaps and the checker

A `Rule` pairs a legal condition (`holds`, a proposition) with an executable test (`eval`)
and carries proofs that the test never contradicts the condition. The test has three
answers. `gap` means the statute turns on a judgment the model does not make: the checker
then answers "defer to counsel" instead of guessing.
-/

namespace GovLean

/-- Where a rule comes from: a statute or a court ruling. `quote` must appear verbatim in its text; the
`audit` executable fails if it does not. -/
structure Cite where
  /-- Whose text it is: `us-de` for the Delaware statute, `rulings` for court rulings. `audit` finds the text by it. -/
  code : String
  sec : String
  para : String := ""
  quote : String
deriving Repr, DecidableEq

def Cite.isRuling (c : Cite) : Bool := c.code = "rulings"

def Cite.label (c : Cite) : String :=
  if c.code.startsWith "us" then s!"§{c.sec}{c.para}" else s!"{c.sec} {c.para}"

inductive Status where
  | ok | broken | gap
deriving DecidableEq, Repr

structure Rule (α : Type) where
  id : String
  cite : Cite
  summary : String
  holds : α → Prop
  eval : α → Status
  sound : ∀ a, eval a = .ok → holds a
  refute : ∀ a, eval a = .broken → ¬ holds a

namespace Rule
variable {α β : Type}

/-- A rule the model can decide outright. -/
def dec (id : String) (cite : Cite) (summary : String) (p : α → Prop) [DecidablePred p] :
    Rule α where
  id := id
  cite := cite
  summary := summary
  holds := p
  eval a := if p a then .ok else .broken
  sound a h := by
    by_cases hp : p a
    · exact hp
    · simp [hp] at h
  refute a h := by
    by_cases hp : p a
    · simp [hp] at h
    · exact hp

/-- A rule whose condition is a human judgment. `none` = nobody has attested to it yet. -/
def attested (id : String) (cite : Cite) (summary : String) (get : α → Option Bool) :
    Rule α where
  id := id
  cite := cite
  summary := summary
  holds a := get a = some true
  eval a := match get a with
    | some true => .ok
    | some false => .broken
    | none => .gap
  sound a h := by
    cases hg : get a with
    | none => simp [hg] at h
    | some b => cases b <;> simp [hg] at h ⊢
  refute a h := by
    cases hg : get a with
    | none => simp
    | some b => cases b <;> simp [hg] at h ⊢

/-- A confirmation that the record is complete. Without one the answer is a gap; an incomplete record
is never itself a breach of the law. -/
def confirmed (id : String) (cite : Cite) (summary : String) (get : α → Option Bool) :
    Rule α where
  id := id
  cite := cite
  summary := summary
  holds a := get a = some true
  eval a := if get a = some true then .ok else .gap
  sound a h := by
    by_cases hg : get a = some true
    · exact hg
    · simp [hg] at h
  refute a h := by
    by_cases hg : get a = some true <;> simp [hg] at h

/-- Three-way rule: satisfied when `p`, broken when `q`, otherwise a gap. Leave out `q` if the rule is never certainly broken. -/
def split (id : String) (cite : Cite) (summary : String) (p : α → Prop) (q : α → Prop := fun _ => False)
    [DecidablePred p] [DecidablePred q] (_disj : ∀ a, q a → ¬ p a := by exact fun _ h => h.elim) : Rule α where
  id := id
  cite := cite
  summary := summary
  holds := p
  eval a := if p a then .ok else if q a then .broken else .gap
  sound a h := by
    by_cases hp : p a
    · exact hp
    · by_cases hq : q a <;> simp [hp, hq] at h
  refute a h := by
    by_cases hp : p a
    · simp [hp] at h
    · exact hp

/-- Reuse a rule on a larger record that contains the original input. -/
def on (r : Rule α) (f : β → α) : Rule β where
  id := r.id
  cite := r.cite
  summary := r.summary
  holds b := r.holds (f b)
  eval b := r.eval (f b)
  sound b := r.sound (f b)
  refute b := r.refute (f b)

/-- Reuse a rule on an optional part of a larger record. Without that part the rule is satisfied. -/
def onSome (r : Rule α) (f : β → Option α) : Rule β where
  id := r.id
  cite := r.cite
  summary := r.summary
  holds b := ∀ a ∈ f b, r.holds a
  eval b := match f b with | none => .ok | some a => r.eval a
  sound b h := by
    intro a ha
    cases hf : f b with
    | none => simp [hf] at ha
    | some a' => simp [hf] at ha h; exact ha ▸ r.sound a' h
  refute b h := by
    cases hf : f b with
    | none => simp [hf] at h
    | some a => simp [hf] at h ⊢; exact r.refute a h

/-- The same condition, required by another sentence of the law. -/
def citing (r : Rule α) (id : String) (cite : Cite) : Rule α := { r with id := id, cite := cite }

/-- A rule that applies only when `g` does; otherwise it is satisfied. -/
def when (r : Rule α) (g : α → Prop) [DecidablePred g] : Rule α where
  id := r.id
  cite := r.cite
  summary := r.summary
  holds a := g a → r.holds a
  eval a := if g a then r.eval a else .ok
  sound a h hg := r.sound a (by simpa [hg] using h)
  refute a h := by
    by_cases hg : g a
    · simp only [hg, ite_true] at h
      exact fun hh => r.refute a h (hh hg)
    · simp [hg] at h

/-- Like `when`, for a condition that may be unknown. If it is unknown, a breach becomes a gap. -/
def whenKnown (r : Rule α) (g : α → Option Bool) : Rule α where
  id := r.id
  cite := r.cite
  summary := r.summary
  holds a := g a ≠ some false → r.holds a
  eval a := match g a with
    | some true => r.eval a
    | some false => .ok
    | none => if r.eval a = .ok then .ok else .gap
  sound a h hg := by
    cases hk : g a with
    | none =>
      simp only [hk] at h
      by_cases he : r.eval a = .ok
      · exact r.sound a he
      · simp [he] at h
    | some b =>
      cases b
      · exact absurd hk hg
      · simp only [hk] at h; exact r.sound a h
  refute a h := by
    cases hk : g a with
    | none =>
      simp only [hk] at h
      by_cases he : r.eval a = .ok <;> simp [he] at h
    | some b =>
      cases b
      · simp [hk] at h
      · simp only [hk] at h; exact fun hh => r.refute a h (hh (by simp))

end Rule

inductive Verdict where
  /-- Every rule is satisfied and nothing is left to judgment. -/
  | valid
  /-- At least one rule is definitely broken. -/
  | defective (broken : List String)
  /-- No rule is broken, but these need a lawyer's attestation. -/
  | deferToCounsel (gaps : List String)
deriving DecidableEq, Repr

variable {α : Type}

def idsWith (s : Status) (rs : List (Rule α)) (a : α) : List String :=
  (rs.filter (fun r => r.eval a = s)).map (·.id)

/-- Run every rule. A definite breach outranks an open question. -/
def check (rs : List (Rule α)) (a : α) : Verdict :=
  match idsWith .broken rs a, idsWith .gap rs a with
  | [], [] => .valid
  | [], g => .deferToCounsel g
  | b, _ => .defective b

/-- The law's side of the statement, with no reference to the test. -/
def Lawful (rs : List (Rule α)) (a : α) : Prop := ∀ r ∈ rs, r.holds a

theorem idsWith_eq_nil {s : Status} {rs : List (Rule α)} {a : α} :
    idsWith s rs a = [] ↔ ∀ r ∈ rs, r.eval a ≠ s := by
  simp [idsWith, List.filter_eq_nil_iff]

theorem check_eq_valid {rs : List (Rule α)} {a : α} :
    check rs a = .valid ↔ ∀ r ∈ rs, r.eval a = .ok := by
  have key : check rs a = .valid ↔ idsWith .broken rs a = [] ∧ idsWith .gap rs a = [] := by
    unfold check
    split <;> simp_all
  rw [key, idsWith_eq_nil, idsWith_eq_nil]
  constructor
  · intro ⟨h1, h2⟩ r hr
    have := h1 r hr
    have := h2 r hr
    cases h : r.eval a <;> simp_all
  · intro h
    exact ⟨fun r hr => by simp [h r hr], fun r hr => by simp [h r hr]⟩

/-- **Soundness.** If the checker says `valid`, every encoded condition holds. -/
theorem check_sound {rs : List (Rule α)} {a : α} (h : check rs a = .valid) : Lawful rs a :=
  fun r hr => r.sound a (check_eq_valid.mp h r hr)

/-- If the checker says `defective`, some encoded condition really fails. Whether the encoding matches
the statute is a separate question that no proof here settles. -/
theorem check_defective {rs : List (Rule α)} {a : α} {b : List String}
    (h : check rs a = .defective b) : ∃ r ∈ rs, r.id ∈ b ∧ ¬ r.holds a := by
  have hb : idsWith .broken rs a = b ∧ b ≠ [] := by
    unfold check at h
    split at h <;> simp_all
  obtain ⟨hb, hne⟩ := hb
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil b hne
  have hi' := hi
  rw [← hb] at hi'
  simp only [idsWith, List.mem_map, List.mem_filter, decide_eq_true_eq] at hi'
  obtain ⟨r, ⟨hr, he⟩, hid⟩ := hi'
  exact ⟨r, hr, hid ▸ hi, r.refute a he⟩

/-- One broken rule settles the answer, whatever the others say. -/
theorem check_broken {rs : List (Rule α)} {a : α} {r : Rule α} (hr : r ∈ rs) (h : r.eval a = .broken) :
    ∃ b, check rs a = .defective b ∧ r.id ∈ b := by
  have hm : r.id ∈ idsWith .broken rs a := by
    simp only [idsWith, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨r, ⟨hr, h⟩, rfl⟩
  refine ⟨idsWith .broken rs a, ?_, hm⟩
  unfold check
  split <;> simp_all

/-- **Completeness up to gaps.** A lawful act is either `valid` or sent to counsel. -/
theorem check_complete {rs : List (Rule α)} {a : α} (h : Lawful rs a) :
    check rs a = .valid ∨ ∃ g, check rs a = .deferToCounsel g := by
  cases hc : check rs a with
  | valid => exact .inl rfl
  | deferToCounsel g => exact .inr ⟨g, rfl⟩
  | defective b =>
    obtain ⟨r, hr, _, hn⟩ := check_defective hc
    exact absurd (h r hr) hn

end GovLean
