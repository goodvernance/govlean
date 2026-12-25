import GovLean.Core.Source
import GovLean.US.DE.DGCL.Bylaws

/-!
# Charter against bylaws against statute

The other modules are told that two texts conflict. This one finds out. Enter what the charter and the bylaws each say
on eight topics, and `Documents.conflicts` looks for a situation on which two texts give opposite answers: "of 1,000
votes, 301 are for removing the director and 299 against: the bylaws remove, the charter does not".

The statute is a third text. It only answers what the document below it cannot change: a charter may ask for a larger
vote than §141(k), so the statute is silent on that vote when it is compared with a charter, but not when it is compared
with bylaws (§102(b)(4)).
-/

namespace GovLean.US.DE

/-- How stockholders remove a director. -/
structure RemovalClause where
  vote : Option VoteStandard := none
  /-- `some false`: only for cause. -/
  withoutCause : Option Bool := none
deriving DecidableEq, Repr

/-- No vote is enough. A fraction with denominator 0 is never met. -/
def noVote : VoteStandard := .ofOutstanding (.atLeast 1 0)

/-- The holding needed to have a special meeting called. -/
inductive Holding where
  | never
  | atLeast (t : Threshold .outstanding)
deriving DecidableEq, Repr

/-- Who may call a special meeting of stockholders. -/
structure CallClause where
  board : Option Bool := none
  chair : Option Bool := none
  ceo : Option Bool := none
  president : Option Bool := none
  holders : Option Holding := none
deriving DecidableEq, Repr

inductive Topic where
  | removal | yearly | consent | special | boardAmends | stockholdersAmend | fillVacancies | cumulative
deriving DecidableEq, Repr

/-- What a charter or a set of bylaws says. A missing field means that the document does not settle the point. -/
structure Document where
  removal : RemovalClause := {}
  /-- Every director is up for election each year. `some false`: the board is divided into classes (§141(d)). -/
  yearly : Option Bool := none
  /-- Stockholders may act by written consent. -/
  consent : Option Bool := none
  special : CallClause := {}
  /-- The board may change the bylaws. -/
  boardAmends : Option Bool := none
  /-- The vote stockholders need to change the bylaws. If the document says that they cannot, give a vote that nobody can reach: more than 1/1. -/
  stockholdersAmend : Option VoteStandard := none
  /-- Stockholders may fill a vacancy on the board. -/
  stockholdersFill : Option Bool := none
  /-- Directors are elected by cumulative voting (§214). Only the charter can provide for it. -/
  cumulative : Option Bool := none
  /-- Topics whose clause gives way to the law ("except as required by law"). -/
  yieldsToLaw : List Topic := []
  /-- Topics whose clause gives way to the charter ("unless the certificate provides otherwise"). -/
  yieldsToCharter : List Topic := []
  /-- Topics on which the document says something, but what it says today turns on a fact nobody entered ("until the
  founder holds less than 40%"). Leave the clause out and list the topic here: silence would mean the statute's default. -/
  unclear : List Topic := []
deriving DecidableEq, Repr

/-- The document without its clauses on these topics. -/
def Document.without (d : Document) (ts : List Topic) : Document :=
  { d with
    removal := if .removal ∈ ts then {} else d.removal
    yearly := if .yearly ∈ ts then none else d.yearly
    consent := if .consent ∈ ts then none else d.consent
    special := if .special ∈ ts then {} else d.special
    boardAmends := if .boardAmends ∈ ts then none else d.boardAmends
    stockholdersAmend := if .stockholdersAmend ∈ ts then none else d.stockholdersAmend
    stockholdersFill := if .fillVacancies ∈ ts then none else d.stockholdersFill
    cumulative := if .cumulative ∈ ts then none else d.cumulative }

inductive Caller where
  | board | chair | ceo | president
  /-- Holders of this many votes out of that many. -/
  | holders (votes outstanding : Nat)
deriving DecidableEq, Repr

/-- Situations with a yes-or-no answer. -/
inductive Question where
  /-- Does this vote of the stockholders remove a director, for cause or without? -/
  | removed (forCause : Bool) (p : Poll)
  /-- Can stockholders remove a director without cause at all? Settles clauses that state no vote. -/
  | withoutCause
  | yearly
  | consent
  | special (by_ : Caller)
  | boardAmends
  /-- Does this vote of the stockholders change the bylaws? -/
  | amended (p : Poll)
  | stockholdersFill
  | cumulative
deriving DecidableEq, Repr

def Question.topic : Question → Topic
  | .removed .. | .withoutCause => .removal
  | .yearly => .yearly
  | .consent => .consent
  | .special _ => .special
  | .boardAmends => .boardAmends
  | .amended _ => .stockholdersAmend
  | .stockholdersFill => .fillVacancies
  | .cumulative => .cumulative

/-! ## What each text answers -/

def RemovalClause.says (r : RemovalClause) (forCause : Bool) (p : Poll) : Option Bool :=
  match forCause, r.withoutCause with
  | false, some false => some false
  | false, none => none
  | _, _ => r.vote.map fun v => decide (v.Met p)

def CallClause.says (c : CallClause) : Caller → Option Bool
  | .board => c.board
  | .chair => c.chair
  | .ceo => c.ceo
  | .president => c.president
  | .holders n total => c.holders.map fun h => match h with
    | .never => false
    | .atLeast t => decide (t.Met n ⟨total⟩)

def Document.source (name : String) (d : Document) : Source Question where
  name := name
  says
    | .removed c p => d.removal.says c p
    | .withoutCause => d.removal.withoutCause
    | .yearly => d.yearly
    | .consent => d.consent
    | .special w => d.special.says w
    | .boardAmends => d.boardAmends
    | .amended p => d.stockholdersAmend.map fun v => decide (v.Met p)
    | .stockholdersFill => d.stockholdersFill
    | .cumulative => d.cumulative

/-- More than half of all the votes, as §141(k) asks. -/
def MajorityOfAll (p : Poll) : Prop := (VoteStandard.ofOutstanding .majority).Met p
deriving Decidable

/-- What the statute imposes on a charter. `yearly`: every director is up for election each year.

A charter can ask for more votes than the statute (§102(b)(4)) but not for more than all of them. -/
def statuteForCharter (yearly : Option Bool) : Source Question where
  name := "statute"
  says
    | .removed c p =>
      if ¬ MajorityOfAll p then some false
      else if p.yes = p.outstanding ∧ (c = true ∨ yearly = some true) then some true
      else none
    | .withoutCause => if yearly = some true then some true else none
    | .amended p => if 0 < p.yes ∧ p.yes = p.outstanding then some true else none
    | _ => none

/-- What the statute, and what it reserves to the charter, impose on bylaws. `charter = none`: nobody read the charter. -/
def statuteForBylaws (charter : Option Document) (yearly : Option Bool) : Source Question where
  name := "statute"
  says
    | .removed c p =>
      match (statuteForCharter yearly).says (.removed c p), charter with
      | some x, _ => some x
      | none, none => none
      | none, some ch =>
        if .removal ∈ ch.unclear then none
        else if c = true ∨ (yearly = some true ∧ ch.cumulative ≠ some true) then
          if ch.removal.vote.all (fun v => decide (v.Met p)) then some true else none
        else if yearly = some false ∧ ch.removal.withoutCause ≠ some true then some false
        else none
    | .withoutCause => match charter with
      | some ch => if yearly = some true then some true
        else if yearly = some false ∧ ch.removal.withoutCause ≠ some true ∧ .removal ∉ ch.unclear then some false else none
      | none => (statuteForCharter yearly).says .withoutCause
    | .consent => match charter with
      | some ch => if ch.consent = some false ∨ .consent ∈ ch.unclear then none else some true
      | none => none
    | .boardAmends => match charter with
      | some ch => if ch.boardAmends = some true ∨ .boardAmends ∈ ch.unclear then none else some false
      | none => none
    -- §211(d) names the board first. Whether a charter could deny it this power is not settled; a bylaw cannot.
    | .special .board => match charter with
      | some ch => if ch.special.board = some false ∨ .special ∈ ch.unclear then none else some true
      | none => none
    | .cumulative => match charter with
      | some ch => if ch.cumulative = some true ∨ .cumulative ∈ ch.unclear then none else some false
      | none => none
    | q => (statuteForCharter yearly).says q

/-! ## The situations tried -/

/-- The fewest votes out of `total` that meet the fraction. -/
def leastVotes {b : Base} (t : Threshold b) (total : Nat) : Nat :=
  if t.strict then t.num * total / t.den + 1 else (t.num * total + t.den - 1) / t.den

def VoteStandard.den : VoteStandard → Nat
  | .ofPresent t => t.den
  | .ofCast t => t.den
  | .ofOutstanding t => t.den

/-- Out of 1,000 votes, 5,001 and 5,005 ten-thousandths are the same number of votes. For a fraction that fine, more votes are tried too. -/
def totalsFor (vs : List VoteStandard) : List Nat :=
  1000 :: ((vs.map VoteStandard.den).filter (20 < ·)).map (10 * ·)

/-- For each total and a few attendances, the vote that just meets each standard, the vote that just misses it, and a unanimous vote. -/
def pollsFor (vs : List VoteStandard) : List Poll :=
  let all := (totalsFor vs).flatMap fun total => vs.flatMap fun v => [(total * 6 / 10, 0), (total * 6 / 10, total / 10), (total, 0)].flatMap fun (present, abstain) =>
    let y := match v with
      | .ofPresent t => leastVotes t present
      | .ofCast t => leastVotes t (present - abstain)
      | .ofOutstanding t => leastVotes t total
    [y, y - 1].filterMap fun y => if y ≤ present - abstain then some (Poll.mk total y (present - abstain - y) abstain) else none
  (all ++ [Poll.mk 1000 1000 0 0]).eraseDups

def questionsFor (ds : List Document) : List Question :=
  let majority := VoteStandard.ofOutstanding .majority
  let removal := pollsFor ((ds.filterMap (·.removal.vote)) ++ [majority])
  let amend := pollsFor (ds.filterMap (·.stockholdersAmend))
  let holdings := (ds.filterMap (·.special.holders)).flatMap fun h => match h with
    | .never => [1000]
    | .atLeast t => [leastVotes t 1000, leastVotes t 1000 - 1]
  removal.map (.removed true) ++ removal.map (.removed false)
    ++ [.withoutCause, .yearly, .consent, .special .board, .special .chair, .special .ceo, .special .president]
    ++ holdings.eraseDups.map (fun n => .special (.holders n 1000))
    ++ [.boardAmends] ++ amend.map .amended ++ [.stockholdersFill, .cumulative]

/-! ## Comparing -/

/-- A corporation's two documents. `charter = none`: not read, which is never held against the company. -/
structure Documents where
  charter : Option Document
  bylaws : Document
  /-- Only if the bylaws alone divide the board into classes: they did so from the start, or the stockholders adopted that bylaw (§141(d)). -/
  classesByHolders : Option Bool := none
deriving DecidableEq, Repr

namespace Documents

/-- Whether the whole board is elected each year, as the higher document that says so has it. If both were read and neither
divides the board into classes, it is: only the charter or the bylaws can do so (§141(d)), and directors are otherwise elected
at the annual meeting (§211(b)). -/
def yearly (d : Documents) : Option Bool :=
  if d.charter.any (.yearly ∈ ·.unclear) then none
  else match governs ((d.charter.toList.map (Document.source "charter")) ++ [d.bylaws.source "bylaws"]) .yearly with
    | some x => some x
    | none => if d.charter ≠ none ∧ .yearly ∉ d.bylaws.unclear then some true else none

def charterText (d : Documents) (ts : Document → List Topic) : Document :=
  match d.charter with
  | some c => c.without (ts c)
  | none => {}

/-- The clauses of the bylaws that do not give way to the charter. -/
def bylawsAgainstCharter (d : Documents) : Source Question := (d.bylaws.without d.bylaws.yieldsToCharter).source "bylaws"
def charterSource (d : Documents) : Source Question := (d.charter.getD {}).source "charter"

def charterVsBylaws (d : Documents) : List Question :=
  clashes d.charterSource d.bylawsAgainstCharter (questionsFor [d.charter.getD {}, d.bylaws])
def statuteVsCharter (d : Documents) : List Question :=
  clashes (statuteForCharter d.yearly) ((d.charterText (·.yieldsToLaw)).source "charter") (questionsFor [d.charter.getD {}])
def statuteVsBylaws (d : Documents) : List Question :=
  clashes (statuteForBylaws d.charter d.yearly) ((d.bylaws.without d.bylaws.yieldsToLaw).source "bylaws")
    (questionsFor [d.charter.getD {}, d.bylaws])

/-- The rule that matters most here turns on whether the board is elected yearly. -/
def needsYearly (d : Documents) (x : Document) : Prop := x.removal.withoutCause = some false ∧ d.yearly = none
deriving Decidable

/-- With cumulative voting, a minority can protect its director from removal without a cause (§141(k)(2)). A clause that states a vote for removal and does not
mention this is for counsel. -/
def ignoresMinority (d : Documents) (x : Document) : Prop :=
  d.charter.any (·.cumulative = some true) = true ∧ x.removal.withoutCause = some true ∧ .removal ∉ x.yieldsToLaw
deriving Decidable

/-- Only the bylaws divide the board into classes. Unknown if nobody has read the charter, or its clause is unclear. -/
def classesOnlyInBylaws (d : Documents) : Option Bool :=
  if d.bylaws.yearly = some false then d.charter.bind (fun c => if .yearly ∈ c.unclear then none else some (c.yearly = none)) else some false

/-- Every clause was settled. An unclear one is a question for counsel, never a breach. -/
def Clear (d : Documents) : Prop := d.bylaws.unclear = [] ∧ ∀ c ∈ d.charter, c.unclear = []
deriving Decidable

end Documents

/-- Silent on one side, or the same on both. -/
def Compatible {α : Type} (x y : Option α) : Prop := x = none ∨ y = none ∨ x = y
instance {α : Type} [DecidableEq α] (x y : Option α) : Decidable (Compatible x y) := by unfold Compatible; infer_instance

/-- On every topic one document is silent or both say the same. -/
def Agree (c b : Document) : Prop :=
  Compatible c.removal.vote b.removal.vote ∧ Compatible c.removal.withoutCause b.removal.withoutCause ∧
  Compatible c.yearly b.yearly ∧ Compatible c.consent b.consent ∧
  Compatible c.special.board b.special.board ∧ Compatible c.special.chair b.special.chair ∧
  Compatible c.special.ceo b.special.ceo ∧ Compatible c.special.president b.special.president ∧
  Compatible c.special.holders b.special.holders ∧ Compatible c.boardAmends b.boardAmends ∧
  Compatible c.stockholdersAmend b.stockholdersAmend ∧ Compatible c.stockholdersFill b.stockholdersFill ∧
  Compatible c.cumulative b.cumulative
instance (c b : Document) : Decidable (Agree c b) := by unfold Agree; infer_instance

theorem Compatible.no_opposite {α : Type} {x y : Option α} (h : Compatible x y) (f : α → Bool) :
    ¬ ∃ z, x.map f = some z ∧ y.map f = some (!z) := by
  rintro ⟨z, h1, h2⟩
  rcases h with rfl | rfl | rfl
  · simp at h1
  · simp at h2
  · rw [h1] at h2; simp at h2

theorem Compatible.no_opposite' {x y : Option Bool} (h : Compatible x y) : ¬ ∃ z, x = some z ∧ y = some (!z) := by
  simpa using h.no_opposite id

/-- **Documents that agree never clash, on any situation**, tried or not. -/
theorem no_clash_of_agree {c b : Document} (h : Agree c b) (n m : String) (q : Question) :
    ¬ Clash (c.source n) (b.source m) q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  cases q with
  | removed cause p =>
    have hv := h1.no_opposite fun v => decide (v.Met p)
    cases cause
    · unfold Clash Document.source RemovalClause.says
      cases hc : c.removal.withoutCause with
      | none => simp
      | some x =>
        cases hb : b.removal.withoutCause with
        | none => simp
        | some y =>
          have : x = y := by simpa [Compatible, hc, hb] using h2
          subst this
          cases x
          · simp
          · simpa using hv
    · simpa [Clash, Document.source, RemovalClause.says] using hv
  | withoutCause => exact h2.no_opposite'
  | yearly => exact h3.no_opposite'
  | consent => exact h4.no_opposite'
  | special w =>
    cases w with
    | board => exact h5.no_opposite'
    | chair => exact h6.no_opposite'
    | ceo => exact h7.no_opposite'
    | president => exact h8.no_opposite'
    | holders k t => exact h9.no_opposite _
  | boardAmends => exact h10.no_opposite'
  | amended p => exact h11.no_opposite _
  | stockholdersFill => exact h12.no_opposite'
  | cumulative => exact h13.no_opposite'

/-- "The bylaws may contain any provision not inconsistent with ... the certificate of incorporation": on every situation,
not only on those tried. Broken when a scenario shows it, satisfied when the texts agree, and otherwise left to counsel
(say, 66 2/3% in one and 66.67% in the other). -/
def charterRule : Rule Documents where
  id := "109b.charter"
  cite := dgcl "109" "(b)" "not inconsistent with law or with the certificate of incorporation"
  summary := "No clause of the bylaws contradicts the charter, unless it says that it gives way to it."
  holds d := d.charter ≠ none ∧ ∀ q, ¬ Clash d.charterSource d.bylawsAgainstCharter q
  eval d := if d.charterVsBylaws ≠ [] then .broken
    else if (d.charter ≠ none ∧ d.Clear) ∧ Agree (d.charter.getD {}) (d.bylaws.without d.bylaws.yieldsToCharter) then .ok else .gap
  sound d h := by
    by_cases h1 : d.charterVsBylaws ≠ []
    · simp [h1] at h
    · by_cases h2 : (d.charter ≠ none ∧ d.Clear) ∧ Agree (d.charter.getD {}) (d.bylaws.without d.bylaws.yieldsToCharter)
      · exact ⟨h2.1.1, fun q => no_clash_of_agree h2.2 _ _ q⟩
      · simp only [h1, h2, ite_false] at h; simp at h
  refute d h := by
    by_cases h1 : d.charterVsBylaws ≠ []
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h1
      exact fun hh => hh.2 q (clashes_sound hq)
    · simp only [h1, ite_false] at h
      split at h <;> simp at h

def documentRules : List (Rule Documents) := [
  .split "102b1.lawful" (dgcl "102" "(b)(1)" "if such provisions are not contrary to the laws of this State")
    "No clause of the charter contradicts what the statute imposes, on the situations tried."
    (fun d => d.statuteVsCharter = [] ∧ ∀ c ∈ d.charter, c.unclear = [] ∧ ¬ d.needsYearly c ∧ ¬ d.ignoresMinority c ∧ c.special.board ≠ some false)
    (fun d => d.statuteVsCharter ≠ [])
    (by rintro d h ⟨h', _⟩; exact h h'),
  .split "109b.lawful" (dgcl "109" "(b)" "The bylaws may contain any provision, not inconsistent with law")
    "No clause of the bylaws contradicts what the statute imposes or reserves to the charter, on the situations tried."
    (fun d => d.statuteVsBylaws = [] ∧ d.charter ≠ none ∧ d.Clear ∧ ¬ d.needsYearly d.bylaws ∧ ¬ d.ignoresMinority d.bylaws)
    (fun d => d.statuteVsBylaws ≠ [])
    (by rintro d h ⟨h', _⟩; exact h h'),
  (Rule.attested "141d.classes-by-holders" (dgcl "141" "(d)" "The directors of any corporation organized under this chapter may, by the certificate of incorporation or by an initial bylaw, or by a bylaw adopted by a vote of the stockholders, be divided into 1, 2 or 3 classes")
    "If only the bylaws divide the board into classes, they did so from the start or the stockholders voted for it." (·.classesByHolders)).whenKnown (·.classesOnlyInBylaws),
  charterRule
]

/-! ## In words -/

private def votes (p : Poll) : String :=
  let absent := p.outstanding - p.presentN
  s!"of {p.outstanding} votes, {p.yes} are for and {p.no} against" ++ (if p.abstain = 0 then "" else s!", {p.abstain} abstain")
    ++ (if absent = 0 then "" else s!", {absent} are absent")

def Question.inWords : Question → String
  | .removed c p => s!"A vote to remove a director {if c then "for cause" else "without cause"}: {votes p}. Is the director removed?"
  | .withoutCause => "Can stockholders remove a director without cause?"
  | .yearly => "Is every director up for election each year?"
  | .consent => "Can stockholders act by written consent, without a meeting?"
  | .special .board => "Can the board call a special meeting?"
  | .special .chair => "Can the chair of the board call a special meeting?"
  | .special .ceo => "Can the CEO call a special meeting?"
  | .special .president => "Can the president call a special meeting?"
  | .special (.holders n t) => s!"Can holders of {n} votes out of {t} have a special meeting called?"
  | .boardAmends => "Can the board change the bylaws?"
  | .amended p => s!"A vote of the stockholders to change the bylaws: {votes p}. Are they changed?"
  | .stockholdersFill => "Can stockholders fill a vacancy on the board?"
  | .cumulative => "Are directors elected by cumulative voting?"

/-- The votes in favor, or held by those who call. The smallest such scenario is the easiest to grasp. -/
def Question.size : Question → Nat
  | .removed _ p | .amended p => p.yes
  | .special (.holders n _) => n
  | _ => 0

/-- One scenario per pair of texts and topic: (higher text, its answer, lower text, question). -/
def Documents.conflicts (d : Documents) : List (String × Bool × String × Question) :=
  let first (hi : Source Question) (lo : String) (qs : List Question) := (qs.map (·.topic)).eraseDups.filterMap fun t => do
    let q ← (qs.filter (·.topic = t)).foldl (fun best q => match best with
      | some b => if q.size < b.size then some q else some b
      | none => some q) none
    return (hi.name, ← hi.says q, lo, q)
  first (statuteForCharter d.yearly) "charter" d.statuteVsCharter
    ++ first (statuteForBylaws d.charter d.yearly) "bylaws" d.statuteVsBylaws
    ++ first d.charterSource "bylaws" d.charterVsBylaws

/-- Every clause taken at its word, without "except as required by law" or "unless the certificate provides otherwise". -/
def Documents.atTheirWord (d : Documents) : Documents :=
  let plain (x : Document) := { x with yieldsToLaw := [], yieldsToCharter := [] }
  { charter := d.charter.map plain, bylaws := plain d.bylaws }

/-- The conflicts that only those words avoid. No rule is broken, but a reader of the lower text alone would be misled. -/
def Documents.avoided (d : Documents) : List (String × Bool × String × Question) :=
  let pair := fun (x : String × Bool × String × Question) => (x.1, x.2.2.1, x.2.2.2.topic)
  d.atTheirWord.conflicts.filter fun x => pair x ∉ d.conflicts.map pair

end GovLean.US.DE
