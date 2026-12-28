import GovLean.Json

/-!
# Facts that nobody knows

A rule keeps its answer when a fact is unknown only if Lean has proved that the rule does not use that fact. Any other rule is open.
So a firm answer is the same for every value of the unknown facts: `check_blur_valid` and `check_blur_defective`.

- A `Place` is where a fact stands in a record.
- `trace_rules` finds, for each rule of a list, the places that it ignores, with the proofs.
- `blur` opens the rules that use an unknown fact.

Nothing about the law is in this file.
-/

namespace GovLean

/-- Where one fact stands in a record: `put rest x` is the record with the value `x` there. -/
structure Place (α : Type) where
  Rest : Type
  Value : Type
  put : Rest → Value → α

/-- A place in one part of a larger record. -/
def Place.within {α β Rest : Type} (put : Rest → β → α) (p : Place β) : Place α where
  Rest := Rest × p.Rest
  Value := p.Value
  put rest x := put rest.1 (p.put rest.2 x)

variable {α : Type}

/-- Whatever stands at the place, the result of the rule is the same. -/
def Rule.Ignores (r : Rule α) (p : Place α) : Prop := ∀ rest x y, r.eval (p.put rest x) = r.eval (p.put rest y)

/-- `ignored` marks places that the rule ignores. -/
def Rule.IgnoresMarked (r : Rule α) : List (Place α) → List Bool → Prop
  | p :: ps, true :: ignored => r.Ignores p ∧ r.IgnoresMarked ps ignored
  | _ :: ps, false :: ignored => r.IgnoresMarked ps ignored
  | _, _ => True

def AllIgnoreMarked (ps : List (Place α)) : List (Rule α) → List (List Bool) → Prop
  | r :: rs, ignored :: rest => r.IgnoresMarked ps ignored ∧ AllIgnoreMarked ps rs rest
  | _, _ => True

/-- The last `n` binary digits of `m`, the lowest first. -/
def bits : (n m : Nat) → List Bool
  | 0, _ => []
  | n + 1, m => (m % 2 == 1) :: bits n (m / 2)

/-- The places that each rule of a list ignores. Only the names and the marks are left in the program. -/
structure Trace (rs : List (Rule α)) where
  /-- The names of the places, written as in the JSON of the facts. -/
  names : List String
  /-- For each rule, the places that it ignores, as the binary digits of a number: long lists of `true` and `false` are slow to compile. -/
  marks : List Nat
  proof : ∃ ps : List (String × Place α), ps.map (·.1) = names ∧ AllIgnoreMarked (ps.map (·.2)) rs (marks.map (bits names.length))

def Trace.ignored {rs : List (Rule α)} (t : Trace rs) : List (List Bool) := t.marks.map (bits t.names.length)

/-- Does a rule with these marks ignore all the unknown places? A place without a mark counts as used. -/
def ignoresAll (ignored : List Bool) (unknown : List Nat) : Bool := unknown.all fun i => ignored[i]?.getD false

/-- The rule, left open if `b`. -/
def Rule.openIf (r : Rule α) (b : Bool) : Rule α where
  id := r.id
  cite := r.cite
  summary := r.summary
  holds := r.holds
  eval a := if b then .gap else r.eval a
  sound a h := r.sound a (by cases b <;> simp_all)
  refute a h := r.refute a (by cases b <;> simp_all)

/-- The rules when the facts at these places are unknown: each one that may use such a fact is open. -/
def blur (unknown : List Nat) : List (Rule α) → List (List Bool) → List (Rule α)
  | [], _ => []
  | r :: rs, [] => r.openIf (!unknown.isEmpty) :: blur unknown rs []
  | r :: rs, ignored :: rest => r.openIf (!ignoresAll ignored unknown) :: blur unknown rs rest

/-- Two records that differ only in the unknown facts. -/
inductive SameKnown (ps : List (Place α)) (unknown : List Nat) : α → α → Prop where
  | refl (a : α) : SameKnown ps unknown a a
  | step {a : α} {p : Place α} (i : Nat) (hi : i ∈ unknown) (hp : ps[i]? = some p) (rest : p.Rest) (x y : p.Value)
      (h : SameKnown ps unknown a (p.put rest x)) : SameKnown ps unknown a (p.put rest y)

theorem Rule.ignores_of_marked {r : Rule α} {p : Place α} : ∀ {ps : List (Place α)} {ignored : List Bool} {i : Nat},
    r.IgnoresMarked ps ignored → ignored[i]? = some true → ps[i]? = some p → r.Ignores p
  | [], _, _, _, _, hp => by simp at hp
  | _ :: _, [], _, _, hi, _ => by simp at hi
  | q :: ps, b :: ignored, 0, h, hi, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hp
    subst hi hp
    exact h.1
  | q :: ps, b :: ignored, i + 1, h, hi, hp => by
    simp only [List.getElem?_cons_succ] at hi hp
    cases b
    · exact ignores_of_marked (ps := ps) h hi hp
    · exact ignores_of_marked (ps := ps) h.2 hi hp

/-- A rule that ignores all the unknown facts gives the same result on two records that differ only in them. -/
theorem Rule.eval_eq_of_sameKnown {r : Rule α} {ps : List (Place α)} {ignored : List Bool} {unknown : List Nat} {a b : α}
    (hr : r.IgnoresMarked ps ignored) (hu : ignoresAll ignored unknown = true) (h : SameKnown ps unknown a b) :
    r.eval a = r.eval b := by
  induction h with
  | refl => rfl
  | step i hi hp rest x y _ ih =>
    have hm : ignored[i]? = some true := by
      have := List.all_eq_true.mp hu i hi
      cases h' : ignored[i]? <;> simp_all
    exact ih.trans (ignores_of_marked hr hm hp rest x y)

/-- The same rules, one by one: each on the right is open on `a`, or gives there the result of the one on the left on `b`. -/
inductive Agree (a b : α) : List (Rule α) → List (Rule α) → Prop where
  | nil : Agree a b [] []
  | cons {r r' : Rule α} {rs rs' : List (Rule α)} (id : r'.id = r.id) (eval : r'.eval a = .gap ∨ r'.eval a = r.eval b)
      (rest : Agree a b rs rs') : Agree a b (r :: rs) (r' :: rs')

theorem blur_spec {ps : List (Place α)} {unknown : List Nat} {a b : α} (h : SameKnown ps unknown a b) :
    ∀ {rs : List (Rule α)} {ignored : List (List Bool)}, AllIgnoreMarked ps rs ignored →
      Agree a b rs (blur unknown rs ignored)
  | [], _, _ => .nil
  | r :: rs, [], _ => by
    refine .cons rfl ?_ (blur_spec h (by cases rs <;> trivial))
    cases unknown with
    | nil => cases h with
      | refl => exact .inr rfl
      | step i hi => simp at hi
    | cons => exact .inl rfl
  | r :: rs, m :: _, hs => by
    refine .cons rfl ?_ (blur_spec h hs.2)
    by_cases hu : ignoresAll m unknown = true
    · exact .inr (by simp [Rule.openIf, hu, Rule.eval_eq_of_sameKnown hs.1 hu h])
    · exact .inl (by simp [Rule.openIf, hu])

/-- **A "yes" does not depend on the unknown facts.** Whatever they are, every rule is met. -/
theorem check_blur_valid {rs : List (Rule α)} {ps : List (Place α)} {ignored : List (List Bool)} {unknown : List Nat} {a b : α}
    (hs : AllIgnoreMarked ps rs ignored) (h : SameKnown ps unknown a b) (hv : check (blur unknown rs ignored) a = .valid) :
    check rs b = .valid := by
  rw [check_eq_valid] at hv ⊢
  have hf := blur_spec h hs
  generalize blur unknown rs ignored = rs' at hf hv
  clear hs
  induction hf with
  | nil => simp
  | cons _ hr _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hv ⊢
    exact ⟨by rcases hr with e | e <;> simp_all, ih hv.2⟩

/-- **A "no" does not depend on them either.** Whatever they are, the rules listed as broken are broken. -/
theorem check_blur_defective {rs : List (Rule α)} {ps : List (Place α)} {ignored : List (List Bool)} {unknown : List Nat} {a b : α}
    {broken : List String} (hs : AllIgnoreMarked ps rs ignored) (h : SameKnown ps unknown a b)
    (hd : check (blur unknown rs ignored) a = .defective broken) :
    ∃ all, check rs b = .defective all ∧ ∀ i ∈ broken, i ∈ all := by
  have hf := blur_spec h hs
  generalize blur unknown rs ignored = rs' at hf hd
  have hsub : ∀ i ∈ idsWith .broken rs' a, i ∈ idsWith .broken rs b := by
    clear hd hs
    induction hf with
    | nil => simp [idsWith]
    | cons hid hr _ ih =>
      intro i hi
      simp only [idsWith, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_cons] at hi ih ⊢
      obtain ⟨q, ⟨rfl | hq, he⟩, rfl⟩ := hi
      · exact ⟨_, ⟨.inl rfl, by rcases hr with e | e <;> simp_all⟩, hid.symm⟩
      · obtain ⟨q', ⟨hq', he'⟩, e⟩ := ih _ ⟨q, ⟨hq, he⟩, rfl⟩
        exact ⟨q', ⟨.inr hq', he'⟩, e⟩
  have hb : idsWith .broken rs' a = broken ∧ broken ≠ [] := by
    unfold check at hd
    split at hd <;> simp_all
  obtain ⟨rfl, hne⟩ := hb
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨idsWith .broken rs b, ?_, hsub⟩
  have := hsub i hi
  unfold check
  split <;> simp_all

/-! ## Finding the places and the proofs -/

section
open Lean Meta Elab Tactic GovLean.Form

/-- The places inside a type, named as `prepare` names them. A list or a pair is one place: what stands inside has no place of its own. -/
partial def placesIn (path : String) (type : Expr) : MetaM (List (String × Expr)) := do
  let type ← whnfR type
  let some n := type.getAppFn.constName? | return []
  let at_ (s : String) := if path.isEmpty then s else s!"{path}.{s}"
  let inside (rest put value : Expr) (name : String) : MetaM (List (String × Expr)) := do
    let own ← mkAppOptM ``Place.mk #[type, rest, value, put]
    let parts ← (← placesIn name value).mapM fun (m, p) => return (m, ← mkAppOptM ``Place.within #[type, value, rest, put, p])
    return (name, own) :: parts
  if n == ``Option then
    let value := type.appArg!
    let put ← withLocalDeclD `u (mkConst ``Unit) fun u => do mkLambdaFVars #[u] (← mkAppOptM ``Option.some #[value])
    (← placesIn path value).mapM fun (m, p) => return (m, ← mkAppOptM ``Place.within #[type, value, mkConst ``Unit, put, p])
  else if !type.isConst || [``Nat, ``Int, ``Bool, ``String, ``Day, ``Event].contains n then return []
  else
    let some (.inductInfo info) := (← getEnv).find? n | return []
    let record := isStructure (← getEnv) n
    info.ctors.flatMapM fun c => do
      let fields ← ctorFields c
      let case : Case := { name := short c, doc := "", fields := fields.map fun (f, t, _) => { name := short f, doc := "", ty := t, default := none } }
      forallTelescope (← getConstInfo c).type fun xs _ => do
        let types ← xs.toList.mapM inferType
        -- The other facts of the same case, as a product. The value that they hold at the place itself is not used.
        let rest ← types.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) (mkConst ``Unit)
        let rest := if record then type else rest
        (fields.zip types).zipIdx.flatMapM fun (((f, _, _), value), i) => do
          let put ← withLocalDeclD `rest rest fun r => withLocalDeclD `x value fun x => do
            let mut args := #[]
            let mut tail := r
            for (g, _, _) in fields, j in [0:fields.length] do
              args := args.push (← if j = i then pure x else if record then mkProjection r g else mkAppM ``Prod.fst #[tail])
              unless record do tail ← mkAppM ``Prod.snd #[tail]
            mkLambdaFVars #[r, x] (mkAppN (mkConst c) args)
          let name := if record then at_ (short f) else if case.single?.isSome then at_ case.name else s!"{at_ case.name}.{short f}"
          inside rest put value name

/-- The proof that `r` ignores the place, by unfolding alone, if there is one. The search is cut short: where a rule does use a date, Lean would
otherwise unfold the whole calendar. Without a proof the rule counts as using the fact, which is always safe. -/
def ignores? (r place : Expr) : MetaM (Option Expr) := do
  let put ← whnf (← mkAppM ``Place.put #[place])
  lambdaTelescope put fun xs _ => do
    let rest := xs[0]!
    let value ← inferType xs[1]!
    withLocalDeclD `x value fun x => withLocalDeclD `y value fun y => do
      let result (v : Expr) := mkAppM ``Rule.eval #[r, (mkAppN put #[rest, v]).headBeta]
      let a ← result x
      let b ← result y
      let same ← tryCatchRuntimeEx
        (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 2000000 }) <| withAtLeastTransparency .default <| isDefEq a b)
        fun _ => pure false
      if same then some <$> mkLambdaFVars #[rest, x, y] (← mkEqRefl a) else return none

/-- `Prod.fst` or `Prod.snd`, as a function on the elements of a list of pairs. -/
def half (projection : Name) (pairs : Expr) : MetaM Expr := do
  withLocalDeclD `p (← inferType pairs).appArg! fun p => do mkLambdaFVars #[p] (← mkAppM projection #[p])

/-- Prove `Trace rs`: which facts each rule ignores. -/
elab "trace_rules" : tactic => liftMetaTactic1 fun goal => do
  let rs := (← whnfR (← goal.getType)).appArg!
  let α := (← whnfR (← inferType rs)).appArg!.appArg!
  let places ← placesIn "" α
  let placeType ← mkAppM ``Place #[α]
  let mut marks : List Nat := []
  let mut proofs : List Expr := []
  let mut rest ← whnf rs
  while rest.isAppOfArity ``List.cons 3 do
    let r := rest.getArg! 1
    let found ← places.mapM fun (_, p) => ignores? r p
    marks := marks ++ [found.foldr (fun h m => 2 * m + h.isSome.toNat) 0]
    proofs := proofs ++ [← (found.filterMap id).foldrM (fun h acc => mkAppM ``And.intro #[h, acc]) (mkConst ``True.intro)]
    rest ← whnf (rest.getArg! 2)
  let names := places.map (·.1)
  let named ← mkListLit (← mkAppM ``Prod #[mkConst ``String, placeType]) (← places.mapM fun (n, p) => mkAppM ``Prod.mk #[mkStrLit n, p])
  let motive ← withLocalDeclD `ps (← inferType named) fun ps => do
    let names' ← mkEq (← mkAppM ``List.map #[← half ``Prod.fst ps, ps]) (toExpr names)
    let ignored ← mkAppM ``List.map #[mkApp (mkConst ``bits) (← mkAppM ``List.length #[toExpr names]), toExpr marks]
    let all ← mkAppM ``AllIgnoreMarked #[← mkAppM ``List.map #[← half ``Prod.snd ps, ps], rs, ignored]
    mkLambdaFVars #[ps] (mkAnd names' all)
  let all ← proofs.foldrM (fun h acc => mkAppM ``And.intro #[h, acc]) (mkConst ``True.intro)
  let type := motive.beta #[named]
  let proof := mkApp4 (mkConst ``And.intro) (type.getArg! 0) (type.getArg! 1) (← mkEqRefl (toExpr names)) all
  -- A theorem and a definition of their own: a list of checks that contains them whole is too large to compile.
  let proof ← mkAuxTheorem (← mkAppM ``Exists #[motive]) (← mkAppOptM ``Exists.intro #[none, motive, named, proof])
  let trace ← mkAppOptM ``Trace.mk #[α, rs, toExpr names, toExpr marks, proof]
  goal.assign (← mkAuxDefinition (← mkAuxDeclName `trace) (← goal.getType) trace (compile := true))
  return none
end

end GovLean
