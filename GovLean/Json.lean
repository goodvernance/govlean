import GovLean.Core.Event
import GovLean.Core.Vote
import GovLean.Core.Rule
import Lean

/-!
# Rules from JSON

Turns a list of rules into a check that takes its facts as JSON. The form (which facts, what each one means) is read off the Lean
structure and its comments, so it cannot drift from the code. Nothing about the law is in this file.

- `json_forms A B` writes the JSON readers of these structures and of everything they are made of.
- `form% A` is the description of `A`.
- `prepare` compares some JSON with a description: it fills in the default values and refuses unknown or missing fields.
- `spread` turns facts that are known only in part (`{"one_of": [...]}`) into every version they allow.
- `Form.expand` deals with the facts that nobody knows (`"unknown"`).
- `Form.leftBlank` lists the optional facts that were not given, so that an answer can say what it rests on.
-/

namespace GovLean.Form
open Lean

inductive Ty where
  | nat | int | bool | text | date
  /-- A day, `"never"`, or null if nobody knows. -/
  | event
  /-- A fraction of the votes: `"more than 1/2"`, `"at least 2/3"`. -/
  | fraction
  | opt (t : Ty)
  | list (t : Ty)
  | pair (a b : Ty)
  | ref (name : String)
deriving Repr, Inhabited, ToExpr

structure Field where
  name : String
  doc : String
  ty : Ty
  /-- The value if the field is left out, as JSON text. -/
  default : Option String
deriving Repr, Inhabited, ToExpr

structure Case where
  name : String
  doc : String
  fields : List Field
deriving Repr, Inhabited, ToExpr

inductive Shape where
  | record (doc : String) (fields : List Field)
  | choice (doc : String) (cases : List Case)
deriving Repr, Inhabited, ToExpr

/-- A structure and all the structures it is made of. -/
structure Form where
  root : String
  shapes : List (String × Shape)
deriving Repr, Inhabited, ToExpr

/-! ## Reading dates and fractions -/

def parseDay (s : String) : Except String Day :=
  match (s.splitOn "-").map String.toNat? with
  | [some y, some m, some d] =>
    let day := Day.ymd y m d
    if day.toYMD = ((y : Int), (m : Int), (d : Int)) then .ok day else .error s!"no such date: {s}"
  | _ => .error s!"not a date like 2026-03-02: {s}"

def two (n : Int) : String := if n < 10 then s!"0{n}" else toString n
def showDay (d : Day) : String := let (y, m, d) := d.toYMD; s!"{y}-{two m}-{two d}"

instance : FromJson Day := ⟨fun j => j.getStr? >>= parseDay⟩
instance : ToJson Day := ⟨fun d => showDay d⟩

instance : FromJson Event := ⟨fun
  | .null => .ok .unknown
  | .str "never" => .ok .never
  | j => .on <$> fromJson? j⟩
instance : ToJson Event := ⟨fun
  | .on d => toJson d
  | .never => "never"
  | .unknown => .null⟩

def parseThreshold {b : Base} (s : String) : Except String (Threshold b) := do
  let bad := s!"not a fraction like \"more than 1/2\" or \"at least 2/3\": {s}"
  let (strict, f) ← if s.startsWith "more than " then pure (true, (s.drop 10).toString)
    else if s.startsWith "at least " then pure (false, (s.drop 9).toString) else throw bad
  let [some n, some d] := (f.splitOn "/").map String.toNat? | throw bad
  if d = 0 ∨ d < n then throw s!"not between 0 and 1: {s}"
  return ⟨n, d, strict⟩

instance {b : Base} : FromJson (Threshold b) := ⟨fun j => j.getStr? >>= parseThreshold⟩
instance {b : Base} : ToJson (Threshold b) :=
  ⟨fun t => s!"{if t.strict then "more than" else "at least"} {t.num}/{t.den}"⟩

/-! ## Reading the structures -/

section
open Meta Elab

def short (n : Name) : String := n.getString!

def docOf (n : Name) : MetaM String := do
  return (((← findDocString? (← getEnv) n).getD "").splitOn "\n").map (·.trimAscii.toString) |> " ".intercalate |>.trimAscii.toString

/-- The type of a field, and the structures it needs. -/
partial def tyOf (e : Expr) : MetaM (Ty × List Name) := do
  let e ← whnfR e
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Nat => return (.nat, [])
  | some ``Int => return (.int, [])
  | some ``Bool => return (.bool, [])
  | some ``String => return (.text, [])
  | some ``Day => return (.date, [])
  | some ``Event => return (.event, [])
  | some ``Threshold => return (.fraction, [])
  | some ``Option => let (t, d) ← tyOf args[0]!; return (.opt t, d)
  | some ``List => let (t, d) ← tyOf args[0]!; return (.list t, d)
  | some ``Prod => let (a, d) ← tyOf args[0]!; let (b, d') ← tyOf args[1]!; return (.pair a b, d ++ d')
  | some n =>
    if args.isEmpty && (← getEnv).contains (n ++ `rec) then return (.ref (short n), [n])
    throwError "no JSON form for the type {e}"
  | none => throwError "no JSON form for the type {e}"

def ctorFields (c : Name) : MetaM (List (Name × Ty × List Name)) := do
  forallTelescope (← getConstInfo c).type fun xs _ => xs.toList.mapM fun x => do
    let d ← x.fvarId!.getDecl
    let (t, ds) ← tyOf d.type
    return (d.userName, t, ds)

/-- The structures behind `n`, each after those it is made of. -/
partial def dependencies (n : Name) (done : List Name) : MetaM (List Name) := do
  if done.contains n then return done
  let some (.inductInfo i) := (← getEnv).find? n | throwError "{n} is not a structure"
  let mut done := done
  for c in i.ctors do
    for (_, _, ds) in ← ctorFields c do
      for d in ds do
        if d != n then done ← dependencies d done
  return done ++ [n]

unsafe def evalJsonText (e : Expr) : MetaM String := do
  evalExpr String (mkConst ``String) (← mkAppM ``Json.compress #[← mkAppM ``toJson #[e]])
@[implemented_by evalJsonText] opaque jsonText (e : Expr) : MetaM String

def shapeOf (n : Name) : MetaM Shape := do
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | throwError "{n} is not a structure"
  if isStructure env n then
    let fields ← (← ctorFields i.ctors.head!).mapM fun (f, t, _) => do
      let default ← match getDefaultFnForField? env n f with
        | none => pure none
        | some fn =>
          let v ← instantiateValueLevelParams (← getConstInfo fn) []
          -- A default that depends on another field has no fixed value.
          if v.isLambda then throwError "{n}.{f}: its default depends on other fields"
          some <$> jsonText v
      return { name := short f, doc := ← docOf (n ++ f), ty := t, default : Field }
    return .record (← docOf n) fields
  else
    let cases ← i.ctors.mapM fun c => do
      return { name := short c, doc := ← docOf c
               fields := (← ctorFields c).map fun (f, t, _) => { name := short f, doc := "", ty := t, default := none } : Case }
    return .choice (← docOf n) cases

/-- The description of a structure. -/
elab "form% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let shapes ← (← dependencies n []).mapM fun d => return (short d, ← shapeOf d)
  return toExpr ({ root := short n, shapes } : Form)

open Command in
/-- Derive the JSON readers of these structures and of everything they are made of. -/
elab "json_forms " ids:ident* : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    for d in ← liftTermElabM <| dependencies n [] do
      let known ← liftTermElabM do
        return (← synthInstance? (← mkAppM ``FromJson #[mkConst d])).isSome
      unless known do
        let i := mkIdent (`_root_ ++ d)
        elabCommand (← `(command| deriving instance FromJson, ToJson for $i))
end

/-! ## Comparing JSON with a description -/

/-- `null`, or leaving it out, is an answer: nobody knows, or there is none. -/
def Ty.mayBeNull : Ty → Bool
  | .opt _ | .event => true
  | _ => false

def Ty.words : Ty → String
  | .nat => "a whole number"
  | .int => "a whole number"
  | .bool => "true or false"
  | .text => "text"
  | .date => "a date like \"2026-03-02\""
  | .event => "a date like \"2026-03-02\", \"never\", or \"unknown\""
  | .fraction => "a fraction like \"more than 1/2\" or \"at least 2/3\""
  | .opt t => s!"{t.words}, or null"
  | .list t => s!"a list, each {t.words}"
  | .pair a b => s!"a pair: [{a.words}, {b.words}]"
  | .ref n => n

/-- A case whose only fact is a structure or a fraction is written `{"case": {...}}`, without the inner name. -/
def Case.single? (c : Case) : Option Field := match c.fields with
  | [f] => match f.ty with
    | .ref _ | .fraction | .list _ => some f
    | _ => none
  | _ => none

mutual
/-- Check `j` against the type and put it in the exact form that the derived readers expect. -/
partial def prepare (form : Form) (path : String) (t : Ty) (j : Json) : Except String Json := do
  let expected := s!"{path}: expected {t.words}"
  match t with
  | .nat => match j.getNat? with | .ok _ => return j | _ => throw expected
  | .int => match j.getInt? with | .ok _ => return j | _ => throw expected
  | .bool => match j.getBool? with | .ok _ => return j | _ => throw s!"{expected}; if nobody knows, enter \"unknown\""
  | .text => match j.getStr? with | .ok _ => return j | _ => throw expected
  | .date => match j.getStr? with
    | .ok s => match parseDay s with | .ok _ => return j | .error e => throw s!"{path}: {e}"
    | _ => throw expected
  | .event => match j with
    | .null | .str "never" => return j
    | .str s => match parseDay s with | .ok _ => return j | .error e => throw s!"{path}: {e}, nor \"never\""
    | _ => throw expected
  | .fraction => match j.getStr? with
    | .ok s => match parseThreshold (b := .outstanding) s with | .ok _ => return j | .error e => throw s!"{path}: {e}"
    | _ => throw expected
  | .opt t => if j.isNull then return j else prepare form path t j
  | .list t => match j with
    | .arr a =>
      let l ← a.toList.zipIdx.mapM fun (x, i) => prepare form s!"{path}[{i + 1}]" t x
      return .arr l.toArray
    | _ => throw expected
  | .pair a b => match j with
    | .arr #[x, y] => return .arr #[← prepare form s!"{path}[1]" a x, ← prepare form s!"{path}[2]" b y]
    | _ => throw expected
  | .ref n => match form.shapes.lookup n with
    | none => throw s!"{path}: no form called {n}"
    | some (.record _ fields) => prepareFields form path fields j
    | some (.choice _ cases) =>
      let names := ", ".intercalate (cases.map (·.name))
      let known := s!"{path}: expected one of {names}"
      match j with
      | .str s => match cases.find? (·.name = s) with
        | some c => if c.fields.isEmpty then return j
                    else throw s!"{path}: \"{s}\" needs its facts: {", ".intercalate (c.fields.map (·.name))}"
        | none => throw known
      | .obj o => match o.toList with
        | [(k, v)] => match cases.find? (·.name = k) with
          | none => throw known
          | some c =>
            let path := s!"{path}.{k}"
            match c.single? with
            | some f => return Json.mkObj [(k, Json.mkObj [(f.name, ← prepare form path f.ty v)])]
            | none => return Json.mkObj [(k, ← prepareFields form path c.fields v)]
        | _ => throw known
      | _ => throw known

partial def prepareFields (form : Form) (path : String) (fields : List Field) (j : Json) : Except String Json := do
  let .obj o := j | throw s!"{path}: expected the facts {", ".intercalate (fields.map (·.name))}"
  for (k, _) in o.toList do
    unless fields.any (·.name = k) do
      throw s!"{path}: unknown field \"{k}\" (known: {", ".intercalate (fields.map (·.name))})"
  let out ← fields.mapM fun f => do
    let v ← match o.get? f.name, f.default, f.ty with
      | some v, _, _ => pure v
      | none, some d, _ => return (f.name, ← Json.parse d)
      | none, none, t =>
        if t.mayBeNull then pure Json.null
        else throw s!"{path}: \"{f.name}\" is missing ({if f.doc.isEmpty then f.ty.words else f.doc}); if nobody knows, enter \"unknown\""
    return (f.name, ← prepare form s!"{path}.{f.name}" f.ty v)
  return Json.mkObj out
end

/-- Read a structure from JSON written by a person or a program. -/
def Form.read {α : Type} [FromJson α] (form : Form) (j : Json) : Except String α := do
  fromJson? (← prepare form "facts" (.ref form.root) j)

mutual
/-- The reverse of `prepare`, for printing examples: the short form of a case. -/
partial def shorten (form : Form) (t : Ty) (j : Json) : Json :=
  match t, j with
  | .opt t, j => if j.isNull then j else shorten form t j
  | .list t, .arr a => .arr (a.map (shorten form t))
  | .pair a b, .arr #[x, y] => .arr #[shorten form a x, shorten form b y]
  | .ref n, j => match form.shapes.lookup n, j with
    | some (.record _ fields), j => shortenFields form fields j
    | some (.choice _ cases), .obj o => match o.toList with
      | [(k, v)] => match cases.find? (·.name = k) with
        | some c => match c.single? with
          | some f => Json.mkObj [(k, shorten form f.ty (v.getObjValD f.name))]
          | none => Json.mkObj [(k, shortenFields form c.fields v)]
        | none => j
      | _ => j
    | _, j => j
  | _, j => j
partial def shortenFields (form : Form) (fields : List Field) (j : Json) : Json :=
  Json.mkObj (fields.map fun f => (f.name, shorten form f.ty (j.getObjValD f.name)))
end

/-! ## Facts known only in part -/

/-- The values that `{"one_of": ...}` allows: a list, or every day or whole number from one to another. `none` if `j` is nothing of the kind. -/
def oneOf? (j : Json) : Option (Except String (List Json)) := do
  let .obj o := j | none
  let [("one_of", v)] := o.toList | none
  some <| match v with
  | .arr #[] => .error "one_of: no value given"
  | .arr a => .ok a.toList
  | v => do
    let bad := "one_of: expected a list of values, or {\"from\": ..., \"to\": ...} with two dates or two whole numbers"
    let .obj r := v | throw bad
    let [("from", a), ("to", b)] := r.toList | throw bad
    let (lo, hi, val) ← match a, b with
      | .str x, .str y => do pure ((← parseDay x).n, (← parseDay y).n, fun i => (showDay ⟨i⟩ : Json))
      | x, y => match x.getInt?, y.getInt? with
        | .ok x, .ok y => pure (x, y, fun i => (i : Json))
        | _, _ => throw bad
    if hi < lo then throw "one_of: \"to\" comes before \"from\""
    if 1000 < hi - lo then throw "one_of: more than 1000 values"
    return (List.range (hi - lo + 1).toNat).map fun i => val (lo + Int.ofNat i)

/-- One version of the facts, and the values it uses for those known only in part. -/
abbrev Version := List (String × Json) × Json

/-- Every version of facts that contain `one_of`, at most 1000. Facts without any have one version: themselves. -/
partial def spread (path : String) (j : Json) : Except String (List Version) := do
  let capped := fun (l : List Version) => if 1000 < l.length then throw "one_of: more than 1000 combinations" else pure l
  let cross := fun (acc : List (List (String × Json) × List (String × Json))) (k p : String) (v : Json) => do
    let vs ← spread p v
    if 1000 < acc.length * vs.length then throw "one_of: more than 1000 combinations"
    pure <| acc.flatMap fun (used, fs) => vs.map fun (u, x) => (used ++ u, fs ++ [(k, x)])
  match oneOf? j with
  | some xs => (← xs).flatMapM (fun x => do return (← spread path x).map fun (u, y) => ((if path.isEmpty then "facts" else path, x) :: u, y)) >>= capped
  | none => match j with
    | .obj o => do
      let all ← o.toList.foldlM (fun acc (k, v) => cross acc k (if path.isEmpty then k else s!"{path}.{k}") v) [([], [])]
      return all.map fun (u, fs) => (u, Json.mkObj fs)
    | .arr a => do
      let all ← a.toList.zipIdx.foldlM (fun acc (v, i) => cross acc "" s!"{path}[{i + 1}]" v) [([], [])]
      return all.map fun (u, fs) => (u, .arr (fs.map (·.2)).toArray)
    | j => return [([], j)]

/-! ## Facts left blank, and facts that nobody knows -/

/-- An optional fact that was left out or entered as null, or any fact entered as `"unknown"`. -/
structure Blank where
  path : String
  doc : String
  ty : Ty
  /-- What the rules read instead. For an unknown fact: `"unknown"`. -/
  readAs : Json
  isUnknown : Bool := false
  /-- The same facts with this one filled in. -/
  fill : Json → Json

def Blank.isBool (b : Blank) : Bool := b.ty matches .bool | .opt .bool

/-- `"unknown"`, unless the type has a case of that name: the rules then say themselves what it means. -/
def Form.isUnknown (form : Form) (t : Ty) (j : Json) : Bool :=
  let hasCase (n : String) := match form.shapes.lookup n with
    | some (.choice _ cases) => cases.any (·.name = "unknown")
    | _ => false
  (j matches .str "unknown") && !(match t with | .ref n | .opt (.ref n) => hasCase n | _ => false)

mutual
/-- The facts left blank or unknown, in JSON that `prepare` accepts otherwise. `put` places a new value where `j` stands. -/
partial def blanks (form : Form) (path : String) (t : Ty) (j : Json) (put : Json → Json) : List Blank :=
  if (oneOf? j).isSome then []
  else if form.isUnknown t j then [{ path, doc := "", ty := t, readAs := j, isUnknown := true, fill := put }]
  else match t, j with
  | .opt t, j => if j.isNull then [] else blanks form path t j put
  | .list t, .arr a => a.toList.zipIdx.flatMap fun (x, i) =>
      blanks form s!"{path}[{i + 1}]" t x fun y => put (.arr (a.set! i y))
  | .pair a b, .arr #[x, y] =>
      blanks form s!"{path}[1]" a x (fun x' => put (.arr #[x', y])) ++ blanks form s!"{path}[2]" b y (fun y' => put (.arr #[x, y']))
  | .ref n, j => match form.shapes.lookup n, j with
    | some (.record _ fields), j => blankFields form path fields j put
    | some (.choice _ cases), .obj o => match o.toList with
      | [(k, v)] => match cases.find? (·.name = k) with
        | some c =>
          let put := fun x => put (Json.mkObj [(k, x)])
          match c.single? with
          | some f => blanks form s!"{path}.{k}" f.ty v put
          | none =>
            -- "A written consent, and nobody knows more": each of its facts is unknown.
            let v := if v matches .str "unknown" then Json.mkObj (c.fields.map (·.name, v)) else v
            blankFields form s!"{path}.{k}" c.fields v put
        | none => []
      | _ => []
    | _, _ => []
  | _, _ => []
partial def blankFields (form : Form) (path : String) (fields : List Field) (j : Json) (put : Json → Json) : List Blank :=
  fields.flatMap fun f =>
    let here := if path.isEmpty then f.name else s!"{path}.{f.name}"
    let fill := fun x => put (j.setObjVal! f.name x)
    let blank := fun readAs => [{ path := here, doc := f.doc, ty := f.ty, readAs, fill : Blank }]
    match (j.getObjVal? f.name).toOption with
    | none => blank ((f.default.bind fun d => (Json.parse d).toOption).getD .null)
    | some .null => blank .null
    | some v => blanks form here f.ty v fill
end

/-- The facts left blank, for a form that `Form.read` accepts. -/
def Form.leftBlank (form : Form) (j : Json) : List Blank := (blanks form "" (.ref form.root) j id).filter (!·.isUnknown)

/-- The facts entered as `"unknown"`. -/
def Form.unknown (form : Form) (j : Json) : List Blank := (blanks form "" (.ref form.root) j id).filter (·.isUnknown)

/-- Some value of the type. It stands in for an unknown fact, and only rules that ignore the fact may answer. -/
partial def Form.someValue (form : Form) : Ty → Json
  | .nat | .int => (0 : Nat)
  | .bool => false
  | .text => ""
  | .date => "2000-01-01"
  | .event | .opt _ => .null
  | .fraction => "more than 1/2"
  | .list _ => .arr #[]
  | .pair a b => .arr #[form.someValue a, form.someValue b]
  | .ref n =>
    let values (fields : List Field) := Json.mkObj (fields.map fun f => (f.name, form.someValue f.ty))
    match form.shapes.lookup n with
    | some (.record _ fields) => values fields
    | some (.choice _ (c :: _)) =>
      if c.fields.isEmpty then c.name else Json.mkObj [(c.name, match c.single? with | some f => form.someValue f.ty | none => values c.fields)]
    | _ => .null

/-- Facts without `"unknown"`, ready for the rules. -/
structure Filled where
  /-- The yes/no facts tried both ways, and the value in this version. -/
  tried : List (String × Json) := []
  /-- The other unknown facts. The value that stands there means nothing. -/
  hidden : List String := []
  facts : Json

/-- Replace each `"unknown"`. A yes/no fact is tried with every value, in at most `room` versions. Any other fact, or a yes/no fact for which
there is no room, is hidden. -/
partial def Form.expand (form : Form) (room : Nat) (j : Json) : List Filled :=
  match form.unknown j with
  | [] => [{ facts := j }]
  | b :: _ =>
    let values : List Json := match b.ty with | .bool => [true, false] | .opt .bool => [.null, true, false] | _ => []
    if values.isEmpty || room < values.length then
      (form.expand room (b.fill (form.someValue b.ty))).map fun f => { f with hidden := b.path :: f.hidden }
    else values.flatMap fun v => (form.expand (room / values.length) (b.fill v)).map fun f => { f with tried := (b.path, v) :: f.tried }

/-! ## JSON Schema -/

mutual
def Ty.schema : Ty → Json
  | .nat => Json.mkObj [("type", "integer"), ("minimum", (0 : Nat))]
  | .int => Json.mkObj [("type", "integer")]
  | .bool => Json.mkObj [("type", "boolean")]
  | .text => Json.mkObj [("type", "string")]
  | .date => Json.mkObj [("type", "string"), ("format", "date")]
  | .event => Json.mkObj [("anyOf", .arr #[Json.mkObj [("type", "string"), ("format", "date")],
      Json.mkObj [("const", "never"), ("description", "It has not happened")], Json.mkObj [("type", "null"), ("description", "Nobody knows")]])]
  | .fraction => Json.mkObj [("type", "string"), ("pattern", "^(more than|at least) [0-9]+/[0-9]+$")]
  | .opt t => Json.mkObj [("anyOf", .arr #[t.schema, Json.mkObj [("type", "null")]])]
  | .list t => Json.mkObj [("type", "array"), ("items", t.schema)]
  | .pair a b => Json.mkObj [("type", "array"), ("prefixItems", .arr #[a.schema, b.schema]), ("minItems", (2 : Nat)), ("maxItems", (2 : Nat))]
  | .ref n => Json.mkObj [("$ref", s!"#/$defs/{n}")]
end

def withDoc (doc : String) (j : Json) : Json := if doc.isEmpty then j else j.setObjVal! "description" doc

def fieldsSchema (fields : List Field) : Json :=
  let required := fields.filter fun f => f.default.isNone && !f.ty.mayBeNull
  Json.mkObj [("type", "object"),
    ("properties", Json.mkObj (fields.map fun f =>
      let s := withDoc f.doc f.ty.schema
      (f.name, match f.default.bind (fun d => (Json.parse d).toOption) with | some d => s.setObjVal! "default" d | none => s))),
    ("required", toJson (required.map (·.name))),
    ("additionalProperties", false)]

def Shape.schema : Shape → Json
  | .record doc fields => withDoc doc (fieldsSchema fields)
  | .choice doc cases => withDoc doc <| Json.mkObj [("oneOf", .arr (cases.map fun c =>
      withDoc c.doc <| if c.fields.isEmpty then Json.mkObj [("const", c.name)] else
        Json.mkObj [("type", "object"), ("required", toJson [c.name]), ("additionalProperties", false),
          ("properties", Json.mkObj [(c.name, match c.single? with | some f => f.ty.schema | none => fieldsSchema c.fields)])]).toArray)]

/-- A standard JSON Schema: what an AI model or a form builder needs to fill in the facts. -/
def Form.schema (f : Form) : Json :=
  Json.mkObj [("$schema", "https://json-schema.org/draft/2020-12/schema"), ("$ref", s!"#/$defs/{f.root}"),
    ("$defs", Json.mkObj (f.shapes.map fun (n, s) => (n, s.schema)))]

end GovLean.Form
