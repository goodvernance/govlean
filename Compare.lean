import GovLean
import Lean.Data.Json

/-!
`lake exe compare FILE.json` compares a company's charter, its bylaws and the Delaware statute, and prints each conflict
as a concrete scenario. `examples/acme.json` shows the format; `docs/compare-documents.md` explains the fields.

`lake exe compare --lines FILE.jsonl` takes one company per line and prints one JSON object per line.
-/

open Lean GovLean GovLean.US.DE

/-- The value of a field; missing and `null` are the same. Unknown field names are refused, so that a typo is not read as silence. -/
def field (j : Json) (k : String) : Option Json := match j.getObjVal? k with
  | .ok .null | .error _ => none
  | .ok v => some v

def onlyFields (what : String) (j : Json) (ks : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?).toList do
    unless ks.contains k do throw s!"{what}: unknown field \"{k}\" (known: {ks})"

def get? {α : Type} [FromJson α] (what : String) (j : Json) (k : String) : Except String (Option α) :=
  match field j k with
  | none => .ok none
  | some v => match fromJson? v with
    | .ok x => .ok (some x)
    | .error e => .error s!"{what}.{k}: {e}"

def parseFraction (s : String) : Except String (Nat × Nat) := do
  let [some n, some d] := (s.splitOn "/").map String.toNat? | throw s!"not a fraction: {s}"
  if n = 0 ∨ d < n then throw s!"not a fraction between 0 and 1: {s}"
  return (n, d)

/-- `outstanding 2/3`, `present 1/2`, `cast 1/2`, or `never`. One half means more than half; any other fraction means at least that much. -/
def parseVote (s : String) : Except String VoteStandard := do
  if s = "never" then return noVote
  let [base, f] := s.splitOn " " | throw s!"not a vote: {s}"
  let (n, d) ← parseFraction f
  let strict : Bool := 2 * n = d
  let t (b : Base) : Threshold b := if strict then .majority else .atLeast n d
  match base with
  | "outstanding" => return .ofOutstanding (t _)
  | "present" => return .ofPresent (t _)
  | "cast" => return .ofCast (t _)
  | _ => throw s!"a vote is counted on outstanding, present or cast, not on {base}"

def topicNames : List (String × Topic) :=
  [("removal", .removal), ("yearly_elections", .yearly), ("written_consent", .consent), ("special_meetings", .special),
   ("board_amends_bylaws", .boardAmends), ("stockholders_amend_bylaws", .stockholdersAmend), ("stockholders_fill_vacancies", .fillVacancies)]

def parseDocument (what : String) (j : Json) : Except String Document := do
  onlyFields what j ("cumulative_voting" :: "unclear" :: topicNames.map (·.1))
  let sub (k : String) (ks : List String) : Except String Json := do
    match field j k with
    | none => return Json.mkObj []
    | some v => onlyFields s!"{what}.{k}" v (ks ++ ["quote", "yields"]); return v
  let yielding (w : String) : Except String (List Topic) := topicNames.filterMapM fun (k, t) => do
    let some v := field j k | return none
    let ws : List String := (← get? s!"{what}.{k}" v "yields").getD []
    if let some bad := ws.find? (fun w => w ≠ "law" ∧ w ≠ "charter") then throw s!"{what}.{k}.yields: \"{bad}\" is neither \"law\" nor \"charter\""
    return if ws.contains w then some t else none
  let unclear ← ((← get? (α := List String) what j "unclear").getD []).mapM fun k => match topicNames.lookup k with
    | some t => .ok t
    | none => throw s!"{what}.unclear: unknown topic \"{k}\""
  let rem ← sub "removal" ["vote", "without_cause"]
  let year ← sub "yearly_elections" ["value"]
  let cons ← sub "written_consent" ["allowed"]
  let spec ← sub "special_meetings" ["board", "chair", "ceo", "president", "holders"]
  let ba ← sub "board_amends_bylaws" ["allowed"]
  let sa ← sub "stockholders_amend_bylaws" ["vote"]
  let vac ← sub "stockholders_fill_vacancies" ["allowed"]
  let holders : Option Holding ← (← get? (α := String) what spec "holders").mapM fun s => do
    if s = "never" then return Holding.never
    let (n, d) ← parseFraction s
    return .atLeast (.atLeast n d)
  return {
    removal := { vote := ← (← get? what rem "vote").mapM parseVote, withoutCause := ← get? what rem "without_cause" }
    yearly := ← get? what year "value"
    consent := ← get? what cons "allowed"
    special := { board := ← get? what spec "board", chair := ← get? what spec "chair", ceo := ← get? what spec "ceo"
                 president := ← get? what spec "president", holders }
    boardAmends := ← get? what ba "allowed"
    stockholdersAmend := ← (← get? what sa "vote").mapM parseVote
    stockholdersFill := ← get? what vac "allowed"
    cumulative := ← get? what j "cumulative_voting"
    yieldsToLaw := ← yielding "law"
    yieldsToCharter := ← yielding "charter"
    unclear }

def parseCompany (j : Json) : Except String (String × Documents) := do
  onlyFields "company" j ["id", "company", "charter", "bylaws", "notes"]
  let name : String := ((← get? "company" j "company").orElse fun _ => (field j "id").bind (·.getStr?.toOption)).getD "The company"
  let some b := field j "bylaws" | throw "no bylaws"
  return (name, { charter := ← (field j "charter").mapM (parseDocument "charter"), bylaws := ← parseDocument "bylaws" b })

def yesNo (b : Bool) : String := if b then "yes" else "no"

def report (name : String) (d : Documents) : List String :=
  let cs := d.conflicts
  let head := match check documentRules d with
    | .valid => s!"{name}: no conflict found."
    | .deferToCounsel ids => s!"{name}: no conflict found, but open questions remain ({", ".intercalate ids})."
    | .defective ids => s!"{name}: {cs.length} conflict{if cs.length = 1 then "" else "s"} ({", ".intercalate ids})."
  let show_ (cs : List (String × Bool × String × Question)) := cs.flatMap fun (hi, x, lo, q) =>
    ["", s!"  {q.inWords}", s!"    {hi}: {yesNo x}", s!"    {lo}: {yesNo (!x)}"]
  let soft := d.avoided
  (head :: show_ cs) ++ if soft.isEmpty then [] else
    ["", "Avoided only because the lower text says that it gives way:"] ++ show_ soft

def line (l : String) : Except String Json := do
  let j ← Json.parse l
  let (name, d) ← parseCompany j
  let (broken, unsure) := match check documentRules d with
    | .valid => ([], [])
    | .defective ids => (ids, [])
    | .deferToCounsel ids => ([], ids)
  let scenarios (cs : List (String × Bool × String × Question)) := Json.arr (cs.map fun (hi, x, lo, q) =>
      Json.mkObj [("between", toJson [hi, lo]), ("topic", (topicNames.find? (·.2 = q.topic)).elim "" (·.1)),
        ("scenario", q.inWords), (hi, x), (lo, !x)]).toArray
  return Json.mkObj [("id", (field j "id").getD name), ("broken", toJson broken), ("unsure", toJson unsure),
    ("conflicts", scenarios d.conflicts), ("avoided", scenarios d.avoided)]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--lines", path] =>
    let mut bad := 0
    for l in (← IO.FS.lines path) do
      if l.trimAscii.isEmpty then continue
      match line l with
      | .ok j => IO.println j.compress
      | .error e => IO.eprintln s!"rejected: {e}"; bad := bad + 1
    return if bad = 0 then 0 else 1
  | [path] =>
    match (Json.parse (← IO.FS.readFile path) >>= parseCompany) with
    | .ok (name, d) => for l in report name d do IO.println l
                       return if check documentRules d matches .defective _ then 1 else 0
    | .error e => IO.eprintln s!"cannot read {path}: {e}"; return 2
  | _ => IO.eprintln "usage: compare FILE.json | compare --lines FILE.jsonl"; return 2
