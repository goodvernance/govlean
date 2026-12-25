import GovLean.CorporateQuestions

/-! `lake exe corporate-questions` answers ten questions that startups and
other companies ask; `lake exe corporate-questions 3` answers only the third. -/

open GovLean GovLean.CorporateQuestions

def Verdict.word : Verdict → String
  | .valid => "YES"
  | .defective _ => "NO"
  | .deferToCounsel _ => "OPEN"

def printAsk (a : Ask) : IO Unit := do
  IO.println s!"\n   {a.facts}"
  IO.println s!"   → {Verdict.word a.verdict}{if a.because.isEmpty then s!" ({a.rules} rules checked)" else ""}"
  for e in a.because do
    IO.println s!"     {if a.verdict matches .defective _ then "Not met" else "To settle"}: {e.summary}"
    IO.println s!"     {e.cite.label}: \"{e.cite.quote}\""

def printQuestion (n : Nat) (q : Question) : IO Unit := do
  IO.println s!"\n{n}. {q.title}"
  q.asks.forM printAsk
  if let some t := q.always then IO.println s!"\n   Proved for every company: {t}."
  IO.println s!"\n   Not covered: {q.outside}."

def main (args : List String) : IO UInt32 := do
  let numbered := (List.range questions.length).zip questions
  let chosen ← match args with
    | [] => pure numbered
    | [s] => pure (numbered.filter fun (i, _) => some (i + 1) = s.toNat?)
    | _ => pure []
  if chosen.isEmpty then
    IO.eprintln s!"usage: lake exe corporate-questions [1-{questions.length}]"
    return 1
  IO.println "Delaware corporate law only."
  IO.println "YES means that every rule checked is met."
  for (i, q) in chosen do printQuestion (i + 1) q
  return 0
