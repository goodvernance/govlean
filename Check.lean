import GovLean.Checks

/-!
`lake exe check NAME FACTS.json` answers one question from facts in JSON (`-` reads standard input).
`lake exe check --list` names the checks, `--form NAME` prints the JSON Schema of the facts, and `--forms` prints all of them.
`lake exe check --lines FILE.jsonl` answers many: each line is `{"id": ..., "check": NAME, "facts": {...}}`.
`lake exe check --version` prints the version of the library and that of the law.
-/

open Lean GovLean

def usage : String := "usage: lake exe check NAME FACTS.json | --list | --form NAME | --forms | --lines FILE.jsonl | --version"

/-- `Tests/Integration/test_programs.py` compares it with `lakefile.toml` and `sources/manifest.json`. -/
def version : Json := Json.mkObj [("govlean", "0.2.0"), ("law", "Delaware General Corporation Law (8 Del. C. ch. 1)"), ("enacted_as_of", "2026-10-01")]

def read (path : String) : IO String := do
  if path = "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path

def orError : Except String Json → Json
  | .ok j => j
  | .error e => Json.mkObj [("error", e)]

def line (s : String) : Json := Id.run do
  let .ok j := Json.parse s | return orError (.error "not JSON")
  let answer := orError do runCheck (← (← j.getObjVal? "check").getStr?) (← j.getObjVal? "facts")
  match j.getObjVal? "id" with
  | .ok id => return answer.setObjVal! "id" id
  | .error _ => return answer

def about (c : Check) : Json := Json.mkObj
  [("name", c.name), ("title", c.title), ("rules", toJson (c.rules.map (·.id))), ("answers", toJson [c.kind.words.1, c.kind.words.2, "open"]), ("no_means", c.kind.noMeans), ("facts", c.form.schema),
   ("if_not_sure", "If nobody knows a fact, enter \"unknown\" in its place, whatever the fact is. The answer is then firm only if it is the same for every value; if not, it is open, and `needs` names the unknown facts. If the fact is known in part, enter {\"one_of\": [value, value]}, or {\"one_of\": {\"from\": ..., \"to\": ...}} for days and whole numbers. The answer is open if it depends on which value is true.")]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] => for c in checks do IO.println s!"{c.name}: {c.title} ({c.rules.length} rules)"
  | ["--version"] => IO.println version.compress
  | ["--forms"] => for c in checks do IO.println (about c).compress
  | ["--form", name] => match checks.find? (·.name = name) with
    | some c => IO.println (about c).pretty
    | none => IO.eprintln s!"no check called \"{name}\"; see lake exe check --list"; return 1
  | ["--lines", path] =>
    for l in (← read path).splitOn "\n" do
      unless l.trimAscii.isEmpty do IO.println (line l).compress
  | [name, path] =>
    match (do runCheck name (← Json.parse (← read path)) : ExceptT String IO Json) |>.run with
    | r => match ← r with
      | .ok j => IO.println j.pretty
      | .error e => IO.eprintln e; return 1
  | _ => IO.eprintln usage; return 1
  return 0
