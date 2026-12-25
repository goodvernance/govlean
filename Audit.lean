import GovLean
import Lean.Data.Json

/-!
`lake exe audit` checks that every rule quotes the statute, or a court ruling, word for word and that no two rules share an id.
`lake exe audit --write` also regenerates `SPEC.md`. Run `scripts/fetch_sources.py` first: the text of the statute is not in the repository.
`lake exe audit --spec` needs no text: it only checks the ids, and that `SPEC.md` is up to date.
-/

/-- The official link of each section or ruling: the fields `name` and `url` of the entries in a manifest. -/
def officialLinks (manifest : System.FilePath) (name : String) : IO (List (String × String)) := do
  let entries ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile manifest) >>= (·.getArr?))
  entries.toList.mapM fun e => IO.ofExcept do
    return (← e.getObjValAs? String name, ← e.getObjValAs? String "url")

def sourceFile (c : GovLean.Cite) : System.FilePath :=
  if c.isRuling then "sources" / "rulings" / s!"{c.sec}.txt" else "sources" / "raw" / c.code / "sections" / s!"{c.sec}.txt"

def main (args : List String) : IO UInt32 := do
  let links := (← officialLinks "sources/manifest.json" "section") ++ (← officialLinks "sources/rulings.json" "ruling")
  GovLean.runAudit GovLean.registry args sourceFile (List.lookup · links)
