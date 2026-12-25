import GovLean.Core.Event
import GovLean.Core.Rule
import GovLean.Core.Vote

/-! Shared pieces for the Delaware General Corporation Law (8 Del. C. ch. 1). -/

namespace GovLean.US.DE

/-- A citation to the DGCL with a verbatim quote of at most one sentence. `sources/manifest.json` links each section to the official text:
https://delcode.delaware.gov/title8/c001/ -/
def dgcl (sec para quote : String) : Cite := { code := "us-de", sec, para, quote }

/-- A citation to a court ruling, listed in `sources/rulings.json`. `page` is the page of the opinion. -/
def ruling (name page quote : String) : Cite := { code := "rulings", sec := name, para := s!"p. {page}", quote }

/-- Apply an optional stricter requirement from the charter or bylaws. -/
def AlsoMeets {b : Base} (t : Option (Threshold b)) (v : Nat) (c : Count b) : Prop :=
  match t with
  | none => True
  | some t => t.Met v c

instance {b : Base} (t : Option (Threshold b)) (v : Nat) (c : Count b) :
    Decidable (AlsoMeets t v c) := by
  unfold AlsoMeets; split <;> infer_instance

/-- A combined rule list is satisfied exactly when each part is. -/
theorem lawful_append {α : Type} {xs ys : List (Rule α)} {a : α} :
    Lawful (xs ++ ys) a ↔ Lawful xs a ∧ Lawful ys a := by
  simp [Lawful, List.mem_append, or_imp, forall_and]

end GovLean.US.DE
