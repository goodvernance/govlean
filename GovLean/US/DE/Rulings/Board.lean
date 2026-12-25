import GovLean.US.DE.DGCL.S141

/-!
# A board decision: what courts add to the statute

For what belongs here see `Rulings.lean`. This part is a file of its own because every check with a board decision uses it.
-/

namespace GovLean.US.DE

/-- A written consent replaces the meeting, not the quorum. Directors too few to hold a meeting can still fill the empty seats, see
`vacancyRules`. -/
def BoardAct.ConsentQuorum (a : BoardAct) : Prop :=
  match a.form with
  | .meeting _ _ => True
  | .writtenConsent _ => a.quorumRule.Met a.inOffice a.whole
instance (a : BoardAct) : Decidable a.ConsentQuorum := by unfold BoardAct.ConsentQuorum; split <;> infer_instance

def boardRulings : List (Rule BoardAct) := [
  .dec "case.consent-quorum" (ruling "Applied Energetics v. Farley (Del. Ch. 2020)" "28"
      "does not dispense with the basic requirement that the number of directors acting unanimously must be sufficient to constitute a quorum")
    "If the directors signed instead of meeting, enough of them are in office to form a quorum."
    (·.ConsentQuorum)
]

/-- All that is asked of a board decision, by the statute and by the courts. -/
def boardRules : List (Rule BoardAct) := boardStatuteRules ++ boardRulings

end GovLean.US.DE
