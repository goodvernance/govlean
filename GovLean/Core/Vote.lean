/-!
# Votes and denominators

Most voting disputes are about the denominator: a majority of what? Each denominator is a
separate type parameter, so "a majority of shares outstanding" cannot be compared with a
count of shares present.
-/

namespace GovLean

/-- What a fraction is a fraction of. -/
inductive Base where
  | outstanding  -- all votes outstanding and entitled to vote
  | present      -- votes present in person or by proxy
  | cast         -- votes cast for or against
  | wholeBoard   -- the total number of directors
  | dirPresent   -- directors present at the meeting
  | inOffice     -- directors then in office
deriving DecidableEq, Repr

/-- A number of votes measured against base `b`. -/
structure Count (b : Base) where
  n : Nat
deriving DecidableEq, Repr

/-- `num/den`, either strictly exceeded (`strict`, as in "a majority") or at least met. -/
structure Threshold (b : Base) where
  num : Nat
  den : Nat
  strict : Bool := false
deriving DecidableEq, Repr

namespace Threshold
variable {b : Base}

def majority : Threshold b := ⟨1, 2, true⟩
def atLeast (num den : Nat) : Threshold b := ⟨num, den, false⟩

/-- Cross-multiplied, so there is no rounding. A fraction with denominator 0 is never met. -/
def Met (t : Threshold b) (votes : Nat) (total : Count b) : Prop :=
  0 < t.den ∧ if t.strict then t.num * total.n < votes * t.den else t.num * total.n ≤ votes * t.den

instance (t : Threshold b) (v : Nat) (c : Count b) : Decidable (t.Met v c) := by
  unfold Met; infer_instance

theorem majority_met {v : Nat} {c : Count b} : (majority : Threshold b).Met v c ↔ c.n < v * 2 := by
  simp [Met, majority]

/-- More votes never turn approval into rejection. -/
theorem Met.mono {t : Threshold b} {v w : Nat} {c : Count b} (h : t.Met v c) (hvw : v ≤ w) :
    t.Met w c := by
  have := Nat.mul_le_mul_right t.den hvw
  unfold Met at *
  split at h <;> simp_all <;> omega

/-- A smaller denominator is never harder to satisfy. -/
theorem Met.anti {t : Threshold b} {v : Nat} {c d : Count b} (h : t.Met v c) (hdc : d.n ≤ c.n) :
    t.Met v d := by
  have := Nat.mul_le_mul_left t.num hdc
  unfold Met at *
  split at h <;> simp_all <;> omega

end Threshold

/-- The votes of one voting group (the whole electorate, or a class voting separately). All
figures are votes, not shares, so a share with ten votes counts ten (§212(a)). -/
structure Poll where
  outstanding : Nat
  yes : Nat
  no : Nat
  abstain : Nat := 0
deriving DecidableEq, Repr

namespace Poll

def presentN (p : Poll) : Nat := p.yes + p.no + p.abstain
def out (p : Poll) : Count .outstanding := ⟨p.outstanding⟩
def present (p : Poll) : Count .present := ⟨p.presentN⟩
def cast (p : Poll) : Count .cast := ⟨p.yes + p.no⟩

/-- Nobody can be present who does not exist. -/
def WF (p : Poll) : Prop := p.presentN ≤ p.outstanding
instance (p : Poll) : Decidable p.WF := inferInstanceAs (Decidable (_ ≤ _))

end Poll

/-- The vote needed to pass a matter at a meeting, by what it is a fraction of. Votes cast are those for
or against; an abstention or a broker non-vote is not a vote cast. -/
inductive VoteStandard where
  | ofPresent (t : Threshold .present)
  | ofCast (t : Threshold .cast)
  | ofOutstanding (t : Threshold .outstanding)
deriving DecidableEq, Repr

namespace VoteStandard

/-- Did the vote reach the standard? It takes at least one vote in favor: with nobody voting, "at least two
thirds of the votes cast" would otherwise hold. -/
def Met (s : VoteStandard) (p : Poll) : Prop :=
  0 < p.yes ∧ match s with
    | .ofPresent t => t.Met p.yes p.present
    | .ofCast t => t.Met p.yes p.cast
    | .ofOutstanding t => t.Met p.yes p.out
instance (s : VoteStandard) (p : Poll) : Decidable (s.Met p) := by
  unfold Met; cases s <;> infer_instance

/-- The same fraction, of every vote there is: what the standard comes to when all are present and voting. -/
def ofAll : VoteStandard → Threshold .outstanding
  | .ofPresent t => ⟨t.num, t.den, t.strict⟩
  | .ofCast t => ⟨t.num, t.den, t.strict⟩
  | .ofOutstanding t => t

end VoteStandard
end GovLean
