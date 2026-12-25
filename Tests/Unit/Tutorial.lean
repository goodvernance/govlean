import GovLean.Core.Source

/-!
# Using `Source` for other rules than Delaware's

A made-up association: a national act, the articles, then the house rules. None of this depends on Delaware. To add a
real country or another kind of document, write three things: the questions, what each text answers, and their order.
-/

namespace GovLean.Tests.Tutorial

/-- 1. The questions. Each has a yes-or-no answer. -/
inductive Question where
  /-- Does this vote exclude a member? -/
  | excluded (yes no : Nat)
  | mayVoteByProxy
  | feesDueInJanuary
deriving DecidableEq, Repr

/-- 2. What each text answers; `none` when it is silent. The act asks for more than half of the votes, at least. -/
def act : Source Question where
  name := "act"
  says
    | .excluded y n => if y ≤ n then some false else none
    | _ => none

def articles : Source Question where
  name := "articles"
  says
    | .excluded y n => some (decide (3 * y ≥ 2 * (y + n)))
    | .mayVoteByProxy => some true
    | _ => none

def houseRules : Source Question where
  name := "house rules"
  says
    | .excluded y n => some (decide (y > n))
    | .mayVoteByProxy => none
    | .feesDueInJanuary => some true

/-- 3. The order, highest first. -/
def texts : List (Source Question) := [act, articles, houseRules]

/-- Which answer counts? The articles ask for two thirds, so 6 votes against 4 are not enough, whatever the house rules say. -/
example : governs texts (.excluded 6 4) = some false := by decide
/-- Only the house rules speak of fees. -/
example : governs texts .feesDueInJanuary = some true := by decide

/-- Where do two texts contradict each other? The answer is a situation that anyone can check: 6 votes against 4. -/
example : clashes articles houseRules [.excluded 9 1, .excluded 6 4, .mayVoteByProxy] = [.excluded 6 4] := by decide
/-- The act and the articles do not clash on these: asking for more than the act is allowed. -/
example : clashes act articles [.excluded 5 5, .excluded 6 4, .excluded 9 1] = [] := by decide

/-- Beyond the situations tried, a proof covers them all, and finds what nobody thought to try. Lean refused the first
version of this one, which had no condition: if nobody votes, "at least two thirds" of nothing is reached. -/
example (q : Question) (someoneVotes : ∀ y n, q = .excluded y n → 0 < y + n) : ¬ Clash act articles q := by
  cases q <;> simp [Clash, act, articles] at *
  omega
example : Clash act articles (.excluded 0 0) := by decide

end GovLean.Tests.Tutorial
