import GovLean
import GovLean.Checks
import Tests.Unit
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! `lake env lean scripts/Axioms.lean` fails if any declaration rests on `sorry`, on compiled
evaluation (`native_decide`), or on an axiom beyond Lean's standard three. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut thms := 0
  for (c, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? c then
      if [`GovLean, `Tests].contains env.header.moduleNames[i.toNat]!.getRoot then
        n := n + 1
        if info matches .thmInfo _ && !c.isInternalDetail then thms := thms + 1
        for a in (← liftCoreM (collectAxioms c)) do
          unless allowed.contains a do throwError "{c} depends on {a}"
  logInfo m!"{n} declarations ({thms} named theorems), standard axioms only"
