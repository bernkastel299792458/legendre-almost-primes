import LegendreP2.Final.Vanlalngaia
import Lean.Util.CollectAxioms

open Lean Elab Command

example : LegendreP2.Vanlalngaia.Corollary20 → LegendreAlmostPrime :=
  LegendreP2.Vanlalngaia.main

#check LegendreP2.Vanlalngaia.main
#print axioms LegendreP2.Vanlalngaia.main

run_cmd do
  let target := ``LegendreP2.Vanlalngaia.main
  let axioms ← collectAxioms target
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  unless axioms.all permitted.contains && permitted.all axioms.contains do
    throwError m!"Unexpected axioms: {axioms}"
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[target]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      let add (c : Name) (acc : Array Name) := if seen.contains c then acc else acc.push c
      todo := ci.type.foldConsts todo add
      if let some value := ci.value? (allowOpaque := true) then todo := value.foldConsts todo add
    | none => pure ()
  for n in #[``LegendreInputs.Dusart56, ``LegendreP2.Dusart56] do
    if seen.contains n then throwError m!"Found the old premise in the proof: {n}"
  logInfo m!"Reachable declarations: {seen.size}. References to either Dusart56 definition: 0."
