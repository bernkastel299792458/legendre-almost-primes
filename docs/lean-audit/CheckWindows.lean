import LegendreP2
import Lean.Util.CollectAxioms

open LegendreP2

example : LegendreInputs.PrimeEstimates → ConsecutiveSquares.WindowUnion.Paid 161 184 :=
  LegendreP2.S8Progress.low161to184

example : LegendreInputs.PrimeEstimates → ConsecutiveSquares.WindowUnion.Paid 190 198 :=
  ClosedCusp.MiddleRecovery.paid190to198

example : LegendreInputs.PrimeEstimates → ConsecutiveSquares.WindowUnion.Paid 200 230 :=
  LegendreP2.S8Progress.paid200to230

example : LegendreInputs.PrimeEstimates → ConsecutiveSquares.WindowUnion.Paid 232 254 :=
  LegendreP2.S8Progress.paid232to254

example : LegendreInputs.PrimeEstimates → ConsecutiveSquares.WindowUnion.Paid 258 265 :=
  ClosedCusp.Hybrid258.Collected.interval

open Lean Elab Command in
run_cmd do
  for target in #[
      ``LegendreP2.S8Progress.low161to184,
      ``ClosedCusp.MiddleRecovery.paid190to198,
      ``LegendreP2.S8Progress.paid200to230,
      ``LegendreP2.S8Progress.paid232to254,
      ``ClosedCusp.Hybrid258.Collected.interval] do
    let env ← getEnv
    let axioms ← collectAxioms target
    let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.all permitted.contains && permitted.all axioms.contains do
      throwError m!"unexpected axiom list: {axioms}"
    let bad := #["new.", "schoenfeldrh", "primenumbertheoremand", "ternarygoldbach", "mertenstail",
                 "primeinputsclosed", "rsbounds", "finite70", "primealternative.rh", "zeta_zeros", "grh",
                 "riemannhypothesis", "compactriemann"]
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[target]
    let mut hits : Array Name := #[]
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let s := n.toString.toLower
      if bad.any (fun b => (s.splitOn b).length > 1) || (s.splitOn ".").contains "rh" then
        hits := hits.push n
      match env.find? n with
      | some ci =>
        let f := fun (c : Name) (acc : Array Name) => if seen.contains c then acc else acc.push c
        todo := ci.type.foldConsts todo f
        if let some v := ci.value? (allowOpaque := true) then todo := v.foldConsts todo f
      | none => pure ()
    unless hits.isEmpty do throwError m!"unexpected constants in the proof closure: {hits.toList.take 20}"
    logInfo m!"{target}: closure constants: {seen.size}; forbidden hits: {hits.size} {hits.toList.take 20}"
