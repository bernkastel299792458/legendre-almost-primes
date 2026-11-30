import LegendreP2.Interval.Bench
import LegendreP2.Interval.BenchExp
import Lean.Elab.Term

/-! # Time kernel reduction of the certificate booleans (blueprint §5)

The command elaborates a closed Boolean before starting the monotonic clock.
It times the standard kernel reducing that Boolean to a constructor. The
mathematical theorems on the same data are in Bench and BenchExp.
-/

namespace LegendreP2.Interval.KernelBench

open Lean Elab Command

set_option Elab.async false

elab "#time_kernel_bool " label:str " => " t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (some (mkConst ``Bool))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then
    throwErrorAt t "expected a closed Boolean"
  let env ← getEnv
  let start ← IO.monoNanosNow
  match Kernel.whnf env {} e with
  | .error _ => throwErrorAt t "kernel reduction failed"
  | .ok value =>
    unless value.isConstOf ``Bool.true do
      throwErrorAt t "kernel reduction returned {value}"
    let elapsed := (← IO.monoNanosNow) - start
    logInfo m!"{label.getString}: kernel_ns={elapsed}, kernel_ms={elapsed.toFloat / 1000000}"

#time_kernel_bool "log1290" =>
  Expr.checkLT 20 4 (fun _ => Box.point 0) (.mul (.log (.lit 1290)) (.lit (3/25))) (.lit 155)

#time_kernel_bool "rationalPower" =>
  Expr.checkLT 30 12 (fun _ => Box.point 0) (.pow (.lit 2) (.lit (3/2))) (.lit 3)

#time_kernel_bool "logExp100" =>
  Expr.checkCell 352 112 (fun _ => Box.point 0) (.add (.log (.lit 2)) (.exp (.lit (-1))))
    ((Bench.cellNumerator : ℚ) / 10 ^ 100) (((Bench.cellNumerator : ℚ) + 1) / 10 ^ 100)

#time_kernel_bool "exp_neg_three_halves_100" =>
  let J := expPoint 74 (-3 / 2)
  decide ((expNegNumerator : ℚ) / 10 ^ 100 < J.lo ∧ J.hi < ((expNegNumerator : ℚ) + 1) / 10 ^ 100)

end LegendreP2.Interval.KernelBench
