import LegendreP2.Skeleton.BandsTasks

namespace ClosedCusp.ExplicitKnots
open LegendreP2.Skeleton

def endpoint (lo tau e err : ℚ) : Bool :=
  let t := lo*tau*e
  let c : ℚ := if 23 ≤ t then 21/100 else if 11 ≤ t then 1 else 5/2
  decide (0 < e ∧ 7 ≤ t ∧ c ≤ err*t^3)

def step (lo tau : ℚ) (terms : ℕ) (s : AbelStep) : Bool :=
  endpoint lo tau s.lo s.errLo &&
    decide (0 < s.lo ∧ s.lo < s.hi ∧ 0 ≤ s.logUpper ∧ s.hi ≤ s.lo * expLowerSum s.logUpper terms)

structure Knot where
  lo : ℚ
  hi : ℚ
  err : ℚ
  logUpper : ℚ

def knot (s : AbelStep) : Knot := ⟨s.lo,s.hi,s.errLo,s.logUpper⟩

def valid (lo tau : ℚ) (terms : ℕ) (s : Knot) : Bool :=
  endpoint lo tau s.lo s.err &&
    decide (0 < s.lo ∧ s.lo < s.hi ∧ 0 ≤ s.logUpper ∧ s.hi ≤ s.lo * expLowerSum s.logUpper terms)

/-- Check each knot with the literal endpoints and log order of the registered row. -/
theorem checked (p : OuterPlan) (r : BandRow) (lo tau u last : ℚ) (terms : ℕ)
    (rowLo : r.lo = lo) (rowTau : r.tau = tau) (rowU : r.U = u)
    (lastEq : p.lastError = last) (order : p.logOrder = terms)
    (ending : endpoint lo tau u last = true)
    (inside : (p.receipt.blocks.flatMap OuterBlock.steps).all (step lo tau terms) = true) :
    p.knotCheck r = true := by
  change (endpoint r.lo r.tau r.U p.lastError &&
    (p.receipt.blocks.flatMap OuterBlock.steps).all (step r.lo r.tau p.logOrder)) = true
  rw [rowLo,rowTau,rowU,lastEq,order,ending,inside] <;> rfl

#print axioms checked

/-- Heights and oscillations do not occur in the original knot test. A physical mesh can be reused after repricing. -/
theorem ofMesh (p : OuterPlan) (r : BandRow) (lo tau u last : ℚ) (terms : ℕ) (mesh : List Knot)
    (rowLo : r.lo = lo) (rowTau : r.tau = tau) (rowU : r.U = u)
    (lastEq : p.lastError = last) (order : p.logOrder = terms)
    (same : (p.receipt.blocks.flatMap OuterBlock.steps).map knot = mesh)
    (ending : endpoint lo tau u last = true) (inside : mesh.all (valid lo tau terms) = true) :
    p.knotCheck r = true := by
  apply checked p r lo tau u last terms rowLo rowTau rowU lastEq order ending
  rw [← same,List.all_map] at inside
  exact inside

#print axioms ofMesh
end ClosedCusp.ExplicitKnots
