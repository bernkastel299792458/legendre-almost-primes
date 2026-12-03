import LegendreP2.Proofs.H28.FreqGE58Data
import Mathlib.Data.Fin.VecNotation

namespace LegendreP2.Proofs.H28

/-! Upper bounds for the common quadratic spatial charge in 55/G. -/
def gePolynomialBound0 : Fin 3 → ℚ := ![(1309/10000000),(154743/5000000),(284251/2000000)]
def gePolynomialBound1 : Fin 3 → ℚ := ![(1309/10000000),(154743/5000000),(284251/2000000)]
def gePolynomialBound2 : Fin 3 → ℚ := ![(1/10000000),(19/10000000),(28473/2500000)]
def gePolynomialBound3 : Fin 3 → ℚ := ![(2362/78125),(16079/16000),(803471/1250000)]
def gePolynomialBound : Fin 4 → Fin 3 → ℚ :=
  ![gePolynomialBound0,gePolynomialBound1,gePolynomialBound2,gePolynomialBound3]

end LegendreP2.Proofs.H28
