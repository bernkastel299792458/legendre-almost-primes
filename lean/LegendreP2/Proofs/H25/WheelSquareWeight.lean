import LegendreP2.Proofs.H25.WheelSquareMerged
import LegendreP2.Proofs.H25.WheelSquareScaled

/-! S9 §5. Check actual signed Selberg coefficients using the common Euler
denominator and only the R/i multiples of each divisor i. -/
namespace LegendreP2.Proofs.H25
open Finset ArithmeticFunction

private theorem moebius_pair {i j : ℕ} (hd : i ∣ j) (hs : Squarefree j) :
    moebius (j/i)*moebius j = moebius i := by
  have he : j/i*i=j := Nat.div_mul_cancel hd
  have hs' : Squarefree (j/i*i) := he.symm ▸ hs
  have hp := isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs')
  rw [he] at hp
  rw [hp,← mul_assoc,← sq,moebius_sq_eq_one_of_squarefree hs'.of_mul_left,one_mul]

def weightAt (d : SquareData) (v : Array ℕ) (a : Array ℤ) (i : ℕ) : Bool :=
  decide (i < d.R → weightValue a i = moebius i*i*intPrimeMass d.R v i)

theorem integerWeight_of_scaled (d : SquareData) (D T : ℕ) (v : Array ℕ) (a : Array ℤ)
    (phi : scaledPhiCheck d D v = true) (hT : 0 < T) (sumWeights : intPrimeMass d.R v 1 = T)
    (weights : ∀ i < d.R, weightAt d v a i = true) :
    integerWeightCheck d.R d.C T a = true := by
  let S := squareSupport d.R d.C
  have hD : (D:ℚ) ≠ 0 := by
    simp only [scaledPhiCheck,decide_eq_true_eq] at phi
    exact_mod_cast phi.1.ne'
  have ht : (T:ℚ) ≠ 0 := by exact_mod_cast hT.ne'
  have G : (T:ℚ)/D = ∑ j ∈ S, squareInvPhi j := by
    simpa only [sumWeights,one_dvd,filter_true] using scaledMass_eq d D v phi 1
  simp only [integerWeightCheck,decide_eq_true_eq]
  refine ⟨hT,?_⟩
  intro i hi
  have ir := mem_range.mp (mem_filter.mp hi).1
  have hw := of_decide_eq_true (weights i ir) ir
  have wq := congrArg (fun x : ℤ => (x : ℚ)) hw
  simp only [Int.cast_mul,Int.cast_natCast] at wq
  rw [wq]
  have num : (∑ j ∈ S.filter (i ∣ ·),
      (moebius (j/i):ℚ)*(moebius j:ℚ)*squareInvPhi j) =
      (moebius i:ℚ)*((intPrimeMass d.R v i:ℚ)/D) := by
    rw [scaledMass_eq d D v phi i,mul_sum]
    apply sum_congr rfl
    intro j hj
    have h := moebius_pair (mem_filter.mp hj).2 (mem_filter.mp (mem_filter.mp hj).1).2.2.1
    rw [← Int.cast_mul, h]
  change _ = (T:ℚ)*i*(∑ j ∈ S.filter (i ∣ ·), _)/(∑ j ∈ S, squareInvPhi j)
  rw [num,← G]
  field_simp
  <;> ring

end LegendreP2.Proofs.H25