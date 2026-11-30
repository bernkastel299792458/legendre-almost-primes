import LegendreP2.Skeleton.SieveWeight
import LegendreP2.Greaves.Defs
import LegendreP2.Greaves.FactorMass

/-! S1 WEIGHTS §3, the logarithmic degree argument for W1. When all the
single marks contribute and no marked prime square divides the integer,
the linear upper bound on the row weight suffices to pay the root. -/

namespace LegendreP2.Proofs.G06
open Skeleton Finset
open LegendreP2.Greaves (Rough factor_mass)

private theorem mass_le_singles (k : Greaves) (hk : k.Valid) {m : ℕ} (hm : 0 < m)
    (hs : Rough m k.z) (hb : ¬ ∃ p ∈ primeBand m k.z k.y, p ^ 2 ∣ m) :
    (ArithmeticFunction.cardFactors m : ℝ) * k.U - Real.log m / Real.log k.D ≤
      ∑ p ∈ primeBand m k.z k.y, (k.W - k.w p) := by
  classical
  rw [← factor_mass m k.D k.U, primeBand, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  have hz := hs p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  by_cases hy : (p : ℝ) < k.y
  · rw [if_pos (show k.z ≤ (p : ℝ) ∧ (p : ℝ) < k.y from ⟨hz, hy⟩)]
    have hpow : ¬ p ^ 2 ∣ m := fun hd => hb ⟨p, Finset.mem_filter.mpr ⟨hp, hz, hy⟩, hd⟩
    have hfac := mt (hpp.pow_dvd_iff_le_factorization hm.ne').mpr hpow
    have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hone : m.factorization p = 1 := by omega
    rw [hone, Nat.cast_one, one_mul]
    have hw : k.w p ≤ Real.log p / Real.log k.D - k.V :=
      (min_le_right _ _).trans (min_le_left _ _)
    unfold Greaves.W
    linarith only [hw]
  · rw [if_neg (fun h' => hy h'.2)]
    have hu : k.U ≤ Real.logb k.D p :=
      (Real.le_logb_iff_rpow_le hk.base (by exact_mod_cast hpp.pos)).mpr (le_of_not_gt hy)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu)

/-- If every single mark contributes, the log mass of at least three prime
factors, counted with multiplicity, pays the full root weight. -/
theorem mass_debits (k : Greaves) (hk : k.Valid) {m : ℕ} (hm : 0 < m)
    (hdeg : (m : ℝ) < k.D ^ k.g) (hs : Rough m k.z)
    (hn : ¬ ArithmeticFunction.cardFactors m ≤ 2)
    (hb : ¬ ∃ p ∈ primeBand m k.z k.y, p ^ 2 ∣ m)
    (hall : ∀ q ∈ primeBand m k.z k.y, Rough (m / q) (k.cut q))
    (hcharge : ∀ q ∈ primeBand m k.z k.y, Rough (m / q) (k.cut q) →
      k.W - k.w q ≤ markCharge k q (m / q)) :
    k.W ≤ ∑ q ∈ primeBand m k.z k.y, markCharge k q (m / q) := by
  have hmass := (mass_le_singles k hk hm hs hb).trans <|
    Finset.sum_le_sum fun q hq => hcharge q hq (hall q hq)
  have he : Real.log m / Real.log k.D < k.g :=
    (Real.logb_lt_iff_lt_rpow hk.base (by exact_mod_cast hm)).mpr hdeg
  have homega : (3 : ℝ) ≤ ArithmeticFunction.cardFactors m := by
    exact_mod_cast (show 3 ≤ ArithmeticFunction.cardFactors m by omega)
  have hu : 0 ≤ k.U := hk.vpos.le.trans hk.ordered.le
  have hthree := mul_le_mul_of_nonneg_right homega hu
  unfold Greaves.W
  linarith only [hthree, hmass, he, hk.degree]

end LegendreP2.Proofs.G06
