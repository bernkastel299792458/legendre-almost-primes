import LegendreP2.Proofs.G28.Spectrum
namespace PrimeAlternative.SmoothSquares.Flexible
open LegendreP2.Skeleton Finset

private theorem mass {r : BandRow} (ha : r.Admissible) {n : ℕ} (hc : r.Contains (logX n)) :
    0 ≤ r.unitMass n := by
  have tp : 0<(r.tau:ℝ) := Rat.cast_pos.mpr ha.2.1
  have lp : 0<logX n := (Rat.cast_pos.mpr ha.1).trans_le hc.1
  have dh : (r.delta:ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr ha.2.2.2.2.1
  exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_pos tp lp).le

theorem square_share {r : BandRow} (ha : r.Admissible) {b : OuterBlock} {rad cut share : ℚ}
    (s0 : 0 ≤ share) (s1 : share ≤ 1) (b0 : 0 ≤ b.oscillation)
    (full : OnRow r fun n => (OuterKernel.square rad cut 1).paysOscillation r n b) :
    OnRow r fun n => (OuterKernel.square rad cut share).paysOscillation r n b := by
  intro n hn hc
  have h:=full n hn hc
  have unit := mass ha hc
  have rem (q : ℕ) :
      (OuterKernel.square rad cut share).remainderAt r n q =
        (share:ℝ)*(OuterKernel.square rad cut 1).remainderAt r n q := by
    simp only [OuterKernel.remainderAt,Rat.cast_one,mul_one]
    ring
  unfold OuterKernel.paysOscillation at h ⊢
  simp_rw [rem]
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Rat.cast_nonneg.mpr s0)).trans
    (mul_le_of_le_one_left (mul_nonneg unit (Rat.cast_nonneg.mpr b0)) (by exact_mod_cast s1))

theorem raise {r : BandRow} (ha : r.Admissible) {b : OuterBlock} {m : OuterKernel} {x y : ℚ}
    (order : x≤y) (h : OnRow r fun n=>m.paysOscillation r n {b with oscillation:=x}) :
    OnRow r fun n=>m.paysOscillation r n {b with oscillation:=y} := by
  intro n hn hc
  exact (h n hn hc).trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr order) (mass ha hc))

#print axioms square_share
#print axioms raise
end PrimeAlternative.SmoothSquares.Flexible
