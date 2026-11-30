import LegendreP2.Proofs.G25.Quotient
import LegendreP2.Skeleton.Wheel

/-! S9 §5; S8 FINITE8. Majorize the unsmoothed quotient support by a block
of B consecutive natural numbers. The start is the first integer strictly
above n²/q. Both the periodic maximum and the LP can price the same block. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private theorem trapezoid_le_one (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 ≤ δ) :
    windowWeight n δ m ≤ 1 := by
  unfold windowWeight
  split
  · split
    · exact le_rfl
    · rename_i h
      have : 0 < δ := lt_of_le_of_ne hd (Ne.symm h)
      apply max_le zero_le_one
      apply (div_le_one (by positivity)).mpr
      exact (sub_le_self _ (le_max_left ..)).trans (min_le_left ..)
  · norm_num

theorem quotientMass_le_wheelCount (r : BandRow) (n q M B : ℕ) (z : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hM : 0 < M) (hd : 0 ≤ r.delta)
    (hlen : 2*n ≤ B*q) (hcut : ∀ p ∈ M.primeFactors, (p:ℝ) < z) :
    quotientMass r n q (fun v => siftIndicator v z) ≤
      (wheelCount M (n^2/q+1) B : ℝ) := by
  classical
  let s := n^2/q+1
  have width : (n^2+2*n)/q ≤ n^2/q + B := by
    calc
      _ ≤ (n^2+B*q)/q := Nat.div_le_div_right (Nat.add_le_add_left hlen _)
      _ = _ := Nat.add_mul_div_right _ _ hq
  have positions : ((quotientWindow n q).filter (fun v => v.Coprime M)).card ≤
      wheelCount M s B := by
    apply card_le_card_of_injOn (fun v => v-s)
    · intro v hv
      obtain ⟨hwin,hcop⟩ := mem_filter.mp hv
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hwin
      have hsv : s ≤ v := hl
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [s]; omega),?_⟩
      simpa only [Nat.add_sub_of_le hsv] using hcop
    · intro v hv w hw he
      obtain ⟨hv',_⟩ := mem_Ioc.mp (mem_filter.mp hv).1
      obtain ⟨hw',_⟩ := mem_Ioc.mp (mem_filter.mp hw).1
      change v-s = w-s at he
      dsimp [s] at he
      omega
  apply le_trans _ ((Nat.cast_le (α := ℝ)).mpr positions)
  rw [Finset.natCast_card_filter]
  apply sum_le_sum
  intro v hv
  have hvpos : 0 < v := (Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1
  by_cases rough : ∀ p ∈ v.primeFactors, z ≤ (p:ℝ)
  · have hcop : v.Coprime M := by
      by_contra hno
      obtain ⟨p,hp,hpv,hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hno
      exact (hcut p (hp.mem_primeFactors hpM hM.ne')).not_ge
        (rough p (hp.mem_primeFactors hpv hvpos.ne'))
    simp only [siftIndicator, ite_eq_left rough, ite_eq_left hcop, mul_one]
    exact trapezoid_le_one n (v*q) r.delta hn (Rat.cast_nonneg.mpr hd)
  · simp only [siftIndicator, ite_eq_right rough, mul_zero]
    split <;> norm_num

theorem quotientMass_le_wheelCap (wheel : type_of% wheelCap_sound)
    (r : BandRow) (n q M B : ℕ) (z : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hM : 0 < M) (hd : 0 ≤ r.delta)
    (hlen : 2*n ≤ B*q) (hcut : ∀ p ∈ M.primeFactors, (p:ℝ) < z) :
    quotientMass r n q (fun v => siftIndicator v z) ≤ (wheelCap M B : ℝ) := by
  apply (quotientMass_le_wheelCount r n q M B z hn hq hM hd hlen hcut).trans
  apply Nat.cast_le.mpr
  have hstart (i : ℕ) : n^2/q+1+i = i+(n^2/q+1) := Nat.add_comm _ _
  simpa only [wheelCount, hstart] using wheel M B (n^2/q+1) hM

theorem quotientMass_le_wheelLP (mask : type_of% wheelMask_bound) (lp : type_of% wheelLP_bound)
    (r : BandRow) (n q : ℕ) (z : ℝ) (w : WheelLP)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 ≤ r.delta)
    (primal : w.primalOK = true) (bounds : w.boundsOK = true)
    (hlen : 2*n ≤ w.width*q)
    (hcut : ∀ p ∈ (w.W * ∏ t ∈ w.extra, t).primeFactors, (p:ℝ) < z) :
    quotientMass r n q (fun v => siftIndicator v z) ≤ (⌊w.cap⌋₊ : ℝ) := by
  have h := primal
  simp only [WheelLP.primalOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hMod : 0 < w.W * ∏ t ∈ w.extra, t :=
    Nat.mul_pos h.1.1.1 (Finset.prod_pos (fun t ht => (h.1.1.2 t ht).1.pos))
  exact (quotientMass_le_wheelCount r n q _ _ z hn hq hMod hd hlen hcut).trans
    (Nat.cast_le.mpr (lp mask w primal bounds (n^2/q+1)))

end
end LegendreP2.Proofs.G25
