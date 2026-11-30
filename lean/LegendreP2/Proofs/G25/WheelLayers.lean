import LegendreP2.Proofs.G25.SmoothedWheel

/-! S8 smooth_general.local_wheel, S9 §5. Integrate integer wheel bounds
over the level sets of the trapezoid. The permissible width at level t is
(1−2δt)2n/q, and all phases of that width must share the stated cap. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset MeasureTheory
noncomputable section

private def level (w : ℝ) : ℝ → ℝ := (Set.Ico 0 w).indicator fun _ => 1

private lemma level_int (w : ℝ) : IntervalIntegrable (level w) volume 0 1 := by
  apply intervalIntegrable_iff.mpr
  have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  exact hc.def'.integrable.indicator measurableSet_Ico

private lemma level_area {w : ℝ} (hl : 0 ≤ w) (hr : w ≤ 1) :
    (∫ t in (0:ℝ)..1, level w t) = w := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  simp [level, setIntegral_indicator measurableSet_Ico, Set.Ico_inter_Ico,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ico, min_eq_right hr, max_eq_left hl]

private lemma weight_level {r : BandRow} {n m : ℕ} {t : ℝ} (hn : 0 < n)
    (hd : 0 < (r.delta:ℝ)) (ht : 0 ≤ t) (hw : t < windowWeight n r.delta m) :
    (n:ℝ)^2 + (r.delta:ℝ)*(2*n)*t < m ∧
      (m:ℝ) ≤ (n:ℝ)^2 + 2*n - (r.delta:ℝ)*(2*n)*t := by
  let x := (n:ℝ)^2
  let h := 2*(n:ℝ)
  let T := (r.delta:ℝ)*h
  let A := (1-(r.delta:ℝ))*h
  have hT : 0 < T := by dsimp [T,h]; positivity
  have hsum : A+T = h := by dsimp [A,T]; ring
  by_cases hm : m ∈ squareWindow n
  · simp only [windowWeight, if_pos hm, if_neg hd.ne'] at hw
    change t < max 0 ((min T ((m:ℝ)-x) - max 0 ((m:ℝ)-x-A))/T) at hw
    obtain htneg | hv := lt_max_iff.mp hw
    · exact (ht.not_gt htneg).elim
    have hp := (lt_div_iff₀ hT).mp hv
    change x + T*t < (m:ℝ) ∧ (m:ℝ) ≤ x + h - T*t
    constructor <;> linarith only [hp, min_le_left T ((m:ℝ)-x), min_le_right T ((m:ℝ)-x),
      le_max_left 0 ((m:ℝ)-x-A), le_max_right 0 ((m:ℝ)-x-A), hsum]
  · simp only [windowWeight, if_neg hm] at hw
    exact (ht.not_gt hw).elim

/-- Integrating an actual all-shift cap covers the variable-width branch
of the external wheel ledger. The step majorant F may vary with t. -/
theorem quotientMass_le_wheel_layers (r : BandRow) (n q M : ℕ) (z : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hM : 0 < M) (hd : 0 < (r.delta:ℝ))
    (hcut : ∀ p ∈ M.primeFactors, (p:ℝ) < z)
    (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 1)
    (cap : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ B N : ℕ,
      (1-2*(r.delta:ℝ)*t)*(2*n) ≤ (B:ℝ)*q ∧
      (∀ s, wheelCount M s B ≤ N) ∧ (N:ℝ) ≤ F t) :
    quotientMass r n q (fun v => siftIndicator v z) ≤ ∫ t in (0:ℝ)..1, F t := by
  classical
  let x := (n:ℝ)^2
  let h := 2*(n:ℝ)
  let T := (r.delta:ℝ)*h
  have hT : 0 ≤ T := by dsimp [T,h]; positivity
  let S := (quotientWindow n q).filter (fun v : ℕ => ∀ p : ℕ, p ∈ v.primeFactors → z ≤ (p:ℝ))
  let w (v : ℕ) := windowWeight n r.delta (v*q)
  have hcop (v : ℕ) (hv : v ∈ S) : v.Coprime M := by
    obtain ⟨hw,hr⟩ := mem_filter.mp hv
    have hvpos : 0 < v := (Nat.zero_le _).trans_lt (mem_Ioc.mp hw).1
    by_contra hno
    obtain ⟨p,hp,hpv,hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hno
    exact (hcut p (hp.mem_primeFactors hpM hM.ne')).not_ge (hr p (hp.mem_primeFactors hpv hvpos.ne'))
  have hbound (v : ℕ) : w v ≤ 1 := by
    dsimp only [w,windowWeight]
    split_ifs with hwin hzero
    · exact le_rfl
    · apply max_le zero_le_one
      apply (div_le_one (by positivity)).mpr
      exact (sub_le_self _ (le_max_left ..)).trans (min_le_left ..)
    · norm_num
  have each (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∑ v ∈ S, level (w v) t ≤ F t := by
    obtain ⟨B,N,hlen,hnumb,hnum⟩ := cap t ht
    let u := x + T*t
    let A := h - 2*T*t
    have hA : A ≤ (B:ℝ)*q := by dsimp [A,T,h]; linarith only [hlen]
    have subset : S.filter (fun v : ℕ => t < w v) ⊆
        S.filter (fun v : ℕ => u < (v:ℝ)*q ∧ (v:ℝ)*q ≤ u+A) := by
      intro v hv
      obtain ⟨hS,hlt⟩ := mem_filter.mp hv
      obtain ⟨hl,hr⟩ := weight_level hn hd ht.1 hlt
      simp only [Nat.cast_mul] at hl hr
      refine mem_filter.mpr ⟨hS,hl,?_⟩
      change (v:ℝ)*q ≤ x+T*t+(h-2*T*t)
      change (v:ℝ)*q ≤ x+h-T*t at hr
      linarith
    have hu : 0 ≤ u := add_nonneg (sq_nonneg _) (mul_nonneg hT ht.1)
    have hh := (card_le_card subset).trans ((shiftedCoprimeCount_le S q M B u A hu hq hA hcop).trans (hnumb _))
    have hlev (v : ℕ) : level (w v) t = if t < w v then 1 else 0 := by
      simp only [level, Set.indicator_apply, Set.mem_Ico, ht.1, true_and]
    simp only [hlev, ← Finset.natCast_card_filter]
    exact (Nat.cast_le.mpr hh).trans hnum
  have hiS : IntervalIntegrable (fun t => ∑ v ∈ S, level (w v) t) volume 0 1 :=
    intervalIntegrable_iff.mpr
      (integrable_finsetSum S fun v _ => (level_int (w v)).def')
  calc
    _ = ∑ v ∈ S, w v := by simp [quotientMass,siftIndicator,S,w,sum_filter,mul_ite]
    _ = ∫ t in (0:ℝ)..1, ∑ v ∈ S, level (w v) t := by
      rw [intervalIntegral.integral_finsetSum (fun v _ => level_int (w v))]
      exact sum_congr rfl fun v _ => (level_area (weight_nonneg ..) (hbound v)).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one hiS hF each

end
end LegendreP2.Proofs.G25
