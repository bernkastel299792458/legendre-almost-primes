import LegendreP2.Proofs.G25.PeriodicWheel

/-! S9 §5, S8 FINITE8. A trapezoid is the average of shifts of length
(1-δ)2n. In each shift use the very same wheel and integer block width.
This allows the frozen LP and periodic caps to be used at the shorter width. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset MeasureTheory
noncomputable section

private def hit (x A : ℝ) (m : ℕ) : ℝ → ℝ :=
  (Set.Ico ((m:ℝ)-x-A) ((m:ℝ)-x)).indicator fun _ => 1

private theorem hit_int (x A T : ℝ) (m : ℕ) :
    IntervalIntegrable (hit x A m) volume 0 T := by
  apply intervalIntegrable_iff.mpr
  have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 T := intervalIntegrable_const
  exact hc.def'.integrable.indicator measurableSet_Ico

private theorem weight_average {n m : ℕ} {δ : ℝ} (hn : 0 < n) (hd : 0 < δ)
    (hm : m ∈ squareWindow n) :
    windowWeight n δ m = (∫ s in (0:ℝ)..δ*(2*n),
      hit ((n:ℝ)^2) ((1-δ)*(2*n)) m s) / (δ*(2*n)) := by
  have hT : 0 ≤ δ*(2*(n:ℝ)) := by positivity
  rw [intervalIntegral.integral_of_le hT, ← integral_Ico_eq_integral_Ioc]
  simp only [hit, setIntegral_indicator measurableSet_Ico, Set.Ico_inter_Ico,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico,
    windowWeight, ite_eq_left hm, ite_eq_right hd.ne']
  simpa only [zero_div, max_comm (0:ℝ)] using
    (max_div_div_right hT 0 (min (δ*(2*n)) ((m:ℝ)-(n:ℝ)^2) -
      max 0 ((m:ℝ)-(n:ℝ)^2-(1-δ)*(2*n))))

theorem shiftedCoprimeCount_le (S : Finset ℕ) (q M B : ℕ) (u A : ℝ)
    (hu : 0 ≤ u) (hq : 0 < q) (hlen : A ≤ (B:ℝ)*q)
    (hcop : ∀ v ∈ S, v.Coprime M) :
    ((S.filter fun v : ℕ => u < (v:ℝ)*q ∧ (v:ℝ)*q ≤ u+A).card) ≤
        wheelCount M (⌊u/q⌋₊ + 1) B := by
  classical
  let top := ⌊u/q⌋₊
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hu' : 0 ≤ u/(q:ℝ) := div_nonneg hu hq'.le
  have location (v : ℕ) (hv : u < (v:ℝ)*q ∧ (v:ℝ)*q ≤ u+A) :
      top < v ∧ v ≤ top+B := by
    refine ⟨(Nat.floor_lt hu').mpr ((div_lt_iff₀ hq').mpr hv.1), ?_⟩
    rw [show top+B = ⌊u/q + (B:ℝ)⌋₊ from (Nat.floor_add_natCast hu' _).symm]
    apply Nat.le_floor
    rw [← sub_le_iff_le_add, le_div_iff₀ hq']
    linarith only [hv.2, hlen]
  apply card_le_card_of_injOn (fun v => v-(top+1))
  · intro v hv
    obtain ⟨hS, h⟩ := mem_filter.mp hv
    obtain ⟨hl, hr⟩ := location v h
    refine mem_filter.mpr ⟨mem_range.mpr (show v-(top+1) < B by omega),?_⟩
    change (top+1+(v-(top+1))).Coprime M
    simpa only [Nat.add_sub_of_le (show top+1 ≤ v from hl)] using hcop v hS
  · intro v hv w hw he
    have hv' := (location v (mem_filter.mp hv).2).1
    have hw' := (location w (mem_filter.mp hw).2).1
    change v-(top+1) = w-(top+1) at he
    omega

/-- A uniform integer cap may come from any proved wheel table. The single
width condition measures a translate of the smoothed window. -/
theorem quotientMass_le_shifted_wheel (r : BandRow) (n q M B N : ℕ) (z : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hM : 0 < M) (hd : 0 < (r.delta:ℝ))
    (hlen : (1-(r.delta:ℝ))*(2*n) ≤ (B:ℝ)*q)
    (hcut : ∀ p ∈ M.primeFactors, (p:ℝ) < z)
    (cap : ∀ s, wheelCount M s B ≤ N) :
    quotientMass r n q (fun v => siftIndicator v z) ≤ (N:ℝ) := by
  classical
  let x := (n:ℝ)^2
  let A := (1-(r.delta:ℝ))*(2*n)
  let T := (r.delta:ℝ)*(2*n)
  have hT : 0 < T := by dsimp [T]; positivity
  let S := (quotientWindow n q).filter (fun v : ℕ => ∀ p : ℕ, p ∈ v.primeFactors → z ≤ (p:ℝ))
  have hcop (v : ℕ) (hv : v ∈ S) : v.Coprime M := by
    obtain ⟨hw,hr⟩ := mem_filter.mp hv
    have hvpos : 0 < v := (Nat.zero_le _).trans_lt (mem_Ioc.mp hw).1
    by_contra hno
    obtain ⟨p,hp,hpv,hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hno
    exact (hcut p (hp.mem_primeFactors hpM hM.ne')).not_ge
      (hr p (hp.mem_primeFactors hpv hvpos.ne'))
  have hwin (v : ℕ) (hv : v ∈ S) : v*q ∈ squareWindow n := by
    exact (quotient_mem_iff n q v hq).mp (mem_filter.mp hv).1
  have shift (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      ∑ v ∈ S, hit x A (v*q) s ≤ (N:ℝ) := by
    have he (v : ℕ) : hit x A (v*q) s =
        if x+s < (v:ℝ)*q ∧ (v:ℝ)*q ≤ x+s+A then 1 else 0 := by
      simp only [hit, Set.indicator_apply, Set.mem_Ico, Nat.cast_mul]
      congr 1
      apply propext
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [he, ← Finset.natCast_card_filter]
    apply Nat.cast_le.mpr
    exact (shiftedCoprimeCount_le S q M B (x+s) A (add_nonneg (sq_nonneg _) hs.1)
      hq hlen hcop).trans (cap _)
  have hiS : IntervalIntegrable (fun s => ∑ v ∈ S, hit x A (v*q) s) volume 0 T :=
    intervalIntegrable_iff.mpr
      (integrable_finsetSum S fun v _ => (hit_int x A T (v*q)).def')
  calc
    _ = ∑ v ∈ S, windowWeight n r.delta (v*q) := by
      simp [quotientMass, siftIndicator, S, Finset.sum_filter, mul_ite]
    _ = (∫ s in (0:ℝ)..T, ∑ v ∈ S, hit x A (v*q) s) / T := by
      rw [intervalIntegral.integral_finsetSum (fun v _ => hit_int x A T (v*q)),
        Finset.sum_div]
      exact sum_congr rfl (fun v hv => weight_average hn hd (hwin v hv))
    _ ≤ _ := by
      apply (div_le_iff₀ hT).mpr
      have h := intervalIntegral.integral_mono_on hT.le hiS
        (g := fun _ => (N:ℝ)) intervalIntegrable_const shift
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T] using h

theorem quotientMass_le_shifted_cap (wheel : type_of% wheelCap_sound)
    (r : BandRow) (n q M B : ℕ) (z : ℝ) (hn : 0 < n) (hq : 0 < q)
    (hM : 0 < M) (hd : 0 < (r.delta:ℝ)) (hlen : (1-(r.delta:ℝ))*(2*n) ≤ (B:ℝ)*q)
    (hcut : ∀ p ∈ M.primeFactors, (p:ℝ) < z) :
    quotientMass r n q (fun v => siftIndicator v z) ≤ (wheelCap M B : ℝ) := by
  apply quotientMass_le_shifted_wheel r n q M B _ z hn hq hM hd hlen hcut
  intro s
  have hs (i : ℕ) : s+i = i+s := Nat.add_comm _ _
  simpa only [wheelCount, hs] using wheel M B s hM

theorem quotientMass_le_shifted_lp (mask : type_of% wheelMask_bound) (lp : type_of% wheelLP_bound)
    (r : BandRow) (n q : ℕ) (z : ℝ) (w : WheelLP)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ))
    (primal : w.primalOK = true) (bounds : w.boundsOK = true)
    (hlen : (1-(r.delta:ℝ))*(2*n) ≤ (w.width:ℝ)*q)
    (hcut : ∀ p ∈ (w.W * ∏ t ∈ w.extra, t).primeFactors, (p:ℝ) < z) :
    quotientMass r n q (fun v => siftIndicator v z) ≤ (⌊w.cap⌋₊ : ℝ) := by
  have h := primal
  simp only [WheelLP.primalOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hM : 0 < w.W * ∏ t ∈ w.extra, t :=
    Nat.mul_pos h.1.1.1 (Finset.prod_pos (fun t ht => (h.1.1.2 t ht).1.pos))
  exact quotientMass_le_shifted_wheel r n q _ w.width _ z hn hq hM hd hlen hcut
    (lp mask w primal bounds)

end
end LegendreP2.Proofs.G25
