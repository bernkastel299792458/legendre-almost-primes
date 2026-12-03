import LegendreP2.Proofs.H27a.RootBuckets
import LegendreP2.Proofs.H27a.RootSupport

/-! S8 SMOOTH_PROOF, half-logarithm recursion. The table contains
uniform upper bounds for the counting function divided by its argument.
Each finite recurrence is checked against the preceding coefficients. -/
noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset MeasureTheory

private theorem smallIntegral (z y : ℝ) (hy : 1 ≤ y) :
    ∫ t in (1:ℝ)..y, roughModuliCount z t / t ≤ y := by
  by_cases h : IntervalIntegrable (fun t => roughModuliCount z t / t) volume 1 y
  · have H := intervalIntegral.integral_mono_on hy h (g := fun _ => (1:ℝ))
      intervalIntegrable_const (fun t ht => (div_le_one (by linarith [ht.1])).mpr
        (smoothCount_le (by linarith [ht.1])))
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at H
    linarith
  · rw [intervalIntegral.integral_undef h]
    linarith

private theorem integralSplit {u c k : ℚ} {z y : ℝ} (hcount : CountAt z u c)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hk : 0 ≤ k) (hy : 0 < y)
    (hlog : ((u+k:ℚ):ℝ) ≤ Real.log y) {E : ℚ} (hE : Real.exp (-(k:ℝ)) ≤ (E:ℝ)) :
    ∫ t in (1:ℝ)..y, roughModuliCount z t/t ≤ ((c+E:ℚ):ℝ)*y := by
  let q := y*Real.exp (-(k:ℝ))
  have qp : 0 < q := mul_pos hy (Real.exp_pos _)
  have qlog : Real.log q = Real.log y-(k:ℝ) := by simp [q, Real.log_mul hy.ne',sub_eq_add_neg]
  have lim : (u:ℝ) ≤ Real.log q := by rw [qlog]; push_cast at hlog; linarith
  have q1 := (Real.log_nonneg_iff qp).mp ((Rat.cast_nonneg.mpr hu).trans lim)
  have qy : q ≤ y := mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Rat.cast_nonneg.mpr hk)))
  have cpos : 0 ≤ (c:ℝ) := Rat.cast_nonneg.mpr hc
  have Epos := (Real.exp_pos (-(k:ℝ))).le.trans hE
  push_cast
  by_cases hi : IntervalIntegrable (fun t => roughModuliCount z t/t) volume 1 y
  · have hleft := hi.mono_set (by rw [Set.uIcc_of_le q1,Set.uIcc_of_le (q1.trans qy)]
                                  exact Set.Icc_subset_Icc le_rfl qy)
    have hright := hi.mono_set (by rw [Set.uIcc_of_le qy,Set.uIcc_of_le (q1.trans qy)]
                                   exact Set.Icc_subset_Icc q1 le_rfl)
    have H := intervalIntegral.integral_mono_on qy hright (g := fun _ => (c:ℝ))
      intervalIntegrable_const (fun t ht => (div_le_iff₀ (qp.trans_le ht.1)).mpr
        (hcount _ (qp.trans_le ht.1) (lim.trans (Real.log_le_log qp ht.1))))
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
    simp only [intervalIntegral.integral_const,smul_eq_mul] at H
    have hQ : q ≤ (E:ℝ)*y := (mul_le_mul_of_nonneg_left hE hy.le).trans_eq (mul_comm ..)
    nlinarith only [smallIntegral z q q1,H,hQ,mul_nonneg cpos qp.le]
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg (add_nonneg cpos Epos) hy.le

def halfLog (i : ℕ) : ℚ := i/2

private theorem sumBuckets {z y : ℝ} {J i : ℕ} (W c : ℕ → ℚ)
    (hy : 0 < y) (hlog : (halfLog i:ℝ) ≤ Real.log y) (hz : Real.log z ≤ (halfLog J:ℝ))
    (hzp : 0 < z) (hW : ∀ j < J, BucketBound j (W j))
    (hc : ∀ j < i, CountAt z (halfLog j) (c j)) (hc0 : c 0 = 1)
    (hpos : ∀ j, 0 ≤ c j) (hi : 0 < i) :
    (∑ p ∈ oddPrimes z, Real.log p * roughModuliCount z (y/p)) ≤
      (∑ j ∈ range J, W j*c (i-(j+1)) : ℚ)*y := by
  let box (p : ℕ) := ⌊2*Real.log p⌋₊
  have hbox (p : ℕ) (hp : p ∈ oddPrimes z) : box p ∈ range J := by
    have pp := (mem_filter.mp hp).2.1
    have pl := Real.log_lt_log (Nat.cast_pos.mpr pp.pos)
      (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1))
    have hx := pl.trans_le hz
    dsimp [halfLog] at hx
    push_cast at hx
    exact mem_range.mpr ((Nat.floor_lt (by positivity [Real.log_natCast_nonneg p])).mpr (by linarith))
  have eq (j : ℕ) : (oddPrimes z).filter (fun p => box p = j) = logBucket z j := by
    ext p
    simp only [mem_filter,logBucket]
    apply and_congr_right
    intro _
    rw [Nat.floor_eq_iff (by positivity [Real.log_natCast_nonneg p] : 0 ≤ 2*Real.log p)]
    push_cast
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← sum_fiberwise_of_maps_to hbox (fun p => Real.log p * roughModuliCount z (y/p))]
  push_cast
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [eq]
  set k := i-(j+1)
  have hk : k < i := by dsimp [k]; omega
  have H (p : ℕ) (hp : p ∈ logBucket z j) :
      roughModuliCount z (y/p) ≤ (c k:ℝ)*(y/p) := by
    obtain ⟨hP,_,hlogp⟩ := mem_filter.mp hp
    have pp := (mem_filter.mp hP).2.1
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
    by_cases h0 : k = 0
    · simpa [h0,hc0] using (smoothCount_le (z := z) (div_pos hy hp0).le)
    · apply hc k hk _ (div_pos hy hp0)
      rw [Real.log_div hy.ne' hp0.ne']
      have hn : k+(j+1) = i := by dsimp [k] at *; omega
      have hr : (k:ℝ)+((j:ℝ)+1) = i := by exact_mod_cast hn
      dsimp [halfLog] at hlog ⊢
      push_cast at hlog ⊢
      linarith
  have term := sum_le_sum fun p (hp : p ∈ logBucket z j) =>
    mul_le_mul_of_nonneg_left (H p hp) (Real.log_natCast_nonneg p)
  apply term.trans
  have pay := mul_le_mul_of_nonneg_left (hW j (mem_range.mp hj) z)
    (mul_nonneg (Rat.cast_nonneg.mpr (hpos k)) hy.le)
  rw [mul_sum] at pay
  convert pay using 1
  · apply sum_congr rfl; intro p _; ring
  · ring

private theorem oddCount {z y : ℝ} (hy : 1 ≤ y) : roughModuliCount z y ≤ (y+1)/2 := by
  classical
  let S := (Icc 1 ⌊y⌋₊).filter fun d : ℕ => Odd d ∧ Squarefree d ∧
    ∀ p ∈ d.primeFactors, (p:ℝ) < z
  have h : S.card ≤ (range ((⌊y⌋₊+1)/2)).card := by
    apply card_le_card_of_injOn (fun d : ℕ => d/2)
    · intro d hd
      obtain ⟨hd,ho,_,_⟩ := mem_filter.mp hd
      obtain ⟨k,hk⟩ := ho
      apply mem_range.mpr
      change d/2 < (⌊y⌋₊+1)/2
      have := (mem_Icc.mp hd).2
      omega
    · intro a ha b hb eq
      obtain ⟨k,hk⟩ := (mem_filter.mp ha).2.1
      obtain ⟨j,hj⟩ := (mem_filter.mp hb).2.1
      change a/2=b/2 at eq
      omega
  rw [card_range] at h
  have hh : (2:ℝ)*(S.card:ℝ) ≤ (⌊y⌋₊:ℝ)+1 := by exact_mod_cast (show 2*S.card ≤ ⌊y⌋₊+1 by omega)
  change (S.card:ℝ) ≤ _
  linarith [Nat.floor_le (by linarith : 0 ≤ y)]

def exCap (v : ℚ) : ℚ := 1/badExpLower v

private theorem exCap_sound {v : ℚ} (h : 0 < badExpLower v) :
    Real.exp (-(v:ℝ)) ≤ (exCap v:ℝ) := by
  rw [Real.exp_neg, exCap, Rat.cast_div, Rat.cast_one, one_div]
  exact inv_anti₀ (Rat.cast_pos.mpr h) (badExpLower_sound v)

def initialFee (v : ℚ) : ℚ :=
  if 0 < badExpLower v then min (wheelCost v) ((1+exCap v)/2) else 1

private theorem initialFee_sound (rs : RosserAPI) (z : ℝ) (v s : ℚ)
    (hz : 2 ≤ z) (hs : Real.log z ≤ (s:ℝ)) (hs0 : 0 ≤ s) (hv : 0 ≤ v) :
    CountAt z v (initialFee v) := by
  unfold initialFee
  split_ifs with h
  · intro y hy hl
    rw [Rat.cast_min,min_mul_of_nonneg _ _ hy.le]
    refine le_min (?_) ?_
    · exact (supportCost_sound rs s v hz hs hs0 0).2 y hy hl
    · have h1 := (Real.log_nonneg_iff hy).mp ((Rat.cast_nonneg.mpr hv).trans hl)
      have hh : y⁻¹ ≤ (exCap v:ℝ) := by
        rw [← Real.exp_log hy, ← Real.exp_neg]
        exact (Real.exp_le_exp.mpr (neg_le_neg hl)).trans (exCap_sound h)
      have hprod := mul_le_mul_of_nonneg_right hh hy.le
      rw [inv_mul_cancel₀ hy.ne'] at hprod
      push_cast
      linarith only [oddCount (z := z) h1,hprod]
  · exact countAt_base z v

/-- Codes zero and one select monotonicity or the absolute wheel/odd bound.
A higher code pays the logarithmic recurrence, using an integral split
at k/2 with k = code-2; the zero split uses the unit bound. -/
def SmoothStep (J i code : ℕ) (W c : ℕ → ℚ) : Prop :=
  let k := code-2
  if code = 0 then c (i-1) ≤ c i
  else if code = 1 then initialFee (halfLog i) ≤ c i
  else k ≤ i ∧ (k = 0 ∨ 0 < badExpLower (halfLog k)) ∧
    (if k = 0 then 1 else c (i-k)+exCap (halfLog k)) +
      ∑ j ∈ range J, W j*c (i-(j+1)) ≤ halfLog i*c i

instance (J i code : ℕ) (W c : ℕ → ℚ) : Decidable (SmoothStep J i code W c) := by
  unfold SmoothStep
  infer_instance

theorem smoothTable (rs : RosserAPI) {z : ℝ} (J N : ℕ) (W c : ℕ → ℚ) (code : ℕ → ℕ)
    (hz : 2 ≤ z) (hzlog : Real.log z ≤ (halfLog J:ℝ))
    (mass : ∀ j < J, BucketBound j (W j)) (c0 : c 0 = 1) (pos : ∀ i, 0 ≤ c i)
    (check : ∀ i, 0 < i → i ≤ N → SmoothStep J i (code i) W c) :
    ∀ i ≤ N, CountAt z (halfLog i) (c i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases e : i=0
    · subst i
      rw [c0]
      exact countAt_base z _
    have hp : 0 < i := Nat.pos_of_ne_zero e
    have prev (j : ℕ) (hj : j < i) := ih j hj (by omega)
    have hsi := check i hp hi
    unfold SmoothStep at hsi
    dsimp only at hsi
    by_cases eq0 : code i = 0
    · rw [if_pos eq0] at hsi
      intro y hy hl
      have le : (halfLog (i-1):ℝ) ≤ (halfLog i:ℝ) := by dsimp [halfLog]; push_cast; gcongr; omega
      exact (prev (i-1) (by omega) y hy (le.trans hl)).trans
        (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hsi) hy.le)
    rw [if_neg eq0] at hsi
    by_cases eq1 : code i = 1
    · rw [if_pos eq1] at hsi
      intro y hy hl
      exact (initialFee_sound rs z _ _ hz hzlog (by unfold halfLog; positivity)
        (by unfold halfLog; positivity) y hy hl).trans
        (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hsi) hy.le)
    · rw [if_neg eq1] at hsi
      let k := code i-2
      obtain ⟨hk,hk',pay⟩ := hsi
      intro y hy hl
      have vi : (0:ℝ) < (halfLog i:ℝ) := by dsimp [halfLog]; push_cast; positivity
      have hy1 := (Real.log_nonneg_iff hy).mp (vi.le.trans hl)
      have hsum := sumBuckets W c hy hl hzlog (by linarith) mass prev c0 pos hp
      have hint : (∫ t in (1:ℝ)..y, roughModuliCount z t/t) ≤
          ((if k=0 then 1 else c (i-k)+exCap (halfLog k):ℚ):ℝ)*y := by
        split_ifs with h0
        · simpa using smallIntegral z y hy1
        · have hk0 : 0 < badExpLower (halfLog k) := hk'.resolve_left h0
          apply integralSplit (k := halfLog k) (u := halfLog (i-k))
            (prev (i-k) (by omega)) (pos _) (by unfold halfLog; positivity)
            (by unfold halfLog; positivity) hy _ (exCap_sound hk0)
          have e : i-k+k=i := Nat.sub_add_cancel hk
          convert hl using 1
          simp only [halfLog,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
          have e' : ((i-k:ℕ):ℝ)+(k:ℝ) = (i:ℝ) := by exact_mod_cast e
          linarith
      have H := (rs.count z y hy1).trans (add_le_add hsum hint)
      have pay' := Rat.cast_le (K:=ℝ) |>.mpr pay
      change (↑((if k=0 then 1 else c (i-k)+exCap (halfLog k)) +
        ∑ j ∈ range J, W j*c (i-(j+1))) : ℝ) ≤ ((halfLog i * c i:ℚ):ℝ) at pay'
      rw [Rat.cast_add,Rat.cast_mul] at pay'
      have cmp := mul_le_mul_of_nonneg_right pay' hy.le
      have cmp' := mul_le_mul_of_nonneg_left hl (mul_nonneg (Rat.cast_nonneg.mpr (pos i)) hy.le)
      exact le_of_mul_le_mul_right (by linarith only [H,cmp,cmp'] :
        roughModuliCount z y * Real.log y ≤ ((c i:ℝ)*y) * Real.log y) (vi.trans_le hl)

end LegendreP2.Proofs.H27a
