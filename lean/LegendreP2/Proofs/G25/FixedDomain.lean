import LegendreP2.Proofs.G25.Negative

/-! S9 §5, first selected square in [46,50]. Uniform real-domain
inequalities for every prime of the frozen half-open cell, index 21. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton LegendreP2.Interval
noncomputable section

abbrev fixed46Row : BandRow := (frozenRow 18).band
def fixed46Code : ℕ := ((packedRow 18).codes[21]?).getD 0
def fixed46Step : AbelStep := rowStep 18 fixed46Code

set_option maxRecDepth 20000 in
theorem fixed46Data :
    (packedRow 18).codes[21]? = some fixed46Code ∧ recipeNumber fixed46Code ≠ 0 ∧
    fixed46Step.lo = 43/160 ∧ fixed46Step.hi = 323/1200 ∧
    219/100 ≤ fixed46Step.height := by decide +kernel

structure Fixed46Domain (e : AbelStep) (M h : ℝ) (n q : ℕ) : Prop where
  amp : (fixed46Row.kernel n).W - (fixed46Row.kernel n).w q ≤ 685/1000
  cut : 600 ≤ (fixed46Row.kernel n).cut q
  size : (q:ℝ)/(2*n) ≤ 1/M
  z : 69 ≤ (fixed46Row.kernel n).z
  ellLo : 119/5 ≤ (fixed46Row.tau:ℝ)*logX n
  ellHi : (fixed46Row.tau:ℝ)*logX n ≤ 259/10
  height : h ≤ e.height
  weight : ∀ p : ℕ, (fixed46Row.kernel n).w p ≤ Real.log p/(119/5) - 23/1000

abbrev Fixed46Facts := Fixed46Domain fixed46Step 30000000 (219/100)
abbrev Fixed46Common (e : AbelStep) := Fixed46Domain e 20000000 (217/100)

private theorem fixed46Params :
    fixed46Row.lo = 46 ∧ fixed46Row.hi = some 50 ∧ fixed46Row.tau = 259/500 ∧
    fixed46Row.a = 89/500 ∧ fixed46Row.curve = 1 ∧
    fixed46Row.U = 74100001/77700000 ∧ fixed46Row.V = 3599999/155400000 := by decide +kernel

private theorem fixed46Exp :
    (600:ℝ) ≤ Real.exp (32/5) ∧ (69:ℝ) ≤ Real.exp (4237/1000) ∧
    Real.exp 8 ≤ 3000 ∧ (1080000000:ℝ) ≤ Real.exp 23 := by
  have lower (x y : ℚ) (h : x ≤ (expPoint 16 y).lo) : (x:ℝ) ≤ Real.exp (y:ℝ) :=
    (Rat.cast_le.mpr h).trans (expPoint_sound 16 y).1
  have upper (x y : ℚ) (h : (expPoint 16 y).hi ≤ x) : Real.exp (y:ℝ) ≤ (x:ℝ) :=
    (expPoint_sound 16 y).2.trans (Rat.cast_le.mpr h)
  exact ⟨by simpa using lower 600 (32/5) (by decide +kernel),
    by simpa using lower 69 (4237/1000) (by decide +kernel),
    by simpa using upper 3000 8 (by decide +kernel),
    by simpa using lower 1080000000 23 (by decide +kernel)⟩

private theorem fixed46Domain_of_bounds (e : AbelStep) (b M h : ℝ) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 9/32) (hM : 0 < M) (he0 : 43/160 ≤ (e.lo:ℝ)) (he1 : (e.hi:ℝ) ≤ b)
    (hheight : h ≤ e.height) (hwidth : M/2 ≤ Real.exp ((1/2-(259/500)*b)*46))
    (n q : ℕ) (hn : 1 ≤ n) (hc : fixed46Row.Contains (logX n))
    (hq : InCell fixed46Row n e q) : Fixed46Domain e M h n q := by
  let k := fixed46Row.kernel n
  let L := logX n
  let ell := (fixed46Row.tau:ℝ)*L
  obtain ⟨hlo,hhi,ht,ha,hc1,hU,hV⟩ := fixed46Params
  have hL46 := hc.1
  rw [hlo] at hL46
  have hL : 46 ≤ L := by exact_mod_cast hL46
  have hH : L ≤ 50 := by exact_mod_cast (hc.2 50 (by simp [hhi]))
  have ht' : (fixed46Row.tau:ℝ) = 259/500 := by simp only [ht,Rat.cast_div,Rat.cast_ofNat]
  have hLell : ell = (259/500)*L := by dsimp only [ell]; rw [ht']
  have ellLo : 119/5 ≤ ell := by linarith only [hLell,hL]
  have ellHi : ell ≤ 259/10 := by linarith only [hLell,hH]
  have ellpos : 0 < ell := by linarith only [ellLo]
  have hql' := hq.2
  have hqu' : (q:ℝ) < fixed46Row.cut n e.hi :=
    Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hq.1)
  rw [cut_exponential] at hql' hqu'
  change Real.exp (ell*(e.lo:ℝ)) ≤ q at hql'
  change (q:ℝ) < Real.exp (ell*(e.hi:ℝ)) at hqu'
  have hql := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he0 ellpos.le)).trans hql'
  have hqu := hqu'.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he1 ellpos.le))
  have hp : 0 < (q:ℝ) := (Real.exp_pos _).trans_le hql
  have logD : Real.log k.D = ell := Real.log_exp _
  have htq : 43/160 ≤ Real.log q / Real.log k.D := by
    rw [logD,le_div_iff₀ ellpos,mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hql
  have hu : k.U = 74100001/77700000 := by
    change (fixed46Row.U:ℝ) = _
    simp only [hU,Rat.cast_div,Rat.cast_ofNat]
  have hv : k.V = 3599999/155400000 := by
    change (fixed46Row.V:ℝ) = _
    simp only [hV,Rat.cast_div,Rat.cast_ofNat]
  have hcurve : k.curve = 1 := by
    change (fixed46Row.curve:ℝ) = _
    rw [hc1,Rat.cast_one]
  have hw : k.W = 74100001/77700000 - 3599999/155400000 := by rw [Greaves.W,hu,hv]
  obtain ⟨h600,h69,h3000,hD⟩ := fixed46Exp
  have h600q : 600 ≤ (q:ℝ) :=
    h600.trans ((Real.exp_le_exp.mpr (by linarith only [hLell,hL])).trans hql)
  have hq3000 : (q:ℝ) ≤ 3000 :=
    (hqu.le.trans (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul ellHi hb1 hb0 (by norm_num : (0:ℝ) ≤ 259/10)]))).trans h3000
  refine ⟨?_,?_,?_,?_,ellLo,ellHi,hheight,?_⟩
  · change k.W - k.w q ≤ _
    suffices h : k.W - 685/1000 ≤ k.w q by linarith only [h]
    unfold Greaves.w
    rw [hw,hu,hv,hcurve]
    refine le_min (by norm_num) (le_min (by linarith only [htq]) ?_)
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 43/160) htq 2
    linarith only [hh]
  · apply le_max_of_le_right
    refine le_min h600q (Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).mpr ?_))
    change (600:ℝ)^2*q ≤ Real.exp ell
    exact (by linarith only [hq3000] : (600:ℝ)^2*q ≤ 1080000000).trans
      (hD.trans (Real.exp_le_exp.mpr (by linarith only [ellLo])))
  · have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have nexp : Real.exp (L/2) = n := by
      change Real.exp (Real.log ((n:ℝ)^2)/2) = n
      rw [Real.log_pow]; push_cast
      rw [show 2*Real.log n/2 = Real.log n by ring,Real.exp_log hn']
    have hid : Real.exp (L/2-ell*b)*Real.exp (ell*b) = n := by
      rw [← Real.exp_add,sub_add_cancel,nexp]
    have hwi := hwidth.trans (Real.exp_le_exp.mpr (show (1/2-(259/500)*b)*46 ≤ L/2-ell*b by
      rw [hLell]
      nlinarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ 1/2-(259/500)*b by linarith only [hb1])]))
    have hh := mul_le_mul hwi hqu.le hp.le (Real.exp_pos _).le
    rw [hid] at hh
    apply (div_le_div_iff₀ (show 0 < 2*(n:ℝ) by positivity) hM).mpr
    linarith only [hh]
  · change 69 ≤ fixed46Row.cut n fixed46Row.a
    rw [cut_exponential,ha]
    push_cast
    change 69 ≤ Real.exp (ell*(89/500))
    exact h69.trans (Real.exp_le_exp.mpr (by linarith only [hLell,hL]))
  · intro p
    change k.w p ≤ _
    apply (min_le_right ..).trans
    apply (min_le_left ..).trans
    rw [logD,hv]
    exact sub_le_sub (div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (by norm_num) ellLo)
      (by norm_num)

private theorem widthAnchor (M b : ℚ)
    (hh : M/2 ≤ (expPoint 16 ((1/2-(259/500)*b)*46)).lo) :
    (M:ℝ)/2 ≤ Real.exp ((1/2-(259/500)*(b:ℝ))*46) := by
  simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    ((Rat.cast_le (K := ℝ)).mpr hh).trans (expPoint_sound 16 _).1

theorem fixed46Facts (n q : ℕ) (hn : 1 ≤ n) (hc : fixed46Row.Contains (logX n))
    (hq : InCell fixed46Row n fixed46Step q) : Fixed46Facts n q := by
  obtain ⟨_,_,he0,he1,hheight⟩ := fixed46Data
  apply fixed46Domain_of_bounds fixed46Step (323/1200) 30000000 (219/100)
    (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr he0.ge)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr he1.le)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hheight) _ n q hn hc hq
  simpa using widthAnchor 30000000 (323/1200) (by decide +kernel)

private def fixed46IndexCheck (j : ℕ) : Bool :=
  match (packedRow 18).codes[j]? with
  | none => false
  | some c =>
    let e := rowStep 18 c
    decide (recipeNumber c ≠ 0 ∧ 43/160 ≤ e.lo ∧ e.hi ≤ 9/32 ∧ 217/100 ≤ e.height)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem fixed46BatchCheck : (List.range' 21 16).all fixed46IndexCheck = true := by
  decide +kernel

theorem fixed46Common_of_index {j c : ℕ} (hj : 21 ≤ j ∧ j ≤ 36)
    (he : (packedRow 18).codes[j]? = some c) (n q : ℕ) (hn : 1 ≤ n)
    (hc : fixed46Row.Contains (logX n)) (hq : InCell fixed46Row n (rowStep 18 c) q) :
    Fixed46Common (rowStep 18 c) n q := by
  have hmem : j ∈ List.range' 21 16 := by
    simp only [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp fixed46BatchCheck j hmem
  simp only [fixed46IndexCheck,he,decide_eq_true_eq] at h
  obtain ⟨_,hl,hu,hh⟩ := h
  apply fixed46Domain_of_bounds _ (9/32) 20000000 (217/100) (by norm_num) le_rfl (by norm_num)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hl)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hu)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hh) _ n q hn hc hq
  simpa using widthAnchor 20000000 (9/32) (by decide +kernel)

end
end LegendreP2.Proofs.G25
