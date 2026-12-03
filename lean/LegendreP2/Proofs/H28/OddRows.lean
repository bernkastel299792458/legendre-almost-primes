import LegendreP2.Proofs.H28.RosserQuery

/-! Data checks for the upper odd-tree density and the remaining marked
quotient on every window of a hard row. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

private def norm64 : ℚ := 12391163/10^15
private def gammaCap : ℚ := 56145948358/10^11
private def hDen (s : ℚ) := expLowerSum (max 2 s) 16
private def hFac (s : ℚ) : ℚ := if s ≤ 3 then 1 else 3/s
private def fullFactor (s L : ℚ) : ℚ := 1 +
  (L + norm64 * (hFac s / hDen s) * (99/100)/(1-(99/100)^2))

private theorem hcap_sound (n1 : type_of% expLowerSum_sound) (s : ℚ) (hs : 1 ≤ s)
    (hd : 0 < hDen s) : rosserH (s:ℝ) ≤ ((hFac s / hDen s : ℚ):ℝ) := by
  have hp : 0 < (hDen s:ℝ) := by exact_mod_cast hd
  have E := n1 (max 2 s) 16 (le_max_of_le_left (by norm_num))
  change (hDen s:ℝ) ≤ _ at E
  have hd' := one_div_le_one_div_of_le hp E
  rw [one_div, ← Real.exp_neg] at hd'
  by_cases hs2 : s ≤ 2
  · have hs3 : s ≤ 3 := hs2.trans (by norm_num)
    simpa [rosserH, show (s:ℝ) ≤ 2 by exact_mod_cast hs2, hFac, hs3, max_eq_left hs2,
      one_div] using hd'
  · have hs2' : ¬ (s:ℝ) ≤ 2 := by exact_mod_cast hs2
    rw [max_eq_right (le_of_not_ge hs2)] at hd'
    by_cases hs3 : s ≤ 3
    · simpa [rosserH, hs2', show (s:ℝ) ≤ 3 by exact_mod_cast hs3, hFac, hs3, one_div] using hd'
    · have hl : 0 < (s:ℝ) := by linarith only [hs2']
      have hh := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (3:ℝ)/s)
      simp only [rosserH, ite_eq_right hs2', ite_eq_right (show ¬ (s:ℝ) ≤ 3 by exact_mod_cast hs3),
        hFac, ite_eq_right hs3, Rat.cast_div, Rat.cast_ofNat]
      convert hh using 1 <;> ring

private theorem oddEuler_double {z : ℝ} (hz : 2 < z) : oddEuler z = 2*LegendreInputs.V z := by
  have h : oddPrimes z = (LegendreInputs.primesLT z).erase 2 := by
    ext p
    simp only [oddPrimes, LegendreInputs.primesLT, Nat.primesBelow, mem_erase, mem_range,
      mem_filter]
    constructor
    · rintro ⟨hl,hp,h2⟩; exact ⟨h2.ne', hl, hp⟩
    · rintro ⟨hne, hl,hp⟩; exact ⟨hl,hp,lt_of_le_of_ne hp.two_le hne.symm⟩
  have hm : 2 ∈ LegendreInputs.primesLT z := Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hz, Nat.prime_two⟩
  have he := Finset.mul_prod_erase (LegendreInputs.primesLT z) (fun p : ℕ => (1:ℝ)-(p:ℝ)⁻¹) hm
  rw [oddEuler, h, LegendreInputs.V]
  simp only [one_div]
  rw [← he]
  norm_num <;> ring


def oddDensityCheck (r : BandRow) (lev cut L J : ℚ) : Bool :=
  let s := lev/cut
  let x := r.tau*r.lo*cut
  decide (0 < r.tau ∧ 0 < cut ∧ 261/20 ≤ x ∧
    1 ≤ s ∧ s ≤ 16 ∧ 0 < hDen s ∧ 0 ≤ fullFactor s L ∧
    gammaCap/cut*(1+1/(2*x^2))*fullFactor s L ≤ J)

theorem oddRowMain (h : LegendreInputs.PrimeEstimates) (r : BandRow) (lev cut L J : ℚ)
    (checked : oddDensityCheck r lev cut L J = true) (sample : OddFrontSample lev cut L) :
    OddMainRate r lev cut J := by
  let s := lev/cut
  let x := r.tau*r.lo*cut
  obtain ⟨tau,hcut,hmin,hs,h16,hden,hnF,hnum⟩ := of_decide_eq_true checked
  change 261/20 ≤ x at hmin
  have hx : 0 < x := by linarith only [hmin]
  have hcx : 0 < (cut:ℝ) := by exact_mod_cast hcut
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hF : 0 ≤ (fullFactor s L:ℝ) := by exact_mod_cast hnF
  intro n hn hc
  let z := r.cut n cut
  let Y := r.cut n lev
  let ell := (r.tau:ℝ)*logX n
  have hτ : (0:ℝ) < r.tau := by exact_mod_cast tau
  have hxl : (x:ℝ) ≤ ell*cut := by
    dsimp [x,ell]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 hτ.le) hcx.le
  have cutEq (u : ℚ) : r.cut n u = Real.exp (ell*u) := by
    change Real.exp ell ^ (u:ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  have xMin : (261/20:ℝ) ≤ (x:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hmin
  have more : 261/20 ≤ ell*cut := xMin.trans hxl
  have hB : 463181 < z := by
    dsimp only [z]
    rw [cutEq]
    exact (by interval_cert 32 32 : (463181:ℝ) < Real.exp (261/20)).trans_le (Real.exp_le_exp.mpr more)
  have hz : 2 < z := by linarith only [hB]
  have hlog : Real.log z = ell*cut := by rw [show z = _ from cutEq cut,Real.log_exp]
  have hellpos : 0 < ell := pos_of_mul_pos_left (hx'.trans_le hxl) hcx.le
  have hratio : Real.log Y / Real.log z = (s:ℝ) := by
    rw [show Y = _ from cutEq lev,Real.log_exp,hlog]
    simp only [s,Rat.cast_div]
    field_simp [hellpos.ne',hcx.ne']
  have hell : 0 ≤ ell := nonneg_of_mul_nonneg_left (hx'.le.trans hxl) hcx
  have hg := oddMeanDensity_tail h rosser z Y (norm64:ℝ) hB
    (by rw [hratio]; exact_mod_cast hs) (by norm_num [norm64])
    (by simpa [norm64,OddNorm64] using oddNorm)
  change Real.log Y / Real.log z = (s:ℝ) at hratio
  rw [hratio] at hg
  have hu := hcap_sound G01.expLowerSum_sound s hs hden
  have hfac : 1+(layerSum .upper (100027/100000) (s:ℝ) 64 +
      (norm64:ℝ)*rosserH s*0.99/(1-0.99^2)) ≤ (fullFactor s L:ℝ) := by
    have hsamp : layerSum .upper (100027/100000) (s:ℝ) 64 ≤ (L:ℝ) := sample
    calc
      _ ≤ 1+((L:ℝ)+(norm64:ℝ)*((hFac s/hDen s:ℚ):ℝ)*0.99/(1-0.99^2)) := by
        have positive : 0 ≤ (norm64:ℝ) := by norm_num [norm64]
        apply add_le_add le_rfl
        exact add_le_add hsamp (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu positive) (by norm_num))
          (by norm_num))
      _ = _ := by unfold fullFactor; push_cast; ring
  have oddNonneg : 0 ≤ oddEuler z := by
    apply prod_nonneg
    intro p hp
    have pp : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.2
    exact sub_nonneg.mpr ((div_le_one₀ (by linarith : (0:ℝ)<p)).mpr (by linarith))
  have prime := h.upper z (by linarith only [hz])
  change Real.exp Real.eulerMascheroniConstant * Real.log z * LegendreInputs.V z ≤ _ at prime
  rw [hlog] at prime
  have corr : 1/(2*(ell*cut)^2) ≤ 1/(2*(x:ℝ)^2) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx'.le hxl 2) (by norm_num))
  have hmain : ell/2 * oddEuler z ≤ (gammaCap:ℝ)/cut*(1+1/(2*(x:ℝ)^2)) := by
    have hnorm : ell/2 * oddEuler z =
        Real.exp (-Real.eulerMascheroniConstant)/cut *
        (Real.exp Real.eulerMascheroniConstant * (ell*cut) * LegendreInputs.V z) := by
      rw [oddEuler_double hz, Real.exp_neg]
      field_simp [hcx.ne', (Real.exp_pos _).ne']
      <;> ring
    rw [hnorm]
    apply (mul_le_mul_of_nonneg_left (prime.trans (add_le_add le_rfl corr)) (by positivity)).trans
    have gamma : Real.exp (-Real.eulerMascheroniConstant) ≤ (gammaCap:ℝ) := by
      simpa [gammaCap] using exp_neg_gamma_odd
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right gamma hcx.le)
      (by positivity)
  change ell/2 * _ ≤ (J:ℝ)
  calc
    _ ≤ ell/2 * (oddEuler z * (fullFactor s L:ℝ)) := mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left hfac oddNonneg)) (by positivity)
    _ = ell/2 * oddEuler z * (fullFactor s L:ℝ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hmain hF).trans (by
      have h := (Rat.cast_le (K := ℝ)).mpr hnum
      push_cast only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one,
        Rat.cast_ofNat, Rat.cast_pow] at h
      simpa only [x, Rat.cast_mul] using h)


def profileThree : ℚ := 236114096153/1250000000000

def oddFrontCheck (lev cut cap : ℚ) : Bool :=
  if lev/cut < 3 then
    decide (0 < lev/cut ∧ (3*(100027/100000)/(lev/cut))*(1+profileThree)-1 ≤ cap)
  else frontQueryOK lev cut cap

private theorem atThree (stationary : Profile339) : OddFrontSample 3 1 profileThree :=
  frontQuery_soundFor stationary _ _ _ (by decide +kernel)

theorem oddRowFront (stationary : Profile339) (lev cut L : ℚ)
    (checked : oddFrontCheck lev cut L = true) : OddFrontSample lev cut L := by
  unfold oddFrontCheck at checked
  split at checked
  next short =>
    obtain ⟨hp,price⟩ := of_decide_eq_true checked
    have hs' : ((lev/cut:ℚ):ℝ)<3 := by exact_mod_cast short
    have hp' : (0:ℝ)<((lev/cut:ℚ):ℝ) := by exact_mod_cast hp
    have at3 : layerSum .upper (100027/100000) 3 64 ≤ (profileThree:ℝ) := by
      simpa [OddFrontSample] using atThree stationary
    have bound := (Rat.cast_le (K := ℝ)).mpr price
    push_cast only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] at bound
    unfold OddFrontSample
    rw [show (64:ℕ) = 63+1 by decide,upper_layer_short _ _ hs' 63]
    have H := mul_le_mul_of_nonneg_left (add_le_add_left at3 1)
      (by positivity : 0 ≤ 3*(100027/100000)/((lev/cut:ℚ):ℝ))
    push_cast at H ⊢
    linarith only [H,bound]
  next => exact frontQuery_soundFor stationary _ _ _ checked

theorem oddRowTariff (r : BandRow) (j : BlockJob) (s : AbelStep) (lev cut J P : ℚ)
    (hard : r.delta = 0) (rt : 0 < r.tau) (rl : 0 < r.lo)
    (hlo : j.block.lo ≤ s.lo) (hhi : s.hi ≤ j.block.hi) (h0 : 0 ≤ s.lo)
    (J0 : 0 ≤ J) (hnum : oddAmplitude r s.lo * J + P ≤ s.height)
    (valid : OnRow r fun n => (r.kernel n).Valid)
    (main : OddMainRate r lev cut J) (pair : OddPairRate r j lev cut P) : OddTariff r s lev cut := by
  have hJ : 0 ≤ (J:ℝ) := Rat.cast_nonneg.mpr J0
  have num := (Rat.cast_le (K := ℝ)).mpr hnum
  push_cast only [Rat.cast_mul, Rat.cast_add] at num
  intro n hn hc q hq hqlo
  let k := r.kernel n
  let ell := (r.tau:ℝ) * logX n
  let u := r.unitMass n
  let C := k.W-k.w q
  let d := tagMean hybridC 463181 (r.cut n cut)
    (fun t => densityMain .upper (oddPrimes (r.cut n cut)) t (r.cut n lev))
  have hC : 0 ≤ C := sub_nonneg.mpr (min_le_left _ _)
  have hτ : (0:ℝ) < r.tau := by exact_mod_cast rt
  have hL : 0 < logX n := (show (0:ℝ) < (r.lo:ℝ) by
    exact_mod_cast rl).trans_le hc.1
  have he : 0 < ell := mul_pos hτ hL
  have hu : u = (2*n)/ell := by
    unfold u BandRow.unitMass
    rw [hard, Rat.cast_zero, sub_zero, one_mul]
  have hu' : 0 ≤ u := by rw [hu]; positivity
  have hk := valid n hn hc
  have mono (a b : ℚ) (h : a ≤ b) : r.cut n a ≤ r.cut n b :=
    Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast h)
  obtain ⟨hstop, hp⟩ := Nat.mem_primesBelow.mp hq
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hmem : q ∈ LegendreInputs.primesLT (r.cut n j.block.hi) :=
    Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Nat.lt_ceil.mp hstop).trans_le (mono _ _ hhi)), hp⟩
  have hpair := pair n hn hc q hmem ((mono _ _ hlo).trans hqlo)
  have hamp := amplitude_le r n q s hk hp.pos h0 hqlo
  have hmain : C*(ell/2*d) ≤ (oddAmplitude r s.lo:ℝ) * J :=
    (mul_le_mul_of_nonneg_left (main n hn hc) hC).trans (mul_le_mul_of_nonneg_right hamp hJ)
  let R := quotientTotal r n q (oddRemainingMarks k q (r.cut n (min cut (lev/3))))
  change C * (((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ)))*d) + R ≤ u*s.height/q
  rw [hard, Rat.cast_zero, sub_zero, one_mul]
  have hmul : 0 ≤ u/q := div_nonneg hu' hqr.le
  calc
    _ = (u/q)*(C*(ell/2*d)) + R := by rw [hu]; field_simp [he.ne', hqr.ne'] <;> ring
    _ ≤ (u/q)*((oddAmplitude r s.lo:ℝ)*J) + (u*P/q) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain hmul) hpair
    _ = (u/q)*((oddAmplitude r s.lo:ℝ)*J + P) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left num hmul).trans_eq (by ring)


theorem oddEmptyPairs (r : BandRow) (j : BlockJob) (lev cut : ℚ)
    (tiny : min cut (lev/3) ≤ r.a) (valid : OnRow r fun n => (r.kernel n).Valid) :
    OddPairRate r j lev cut 0 := by
  intro n hn hc q _ _
  have bound : r.cut n (min cut (lev/3)) ≤ (r.kernel n).z :=
    Real.rpow_le_rpow_of_exponent_le (valid n hn hc).base.le (by exact_mod_cast tiny)
  have zero : oddRemainingMarks (r.kernel n) q (r.cut n (min cut (lev/3))) = (fun _ => 0) :=
    funext fun b => oddMarks_zero (r.kernel n) q b _ bound
  simp [zero,quotientTotal,weightedTotal]

#print axioms oddRowMain
#print axioms oddRowFront
#print axioms oddRowTariff
#print axioms oddEmptyPairs
end
end LegendreP2.Proofs.H28
