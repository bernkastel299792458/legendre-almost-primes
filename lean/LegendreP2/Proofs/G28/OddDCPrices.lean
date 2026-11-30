import LegendreP2.Proofs.G28.OddAxisMass
import LegendreP2.Proofs.G28.OddSmallPrices
import Mathlib.Analysis.Complex.ExponentialBounds

/-! S7-00. Fejér constant frequencies of all 28 odd trees. The q axis
uses the better of the endpoint count and up to three dyadic prime boxes.
The d axis uses the support of the actual mean Rosser coefficient. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private abbrev e0 : ℚ := 339*(13/25)
private abbrev e1 : ℚ := 340*(13/25)
private def depth (a b : ℚ) : ℕ := ⌈e1*(b-a)/(69/100)⌉₊
private def countRate (a b : ℚ) :=
  let near := e0*a-7/10
  min (b/a-1+(42/100)/(e0*a)^3)
    ((1/(2*near)+(42/100)/near^3)*dyadicMass (depth a b))
private def excess (b l : ℚ) := (13/25)*(b+l)-1/2
private def trial (b l : ℚ) : ℚ := (⌈1000*(340*excess b l)⌉ : ℚ)/1000
private def factor (b l : ℚ) : ℚ := (expBox (trial b l) 16 9).hi

private def dcOK (a b l : ℚ) (v : OddSpectrum) : Prop :=
  0 < a ∧ a ≤ b ∧ 23 ≤ e0*a-7/10 ∧ 0 < l ∧ 10 ≤ e0*l ∧
  e1*(b-a) ≤ (depth a b:ℚ)*(69/100) ∧ 0 ≤ excess b l ∧
  340*excess b l ≤ trial b l ∧ expOK (trial b l) 16 9 = true ∧
  0 ≤ oddAmplitude tightRow a ∧ 0 ≤ countRate a b ∧
  oddAmplitude tightRow a * countRate a b * ((51/100)*(10331/100000)) * e1 * factor b l ≤
    2*((v.order:ℚ)+1)*v.dc

private instance (a b l : ℚ) (v : OddSpectrum) : Decidable (dcOK a b l v) := by
  unfold dcOK; infer_instance

private def dcMatch (j : BlockJob) (v : Option OddSpectrum) : Bool :=
  match j.model, v with
  | .oddTree l _ _, some s => decide (dcOK j.block.lo j.block.hi l s)
  | _, _ => true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem allDC : ∀ i : Fin tightPlan.jobs.length,
    dcMatch tightPlan.jobs[i] (oddSpectrum i.val) = true := by decide +kernel

private theorem countRate_sound (h : LegendreInputs.PrimeEstimates)
    (a b : ℚ) (ell : ℝ) (lo : (e0:ℝ) ≤ ell) (hi : ell ≤ (e1:ℝ))
    (ha : 0 < a) (hab : a ≤ b) (hnear : 23 ≤ e0*a-7/10)
    (hdepth : e1*(b-a) ≤ (depth a b : ℚ)*(69/100)) :
    (((LegendreInputs.primesLT (Real.exp (ell*b))).filter
      (fun q : ℕ => Real.exp (ell*a) ≤ (q:ℝ))).card : ℝ) ≤
      Real.exp (ell*b) * countRate a b := by
  let s := e0*a-7/10
  let m := depth a b
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h0 : 0 < (e0:ℝ) := by norm_num [e0]
  have ep := h0.trans_le lo
  have hs : 23 ≤ (s:ℝ) := by exact_mod_cast hnear
  have bs : (s:ℝ) ≤ Real.log (Real.exp (ell*a)/2) := by
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    have upper : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
    simpa only [s,e0,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using
      sub_le_sub (mul_le_mul_of_nonneg_right lo ha'.le) upper
  have width : ell*((b:ℝ)-a) ≤ (m:ℝ)*Real.log 2 := calc
    _ ≤ (e1:ℝ)*((b:ℝ)-a) := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hab')
    _ ≤ (m:ℝ)*(69/100) := by
      simpa only [m,e1,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
        using (Rat.cast_le (K := ℝ)).mpr hdepth
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg m)
  have cover : Real.exp (ell*b)/2^m ≤ Real.exp (ell*a) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2^m)]
    conv_rhs => rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [width])
  have dy := dyadicPrime_count h _ _ _ m (Real.exp_pos _) (Real.exp_pos _) hs bs cover
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab' ep.le))
  have tier : (23:ℚ) ≤ e0*a := hnear.trans (sub_le_self _ (by norm_num))
  have full := expBlock_count h e0 ell a b h0 lo ha' hab' (by
    simpa only [Rat.cast_ofNat, Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr tier)
  unfold countRate
  push_cast
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  apply le_min
  · simpa only [e0, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using full
  · simpa only [s, m, e0, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, mul_assoc] using dy

theorem tightOddDCFee (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (n2 : type_of% expBox_sound) (i : Fin tightPlan.jobs.length) (lev cut : ℚ)
    (model : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (v : OddSpectrum) (spec : oddSpectrum i.val = some v)
    (n : ℕ) (hn : 1 ≤ n) (hc : tightRow.Contains (logX n)) (hk : (tightRow.kernel n).Valid) :
    let Q := blockPrimes tightRow n tightPlan.jobs[i].block
    let z := tightRow.cut n cut
    let Y := tightRow.cut n lev
    (∑ q ∈ Q, |(tightRow.kernel n).W-(tightRow.kernel n).w q|) *
      (∑ d ∈ oddModuli z, |oddAxisCoeff 463181 z Y d|)/(v.order+1:ℝ) ≤
      tightRow.unitMass n*v.dc := by
  let j := tightPlan.jobs[i].block
  let a := j.lo
  let b := j.hi
  let R := countRate a b
  let A := oddAmplitude tightRow a
  let C : ℝ := (51/100)*(10331/100000)
  let ell := (13/25:ℝ)*logX n
  let X := Real.exp (ell*b)
  let Y := Real.exp (ell*lev)
  let E := factor b lev
  let Q := blockPrimes tightRow n j
  let k := tightRow.kernel n
  have ok : dcOK a b lev v := by simpa only [dcMatch, model, spec, decide_eq_true_eq, a,b,j] using allDC i
  obtain ⟨ha,hab,hs,hl,h10,depth_ok,hg,htr,exp_ok,hA,hR,cert⟩ := ok
  have fromA : (0:ℝ) ≤ A := by exact_mod_cast hA
  have fromR : (0:ℝ) ≤ R := by exact_mod_cast hR
  have Llo : (339:ℝ) ≤ logX n := by exact_mod_cast hc.1
  have Lhi : logX n ≤ (340:ℝ) := by exact_mod_cast hc.2 340 (by decide)
  have elo : (e0:ℝ) ≤ ell := by norm_num [e0,ell]; linarith only [Llo]
  have ehi : ell ≤ (e1:ℝ) := by norm_num [e1,ell]; linarith only [Lhi]
  have ep : 0 < ell := by dsimp [ell]; linarith only [Llo]
  have cutEq (u : ℚ) : tightRow.cut n u = Real.exp (ell*u) := by
    change Real.exp ((tightRow.tau:ℝ)*logX n) ^ (u:ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, show tightRow.tau = 13/25 by decide +kernel]
    push_cast; ring
  have qc : (Q.card:ℝ) ≤ X*R := by
    simpa only [Q,j,X,R,a,b,blockPrimes,cutEq] using countRate_sound h a b ell elo ehi ha hab hs depth_ok
  have qbound := (blockWeight_cap tightRow n j ha.le hk).trans (mul_le_mul_of_nonneg_right qc fromA)
  have lpos : 0 ≤ (lev:ℝ) := by exact_mod_cast hl.le
  have big : (1000:ℝ) ≤ tightRow.cut n lev := by
    rw [cutEq]
    have ten : (10:ℝ) ≤ (e0:ℝ)*lev := by exact_mod_cast h10
    exact (by interval_cert 24 8 : (1000:ℝ) < Real.exp 10).le.trans
      (Real.exp_le_exp.mpr (ten.trans (mul_le_mul_of_nonneg_right elo lpos)))
  have dmass := oddAxis_mass rs (tightRow.cut n cut) (tightRow.cut n lev) big
  rw [cutEq lev] at dmass
  have dbound := dmass.trans_eq (show (51/100:ℝ)*(0.10331*Y) = C*Y by dsimp [C]; ring)
  have gp : (0:ℝ) ≤ excess b lev := by exact_mod_cast hg
  have growth := (n2 (trial b lev) 16 9 exp_ok).2
  have Htr : 340*(excess b lev:ℝ) ≤ (trial b lev:ℝ) := by exact_mod_cast htr
  have xy : X*Y ≤ n*E := by
    have H := ((mul_le_mul_of_nonneg_right Lhi gp).trans Htr)
    have logn : logX n = 2*Real.log n := by simp [logX, Real.log_pow]
    have arg : ell*b+ell*lev ≤ Real.log n+(trial b lev:ℝ) := by
      dsimp [excess] at H
      push_cast at H
      dsimp [ell]
      nlinarith only [H, logn]
    rw [show X*Y = Real.exp (ell*b+ell*lev) by exact (Real.exp_add ..).symm]
    apply (Real.exp_le_exp.mpr arg).trans
    rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hn)]
    exact mul_le_mul_of_nonneg_left growth (Nat.cast_nonneg n)
  have fee : ((A:ℝ)*R*C)*(e1:ℝ)*E ≤ 2*((v.order:ℝ)+1)*v.dc := by
    have cert' := (Rat.cast_le (K := ℝ)).mpr cert
    push_cast only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one] at cert'
    simpa only [A,R,C,E,e1,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using cert'
  have unit : tightRow.unitMass n = 2*n/ell := by
    unfold BandRow.unitMass
    rw [show tightRow.delta = 0 by decide +kernel, show tightRow.tau = 13/25 by decide +kernel]
    push_cast; simp [ell]
  dsimp only
  rw [cutEq lev, unit, div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ep]
  have Cp : 0 ≤ C := by norm_num [C]
  have xp : 0 ≤ X := (Real.exp_pos _).le
  have yp : 0 ≤ Y := (Real.exp_pos _).le
  have qr : 0 ≤ X*(R:ℝ)*A := by positivity
  have bound := mul_le_mul qbound dbound (sum_nonneg fun _ _ => abs_nonneg _) qr
  apply (mul_le_mul_of_nonneg_right bound ep.le).trans
  calc
    _ = X*Y*((A:ℝ)*R*C)*ell := by ring
    _ ≤ X*Y*((A:ℝ)*R*C)*(e1:ℝ) := mul_le_mul_of_nonneg_left ehi (by positivity)
    _ = X*Y*(((A:ℝ)*R*C)*(e1:ℝ)) := by ring
    _ ≤ (n*E)*(((A:ℝ)*R*C)*(e1:ℝ)) := mul_le_mul_of_nonneg_right xy (by
      have : (0:ℝ) ≤ (e1:ℝ) := by norm_num [e1]
      positivity)
    _ = n*((A:ℝ)*R*C*(e1:ℝ)*E) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg n)).trans_eq (by ring)

end
end LegendreP2.Proofs.G28
