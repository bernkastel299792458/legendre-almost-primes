import LegendreP2.Proofs.G25.WheelLayers
import LegendreP2.Proofs.H25.LPWidths
import LegendreP2.Proofs.H25.Refined2310

/-! S9 §5, L9. Integrate the exact cap of the 2310 wheel on successive
horizontal layers of the trapezoid. Each rational width certificate applies to
all n and outer primes in its rectangle. Splits retain the frozen height. -/
namespace LegendreP2.Proofs.H25.WheelLayers2310
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Proofs.H25 MeasureTheory

inductive Layers
  | last (width : ℕ)
  | next (stop : ℚ) (width : ℕ) (tail : Layers)

private noncomputable def band (a b : ℚ) (w : ℕ) : ℝ → ℝ :=
  (Set.Icc (a:ℝ) (b:ℝ)).indicator fun _ => (G24.wheel2310Cap w : ℝ)

private theorem bandNonneg (a b : ℚ) (w : ℕ) (t : ℝ) : 0 ≤ band a b w t := by
  simp only [band,Set.indicator_apply]
  split <;> positivity

private theorem bandInt (a b : ℚ) (w : ℕ) : IntervalIntegrable (band a b w) volume 0 1 := by
  apply intervalIntegrable_iff.mpr
  have hc : IntervalIntegrable (fun _ : ℝ => (G24.wheel2310Cap w:ℝ)) volume 0 1 :=
    intervalIntegrable_const
  exact hc.def'.integrable.indicator measurableSet_Icc

private theorem bandArea {a b : ℚ} (w : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in (0:ℝ)..1, band a b w t) = (b-a : ℚ)*(G24.wheel2310Cap w : ℝ) := by
  have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  have hab' : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp [band, setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_right ha',
    max_eq_left ha', min_eq_right hb', min_eq_left hb', sub_nonneg.mpr hab']

private noncomputable def Layers.value : Layers → ℚ → ℝ → ℝ
  | .last w, a, t => band a 1 w t
  | .next b w tail, a, t => band a b w t + tail.value b t

def Layers.area : Layers → ℚ → ℚ
  | .last w, a => (1-a)*G24.wheel2310Cap w
  | .next b w tail, a => (b-a)*G24.wheel2310Cap w + tail.area b

private def layerOK (d y a b : ℚ) (w : ℕ) : Bool :=
  decide (0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ w < 2310 ∧ (1-2*d*a)*y ≤ w)

def Layers.check : Layers → ℚ → ℚ → ℚ → Bool
  | .last w, d, y, a => layerOK d y a 1 w
  | .next b w tail, d, y, a => layerOK d y a b w && tail.check d y b

private theorem Layers.int (p : Layers) (a : ℚ) : IntervalIntegrable (p.value a) volume 0 1 := by
  induction p generalizing a with
  | last w => exact bandInt a 1 w
  | next b w tail ih => exact (bandInt a b w).add (ih b)

private theorem Layers.nonneg (p : Layers) (a : ℚ) (t : ℝ) : 0 ≤ p.value a t := by
  induction p generalizing a with
  | last w => exact bandNonneg a 1 w t
  | next b w tail ih => exact add_nonneg (bandNonneg a b w t) (ih b)

private theorem Layers.integral (p : Layers) (d y a : ℚ) (ok : p.check d y a = true) :
    (∫ t in (0:ℝ)..1, p.value a t) = (p.area a : ℝ) := by
  induction p generalizing a with
  | last w =>
    simp only [check,layerOK,decide_eq_true_eq] at ok
    simpa [value,area] using bandArea w ok.1 ok.2.1 ok.2.2.1
  | next b w tail ih =>
    simp only [check, Bool.and_eq_true,layerOK,decide_eq_true_eq] at ok
    simp only [value,area,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast]
    rw [intervalIntegral.integral_add (bandInt a b w) (tail.int b), ih b ok.2,
      bandArea w ok.1.1 ok.1.2.1 ok.1.2.2.1]
    push_cast
    rfl

private theorem Layers.covers (p : Layers) (d y a : ℚ) (ok : p.check d y a = true)
    (t : ℝ) (ht : (a:ℝ) ≤ t ∧ t ≤ 1) (hd : 0 ≤ d) (hy : 0 ≤ y) :
    ∃ w : ℕ, w < 2310 ∧ (1-2*(d:ℝ)*t)*y ≤ w ∧ (G24.wheel2310Cap w:ℝ) ≤ p.value a t := by
  have one (a b : ℚ) (w : ℕ) (h : layerOK d y a b w = true)
      (hm : (a:ℝ) ≤ t ∧ t ≤ (b:ℝ)) :
      w < 2310 ∧ (1-2*(d:ℝ)*t)*y ≤ w ∧ (G24.wheel2310Cap w:ℝ) ≤ band a b w t := by
    simp only [layerOK,decide_eq_true_eq] at h
    have hcost := (Rat.cast_le (K := ℝ)).mpr h.2.2.2.2
    push_cast at hcost
    have hdt : (2*(d:ℝ))*a ≤ (2*(d:ℝ))*t := mul_le_mul_of_nonneg_left hm.1
      (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hd))
    exact ⟨h.2.2.2.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left hdt 1)
      (Rat.cast_nonneg.mpr hy)).trans hcost,by
      rw [band, Set.indicator_of_mem (show t ∈ Set.Icc (a:ℝ) (b:ℝ) from hm)]⟩
  induction p generalizing a with
  | last w => exact ⟨w,one a 1 w ok (by simpa using ht)⟩
  | next b w tail ih =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨left,right⟩ := ok
    by_cases ht' : t ≤ (b:ℝ)
    · obtain ⟨h₁,h₂,h₃⟩ := one a b w left ⟨ht.1,ht'⟩
      exact ⟨w,h₁,h₂,h₃.trans (le_add_of_nonneg_right (tail.nonneg b t))⟩
    · obtain ⟨k,h₁,h₂,h₃⟩ := ih b right ⟨le_of_not_ge ht',ht.2⟩
      exact ⟨k,h₁,h₂,h₃.trans (le_add_of_nonneg_left (bandNonneg a b w t))⟩

def leafOK (p : Layers) (y : ℚ) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  decide (0 < r.lo ∧ 0 < r.tau ∧ 0 < r.delta ∧ r.delta ≤ 1/2 ∧
    0 ≤ r.a ∧ 3 ≤ r.tau*r.a*r.lo ∧ 0 ≤ e.lo ∧ e.lo ≤ e.hi ∧
    0 ≤ 1/2-r.tau*e.hi ∧ 0 ≤ r.curve*9*(r.U-1/3) ∧ 0 ≤ e.height ∧
    0 ≤ y ∧ (profileWidths r hi e).hi ≤ (1-r.delta)*y ∧
    lpAmp r e*r.tau*hi*p.area 0 ≤ e.height*(profileWidths r hi e).lo) &&
    p.check r.delta y 0

private theorem leafWheel (p : Layers) (y : ℚ) {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hh : r.hi = some hi) (ok : leafOK p y r hi e = true) : WheelCountJob r e := by
  simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,ht,hd,hd1,ha,hz,he0,he,hx,hm,hfee,hy,hhi,hpay⟩,hplan⟩ := ok
  intro n hn hc q mem
  let ell := (r.tau:ℝ)*logX n
  let x := (1-(r.delta:ℝ))*(2*n)/q
  have pos := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hell : 0 < ell := mul_pos pos ((Rat.cast_pos.mpr hl).trans_le hc.1)
  have hEll : ell ≤ (r.tau:ℝ)*hi := mul_le_mul_of_nonneg_left (hc.2 hi (by simp [hh])) pos.le
  have hq := (Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from mem.1)).pos
  have hqr : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have dg : (r.delta:ℝ) ≤ 1/2 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hd1
    push_cast at hh
    exact hh
  have dg' : (r.delta:ℝ) < 1 := by linarith
  have hg := profileWidth_bounds r hi e n q hn hc hh ht (by linarith) he hx mem
  have hh' := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hh'
  have high : (2*(n:ℝ))/(q:ℝ) ≤ y := by
    apply le_of_mul_le_mul_left (a := (1-(r.delta:ℝ))) _ (sub_pos.mpr dg')
    simpa only [← mul_div_assoc] using hg.2.trans hh'
  have hmass : quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) ≤ (p.area 0:ℝ) := by
    rw [← p.integral _ _ _ hplan]
    apply quotientMass_le_wheel_layers r n q 2310 _ hn hq (by decide) (Rat.cast_pos.mpr hd)
      (wheel2310.cutoff r n hc ht ha hz) _ (p.int 0)
    intro t ht'
    obtain ⟨w,hw,hw',hw''⟩ := p.covers r.delta y 0 hplan t (by simpa using ht') hd.le hy
    refine ⟨w,G24.wheel2310Cap w,?_,fun s => wheel2310.sound s w hw,hw''⟩
    apply (div_le_iff₀ hqr).mp
    rw [mul_div_assoc]
    have htt := mul_le_mul_of_nonneg_left ht'.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Rat.cast_nonneg.mpr hd.le))
    apply (mul_le_mul_of_nonneg_left high (by linarith only [dg,htt])).trans hw'
  have heq := mem.2
  rw [cut_exponential] at heq
  have tlo : (e.lo:ℝ) ≤ Real.log q / Real.log (r.kernel n).D := by
    change (e.lo:ℝ) ≤ Real.log q / Real.log (Real.exp ell)
    rw [Real.log_exp,le_div_iff₀ hell,mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) heq
  have hcoef := (Rat.cast_nonneg (K := ℝ)).mpr hm
  push_cast at hcoef
  have hA : (r.kernel n).W - (r.kernel n).w q ≤ (lpAmp r e:ℝ) := by
    dsimp only [lpAmp]
    push_cast
    apply sub_le_sub_left
    apply min_le_min le_rfl (min_le_min (sub_le_sub_right tlo _) _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr he0) tlo 2) hcoef
  have hA0 := sub_nonneg.mpr (min_le_left _ _ : (r.kernel n).w q ≤ (r.kernel n).W)
  have hmean : 0 ≤ (p.area 0:ℝ) := by
    rw [← p.integral _ _ _ hplan]
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => p.nonneg 0 t)
  have budget := (Rat.cast_le (K := ℝ)).mpr hpay
  push_cast at budget
  have pay : (lpAmp r e:ℝ)*(p.area 0:ℝ) ≤ x*e.height/ell := by
    apply (le_div_iff₀ hell).mpr
    calc
      _ ≤ (lpAmp r e:ℝ)*(p.area 0:ℝ)*((r.tau:ℝ)*hi) :=
        mul_le_mul_of_nonneg_left hEll (mul_nonneg (hA0.trans hA) hmean)
      _ = ((lpAmp r e:ℝ)*r.tau*hi)*(p.area 0:ℝ) := by ring
      _ ≤ _ := budget.trans ((mul_le_mul_of_nonneg_left hg.1
        (Rat.cast_nonneg.mpr hfee)).trans_eq (mul_comm ..))
  exact (mul_le_mul_of_nonneg_left hmass hA0).trans
    ((mul_le_mul_of_nonneg_right hA hmean).trans
      (pay.trans_eq (by dsimp [BandRow.unitMass,x,ell]; ring)))


def staircase (d y : ℚ) : List ℕ → ℕ → Layers
  | [], w => .last w
  | k :: ks, w => .next ((1-(k:ℚ)/y)/(2*d)) w (staircase d y ks k)

def Layers.atIndex (p : Layers) (y : ℚ) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some c, some h => leafOK p y (frozenRow i).band h (rowStep i c)
  | _, _ => false

theorem Layers.paid (p : Layers) (y : ℚ) (i : Fin 38) (j : ℕ)
    (ok : p.atIndex y i j = true) : PaidIndex i j := by
  intro c he n hn hc
  unfold Layers.atIndex at ok
  cases hb : (frozenRow i).band.hi with
  | none => simp [he,hb] at ok
  | some h =>
    have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
    have hk := (G21.band_geometry _ n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).1
    apply wheelCount_paid (leafWheel p y hb (by simpa [he,hb] using ok)) n hn hc hk
    intro q hq
    exact cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? he) hk hq.1 hq.2
#print axioms Layers.paid
end LegendreP2.Proofs.H25.WheelLayers2310
