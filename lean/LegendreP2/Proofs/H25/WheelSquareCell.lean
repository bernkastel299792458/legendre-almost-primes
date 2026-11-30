import LegendreP2.Proofs.H25.WheelSquareSupport
import LegendreP2.Proofs.G12.Support
import LegendreP2.Proofs.G25.WheelRange

/-! S9 §5. Check a frozen cell using a fixed support. A positive lower
width w is supplied in units of (1-δ)2n/q. All price comparisons are rational. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval Finset
noncomputable section

def squareCellCheck (d : SquareData) (r : BandRow) (b : ℚ) (e : AbelStep) (w : ℚ) : Bool :=
  let amp := r.U-r.V-min (r.U-r.V) (min (e.lo-r.V) (r.curve*9*(r.U-1/3)*e.lo^2))
  decide (0 < r.tau ∧ 0 < r.delta ∧ r.delta ≤ 1/2 ∧ d.ellMin ≤ r.tau*r.lo ∧
    d.vMin ≤ r.V ∧ 0 ≤ r.a ∧ 0 ≤ e.lo ∧ e.lo ≤ e.hi ∧ e.hi ≤ 1 ∧
    0 ≤ 1/2-r.tau*e.hi ∧ 0 ≤ r.curve*9*(r.U-1/3) ∧ amp ≤ d.K ∧
    (d.zMin:ℚ) ≤ (expPoint 16 (d.ellMin*r.a)).lo ∧
    (d.C:ℚ) ≤ (expPoint 16 (d.ellMin*e.lo)).lo ∧
    (d.C:ℚ) ≤ (expPoint 16 (d.ellMin*((1-e.hi)/2))).lo ∧
    0 < w ∧ w ≤ (profileWidths r b e).lo ∧
    d.K*(1/d.gramMin + (1-r.delta)*d.momentMax^2/(4*r.delta*w^2))*(r.tau*b) ≤ e.height)

private theorem expLower (a x : ℚ) (h : a ≤ (expPoint 16 x).lo) :
    (a:ℝ) ≤ Real.exp (x:ℝ) := (Rat.cast_le.mpr h).trans (expPoint_sound 16 x).1

private theorem normalizedSquare (h q ell upper δ K M G g x w H E : ℝ)
    (hh : 0 < h) (hq : 0 < q) (hl : 0 < ell) (hu : ell ≤ upper)
    (hd : 0 < δ) (hd1 : δ < 1) (hK : 0 ≤ K) (hg : 0 < g) (hG : g ≤ G)
    (hx : x = (1-δ)*h/q) (hw : 0 < w) (hwidth : w ≤ x)
    (hE : E ≤ q/(4*δ*h)*M^2)
    (hpay : K*(1/g+(1-δ)*M^2/(4*δ*w^2))*upper ≤ H) :
    K*(x/G+E) ≤ ((1-δ)*h/ell)*H/q := by
  have hxp := hw.trans_le hwidth
  have hGp := hg.trans_le hG
  have heq : q/(4*δ*h)*M^2 = x*((1-δ)*M^2/(4*δ*x^2)) := by
    rw [hx]; field_simp <;> ring
  have he : (1-δ)*M^2/(4*δ*x^2) ≤ (1-δ)*M^2/(4*δ*w^2) :=
    div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hd1.le) (sq_nonneg _))
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hwidth 2) (by positivity))
  have hm : x/G+E ≤ x*(1/g+(1-δ)*M^2/(4*δ*w^2)) := by
    rw [mul_add]
    apply add_le_add
    · simpa only [div_eq_mul_inv,one_mul] using
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hg hG) hxp.le
    · exact hE.trans (heq.trans_le (mul_le_mul_of_nonneg_left he hxp.le))
  have hB : 0 ≤ K*(1/g+(1-δ)*M^2/(4*δ*w^2)) :=
    mul_nonneg hK (add_nonneg (by positivity) (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hd1.le) (sq_nonneg _)) (by positivity)))
  have hp := (mul_le_mul_of_nonneg_left hu hB).trans hpay
  have hh' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hl).mpr hp) hxp.le
  calc
    _ ≤ K*(x*(1/g+(1-δ)*M^2/(4*δ*w^2))) := mul_le_mul_of_nonneg_left hm hK
    _ = x*(K*(1/g+(1-δ)*M^2/(4*δ*w^2))) := by ring
    _ ≤ x*(H/ell) := hh'
    _ = _ := by rw [hx]; ring

theorem squareCell_paid_withPhase (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    (M : ℕ) {r : BandRow} {b : ℚ} {e : AbelStep} {w : ℚ} (hb : r.hi = some b)
    (ok : squareCellCheck { d with momentMax := M } r b e w = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (phase : ∀ q : ℕ, 0 < q → 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 →
      squarePhase r n q (gramSupport d.R d.C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  simp only [squareCellCheck, decide_eq_true_eq] at ok
  obtain ⟨ht,hd,hd1,hl,hv,ha,he0,he,he1,hwcoef,hamcoef,hamp,hz,hqlo,hsqrt,hw,hwlo,hpay⟩ := ok
  let k := r.kernel n
  let ell := (r.tau:ℝ)*logX n
  have hL := mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr ht.le : (0:ℝ) ≤ r.tau)
  have hElo : (d.ellMin:ℝ) ≤ ell := ((by exact_mod_cast hl :
    (d.ellMin:ℝ) ≤ (r.tau:ℝ)*r.lo)).trans hL
  have hell := facts.logPos.trans_le hElo
  have hEhi : ell ≤ (r.tau:ℝ)*b := mul_le_mul_of_nonneg_left
    (hc.2 b (by simp [hb])) (Rat.cast_nonneg.mpr ht.le)
  have hd' := (Rat.cast_pos (K := ℝ)).mpr hd
  have hd1' : (r.delta:ℝ) ≤ 1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hd1
  have hRad : (1:ℝ) < d.R := by exact_mod_cast facts.radius
  intro q hp hlow
  have mem : InCell r n e q := ⟨hp,hlow⟩
  obtain ⟨hzq,hy⟩ := domain q mem
  have prime := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp)
  have hqp : 0 < (q:ℝ) := Nat.cast_pos.mpr prime.pos
  have hhigh : (q:ℝ) < r.cut n e.hi := Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hp)
  rw [cut_exponential] at hhigh hlow
  change Real.exp (ell*(e.lo:ℝ)) ≤ q at hlow
  change (q:ℝ) < Real.exp (ell*(e.hi:ℝ)) at hhigh
  have hlog : Real.log k.D = ell := Real.log_exp _
  have tq : (e.lo:ℝ) ≤ Real.log q / Real.log k.D := by
    rw [hlog,le_div_iff₀ hell,mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlow
  have coef := (Rat.cast_nonneg (K := ℝ)).mpr hamcoef
  push_cast at coef
  have amp' := (Rat.cast_le (K := ℝ)).mpr hamp
  push_cast at amp'
  have ramp : k.W-k.w q ≤ (d.K:ℝ) := by
    apply le_trans _ amp'
    apply sub_le_sub_left
    apply min_le_min le_rfl (min_le_min (sub_le_sub_right tq _) _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr he0) tq 2) coef
  have lowExp (m : ℕ) (u : ℚ) (hu : 0 ≤ u) (ok : (m:ℚ) ≤ (expPoint 16 (d.ellMin*u)).lo) :
      (m:ℝ) ≤ Real.exp (ell*(u:ℝ)) := by
    have h := expLower _ _ ok
    push_cast at h
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hElo (Rat.cast_nonneg.mpr hu)))
  have zmin : (d.zMin:ℝ) ≤ k.z := by
    change _ ≤ r.cut n r.a
    rw [cut_exponential]
    exact lowExp _ _ ha hz
  have cq := (lowExp _ _ he0 hqlo).trans hlow
  have cs := lowExp _ _ (div_nonneg (sub_nonneg.mpr he1) (by decide)) hsqrt
  push_cast at cs
  have cc : (d.C:ℝ) ≤ k.cut q := by
    apply le_max_of_le_right
    apply le_min cq
    apply Real.le_sqrt_of_sq_le ((le_div_iff₀ hqp).mpr ?_)
    change (d.C:ℝ)^2*q ≤ Real.exp ell
    have hh := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) cs 2) hhigh.le
      hqp.le (sq_nonneg _)
    refine hh.trans_eq ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  let S := gramSupport d.R d.C
  have zero : quotientMass r n q (residualPairs k q d.R d.C d.K) = 0 := by
    rw [residualPairs_price r n q prime.pos hk hy _ _ _ ramp]
    apply sum_eq_zero
    intro p pm
    have wt : k.w p ≤ Real.log p / d.ellMin - d.vMin := by
      apply (min_le_right ..).trans
      apply (min_le_left ..).trans
      change Real.log p / Real.log k.D - (r.V:ℝ) ≤ _
      rw [hlog]
      exact sub_le_sub (div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) facts.logPos hElo)
        (Rat.cast_le.mpr hv)
    rw [facts.pair k q p zmin wt pm, zero_mul]
  have split := charge_le_square_and_pairs api r n q hk ⟨prime,hzq,hy⟩
    _ _ _ hRad ⟨Nat.cast_pos.mpr facts.cutoff,cc⟩ ramp
  rw [zero,add_zero,squarePart_price api r n q hn prime.pos ⟨hd'.le,hd1'⟩ _ _ _ hRad] at split
  apply split.trans
  have hphase := phase q prime.pos ⟨hd',hd1'⟩
  have width := (profileWidth_bounds r b e n q hn hc hb ht (by linarith) he hwcoef mem).1
  have pay := (Rat.cast_le (K := ℝ)).mpr hpay
  push_cast at pay
  unfold BandRow.unitMass
  exact normalizedSquare _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity) hqp hell hEhi
    hd' (by linarith) facts.ampNonneg facts.gramPos facts.gram rfl (Rat.cast_pos.mpr hw)
    ((Rat.cast_le.mpr hwlo).trans width) hphase pay

theorem squareCell_paid (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    {r : BandRow} {b : ℚ} {e : AbelStep} {w : ℚ} (hb : r.hi = some b)
    (ok : squareCellCheck d r b e w = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  apply squareCell_paid_withPhase api d facts d.momentMax hb ok n hn hc hk _ domain
  intro q hq hd
  have hR : (1:ℝ) < d.R := by exact_mod_cast facts.radius
  have hs := (le_abs_self _).trans (squarePhase_le_supportMoment api r n q hn hq hd
    (gramSupport d.R d.C) (G12.support_divClosed hR))
  have hmoment := pow_le_pow_left₀ (sum_nonneg (fun i _ => Nat.cast_nonneg i)) facts.moment 2
  exact hs.trans (mul_le_mul_of_nonneg_left hmoment
    (div_nonneg (Nat.cast_nonneg _) (by have := hd.1; positivity)))

end
end LegendreP2.Proofs.H25
