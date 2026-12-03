import FrozenBasis
import LegendreP2.Proofs.Q7.Row00Pairs
import LegendreP2.Proofs.G28.SquareCells

namespace K1Square
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open H25 G25 Q7
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
abbrev r := K1Frozen.r0
def lo : ℚ := r.tau * r.lo
def hi : ℚ := r.tau * 372
def scalarOK (s : AbelStep) (g d m : ℚ) : Bool := decide
  (0 ≤ s.lo ∧ 0 < g ∧ 0 ≤ d ∧ 0 ≤ m ∧
    lpAmp r s * lo ≤ m * (g*lo + d) ∧ lpAmp r s * hi ≤ m * (g*hi + d))

theorem main_price {s : AbelStep} {rad cut g d m : ℚ} (check : scalarOK s g d m = true)
    (gram_lb : ∀ x : ℝ, ((ellLo r : ℚ) : ℝ) ≤ x →
        (g:ℝ)*x + d ≤ gram (gramSupport (Real.exp (rad*x)) (Real.exp (cut*x)))) :
    OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q:ℝ) →
      ((r.kernel n).W - (r.kernel n).w q) * (((1-(r.delta:ℝ))*(2*n)/q) *
        (1/gram (gramSupport (r.cut n rad) (r.cut n cut)))) ≤ r.unitMass n * m / q := by
  obtain ⟨hs,hg,hd,hm,hl,hu⟩ := of_decide_eq_true check
  intro n hn hc q hq hleft
  let x := (r.tau:ℝ) * logX n
  let G := gram (gramSupport (r.cut n rad) (r.cut n cut))
  have hr : RowFacts r 372 n := ⟨hn, by decide +kernel, by decide +kernel, rfl, by decide +kernel, hc⟩
  have xlo : (lo:ℝ) ≤ x := hr.ell_lo
  have xhi : x ≤ (hi:ℝ) := hr.ell_hi
  have lpos : (0:ℝ) < lo := Rat.cast_pos.mpr (by decide +kernel)
  have xpos := lpos.trans_le xlo
  have h0 : (0:ℝ) < (g:ℝ)*lo+d := add_pos_of_pos_of_nonneg (mul_pos (Rat.cast_pos.mpr hg) lpos) (Rat.cast_nonneg.mpr hd)
  have h1 : (0:ℝ) < (g:ℝ)*hi+d := add_pos_of_pos_of_nonneg (mul_pos (Rat.cast_pos.mpr hg) (xpos.trans_le xhi)) (Rat.cast_nonneg.mpr hd)
  have hx : (0:ℝ) < (g:ℝ)*x+d := add_pos_of_pos_of_nonneg (mul_pos (Rat.cast_pos.mpr hg) xpos) (Rat.cast_nonneg.mpr hd)
  have Gbound : (g:ℝ)*x+d ≤ G := by
    dsimp only [G]
    rw [Q7.cut_eq_exp, Q7.cut_eq_exp]
    simpa only [x, mul_comm (rad:ℝ) ((r.tau:ℝ)*logX n), mul_comm (cut:ℝ) ((r.tau:ℝ)*logX n)] using gram_lb x xlo
  have Gpos : 0 < G := hx.trans_le Gbound
  have a0 : (lpAmp r s:ℝ)*lo ≤ (m:ℝ)*((g:ℝ)*lo + d) := by exact_mod_cast hl
  have a1 : (lpAmp r s:ℝ)*hi ≤ (m:ℝ)*((g:ℝ)*hi + d) := by exact_mod_cast hu
  have hfrac := frac_le_max (α := (lpAmp r s:ℝ)) (β := 0) xlo xhi h0 h1
  simp only [add_zero] at hfrac
  have prod := (div_le_iff₀ hx).mp (hfrac.trans (max_le ((div_le_iff₀ h0).mpr a0) ((div_le_iff₀ h1).mpr a1)))
  have pg : (lpAmp r s:ℝ)*x ≤ (m:ℝ)*G := prod.trans (mul_le_mul_of_nonneg_left Gbound (Rat.cast_nonneg.mpr hm))
  have qq := (G22.mem_primesLT_iff.mp hq).1.pos
  have tlo : (s.lo:ℝ) ≤ Real.log q / Real.log (r.kernel n).D := by
    change (s.lo:ℝ) ≤ Real.log q / Real.log (Real.exp x)
    rw [Real.log_exp,le_div_iff₀ xpos,mul_comm]
    rw [G25.cut_exponential] at hleft
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hleft
  have hcoef : 0 ≤ (r.curve:ℝ)*9*((r.U:ℝ)-1/3) := by
    have c := (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel : 0 ≤ r.curve*9*(r.U-1/3))
    push_cast at c
    exact c
  have amp : (r.kernel n).W - (r.kernel n).w q ≤ (lpAmp r s:ℝ) := by
    dsimp only [lpAmp]
    push_cast
    apply sub_le_sub_left
    apply min_le_min le_rfl (min_le_min (sub_le_sub_right tlo _) _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hs) tlo 2) hcoef
  have rate : ((r.kernel n).W - (r.kernel n).w q) / G ≤ m / x :=
    (div_le_div_iff₀ Gpos xpos).mpr ((mul_le_mul_of_nonneg_right amp xpos.le).trans pg)
  have mass : 0 ≤ (1-(r.delta:ℝ))*(2*n)/(q:ℝ) := by
    have hd1 : (r.delta:ℝ) ≤ 1 := by exact_mod_cast (by decide +kernel : r.delta ≤ 1)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hd1) (by positivity)) (Nat.cast_nonneg _)
  calc
    _ = ((1 - (r.delta:ℝ))*(2*n)/q) * (((r.kernel n).W-(r.kernel n).w q)/G) := by dsimp [G]; ring
    _ ≤ ((1 - (r.delta:ℝ))*(2*n)/q) * (m/x) := mul_le_mul_of_nonneg_left rate mass
    _ = _ := by unfold BandRow.unitMass; dsimp [x]; ring

end
end K1Square
