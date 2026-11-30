import LegendreP2.Proofs.G28.RestrictedPrice
import LegendreP2.Interval.Tactic

/-! S7 §2. Restricted Gram lower slopes on a closed interval of log D.
Bound log(rad/cut) and the small exponential at rational witnesses.
The left endpoint controls the prime-prefix error and the right endpoint
controls the nonnegative intercept divided by log D. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton LegendreP2.Interval LegendreInputs

private def inflation : ℚ := 1 + 1/1000000000

structure GramWitness where
  logUpper : ℚ
  expAt : ℚ
  expError : ℚ
  tier : ℚ

def restrictedSlabOK (rad cut lo hi gain : ℚ) (v : GramWitness) : Prop :=
  let E := v.tier/(cut*lo)^3
  let loss := rad*v.logUpper-(rad-cut)+(rad-cut)*E
  let d := 1.332 - 12*v.expError - inflation*1.48*(v.logUpper+E)
  0 < cut ∧ cut ≤ rad ∧ 0 < lo ∧ lo ≤ hi ∧ 21 ≤ cut*lo ∧
    ((23 ≤ cut*lo ∧ v.tier = 0.42) ∨ (11 ≤ cut*lo ∧ v.tier = 2)) ∧
    rad ≤ cut*(expPoint 16 v.logUpper).lo ∧ v.expAt ≤ rad*lo/3 ∧
    (expPoint 18 (-v.expAt)).hi ≤ v.expError ∧
    0 ≤ loss ∧ 0 ≤ v.logUpper+E ∧ 0 ≤ d ∧ (gain+inflation*loss)*hi ≤ d

instance (rad cut lo hi gain : ℚ) (v : GramWitness) :
    Decidable (restrictedSlabOK rad cut lo hi gain v) := by
  unfold restrictedSlabOK
  infer_instance

theorem restrictedSlab_lower (h : PrimeEstimates) (sq : SelbergAPI)
    (rad cut lo hi gain : ℚ) (v : GramWitness)
    (ok : restrictedSlabOK rad cut lo hi gain v) (ell : ℝ)
    (hl : (lo:ℝ) ≤ ell) (hh : ell ≤ (hi:ℝ)) :
    ((rad:ℝ)+gain)*ell ≤ gram (gramSupport (Real.exp (rad*ell)) (Real.exp (cut*ell))) := by
  obtain ⟨cutpos, order, lopos, _, cmin, tier, lg, ex, exerr, loss0, log0, d0, price⟩ := ok
  have cast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr h
  have cp : 0 < (cut:ℝ) := Rat.cast_pos.mpr cutpos
  have order' := cast_le order
  have rp : 0 < (rad:ℝ) := cp.trans_le order'
  have lp : 0 < (lo:ℝ) := Rat.cast_pos.mpr lopos
  have ep := lp.trans_le hl
  have cl := mul_le_mul_of_nonneg_left hl cp.le
  have rl := mul_le_mul_of_nonneg_left hl rp.le
  have cmin' := cast_le cmin
  push_cast at cmin'
  let a : ℝ := cut*ell
  let b : ℝ := rad*ell
  have ap : 0 < a := mul_pos cp ep
  have bp : 0 < b := mul_pos rp ep
  have ht : GramTier a v.tier := by
    rcases tier with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; exact ⟨(by exact_mod_cast t : (23:ℝ) ≤ (cut:ℝ)*lo).trans cl, by rw [ht]; norm_num⟩
    · right; exact ⟨(by exact_mod_cast t : (11:ℝ) ≤ (cut:ℝ)*lo).trans cl, by rw [ht]; norm_num⟩
  have Epos : 0 ≤ (v.tier:ℝ) := by rcases ht with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> norm_num
  let E := (v.tier:ℝ)/((cut:ℝ)*lo)^3
  have Ebd : (v.tier:ℝ)/a^3 ≤ E := div_le_div_of_nonneg_left Epos (by positivity) (by
    exact pow_le_pow_left₀ (mul_nonneg cp.le lp.le) cl 3)
  have inf0 : 0 ≤ (inflation:ℝ) := by norm_num [inflation]
  have e21 : (1000000001:ℝ) < Real.exp 21 := by interval_cert 24 8
  have expA := e21.trans_le (Real.exp_le_exp.mpr (cmin'.trans cl))
  have infpos : 0 ≤ Real.exp a/(Real.exp a-1) := div_nonneg (Real.exp_pos _).le (by linarith)
  have infle : Real.exp a/(Real.exp a-1) ≤ (inflation:ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < Real.exp a-1)]
    norm_num [inflation]; linarith only [expA]
  have l1 := cast_le lg
  push_cast at l1
  have l2 := mul_le_mul_of_nonneg_left (expPoint_sound 16 v.logUpper).1 cp.le
  have lb : Real.log b - Real.log a ≤ (v.logUpper:ℝ) := by
    rw [← Real.log_div bp.ne' ap.ne', Real.log_le_iff_le_exp (div_pos bp ap), div_le_iff₀ ap]
    dsimp [a,b]
    nlinarith only [mul_le_mul_of_nonneg_right (l1.trans l2) ep.le]
  have x1 := cast_le ex
  have x2 := cast_le exerr
  push_cast at x1
  have exb : (Real.exp b)^(-(1/3:ℝ)) ≤ v.expError := by
    rw [← Real.exp_mul]
    have e := (expPoint_sound 18 (-v.expAt)).2
    push_cast at e
    exact (Real.exp_le_exp.mpr (by dsimp [b]; linarith only [rl,x1])).trans (e.trans x2)
  let g := (rad:ℝ)*v.logUpper-(rad-cut)+(rad-cut)*E
  let d := 1.332 - 12*(v.expError:ℝ) - inflation*1.48*((v.logUpper:ℝ)+E)
  have hg := cast_le loss0
  have hlg := cast_le log0
  have hd := cast_le d0
  have paid := cast_le price
  push_cast at hg hlg hd paid
  change 0 ≤ g at hg
  change 0 ≤ d at hd
  change ((gain:ℝ)+inflation*g)*(hi:ℝ) ≤ d at paid
  have cap : ((gain:ℝ)+inflation*g)*ell ≤ d := by
    by_cases pos : 0 ≤ (gain:ℝ)+inflation*g
    · exact (mul_le_mul_of_nonneg_left hh pos).trans paid
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) ep.le).trans hd
  have diff : 0 ≤ b-a := sub_nonneg.mpr (mul_le_mul_of_nonneg_right order' ep.le)
  have area : b*(Real.log b - Real.log a) - (b-a) + (b-a)*((v.tier:ℝ)/a^3) +
      1.48*(Real.log b - Real.log a + (v.tier:ℝ)/a^3) ≤ ell*g + 1.48*((v.logUpper:ℝ)+E) := by
    dsimp only [g]
    have m := mul_le_mul_of_nonneg_left lb bp.le
    have n := mul_le_mul_of_nonneg_left Ebd diff
    dsimp only [a,b] at m n ⊢
    nlinarith only [m,n,lb,Ebd]
  have caps : 0 ≤ ell*g + 1.48*((v.logUpper:ℝ)+E) :=
    add_nonneg (mul_nonneg ep.le hg) (mul_nonneg (by norm_num) hlg)
  have cost := (mul_le_mul_of_nonneg_left area infpos).trans
    (mul_le_mul_of_nonneg_right infle caps)
  have base := restrictedGram_price h sq a b v.tier ht (sub_nonneg.mp diff)
  dsimp only [d] at cap
  change _ ≤ gram (gramSupport (Real.exp b) (Real.exp a))
  apply le_trans _ base
  dsimp only [b] at cost exb ⊢
  nlinarith only [cap, exb, cost]

end LegendreP2.Proofs.G28
