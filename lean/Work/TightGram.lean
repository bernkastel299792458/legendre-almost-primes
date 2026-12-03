import RestrictedPlan
namespace K1Next.Wide.TightGram
open LegendreP2.Skeleton LegendreP2.Proofs G28 LegendreP2.Interval LegendreInputs
noncomputable section
set_option maxHeartbeats 0
private def inflation : ℚ := 1+1/10^25

def slabOK (rad cut lo hi gain : ℚ) (v : GramWitness) : Prop :=
  let E := v.tier/(cut*lo)^3
  let loss := rad*v.logUpper-(rad-cut)+(rad-cut)*E
  let d := 1.332 - 12*v.expError - inflation*1.48*(v.logUpper+E)
  0 < cut ∧ cut ≤ rad ∧ 0 < lo ∧ lo ≤ hi ∧ 60 ≤ cut*lo ∧
    ((23 ≤ cut*lo ∧ v.tier = 0.42) ∨ (11 ≤ cut*lo ∧ v.tier = 2)) ∧
    rad ≤ cut*(expPoint 36 v.logUpper).lo ∧ v.expAt ≤ rad*lo/3 ∧
    (expPoint 18 (-v.expAt)).hi ≤ v.expError ∧
    0 ≤ loss ∧ 0 ≤ v.logUpper+E ∧ 0 ≤ d ∧ (gain+inflation*loss)*hi ≤ d

instance (rad cut lo hi gain : ℚ) (v : GramWitness) :
    Decidable (slabOK rad cut lo hi gain v) := by
  unfold slabOK
  infer_instance

theorem slabLower (h : PrimeEstimates) (sq : SelbergAPI)
    (rad cut lo hi gain : ℚ) (v : GramWitness)
    (ok : slabOK rad cut lo hi gain v) (ell : ℝ)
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
  have e21 : (10000000000000000000000001:ℝ) < Real.exp 60 := by interval_cert 100 32
  have expA := e21.trans_le (Real.exp_le_exp.mpr (cmin'.trans cl))
  have infpos : 0 ≤ Real.exp a/(Real.exp a-1) := div_nonneg (Real.exp_pos _).le (by linarith)
  have infle : Real.exp a/(Real.exp a-1) ≤ (inflation:ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < Real.exp a-1)]
    norm_num [inflation]; linarith only [expA]
  have l1 := cast_le lg
  push_cast at l1
  have l2 := mul_le_mul_of_nonneg_left (expPoint_sound 36 v.logUpper).1 cp.le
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

def slopeRate (rad cut lo gain : ℚ) (v : GramWitness) : ℚ :=
  gain+(inflation)*(rad*v.logUpper-(rad-cut)+(rad-cut)*(v.tier/(cut*lo)^3))

theorem rayLower (pe : LegendreInputs.PrimeEstimates) (rad cut lo gain : ℚ) (v : GramWitness)
    (ok : slabOK rad cut lo lo gain v) (slope : slopeRate rad cut lo gain v ≤ 0)
    (ell : ℝ) (hl : (lo:ℝ)≤ell) :
    ((rad:ℝ)+gain)*ell ≤ gram (gramSupport (Real.exp (rad*ell)) (Real.exp (cut*ell))) := by
  let hi : ℚ := ⌈ell⌉₊
  have endR : ell ≤ (hi:ℝ) := by simpa [hi] using Nat.le_ceil ell
  have endQ : lo ≤ hi := Rat.cast_le.mp (hl.trans endR)
  apply slabLower pe H25.squareAPI rad cut lo hi gain v _ ell hl endR
  obtain ⟨a,b,c,_,d,e,f,g,h,i,j,k,l⟩ := ok
  refine ⟨a,b,c,endQ,d,e,f,g,h,i,j,k,?_⟩
  exact (mul_le_mul_of_nonpos_left endQ slope).trans l


open Real
theorem bounded (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (rad cut gain top : ℚ) (w : GramWitness) (endpoint : r.hi=some top)
    (ck : slabOK rad cut (r.tau*r.lo) (r.tau*top) gain w) :
    restrictedSlope r rad cut gain := by
  intro n hn hc
  let ell := (r.tau:ℝ)*logX n
  have e0 : ((r.tau*r.lo:ℚ):ℝ) ≤ ell := by
    push_cast; exact mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr ha.2.1.le)
  have e1 : ell ≤ ((r.tau*top:ℚ):ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (hc.2 top (by simp [endpoint])) (Rat.cast_nonneg.mpr ha.2.1.le)
  have slope := slabLower pe H25.squareAPI rad cut _ _ gain w ck ell e0 e1
  have c (v : ℚ) : r.cut n v=exp ((v:ℝ)*ell) := by
    change exp _ ^ (v:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp,mul_comm]
  simpa only [c] using slope

theorem ray (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (rad cut gain : ℚ) (w : GramWitness)
    (ck : slabOK rad cut (r.tau*r.lo) (r.tau*r.lo) gain w)
    (decay : slopeRate rad cut (r.tau*r.lo) gain w ≤ 0) :
    restrictedSlope r rad cut gain := by
  intro n hn hc
  let ell := (r.tau:ℝ)*logX n
  have e0 : ((r.tau*r.lo:ℚ):ℝ) ≤ ell := by
    push_cast; exact mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr ha.2.1.le)
  have slope := rayLower pe rad cut (r.tau*r.lo) gain w ck decay ell e0
  have c (v : ℚ) : r.cut n v=exp ((v:ℝ)*ell) := by
    change exp _ ^ (v:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp,mul_comm]
  simpa only [c] using slope


#print axioms bounded
#print axioms ray
end
end K1Next.Wide.TightGram
