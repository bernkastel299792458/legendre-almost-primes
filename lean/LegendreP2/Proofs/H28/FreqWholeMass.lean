import LegendreP2.Proofs.H28.FreqExpr
import LegendreP2.Proofs.G28.OddAxisMass
import LegendreP2.Proofs.G28.PrimeBlockCount
import Mathlib.NumberTheory.PrimeCounting

/-! Full exterior-prime and original odd-modulus masses in a hard slab.
The short-modulus and DC checks use the smallest of three prime-count
estimates on the exterior interval. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

def OddIntervalData.primeRate (D : OddIntervalData) : ℚ :=
  let y := D.tau*D.loL*D.qlo
  min ((63/50)/(D.tau*D.qhi*D.loL))
    (min (D.qhi/D.qlo-1+(42/100)/y^3) (D.halfDensity*dyadicMass D.depth))

def oddWholeExp (D : OddIntervalData) (v : OddSpectrum) (constant : Bool) : Expr :=
  let coefficient := D.tau*D.amplitude*D.primeRate/2 *
    (if constant then (51/100)*(10331/100000)/((v.order:ℚ)+1) else 64)
  let slope := D.tau*D.qhi+(if constant then D.tau*D.level else 0)-1/2
  .mul (.mul (.lit coefficient) (.var 0)) (.exp (.mul (.lit slope) (.var 0)))

def wholeFeeCheck (D : OddIntervalData) (v : OddSpectrum) (constant : Bool) : Bool :=
  Expr.checkLT 144 14 (fun _ => ⟨D.loL,D.hiL⟩) (oddWholeExp D v constant)
    (.lit (if constant then v.dc else v.small))

private theorem fullPrimeRate (h : LegendreInputs.PrimeEstimates) (Q : Finset ℕ) (x s : ℝ)
    (sp : 0 < s) (sx : s ≤ x) (mem : ∀ q ∈ Q, q.Prime ∧ (q:ℝ) ≤ Real.exp x) :
    (Q.card:ℝ) ≤ Real.exp x*((63/50)/s) := by
  have sub : Q ⊆ Nat.primesLE ⌊Real.exp x⌋₊ := by
    intro q hq
    have qs := mem q hq
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor qs.2,qs.1⟩
  have size := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at size
  have pi := h.count (Real.exp x) (Real.one_lt_exp_iff.mpr (sp.trans_le sx))
  rw [Real.log_exp] at pi
  apply (show (Q.card:ℝ) ≤ (Nat.primeCounting ⌊Real.exp x⌋₊:ℝ) by exact_mod_cast size).trans
  apply pi.le.trans
  rw [show (63/50:ℝ)*Real.exp x/x = Real.exp x*((63/50)/x) by ring]
  gcongr

theorem rowPrimeRate (D : OddIntervalData) (h : LegendreInputs.PrimeEstimates)
    (Q : Finset ℕ) (t : ℝ) (lo : (D.loL:ℝ) ≤ t) (hi : t ≤ (D.hiL:ℝ))
    (lp : 0 < D.loL) (tp : 0 < D.tau) (qp : 0 < D.qlo) (order : D.qlo ≤ D.qhi)
    (width : D.tau*D.hiL*(D.qhi-D.qlo) < (69/100)*D.depth)
    (tier : 23 ≤ D.tau*D.loL*D.qlo-7/10)
    (pr : ∀ q ∈ Q, q.Prime ∧ Real.exp ((D.tau:ℝ)*t*D.qlo) ≤ q ∧
      (q:ℝ) < Real.exp ((D.tau:ℝ)*t*D.qhi)) :
    (Q.card:ℝ) ≤ Real.exp ((D.tau:ℝ)*D.qhi*t)*(D.primeRate:ℝ) := by
  let ell := (D.tau:ℝ)*t
  let e := (D.tau:ℝ)*D.loL
  let l := (D.qlo:ℝ)
  let u := (D.qhi:ℝ)
  let s := e*l-7/10
  let T := Real.exp (ell*u)
  let P := Real.exp (ell*l)
  have tp' := (Rat.cast_pos (K:=ℝ)).mpr tp
  have ep : 0 < e := mul_pos tp' (Rat.cast_pos.mpr lp)
  have left : 0 < l := Rat.cast_pos.mpr qp
  have ord : l ≤ u := Rat.cast_le.mpr order
  have le : e ≤ ell := mul_le_mul_of_nonneg_left lo tp'.le
  have he : 0 < ell := ep.trans_le le
  have hs : 23 ≤ s := by
    simpa only [s,e,l,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr tier
  have w : (D.tau:ℝ)*D.hiL*(u-l) < (69/100)*(D.depth:ℝ) := by
    simpa only [u,l,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr width
  have cover : T/2^D.depth ≤ P := by
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^D.depth)]
    conv_rhs => rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul]
    change Real.exp (ell*u) ≤ Real.exp (ell*l)*Real.exp _
    rw [← Real.exp_add,Real.exp_le_exp]
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi tp'.le) (sub_nonneg.mpr ord)
    have b := mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_gt_d9] : (69/100:ℝ) ≤ Real.log 2)
      (Nat.cast_nonneg (α:=ℝ) D.depth)
    dsimp only [ell]
    nlinarith only [a,w,b]
  have half : s ≤ Real.log (P/2) := by
    dsimp only [P,s]
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp]
    linarith only [mul_le_mul_of_nonneg_right le left.le,Real.log_two_lt_d9]
  let all := (LegendreInputs.primesLT T).filter (fun q : ℕ => P ≤ (q:ℝ))
  have sub : Q ⊆ all := by
    intro q hq
    obtain ⟨p,lower,upper⟩ := pr q hq
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr upper,p⟩,lower⟩
  have card : (Q.card:ℝ) ≤ (all.card:ℝ) := by exact_mod_cast card_le_card sub
  have overall := fullPrimeRate h Q (ell*u) (e*u) (mul_pos ep (left.trans_le ord))
    (mul_le_mul_of_nonneg_right le (left.le.trans ord)) (fun q hq => ⟨(pr q hq).1,(pr q hq).2.2.le⟩)
  have whole := card.trans (expBlock_count h e ell l u ep le left ord (by dsimp [s] at hs; linarith))
  have dy := card.trans (dyadicPrime_count h P T s D.depth (Real.exp_pos _) (Real.exp_pos _)
    hs half cover (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ord he.le)))
  rw [show (D.tau:ℝ)*D.qhi*t = ell*u by dsimp [ell,u]; ring]
  simp only [OddIntervalData.primeRate,OddIntervalData.halfDensity,Rat.cast_min,Rat.cast_div,
    Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le,mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  refine le_min ?_ (le_min whole ?_)
  · convert overall using 1 <;> dsimp [ell,e,u] <;> ring
  · convert dy using 1 <;> dsimp only [s,e,l,T,u,ell] <;> ring

/-- Transfer both data-specified scalar fees to every original exterior
prime and the full odd-modulus support. The endpoint t is log(x). -/
theorem checkedWholeFees (D : OddIntervalData) (v : OddSpectrum)
    (rs : RosserAPI) (Q : Finset ℕ) (w : ℕ → ℝ)
    (t z : ℝ) (lo : (D.loL:ℝ) ≤ t) (hi : t ≤ (D.hiL:ℝ))
    (lp : 0 < D.loL) (tau : 0 < D.tau) (ap : 0 ≤ D.amplitude)
    (count : (Q.card:ℝ) ≤ Real.exp ((D.tau:ℝ)*D.qhi*t)*(D.primeRate:ℝ))
    (aw : ∀ q ∈ Q, |w q| ≤ D.amplitude)
    (level : 1000 ≤ Real.exp ((D.tau:ℝ)*D.level*t))
    (small : wholeFeeCheck D v false = true) (dc : wholeFeeCheck D v true = true) :
    let Y := Real.exp ((D.tau:ℝ)*D.level*t)
    let mass := 2*Real.exp (t/2)/((D.tau:ℝ)*t)
    (∑ q ∈ Q, |w q|)*64 ≤ mass*v.small ∧
      (∑ q ∈ Q, |w q|)*(∑ d ∈ oddModuli z, |oddAxisCoeff 463181 z Y d|) /
        ((v.order:ℝ)+1) ≤ mass*v.dc := by
  let u := (D.tau:ℝ)*D.qhi
  let b := (D.tau:ℝ)*D.level
  have tp := (Rat.cast_pos.mpr lp).trans_le lo
  have ep := mul_pos (Rat.cast_pos.mpr tau) tp
  have ap' := (Rat.cast_nonneg (K:=ℝ)).mpr ap
  have wg : (∑ q ∈ Q, |w q|) ≤ Real.exp (u*t)*(D.primeRate:ℝ)*D.amplitude :=
    (sum_le_sum aw).trans (by simpa only [sum_const,nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right count ap')
  have dm := oddAxis_mass rs z (Real.exp (b*t)) level
  have yc (c : Bool) (h : wholeFeeCheck D v c = true) :=
    Expr.checkLT_sound 144 14 (v := fun _ => t) (env := fun _ => ⟨D.loL,D.hiL⟩)
      (fun _ => ⟨lo,hi⟩) (oddWholeExp D v c) (.lit (if c then v.dc else v.small)) h
  have sm := (yc false small).le
  have cm := (yc true dc).le
  simp only [oddWholeExp,Bool.false_eq_true,ite_false,ite_true,Expr.denote,
    Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_natCast,Rat.cast_zero,
    Rat.cast_one,Rat.cast_ofNat,add_zero] at sm cm
  have factor (a : ℝ) : Real.exp ((a-1/2)*t) = Real.exp (a*t)/Real.exp (t/2) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [factor] at sm cm
  rw [add_mul,Real.exp_add] at cm
  constructor
  · apply (mul_le_mul_of_nonneg_right wg (by norm_num : (0:ℝ) ≤ 64)).trans
    rw [show 2*Real.exp (t/2)/((D.tau:ℝ)*t)*(v.small:ℝ) =
      2*Real.exp (t/2)*v.small/((D.tau:ℝ)*t) by ring,le_div_iff₀ ep]
    dsimp only [u] at *
    convert mul_le_mul_of_nonneg_left sm (show 0 ≤ 2*Real.exp (t/2) by positivity) using 1 <;>
      field_simp <;> ring
  · have prod := mul_le_mul wg dm (sum_nonneg fun _ _ => abs_nonneg _)
      ((sum_nonneg fun _ _ => abs_nonneg _).trans wg)
    apply (div_le_div_of_nonneg_right prod (by positivity)).trans
    rw [show 2*Real.exp (t/2)/((D.tau:ℝ)*t)*(v.dc:ℝ) =
      2*Real.exp (t/2)*v.dc/((D.tau:ℝ)*t) by ring,le_div_iff₀ ep]
    dsimp only [u,b] at *
    convert mul_le_mul_of_nonneg_left cm (show 0 ≤ 2*Real.exp (t/2) by positivity) using 1 <;>
      field_simp <;> ring

#print axioms checkedWholeFees
end
end LegendreP2.Proofs.H28
