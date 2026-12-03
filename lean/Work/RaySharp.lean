import LegendreP2.Proofs.G28.Priority950
import LegendreP2.Proofs.G28.PairBudget
import LegendreP2.Proofs.G28.OddRates
import LegendreP2.Proofs.G13.FullGram
import LegendreP2.Proofs.G26.TailPower
import LegendreP2.Proofs.Q7.PairSound
import LegendreP2.Final.K1Rows
import LegendreP2.Interval.Tactic

namespace K1Tail.Ray
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 G25 Finset Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
abbrev r := G27.s5Row 8
theorem ledger : plan950.check r = true := G28.plan950_check
theorem admissible : r.Admissible := by decide +kernel
theorem degree : r.DegreeOK := (rowsGeometry k1RowsChecked r (by decide +kernel)).2

theorem quotient_eq (r : BandRow) (n q : ℕ) (hq : 0<q) (f : ℕ→ℝ) :
    G28.quotientTotal r n q f = G25.quotientMass r n q f := by
  classical
  unfold G28.quotientTotal weightedTotal G25.quotientMass
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun m _ => m/q) (fun v _ => v*q) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h,hd⟩ := mem_filter.mp hm
    apply (quotient_mem_iff n q _ hq).mpr
    rwa [Nat.div_mul_cancel hd]
  · intro v hv
    exact mem_filter.mpr ⟨(quotient_mem_iff n q v hq).mp hv,dvd_mul_left q v⟩
  · intro m hm
    exact Nat.div_mul_cancel (mem_filter.mp hm).2
  · intro v _
    exact Nat.mul_div_cancel v hq
  · intro m hm
    rw [Nat.div_mul_cancel (mem_filter.mp hm).2]

theorem cardinal (R : ℝ) (hR : 1<R) : ((gramSupport R R).card:ℝ) ≤ R := by
  have ss : gramSupport R R ⊆ Ico 1 ⌈R⌉₊ := by
    intro k hk
    exact mem_Ico.mpr ⟨(mem_filter.mp hk).2.1,mem_range.mp (mem_filter.mp hk).1⟩
  have hc := card_le_card ss
  rw [Nat.card_Ico] at hc
  have pos : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have h := Nat.ceil_lt_add_one (by linarith : 0≤R)
  have cast := (Nat.cast_le (α:=ℝ)).mpr hc
  rw [Nat.cast_sub (by omega : 1≤⌈R⌉₊),Nat.cast_one] at cast
  linarith

theorem sharp (n q : ℕ) (hn : 1≤n) (hq : 0<q) (R : ℝ) (hR : 1<R)
    (hz : R ≤ (r.kernel n).z) :
    quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) ≤
        (2*n/q)*(1/log R) + R^2 := by
  let S := gramSupport R R
  have closed : divClosed S := Q7.support_divClosed hR
  have ct : ∀ e∈S, ∀ p∈e.primeFactors, (p:ℝ)<(r.kernel n).z := fun e he p hp =>
    ((mem_filter.mp he).2.2.2 p hp).trans_le hz
  have raw := pairSift_le_gram_norm H25.squareAPI r n q (r.kernel n).z S closed hn hq rfl ct
  rw [quotient_eq r n q hq] at raw
  apply raw.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.log_pos hR) (G13.full_gram R hR.le).1) (by positivity)
  · exact (lcmAbs_le_card_sq H25.squareAPI S closed).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (cardinal R hR) 2)

def beta (s : AbelStep) (gap : ℚ) : ℚ := (1/2-r.tau*s.hi-gap)/2
def ok (s : AbelStep) (gap E : ℚ) := decide (0 < beta s gap ∧ beta s gap ≤ r.tau*r.a ∧
  0 ≤ s.lo ∧ r.a ≤ s.lo ∧ s.hi ≤ r.U ∧ oddAmplitude r s.lo * (r.tau/beta s gap+E) ≤ s.height)

theorem subtotal (s : AbelStep) (gap start E : ℚ) (hstart : 0<start)
    (hgap : 0 ≤ gap ∧ 1≤gap*start)
    (endpoint : (r.tau:ℝ)/2*(start:ℝ)*exp (-(gap:ℝ)*(start:ℝ)) ≤ (E:ℝ))
    (chk : ok s gap E=true) (n q : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (hL : (start:ℝ)≤logX n)
    (qm : q∈LegendreInputs.primesLT (r.cut n s.hi)) (qlo : r.cut n s.lo ≤ (q:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*s.height/q := by
  obtain ⟨bpos,bsmall,s0,sm,sx,price⟩ := of_decide_eq_true chk
  let L := logX n
  let b := (beta s gap : ℝ)
  let R := exp (b*L)
  let H : ℝ := 2*n/q
  let ℓ : ℝ := (r.tau:ℝ)*L
  have τ : (0:ℝ) < r.tau := Rat.cast_pos.mpr (by decide +kernel)
  have Lpos : 0<L := ((Rat.cast_pos (K:=ℝ)).mpr hstart).trans_le hL
  have ℓpos : 0<ℓ := mul_pos τ Lpos
  have bp : 0<b := Rat.cast_pos.mpr bpos
  have Rbig : 1<R := Real.one_lt_exp_iff.mpr (mul_pos bp Lpos)
  have Rz : R ≤ (r.kernel n).z := by
    change exp (b*L) ≤ r.cut n r.a
    rw [Q7.cut_eq_exp]
    have hh := (Rat.cast_le (K:=ℝ)).mpr bsmall
    push_cast at hh
    apply Real.exp_le_exp.mpr
    calc b*L ≤ ((r.tau:ℝ)*r.a)*L := mul_le_mul_of_nonneg_right hh Lpos.le
         _ = _ := by dsimp [L]; ring
  have qp := (G22.mem_primesLT_iff.mp qm).1.pos
  have hqu := (G22.mem_primesLT_iff.mp qm).2
  have kp := (G21.band_geometry r n hn hc admissible degree).1
  have zq : (r.kernel n).z ≤ q := le_trans
    (Real.rpow_le_rpow_of_exponent_le kp.base.le (Rat.cast_le.mpr sm)) qlo
  have yq : (q:ℝ)<(r.kernel n).y := hqu.trans_le (Real.rpow_le_rpow_of_exponent_le kp.base.le (Rat.cast_le.mpr sx))
  have amp := G28.amplitude_le r n q s kp qp s0 qlo
  have a0 := sub_nonneg.mpr (min_le_left _ _ : (r.kernel n).w q ≤ (r.kernel n).W)
  have Hpos : 0 ≤ H := by dsimp only [H]; positivity
  have raw := (G25.wheel_amplitude_bound r n q qp kp zq yq).trans
    (mul_le_mul_of_nonneg_left (sharp n q hn qp R Rbig Rz) a0)
  have tail := G26.tail_power ((r.tau:ℝ)/2) (gap:ℝ) (start:ℝ) L 1 (by positivity)
    (Rat.cast_nonneg.mpr hgap.1) (Rat.cast_pos.mpr hstart) hL (by exact_mod_cast hgap.2)
  simp only [pow_one] at tail
  have norm : R^2*ℓ ≤ H*(E:ℝ) := by
    have qreal := hqu.le
    rw [Q7.cut_eq_exp] at qreal
    have expn := Q7.exp_half_logX n hn
    have coeff : 2*b+(r.tau:ℝ)*s.hi = 1/2-(gap:ℝ) := by
      dsimp [b,beta]
      push_cast; ring
    have comb : R^2*exp ((r.tau:ℝ)*logX n*s.hi) = exp (-(gap:ℝ)*L)*(n:ℝ) := by
      rw [←expn,←Real.exp_add]
      dsimp only [R,L]
      rw [pow_two,←Real.exp_add,←Real.exp_add]
      congr 1; linear_combination (logX n)*coeff
    change _ ≤ (2*n/q)*(E:ℝ)
    rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr qp)]
    have x := mul_le_mul_of_nonneg_left qreal (sq_nonneg R)
    rw [comb] at x
    have scaled := mul_le_mul_of_nonneg_right (tail.trans endpoint) (by positivity : (0:ℝ) ≤ 2*n)
    have step := mul_le_mul_of_nonneg_right x ℓpos.le
    dsimp only [ℓ] at step
    calc R^2*ℓ*q = R^2*q*((r.tau:ℝ)*L) := by dsimp [ℓ]; ring
         _ ≤ exp (-(gap:ℝ)*L)*n*((r.tau:ℝ)*L) := step
         _ ≤ 2*n*(E:ℝ) := by linarith only [scaled]
  have main : (1/log R)*ℓ = (r.tau:ℝ)/b := by dsimp [R,ℓ]; rw [Real.log_exp]; field_simp [bp.ne',Lpos.ne']
  have cash : (H*(1/log R) + R^2)*ℓ ≤ H*((r.tau:ℝ)/b+(E:ℝ)) := by
    rw [add_mul,mul_assoc,main]; linarith only [norm]
  have ht := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at ht
  have up : (oddAmplitude r s.lo:ℝ)*(H*(1/log R) + R^2)*ℓ ≤ H*(s.height:ℝ) := by
    rw [mul_assoc]
    calc _ ≤ (oddAmplitude r s.lo:ℝ)*(H*((r.tau:ℝ)/b+(E:ℝ))) := mul_le_mul_of_nonneg_left cash (a0.trans amp)
         _ = H*((oddAmplitude r s.lo:ℝ)*((r.tau:ℝ)/b+(E:ℝ))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left ht Hpos
  have pay := (le_div_iff₀ ℓpos).mpr up
  calc _ ≤ _ := raw
       _ ≤ _ := mul_le_mul_of_nonneg_right amp (add_nonneg (mul_nonneg Hpos (one_div_nonneg.mpr (Real.log_pos Rbig).le)) (sq_nonneg _))
       _ ≤ _ := pay
       _ = _ := by unfold BandRow.unitMass; change _ = (1-(↑(0:ℚ):ℝ))*(2*n)/((r.tau:ℝ)*logX n)*s.height/q; push_cast; dsimp [H,ℓ,L]; ring

#print axioms subtotal
end
end K1Tail.Ray
