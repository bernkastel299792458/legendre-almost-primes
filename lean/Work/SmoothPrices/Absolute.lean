import SmoothPrices.Radius
import PhaseScalar
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs G28 G25 Q7 Real
noncomputable section
set_option maxHeartbeats 0

theorem absMain {r : BandRow} {hi rad cut : ℚ} (row : rowOK r hi)
    (w : Radius) (v : Rates) (s : AbelStep) (m : ℚ)
    (rho : w.g=rad) (off : w.off=0) (wr : w.ok r hi s.hi)
    (rv : v.ok (r.tau*r.lo) (r.tau*hi))
    (ph : w.F^2*phaseConst w.K w.N/(4*r.delta*(1-r.delta)) ≤ v.phase)
    (gl : ∀ x : ℝ, ((ellLo r:ℚ):ℝ) ≤ x →
      (v.g:ℝ)*x+v.d ≤ gram (gramSupport (exp (rad*x)) (exp (cut*x))))
    (valid : OnRow r fun n=>(r.kernel n).Valid)
    (s0 : 0 ≤ s.lo) (budget : oddAmplitude r s.lo*(v.main+v.err) ≤ m) :
    OnRow r fun n=>∀q∈LegendreInputs.primesLT (r.cut n s.hi),r.cut n s.lo ≤ (q:ℝ) →
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    let A := (r.kernel n).W-(r.kernel n).w q
    A*(((1-(r.delta:ℝ))*(2*n)/q)*(1/gram S))+
      (OuterKernel.square rad cut 1).remainderAt r n q ≤ r.unitMass n*m/q := by
  intro n hn hc q hq lower
  let x := (r.tau:ℝ)*logX n
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let G := (v.g:ℝ)*x+v.d
  let A := (r.kernel n).W-(r.kernel n).w q
  let H := (1-(r.delta:ℝ))*(2*n)/q
  have rf := facts row hn hc
  obtain ⟨prime,qu⟩ := G22.mem_primesLT_iff.mp hq
  obtain ⟨N0,K0,size⟩ := w.bounds wr rf qu.le
  have id : exp ((w.g:ℝ)*x+w.off)=r.cut n rad := by
    rw [off,rho,Rat.cast_zero,add_zero,Q7.cut_eq_exp];dsimp [x];rw [mul_comm (rad:ℝ)]
  change (w.N:ℝ) ≤ exp ((w.g:ℝ)*x+w.off) at N0
  change exp ((w.g:ℝ)*x+w.off)+1 ≤ _ at K0
  change exp ((w.g:ℝ)*x+w.off)^2*q ≤ _ at size
  rw [id] at N0 K0 size
  have two := wr.2.1
  have rp : 1<r.cut n rad := (by exact_mod_cast (by omega : 1<w.N) : (1:ℝ)<w.N).trans_le N0
  have gramLB : G ≤ gram S := by
    dsimp [S];rw [Q7.cut_eq_exp,Q7.cut_eq_exp]
    simpa only [G,x,mul_comm (rad:ℝ) ((r.tau:ℝ)*logX n),mul_comm (cut:ℝ) ((r.tau:ℝ)*logX n)] using gl x rf.ell_lo
  have base : (0:ℝ)<(v.g:ℝ)*((r.tau:ℝ)*r.lo)+v.d := by exact_mod_cast rv.2.2.2.2.1
  have el : (r.tau:ℝ)*r.lo ≤ x := by simpa only [ellLo,x,Rat.cast_mul] using rf.ell_lo
  have gp : 0<G := base.trans_le (add_le_add (mul_le_mul_of_nonneg_left el (Rat.cast_nonneg.mpr rv.2.2.1)) le_rfl)
  have delta : 0<(r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 :=
    ⟨Rat.cast_pos.mpr rf.delta.1,by simpa using (Rat.cast_le (K:=ℝ)).mpr rf.delta.2⟩
  have phase := K1Phase.phase_scalar r n q (r.cut n rad) (r.cut n cut) G w.F w.K w.N hn prime.pos
    delta rp gp gramLB (Rat.cast_nonneg.mpr wr.2.2.1) size (by omega) N0 K0
  have rate := v.fund rv x G rf.ell_lo rf.ell_hi le_rfl
  have charge := (Rat.cast_le (K:=ℝ)).mpr ph
  push_cast at charge
  have error : (w.F:ℝ)^2*phaseConst w.K w.N/(4*r.delta*(1-r.delta)*G^2) ≤ (v.phase:ℝ)/G^2 := by
    simpa only [div_div] using div_le_div_of_nonneg_right charge (sq_nonneg G)
  have total := (mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le gp gramLB) error) rf.ell_pos.le).trans rate
  have a0 : 0 ≤ A := sub_nonneg.mpr (min_le_left _ _)
  have paid := normalized (q:=q) (C:=A) (m:=m) rf a0 (amplitude_le r n q s (valid n hn hc) prime.pos s0 lower)
    ((Rat.cast_nonneg (K:=ℝ)).mpr (add_nonneg rv.2.2.2.2.2.2.1 rv.2.2.2.2.2.2.2.1))
    total (by exact_mod_cast budget)
  change A*(H*(1/gram S))+(OuterKernel.square rad cut 1).remainderAt r n q ≤ _
  have rem : (OuterKernel.square rad cut 1).remainderAt r n q=A*G25.squarePhase r n q S := by
    simp only [A,S,OuterKernel.remainderAt,Rat.cast_one,mul_one,G25.squarePhase,Nat.cast_mul]
  rw [rem,←mul_add]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl phase) a0)
  simpa only [H,mul_add] using paid

theorem absPaid {r : BandRow} (j : BlockJob) (s : AbelStep) (rad cut main fee : ℚ)
    (model : j.model=.pointwise) (ok : squareCellOK r s rad cut=true)
    (valid : OnRow r fun n=>(r.kernel n).Valid) (delta : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (primary : OnRow r fun n=>∀q∈LegendreInputs.primesLT (r.cut n s.hi),r.cut n s.lo ≤ (q:ℝ) →
      let S := gramSupport (r.cut n rad) (r.cut n cut)
      let A := (r.kernel n).W-(r.kernel n).w q
      A*(((1-(r.delta:ℝ))*(2*n)/q)*(1/gram S))+
        (OuterKernel.square rad cut 1).remainderAt r n q ≤ r.unitMass n*main/q)
    (pair : OnRow r fun n=>∀q∈LegendreInputs.primesLT (r.cut n s.hi),r.cut n s.lo ≤ (q:ℝ) →
      quotientTotal r n q (remainingMarks (r.kernel n) q (gramSupport (r.cut n rad) (r.cut n cut))) ≤ r.unitMass n*fee/q)
    (mass : OnRow r fun n=>0 ≤ r.unitMass n) (cap : main+fee ≤ s.height) :
    PrimeHeightJob r j s := by
  obtain ⟨rp,a,b,cl,cu⟩ := of_decide_eq_true ok
  intro n hn hc q hq lo
  have hk := valid n hn hc
  obtain ⟨prime,qu⟩ := G22.mem_primesLT_iff.mp hq
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr prime.pos
  let D := (r.kernel n).D
  have d0 := zero_lt_one.trans hk.base
  have mono (a b : ℚ) (h : a≤b) : r.cut n a≤r.cut n b :=
    Real.rpow_le_rpow_of_exponent_le hk.base.le (Rat.cast_le.mpr h)
  have size : r.cut n cut^2*q ≤ D := by
    calc _ ≤ r.cut n cut^2*r.cut n s.hi := mul_le_mul_of_nonneg_left qu.le (sq_nonneg _)
         _ = D^((cut:ℝ)+cut+s.hi) := by simp only [D,BandRow.cut,Real.rpow_add d0,pow_two]
         _ ≤ D^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast cu)
         _ = D := Real.rpow_one _
  have cutok : r.cut n cut ≤ (r.kernel n).cut q := le_max_of_le_right
    (le_min ((mono _ _ cl).trans lo) (Real.le_sqrt_of_sq_le ((le_div_iff₀ qp).mpr size)))
  have physical := outerCharge_square H25.squareAPI r n q rad cut hn hk
    ⟨prime,(mono _ _ a).trans lo,qu.trans_le (mono _ _ b)⟩
    (Real.one_lt_rpow hk.base (Rat.cast_pos.mpr rp)) ⟨Real.rpow_pos_of_pos d0 _,cutok⟩ delta
  have both := add_le_add (primary n hn hc q hq lo) (pair n hn hc q hq lo)
  have sum : r.unitMass n*main/q+r.unitMass n*fee/q ≤ r.unitMass n*s.height/q := by
    rw [←add_div,←mul_add]
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left _ (mass n hn hc)) qp.le
    exact_mod_cast cap
  rw [model]
  change outerCharge r n q ≤ _+0
  rw [add_zero]
  have joined := both.trans sum
  dsimp only at physical joined
  linarith only [physical,joined]
#print axioms absPaid
end
end K1Next.SmoothPrices
