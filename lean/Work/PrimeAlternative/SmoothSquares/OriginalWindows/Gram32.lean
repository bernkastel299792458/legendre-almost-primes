import PrimeAlternative.SmoothSquares.OriginalWindows.Sharp32
import SmoothPrices.RealGram
namespace PrimeAlternative.SmoothSquares.Sharp32.ExternalGram
open LegendreP2.Proofs.Q7
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 K1Next.Wide
open private restrictedGram from PrimeAlternative.LcmPhysicalCore
open private weight_pos adaptHead from PrimeAlternative.MovingGeometry
noncomputable section

theorem cutBonus {C R : ℝ} (large : 500 ≤ C) (cutoff : C ≤ R) :
    Real.log C+1.22 ≤ gram (gramSupport R C) := by
  apply (K1Next.SmoothPrices.RealGram.floor500 C large).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by positivity)
  intro i hi
  simp only [gramSupport,mem_filter,mem_range,Nat.lt_ceil] at hi ⊢
  exact ⟨hi.1.trans_le cutoff,hi.2⟩

theorem fromAffine (r : BandRow) (rad cut slope base g : ℚ)
    (sigma : 0 ≤ slope) (tau : 0 ≤ r.tau)
    (atLeft : g ≤ slope*ellLo r+base)
    (affine : ∀ e : ℝ, ((ellLo r:ℚ):ℝ) ≤ e → (slope:ℝ)*e+base ≤
      gram (gramSupport (Real.exp ((rad:ℝ)*e)) (Real.exp ((cut:ℝ)*e)))) :
    OnRow r fun n=>(g:ℝ) ≤ gram (gramSupport (r.cut n rad) (r.cut n cut)) := by
  intro n hn hc
  let e := (r.tau:ℝ)*logX n
  have low : ((ellLo r:ℚ):ℝ) ≤ e := by
    simpa only [ellLo,Rat.cast_mul,e] using
      mul_le_mul_of_nonneg_left hc.1 ((Rat.cast_nonneg (K:=ℝ)).mpr tau)
  have v := (Rat.cast_le (K:=ℝ)).mpr atLeft
  push_cast only [Rat.cast_add,Rat.cast_mul] at v
  have price := v.trans (add_le_add
    (mul_le_mul_of_nonneg_left low ((Rat.cast_nonneg (K:=ℝ)).mpr sigma)) (le_refl (base:ℝ)))
  have z := price.trans (affine e low)
  simpa only [Q7.cut_eq_exp,e,mul_comm (rad:ℝ),mul_comm (cut:ℝ)] using z

#print axioms cutBonus
#print axioms fromAffine

def check (r : BandRow) (b : OuterBlock) (rad cut D g root inv : ℚ) : Bool := decide
   ((8/25 ≤ r.delta ∧ r.delta ≤ 1/2) ∧ r.hi=some D ∧ 50 ≤ r.lo ∧ 0<r.tau ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
    0<cut ∧ cut ≤ rad ∧ cut ≤ b.lo ∧ 23 ≤ r.tau*r.lo*b.lo ∧ 0<g ∧
    0 ≤ root ∧ b.hi/b.lo-1+(42/100)/(r.tau*r.lo*b.lo)^3 ≤ root^2 ∧ 0 ≤ inv ∧
    2*(r.tau*rad*D+3) ≤ 3*inv^2 ∧ (∀i,0 ≤ PrimeAlternative.SmoothSquares.Sharp32.GE.deltaFee g (oddAmplitude r b.lo) root inv i) ∧
    PrimeAlternative.SmoothSquares.Sharp32.GE.deltaBudget r.lo D r.tau b.hi rad g (oddAmplitude r b.lo) root inv ≤ (1-r.delta)*b.oscillation)

theorem ofGram (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut D g root inv : ℚ)
    (paidGram : OnRow r fun n=>(g:ℝ) ≤ gram (gramSupport (r.cut n rad) (r.cut n cut)))
    (checked : check r b rad cut D g root inv=true) :
    OnRow r fun n=>(OuterKernel.square rad cut 1).paysOscillation r n b := by
  obtain ⟨delta,endEq,Blo,τ,alo,ab,cutp,cr,clo,qlo,gp,rp,qrt,inv0,invSq,zero,money⟩:=of_decide_eq_true checked
  intro n hn hc
  let L := logX n
  let t := (r.tau:ℝ)
  let R := r.cut n rad
  let C := r.cut n cut
  let Q := blockPrimes r n b
  have lb : (r.lo:ℝ) ≤ L := hc.1
  have br : 50 ≤ (r.lo:ℝ) := by exact_mod_cast Blo
  have big : 50 ≤ L := br.trans lb
  have lp : 0<L := by linarith
  have tp : 0<t := Rat.cast_pos.mpr τ
  have ap : 0<(b.lo:ℝ) := Rat.cast_pos.mpr alo
  have cp : 0<(cut:ℝ) := Rat.cast_pos.mpr cutp
  have radial := cp.trans_le ((Rat.cast_le (K:=ℝ)).mpr cr)
  have root0 := (Rat.cast_nonneg (K:=ℝ)).mpr rp
  have cutEq (z : ℚ) : r.cut n z = exp ((t*z)*L) := by
    change exp _ ^ (z:ℝ) = _
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    congr 1;dsimp [t,L];ring
  have ellEq (z : ℚ) : r.cut n z=exp ((t*L)*z) := by rw [cutEq];congr 1;ring
  have c1 : 1<C := by dsimp only [C];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have rr : 1<R := by dsimp only [R];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have cR : C ≤ R := by dsimp only [C,R];rw [ellEq,ellEq];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr cr) (mul_pos tp lp).le)
  have grid : (g:ℝ) ≤ gram (gramSupport R C) := paidGram n hn hc
  have ssub : gramSupport R C ⊆ Icc 1 ⌊R⌋₊ := by
    intro d hd
    obtain ⟨rg,p,_,_⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨p,Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp rg)).le⟩
  have ld : L ≤ (D:ℝ) := hc.2 D (by rw [endEq];simp)
  let Mlog:=t*(rad:ℝ)*(D:ℝ)+3
  have logcap : 1+log (2*R+2) ≤ Mlog := by
    have v := log_le_log (by positivity : 0<2*R+2) (show 2*R+2 ≤ 4*R by linarith)
    rw [log_mul (by norm_num) (by linarith : R≠0),show log R=(t*rad)*L by rw [show R=r.cut n rad from rfl,cutEq,log_exp]] at v
    have l4 : log (4:ℝ)<2 := by interval_cert 18 12
    dsimp [Mlog]
    linarith only [v,l4,mul_le_mul_of_nonneg_left ld (mul_nonneg tp.le radial.le)]
  have xp : exp L=(n:ℝ)^2 := exp_log (sq_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)))
  have length : 2*(n:ℝ) ≤ 2*exp L := by
    rw [xp]
    have nt : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [sq_nonneg ((n:ℝ)-1),nt]
  let Y:ℚ:=r.tau*r.lo*b.lo
  have yp:23 ≤ (Y:ℝ) := by exact_mod_cast qlo
  have lowq : (Y:ℝ) ≤ (t*L)*b.lo := by
    dsimp [Y,t]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lb tp.le) ap.le
  have qmass : (∑ q∈Q,(q:ℝ)⁻¹) ≤ (root:ℝ)^2 := by
    have v := (Rat.cast_le (K:=ℝ)).mpr qrt
    push_cast at v
    have ord := (Rat.cast_le (K:=ℝ)).mpr ab
    have ll := log_le_sub_one_of_pos (div_pos (ap.trans_le ord) ap)
    apply le_trans _ ((add_le_add ll (le_refl ((42/100)/(Y:ℝ)^3))).trans (by simpa only [Y,Rat.cast_mul] using v))
    simpa only [Q,blockPrimes,ellEq] using PrimeBand.localReciprocal pe (t*L) b.lo b.hi (mul_pos tp lp) ap ord Y yp lowq
  have primes (q : ℕ) (hq : q∈Q) : q.Prime ∧ C ≤ (q:ℝ) ∧ (q:ℝ) ≤ exp ((t*b.hi)*L) := by
    obtain ⟨inQ,qL⟩ := mem_filter.mp hq
    obtain ⟨qt,pr⟩ := Nat.mem_primesBelow.mp inQ
    refine ⟨pr,?_,(Nat.lt_ceil.mp qt).le.trans_eq (cutEq _)⟩
    apply le_trans _ qL
    rw [show C=r.cut n cut from rfl,ellEq,ellEq]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr clo) (mul_pos tp lp).le)
  have qbig (q : ℕ) (hq : q∈Q) : (100:ℝ) ≤ q := by
    have lo := (mem_filter.mp hq).2
    rw [ellEq] at lo
    exact (show (100:ℝ)<exp 23 by interval_cert 28 16).le.trans ((exp_le_exp.mpr (yp.trans lowq)).trans lo)
  let A := (oddAmplitude r b.lo:ℝ)
  have az : 0 ≤ oddAmplitude r b.lo := sub_nonneg.mpr (min_le_left _ _)
  have ar : 0 ≤ A := Rat.cast_nonneg.mpr az
  have valid := (G21.band_geometry r n hn hc ha degree).1
  have wgt (q : ℕ) (hq : q∈Q) : (squareWeight r n 1 q)^2 ≤ A^2 := by
    have bnd := amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ valid (primes q hq).1.pos alo.le (mem_filter.mp hq).2
    have nonn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simpa only [squareWeight,Rat.cast_one,mul_one] using pow_le_pow_left₀ nonn bnd 2
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have nlog : exp (L/2)=(n:ℝ) := by
    change exp (log ((n:ℝ)^2)/2)=n;rw [log_pow];norm_num;exact exp_log npos
  have nlarge : (200:ℝ) ≤ n := by
    have v:=(show (40000:ℝ)<exp 50 by interval_cert 23 15).trans_le (exp_le_exp.mpr big)
    rw [xp] at v
    by_contra! nn
    nlinarith only [mul_self_lt_mul_self (Nat.cast_nonneg n) nn,v]
  have iv : 0 ≤ (inv:ℝ) := Rat.cast_nonneg.mpr inv0
  have ds := (Rat.cast_le (K:=ℝ)).mpr invSq
  push_cast at ds
  have dx : 0 ≤ (D:ℝ) := lp.le.trans ld
  have mp : 0 ≤ Mlog := by dsimp [Mlog];positivity
  have dl : 8/25 ≤ (r.delta:ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.1
  have dh : (r.delta:ℝ) ≤ 1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.2
  have raw:=PrimeAlternative.SmoothSquares.Sharp32.deltaLattice Q ⌊R⌋₊ n (exp ((t*b.hi)*L)) R C g L Mlog inv A ((root:ℝ)^2)
    dl dh (geDataWeight g) K1Ray.frozen_mean.cap (squareWeight r n 1) npos nlarge xp nlog iv ds
    (exp_pos _) rr (Rat.cast_pos.mpr gp) ar (sq_nonneg _) mp grid
    (K1Ray.frozen_mean.receipt R C rr) ssub logcap qbig wgt qmass primes
    (weight_pos g gp) (adaptHead g gp) (fun _ _ hj=>if_neg (Nat.not_lt.mpr hj))
  have scalarFee:=PrimeAlternative.SmoothSquares.Sharp32.GE.deltaScalar (t:=r.tau) (b:=b.hi) (rad:=rad) (L:=L) gp az rp inv0
  let v:ℚ:=(1-r.delta)*b.oscillation/(1-8/25)
  have scaled : (1-8/25:ℚ)*v=(1-r.delta)*b.oscillation := by dsimp [v];ring
  have moneyV : PrimeAlternative.SmoothSquares.Sharp32.GE.deltaBudget r.lo D r.tau b.hi rad g (oddAmplitude r b.lo) root inv ≤ (1-8/25)*v := scaled.symm ▸ money
  have payFee:=PrimeAlternative.SmoothSquares.Sharp32.GE.deltaPay (A:=oddAmplitude r b.lo) (b:=b.hi) (rad:=rad) (price:=v) τ lp lb ld zero moneyV
  change (∑q∈Q,(OuterKernel.square rad cut 1).remainderAt r n q) ≤ _
  rw [squareRemainder_eq_box]
  apply (le_abs_self _).trans
  rw [←xp]
  apply raw.trans
  apply le_trans _ (payFee.trans_eq _)
  · rw [show R=r.cut n rad from rfl,cutEq]
    exact mul_le_mul_of_nonneg_left scalarFee (by norm_num)
  · rw [nlog]
    change _=(1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*L)*_
    dsimp [v];push_cast;ring

#print axioms ofGram
end
end PrimeAlternative.SmoothSquares.Sharp32.ExternalGram
