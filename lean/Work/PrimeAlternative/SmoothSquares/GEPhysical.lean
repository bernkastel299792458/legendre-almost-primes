import PrimeAlternative.SmoothSquares.GEScalar
import PrimeAlternative.MovingPhysical
import PrimeAlternative.LcmPhysicalCore
namespace PrimeAlternative.SmoothSquares.GE
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 K1Next.Wide
open private restrictedGram from PrimeAlternative.LcmPhysicalCore
open private weight_pos adaptHead from PrimeAlternative.MovingGeometry
noncomputable section

def check (r : BandRow) (b : OuterBlock) (rad cut D g root inv : ℚ) : Bool := decide
   (r.delta=19/100 ∧ r.hi=some D ∧ 50 ≤ r.lo ∧ 0<r.tau ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
    0<cut ∧ cut ≤ rad ∧ cut ≤ b.lo ∧ 48 ≤ r.tau*r.lo*b.lo ∧ 0<g ∧ g ≤ r.tau*r.lo*cut ∧
    0 ≤ root ∧ b.hi/b.lo-1+(42/100)/(48:ℚ)^3 ≤ root^2 ∧ 0 ≤ inv ∧
    2*(r.tau*rad*D+3) ≤ 3*inv^2 ∧ (∀i,0 ≤ fee g (oddAmplitude r b.lo) root inv i) ∧
    budget r.lo D r.tau b.hi rad g (oddAmplitude r b.lo) root inv ≤ (1-19/100)*b.oscillation)

theorem physical (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut D g root inv : ℚ)
    (checked : check r b rad cut D g root inv=true) :
    OnRow r fun n=>(OuterKernel.square rad cut 1).paysOscillation r n b := by
  obtain ⟨delta,endEq,Blo,τ,alo,ab,cutp,cr,clo,qlo,gp,gb,rp,qrt,inv0,invSq,zero,money⟩:=of_decide_eq_true checked
  intro n hn hc
  let L := logX n
  let t := (r.tau:ℝ)
  let R := r.cut n rad
  let C := r.cut n cut
  let Q := blockPrimes r n b
  have lb : (r.lo:ℝ)≤L := hc.1
  have br : 50≤(r.lo:ℝ) := by exact_mod_cast Blo
  have big : 50≤L := br.trans lb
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
  have cR : C≤R := by dsimp only [C,R];rw [ellEq,ellEq];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr cr) (mul_pos tp lp).le)
  have grid : (g:ℝ)≤gram (gramSupport R C) := by
    apply le_trans _ (restrictedGram c1 cR)
    rw [show C=r.cut n cut from rfl,cutEq,log_exp]
    have v := (Rat.cast_le (K:=ℝ)).mpr gb
    push_cast at v
    dsimp [t]
    nlinarith only [v,mul_le_mul_of_nonneg_right lb (mul_nonneg tp.le cp.le)]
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
  have length : 2*(n:ℝ)≤2*exp L := by
    rw [xp]
    have nt : (1:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [sq_nonneg ((n:ℝ)-1),nt]
  have lowq : 48≤(t*L)*b.lo := by
    have v := (Rat.cast_le (K:=ℝ)).mpr qlo
    push_cast at v
    exact v.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lb tp.le) ap.le)
  have qmass : (∑ q∈Q,(q:ℝ)⁻¹)≤(root:ℝ)^2 := by
    have v := (Rat.cast_le (K:=ℝ)).mpr qrt
    push_cast at v
    have ord := (Rat.cast_le (K:=ℝ)).mpr ab
    have ll := log_le_sub_one_of_pos (div_pos (ap.trans_le ord) ap)
    apply le_trans _ ((add_le_add ll (le_refl ((42/100)/(48:ℝ)^3))).trans v)
    simpa only [Q,blockPrimes,ellEq] using PrimeBand.expBlockReciprocal_of_pe pe (t*L) b.lo b.hi (mul_pos tp lp) ap ord lowq
  have primes (q : ℕ) (hq : q∈Q) : q.Prime ∧ C≤(q:ℝ) ∧ (q:ℝ)≤exp ((t*b.hi)*L) := by
    obtain ⟨inQ,qL⟩ := mem_filter.mp hq
    obtain ⟨qt,pr⟩ := Nat.mem_primesBelow.mp inQ
    refine ⟨pr,?_,(Nat.lt_ceil.mp qt).le.trans_eq (cutEq _)⟩
    apply le_trans _ qL
    rw [show C=r.cut n cut from rfl,ellEq,ellEq]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr clo) (mul_pos tp lp).le)
  have qbig (q : ℕ) (hq : q∈Q) : (100:ℝ)≤q := by
    have lo := (mem_filter.mp hq).2
    rw [ellEq] at lo
    exact (show (100:ℝ)<exp 48 by interval_cert 28 16).le.trans ((exp_le_exp.mpr lowq).trans lo)
  let A := (oddAmplitude r b.lo:ℝ)
  have az : 0≤oddAmplitude r b.lo := sub_nonneg.mpr (min_le_left _ _)
  have ar : 0≤A := Rat.cast_nonneg.mpr az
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
  have raw:=ge_lattice Q ⌊R⌋₊ n (exp ((t*b.hi)*L)) R C g L Mlog inv A ((root:ℝ)^2)
    (geDataWeight g) K1Ray.frozen_mean.cap (squareWeight r n 1) npos nlarge xp nlog iv ds
    (exp_pos _) rr (Rat.cast_pos.mpr gp) ar (sq_nonneg _) mp grid
    (K1Ray.frozen_mean.receipt R C rr) ssub logcap qbig wgt qmass primes
    (weight_pos g gp) (adaptHead g gp) (fun _ _ hj=>if_neg (Nat.not_lt.mpr hj))
  have scalarFee:=scalar (t:=r.tau) (b:=b.hi) (rad:=rad) (L:=L) gp az rp inv0
  have payFee:=pay (A:=oddAmplitude r b.lo) (b:=b.hi) (rad:=rad) (price:=b.oscillation) τ lp lb ld zero money
  have dd : (r.delta:ℝ)=19/100 := by rw [delta];norm_num
  change (∑q∈Q,(OuterKernel.square rad cut 1).remainderAt r n q) ≤ _
  rw [squareRemainder_eq_box]
  apply (le_abs_self _).trans
  rw [dd,←xp]
  apply raw.trans
  apply le_trans _ (payFee.trans_eq _)
  · rw [show R=r.cut n rad from rfl,cutEq]
    exact mul_le_mul_of_nonneg_left scalarFee (by norm_num)
  · rw [nlog]
    change _=(1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*L)*_
    rw [dd]

#print axioms physical
end
end PrimeAlternative.SmoothSquares.GE
