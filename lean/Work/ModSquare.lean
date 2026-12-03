import ModMass
import RestrictedMoving
import PrimeAlternative.PrimeBandPE
namespace K1Next.Wide.Physical
open LegendreP2.Skeleton LegendreP2.Proofs G28 PrimeAlternative Finset Real LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def threshold (theta : ℚ) (n : ℕ) := exp ((theta:ℝ)*logX n)
def signalAC (layout : SquareLayout) (r : BandRow) (b : OuterBlock) (rad cut kappa theta : ℚ)
    (n : ℕ) (high : Bool) : ℝ :=
  let Q := blockPrimes r n b
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let w := squareWeight r n 1
  let value {ι : Type} (a : HardSignal ι) :=
    let f := if high then PhysicalAC.high a (threshold theta n) else PhysicalAC.low a (threshold theta n)
    f.ac ((n:ℝ)^2) (2*n) (freqOrder kappa n)
  match layout with
  | .lcm => value (lcmSignal Q S w)
  | .ge => value (tripleSignal Q S w)

def shape (r : BandRow) (b : OuterBlock) (rad kappa : ℚ) : Prop :=
    565≤r.lo ∧ r.delta=0 ∧ r.tau=267/500 ∧ 0<b.lo ∧ b.lo≤b.hi ∧ b.hi/b.lo≤1033/1000 ∧
    48≤r.tau*r.lo*b.lo ∧ 0<rad ∧ r.tau*rad≤207/1000 ∧ 0≤kappa ∧ kappa≤64/1000 ∧ oddAmplitude r b.lo≤1

instance (r : BandRow) (b : OuterBlock) (rad kappa : ℚ) : Decidable (shape r b rad kappa) := by unfold shape;infer_instance

def budget (start theta : ℚ) : Prop :=
  0<start ∧ 0≤1/2-theta ∧ 5≤(1/2-theta)*start ∧
  (15/100* (4/100)*(21/100)^3*(267/1000))*start^5*(expPoint 20 (-(1/2-theta)*start)).hi ≤ 1/1000000000
instance (start theta : ℚ) : Decidable (budget start theta) := by unfold budget;infer_instance

private theorem tariff (base theta : ℚ) (L : ℝ) (ok : budget base theta) (large : (base:ℝ)≤L) :
    (15/100:ℝ)*L*exp ((theta:ℝ)*L)*(4/100)*(21/100*L)^3 ≤
      2*exp (L/2)/((267/500)*L)*(1/1000000000) := by
  obtain ⟨b0,gn,gap,fee⟩ := ok
  let C : ℝ := 15/100*(4/100)*(21/100)^3*(267/1000)
  have bp := (Rat.cast_pos (K:=ℝ)).mpr b0
  have lp := bp.trans_le large
  have g := (Rat.cast_nonneg (K:=ℝ)).mpr gn
  have deg := (Rat.cast_le (K:=ℝ)).mpr gap
  have num := (Rat.cast_le (K:=ℝ)).mpr fee
  have ex := (expPoint_sound 20 (-(1/2-theta)*base)).2
  push_cast at g deg num ex
  have t := G26.tail_power C (1/2-(theta:ℝ)) base L 5 (by norm_num [C]) g bp large (by simpa using deg)
  have small : C*L^5*exp (-(1/2-(theta:ℝ))*L)≤1/1000000000 := by
    apply t.trans
    exact (mul_le_mul_of_nonneg_left ex (by dsimp [C];positivity)).trans num
  have grow := mul_le_mul_of_nonneg_right small (exp_pos (L/2)).le
  rw [mul_assoc,←exp_add,show -(1/2-(theta:ℝ))*L+L/2=theta*L by ring] at grow
  rw [show 2*exp (L/2)/((267/500)*L)*(1/1000000000)=2*exp (L/2)*(1/1000000000)/((267/500)*L) by ring,
    le_div_iff₀ (by positivity)]
  dsimp [C] at grow
  linarith only [grow]

theorem lowPaid (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (adm : r.Admissible) (degree : r.DegreeOK)
    (b : OuterBlock) (rad cutRad kappa theta : ℚ) (layout : SquareLayout)
    (ok : shape r b rad kappa) (fee : budget r.lo theta) :
    OnRow r fun n => signalAC layout r b rad cutRad kappa theta n false ≤ r.unitMass n*(1/1000000000:ℝ) := by
  obtain ⟨left,hard,tau,a0,ab,ratio,qlo,rad0,radmax,k0,kmax,amp⟩ := ok
  intro n hn onrow
  let L := logX n
  let ell := (r.tau:ℝ)*L
  let R := r.cut n rad
  let S := gramSupport R (r.cut n cutRad)
  let Q := blockPrimes r n b
  let K : ℕ := freqOrder kappa n
  have hL : (r.lo:ℝ) ≤ L := onrow.1
  have startR := (Rat.cast_le (K:=ℝ)).mpr left
  have start : 565≤L := by push_cast at startR;linarith
  have lp : 0 < L := by linarith
  have tp : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr adm.2.1
  have ep : 0 < ell := mul_pos tp lp
  have cut (z : ℚ) : r.cut n z = exp (ell*(z:ℝ)) := by
    change exp _ ^ (z:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp]
  have rBig : 1<R := by rw [show R=r.cut n rad from rfl,cut]; exact one_lt_exp_iff.mpr (mul_pos ep (Rat.cast_pos.mpr rad0))
  have nr : 0 < (⌊R⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr rBig.le
  have logR : log ⌊R⌋₊ ≤ ell*(rad:ℝ) := (log_le_log nr (Nat.floor_le (by linarith))).trans_eq
    (show log R = _ by rw [show R=r.cut n rad from rfl,cut,log_exp])
  have rnum := (Rat.cast_le (K:=ℝ)).mpr radmax
  push_cast at rnum
  have logbound : 1+log ⌊R⌋₊ ≤ 21/100*L := by
    dsimp only [ell] at logR
    linarith only [logR,mul_le_mul_of_nonneg_right rnum lp.le,start]
  have posN : (1:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr rBig.le)
  have ssub : S ⊆ Icc 1 ⌊R⌋₊ := by
    intro d hd
    obtain ⟨rg,d0,_,_⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨d0,Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp rg)).le⟩
  have qp (q : ℕ) (hq : q ∈ Q) : 0 < q := (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2.pos
  have coef := (H25.squareAPI.optimal S (G12.support_divClosed rBig)).2.1
  have valid := (G21.band_geometry r n hn onrow adm degree).1
  have wgt (q : ℕ) (hq : q∈Q) : |squareWeight r n 1 q| ≤ 1 := by
    obtain ⟨_,loq⟩ := mem_filter.mp hq
    have nonn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simp only [squareWeight,Rat.cast_one,mul_one,abs_of_nonneg nonn]
    exact (amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ valid (qp q hq) a0.le loq).trans
      (by exact_mod_cast amp)
  have m3 := PhysicalAC.rankin_mass Q S (squareWeight r n 1) (Y:=threshold theta n) (exp_pos _).le ssub qp wgt coef
  have hqnum := (Rat.cast_le (K:=ℝ)).mpr qlo
  push_cast at hqnum
  have aPos := (Rat.cast_pos (K:=ℝ)).mpr a0
  have endpts := (Rat.cast_le (K:=ℝ)).mpr ab
  have low : 48 ≤ ell*(b.lo:ℝ) := hqnum.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL tp.le) aPos.le)
  have primeBill := PrimeAlternative.PrimeBand.expBlockReciprocal_of_pe pe ell b.lo b.hi ep aPos endpts low
  have qmax := (Rat.cast_le (K:=ℝ)).mpr ratio
  push_cast at qmax
  have qmass : (∑ q∈Q,(q:ℝ)⁻¹) ≤ 4/100 := by
    have qright := log_le_log (div_pos (aPos.trans_le endpts) aPos) qmax
    have num : log (1033/1000:ℝ)+(42/100)/(48:ℝ)^3 < 4/100 := by interval_cert 36 20
    apply le_trans _ ((add_le_add qright (le_refl _)).trans num.le)
    simpa only [Q,blockPrimes,cut] using primeBill
  have kpos := (Rat.cast_nonneg (K:=ℝ)).mpr k0
  have klim := (Rat.cast_le (K:=ℝ)).mpr kmax
  push_cast at klim
  have kL := mul_le_mul_of_nonneg_right klim lp.le
  have ex := (one_le_exp_iff.mpr (mul_nonneg kpos lp.le))
  have kn : 0 < (K:ℝ) := by exact_mod_cast (Nat.ceil_pos.mpr (exp_pos ((kappa:ℝ)*L)))
  have his : (K:ℝ) ≤ exp ((kappa:ℝ)*L+1) := by
    have c : (K:ℝ) < exp ((kappa:ℝ)*L)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [exp_add]
    nlinarith only [c,ex,mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (exp_pos ((kappa:ℝ)*L)).le]
  have logK : log K ≤ (kappa:ℝ)*L+1 := (log_le_log kn his).trans_eq (log_exp _)
  have factor : 2*(2+log K) ≤ 15/100*L := by linarith only [logK,kL,start]
  have mcap := m3.trans (mul_le_mul (mul_le_mul_of_nonneg_left qmass (exp_pos _).le)
    (pow_le_pow_left₀ (by linarith only [log_nonneg posN]) logbound 3)
    (by positivity) (by unfold threshold; positivity))
  have rank : signalAC layout r b rad cutRad kappa theta n false ≤
      15/100*L*(threshold theta n*(4/100)*(21/100*L)^3) := by
    cases layout
    · apply (PhysicalAC.ac_mass (PhysicalAC.low (lcmSignal Q S (squareWeight r n 1)) (threshold theta n)) _ _ K).trans
      exact mul_le_mul factor ((lcmLowMass Q S (squareWeight r n 1) (threshold theta n)).trans mcap)
        (sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
    · apply (PhysicalAC.ac_mass (PhysicalAC.low (tripleSignal Q S (squareWeight r n 1)) (threshold theta n)) _ _ K).trans
      exact mul_le_mul factor mcap (sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
  have t := tariff r.lo theta L fee hL
  have nt : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have x : exp (L/2) = n := by change exp (log ((n:ℝ)^2)/2)=n; rw [log_pow];norm_num;exact exp_log nt
  rw [show 15/100*L*exp ((theta:ℝ)*L)*(4/100)*(21/100*L)^3 =
    15/100*L*(threshold theta n*(4/100)*(21/100*L)^3) by unfold threshold; dsimp [L];ring,x] at t
  apply (rank.trans t).trans_eq
  unfold BandRow.unitMass
  rw [hard,tau]
  push_cast
  ring

def Upper (layout : SquareLayout) (r : BandRow) (b : OuterBlock) (rad cut kappa theta cap : ℚ) : Prop :=
  OnRow r fun n => signalAC layout r b rad cut kappa theta n true ≤ r.unitMass n*(b.oscillation-cap-1/1000000000 : ℚ)

theorem fromUpper (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (adm : r.Admissible) (degree : r.DegreeOK)
    (b : OuterBlock) (rad cut kappa theta cap : ℚ) (layout : SquareLayout)
    (ok : shape r b rad kappa) (fee : budget r.lo theta) (hi : Upper layout r b rad cut kappa theta cap) :
    RestrictedNonzero layout r b rad cut kappa cap := by
  intro n hn hc
  have lo := lowPaid pe r adm degree b rad cut kappa theta layout ok fee n hn hc
  have up := hi n hn hc
  let Q := blockPrimes r n b
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let w := squareWeight r n 1
  let K := freqOrder kappa n
  have split : restrictedAC layout r n b rad cut K ≤
    signalAC layout r b rad cut kappa theta n false + signalAC layout r b rad cut kappa theta n true := by
    cases layout
    · exact PhysicalAC.ac_split (lcmSignal Q S w) (fun i=>(lcmSignal Q S w).modulus i≤threshold theta n) _ _ K
    · exact PhysicalAC.ac_split (tripleSignal Q S w) (fun i=>(tripleSignal Q S w).modulus i≤threshold theta n) _ _ K
  apply split.trans
  push_cast at up ⊢
  linarith only [lo,up]

#print axioms lowPaid
#print axioms fromUpper
end
end K1Next.Wide.Physical
