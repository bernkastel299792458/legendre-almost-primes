import ModSquare
import ModOddBase
import WideOddDC
namespace K1Next.Wide.Physical
open LegendreP2.Skeleton LegendreP2.Proofs G28 PrimeAlternative Finset Real LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def oddShape (r : BandRow) (b : OuterBlock) (kappa : ℚ) : Prop :=
    565≤r.lo ∧ r.delta=0 ∧ r.tau=267/500 ∧ 0<b.lo ∧ b.lo≤b.hi ∧ b.hi/b.lo≤1034/1000 ∧
    48≤r.tau*r.lo*b.lo ∧ 0≤kappa ∧ kappa≤84/1000 ∧ oddAmplitude r b.lo≤1
instance (r : BandRow) (b : OuterBlock) (kappa : ℚ) : Decidable (oddShape r b kappa) := by unfold oddShape;infer_instance
def oddBudget (start theta : ℚ) : Prop :=
  0<start ∧ 0≤1/2-theta ∧ 2≤(1/2-theta)*start ∧
  (19/100* (4/100)/2*(267/1000))*start^2*(expPoint 20 (-(1/2-theta)*start)).hi ≤ 1/1000000000
instance (start theta : ℚ) : Decidable (oddBudget start theta) := by unfold oddBudget;infer_instance

private theorem oddTariff (base theta : ℚ) (L : ℝ) (ok : oddBudget base theta) (large : (base:ℝ)≤L) :
    (19/100:ℝ)*L*exp ((theta:ℝ)*L)/2*(4/100) ≤
      2*exp (L/2)/((267/500)*L)*(1/1000000000) := by
  obtain ⟨b0,gn,gap,fee⟩ := ok
  let C : ℝ := 19/100*(4/100)/2*(267/1000)
  have bp := (Rat.cast_pos (K:=ℝ)).mpr b0
  have lp := bp.trans_le large
  have g := (Rat.cast_nonneg (K:=ℝ)).mpr gn
  have deg := (Rat.cast_le (K:=ℝ)).mpr gap
  have num := (Rat.cast_le (K:=ℝ)).mpr fee
  have ex := (expPoint_sound 20 (-(1/2-theta)*base)).2
  push_cast at g deg num ex
  have t := G26.tail_power C (1/2-(theta:ℝ)) base L 2 (by norm_num [C]) g bp large (by simpa using deg)
  have small : C*L^2*exp (-(1/2-(theta:ℝ))*L)≤1/1000000000 := by
    apply t.trans
    exact (mul_le_mul_of_nonneg_left ex (by dsimp [C];positivity)).trans num
  have grow := mul_le_mul_of_nonneg_right small (exp_pos (L/2)).le
  rw [mul_assoc,←exp_add,show -(1/2-(theta:ℝ))*L+L/2=theta*L by ring] at grow
  rw [show 2*exp (L/2)/((267/500)*L)*(1/1000000000)=2*exp (L/2)*(1/1000000000)/((267/500)*L) by ring,
    le_div_iff₀ (by positivity)]
  dsimp [C] at grow
  linarith only [grow]


def oddAC (r : BandRow) (b : OuterBlock) (lev cut kappa theta : ℚ) (n : ℕ) (high : Bool) : ℝ :=
  let a := oddSignal r n b lev cut
  let f := if high then PhysicalAC.high a (threshold theta n) else PhysicalAC.low a (threshold theta n)
  f.ac ((n:ℝ)^2) (2*n) (freqOrder kappa n)

theorem oddLowPaid (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (adm : r.Admissible) (degree : r.DegreeOK)
    (b : OuterBlock) (lev cutRad kappa theta : ℚ)
    (ok : oddShape r b kappa) (fee : oddBudget r.lo theta) :
    OnRow r fun n => oddAC r b lev cutRad kappa theta n false ≤ r.unitMass n*(1/1000000000:ℝ) := by
  obtain ⟨left,hard,tau,a0,ab,ratio,qlo,k0,kmax,amp⟩ := ok
  intro n hn onrow
  let L := logX n
  let ell := (r.tau:ℝ)*L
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
  have qp (q : ℕ) (hq : q ∈ Q) : 0 < q := (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2.pos
  have valid := (G21.band_geometry r n hn onrow adm degree).1
  have wgt (q : ℕ) (hq : q∈Q) : |squareWeight r n 1 q| ≤ 1 := by
    obtain ⟨_,loq⟩ := mem_filter.mp hq
    have nonn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simp only [squareWeight,Rat.cast_one,mul_one,abs_of_nonneg nonn]
    exact (amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ valid (qp q hq) a0.le loq).trans
      (by exact_mod_cast amp)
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
    have num : log (1034/1000:ℝ)+(42/100)/(48:ℝ)^3 < 4/100 := by interval_cert 36 20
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
  have factor : 2*(2+log K) ≤ 19/100*L := by linarith only [logK,kL,start]
  have mass := oddLowMass r b n lev cutRad (threshold theta n) (exp_pos _).le
    (fun q hq => by simpa only [squareWeight,Rat.cast_one,mul_one] using wgt q hq)
  have bound := mass.trans (mul_le_mul_of_nonneg_left qmass (by unfold threshold; positivity))
  have rank := (PhysicalAC.ac_mass (PhysicalAC.low (oddSignal r n b lev cutRad) (threshold theta n)) ((n:ℝ)^2) (2*n) K).trans
    (mul_le_mul factor bound (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have t := oddTariff r.lo theta L fee hL
  have nt : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have x : exp (L/2)=n := by change exp (log ((n:ℝ)^2)/2)=n; rw [log_pow];norm_num;exact exp_log nt
  rw [show 19/100*L*exp ((theta:ℝ)*L)/2*(4/100)=19/100*L*(threshold theta n/2*(4/100)) by unfold threshold;dsimp [L];ring,x] at t
  apply (rank.trans t).trans_eq
  unfold BandRow.unitMass
  rw [hard,tau];push_cast;ring

def OddUpper (r : BandRow) (b : OuterBlock) (lev cut kappa theta cap : ℚ) : Prop :=
  OnRow r fun n => oddAC r b lev cut kappa theta n true ≤ r.unitMass n*(b.oscillation-cap-1/1000000000:ℚ)

theorem oddFromUpper (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (adm : r.Admissible) (degree : r.DegreeOK)
    (b : OuterBlock) (lev cut kappa theta cap : ℚ)
    (ok : oddShape r b kappa) (fee : oddBudget r.lo theta) (hi : OddUpper r b lev cut kappa theta cap) :
    OddNonzero r b lev cut kappa cap := by
  intro n hn hc
  have lo := oddLowPaid pe r adm degree b lev cut kappa theta ok fee n hn hc
  have up := hi n hn hc
  let a := oddSignal r n b lev cut
  let K := freqOrder kappa n
  have split := PhysicalAC.ac_split a (fun i=>a.modulus i≤threshold theta n) ((n:ℝ)^2) (2*n) K
  rw [shifted_eq]
  change _ ≤ oddAC r b lev cut kappa theta n false + oddAC r b lev cut kappa theta n true at split
  apply split.trans
  push_cast at up ⊢
  linarith only [lo,up]

#print axioms oddLowPaid
#print axioms oddFromUpper
end
end K1Next.Wide.Physical

