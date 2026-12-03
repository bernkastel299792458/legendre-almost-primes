import PrimeAlternative.LowModulus
import PrimeAlternative.PrimeBandPE
import DC950_0

namespace PrimeAlternative.K1Ray
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
open K1Next.Wide.DC950_0
noncomputable section
set_option maxRecDepth 300000

abbrev B (v : Entry) := (job v.idx).block
abbrev blockSignal (v : Entry) (n : ℕ) :=
  tripleSignal (blockPrimes r n (B v)) (gramSupport (r.cut n v.rad) (r.cut n v.rad)) (squareWeight r n 1)

def threshold (n : ℕ) := exp ((93/200:ℝ)*logX n)
def smallAC (v : Entry) (n : ℕ) := (PhysicalAC.low (blockSignal v n) (threshold n)).ac
  ((n:ℝ)^2) (2*n) (freqOrder v.kappa n)
def remainingAC (v : Entry) (n : ℕ) := (PhysicalAC.high (blockSignal v n) (threshold n)).ac
  ((n:ℝ)^2) (2*n) (freqOrder v.kappa n)

def shape (v : Entry) : Bool := decide
  (0<(B v).lo ∧ (B v).lo≤(B v).hi ∧ (B v).hi/(B v).lo≤10103/10000 ∧
    48 ≤ r.tau*950*(B v).lo ∧ 0<v.rad ∧ r.tau*v.rad ≤ 102/1000 ∧
    0≤v.kappa ∧ v.kappa≤1/25 ∧ oddAmplitude r (B v).lo ≤ 1)

set_option maxHeartbeats 0 in
theorem shapes : rows.all (fun v => if v.layout=.ge then shape v else true)=true := by decide +kernel

private theorem tariff {L : ℝ} (h : 950 ≤ L) :
    (9/100:ℝ)*L*exp (93/200*L)*(11/1000)*(21/200*L)^3 ≤
      (2*exp (L/2)/((267/500)*L))*(1/1000000) := by
  have p : 0 < L := by linarith
  have rise : L/950 ≤ exp ((7/1000)*(L-950)) :=
    (show L/950 ≤ (7/1000)*(L-950)+1 by linarith).trans (add_one_le_exp _)
  have pay : (L/950)^5 ≤ exp ((7/200)*(L-950)) := by
    calc _ ≤ (exp ((7/1000)*(L-950)))^5 := by gcongr
         _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have num : (9/100:ℝ)*(11/1000)*(21/200)^3*(267/1000)*950^5 <
      (1/1000000)*exp ((7/200)*950) := by interval_cert 48 24
  have grow := mul_le_mul num.le pay (by positivity) (by positivity)
  have expid : exp ((7/200)*950)*exp ((7/200)*(L-950)) = exp ((7/200)*L) := by
    rw [←exp_add];congr 1;ring
  have small : (9/100:ℝ)*(11/1000)*(21/200)^3*(267/1000)*L^5 ≤
      (1/1000000)*exp ((7/200)*L) := by
    rw [mul_assoc (1/1000000:ℝ),expid] at grow
    linarith only [grow]
  have add : exp ((7/200)*L)*exp (93/200*L)=exp (L/2) := by rw [←exp_add];congr 1;ring
  have eq := mul_le_mul_of_nonneg_right small (exp_pos (93/200*L)).le
  rw [mul_assoc (1/1000000:ℝ),add] at eq
  rw [show 2*exp (L/2)/((267/500)*L)*(1/1000000)=
    (2*exp (L/2)*(1/1000000))/((267/500)*L) by ring,le_div_iff₀ (by positivity)]
  linarith only [eq]

/-- Every original nonzero harmonic, both endpoints and both original transforms, on all
physical moduli q*lcm(d,e) ≤ X^(93/200) in each of eight registered ge-square jobs. -/
def Rate48 := ∀ (x a b : ℝ), 0 < x → 0 < a → a ≤ b → 48 ≤ x*a →
  (∑ p ∈ (LegendreInputs.primesLT (exp (x*b))).filter (fun p : ℕ => exp (x*a) ≤ (p:ℝ)),
      (p:ℝ)⁻¹) ≤ log (b/a)+(42/100)/(48:ℝ)^3

theorem low_paid_from (rate : Rate48) (v : Entry) (hv : v ∈ rows) (ly : v.layout=.ge) :
    OnRow r fun n => smallAC v n ≤ r.unitMass n*(1/1000000:ℝ) := by
  obtain ⟨a0,ab,ratio,qlo,rad0,radmax,k0,kmax,amp⟩ := of_decide_eq_true
    ((by simpa [ly] using List.all_eq_true.mp shapes v hv) : shape v=true)
  intro n hn onrow
  let L := logX n
  let ell := (r.tau:ℝ)*L
  let R := r.cut n v.rad
  let S := gramSupport R R
  let Q := blockPrimes r n (B v)
  let K := freqOrder v.kappa n
  have hL : 950 ≤ L := by exact_mod_cast onrow.1
  have lp : 0 < L := by linarith
  have tp : 0 < (r.tau:ℝ) := by change 0 < ((267/500:ℚ):ℝ);norm_num
  have ep : 0 < ell := mul_pos tp lp
  have cut (z : ℚ) : r.cut n z = exp (ell*(z:ℝ)) := by
    change exp _ ^ (z:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp]
  have rBig : 1<R := by rw [show R=r.cut n v.rad from rfl,cut]; exact one_lt_exp_iff.mpr (mul_pos ep (Rat.cast_pos.mpr rad0))
  have nr : 0 < (⌊R⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr rBig.le
  have logR : log ⌊R⌋₊ ≤ ell*(v.rad:ℝ) := (log_le_log nr (Nat.floor_le (by linarith))).trans_eq
    (show log R = _ by rw [show R=r.cut n v.rad from rfl,cut,log_exp])
  have rnum := (Rat.cast_le (K:=ℝ)).mpr radmax
  push_cast at rnum
  have logbound : 1+log ⌊R⌋₊ ≤ 21/200*L := by
    dsimp only [ell] at logR
    linarith only [logR,mul_le_mul_of_nonneg_right rnum lp.le,hL]
  have posN : (1:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr rBig.le)
  have ssub : S ⊆ Icc 1 ⌊R⌋₊ := by
    intro d hd
    obtain ⟨rg,d0,_,_⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨d0,Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp rg)).le⟩
  have qp (q : ℕ) (hq : q ∈ Q) : 0 < q := (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2.pos
  have coef := (H25.squareAPI.optimal S (G12.support_divClosed rBig)).2.1
  have valid := (G21.band_geometry r n hn onrow (by decide +kernel) K1Tail.Ray.degree).1
  have wgt (q : ℕ) (hq : q∈Q) : |squareWeight r n 1 q| ≤ 1 := by
    obtain ⟨_,loq⟩ := mem_filter.mp hq
    have nonn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simp only [squareWeight,Rat.cast_one,mul_one,abs_of_nonneg nonn]
    exact (amplitude_le r n q ⟨(B v).lo,(B v).hi,0,0,0⟩ valid (qp q hq) a0.le loq).trans
      (by exact_mod_cast amp)
  have m := PhysicalAC.rankin_mass Q S (squareWeight r n 1) (Y:=threshold n) (exp_pos _).le ssub qp wgt coef
  have hqnum := (Rat.cast_le (K:=ℝ)).mpr qlo
  push_cast at hqnum
  have aPos := (Rat.cast_pos (K:=ℝ)).mpr a0
  have endpts := (Rat.cast_le (K:=ℝ)).mpr ab
  have low : 48 ≤ ell*((B v).lo:ℝ) := hqnum.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL tp.le) aPos.le)
  have primeBill := rate ell (B v).lo (B v).hi ep aPos endpts low
  have qmax := (Rat.cast_le (K:=ℝ)).mpr ratio
  push_cast at qmax
  have qmass : (∑ q∈Q,(q:ℝ)⁻¹) ≤ 11/1000 := by
    have qright := log_le_log (div_pos (aPos.trans_le endpts) aPos) qmax
    have num : log (10103/10000:ℝ)+(42/100)/(48:ℝ)^3 < 11/1000 := by interval_cert 36 20
    apply le_trans _ ((add_le_add qright (le_refl _)).trans num.le)
    simpa only [Q,blockPrimes,cut] using primeBill
  have kpos := (Rat.cast_nonneg (K:=ℝ)).mpr k0
  have klim := (Rat.cast_le (K:=ℝ)).mpr kmax
  push_cast at klim
  have kL := mul_le_mul_of_nonneg_right klim lp.le
  have ex := (one_le_exp_iff.mpr (mul_nonneg kpos lp.le))
  have kn : 0 < (K:ℝ) := by exact_mod_cast (Nat.ceil_pos.mpr (exp_pos ((v.kappa:ℝ)*L)))
  have his : (K:ℝ) ≤ exp ((v.kappa:ℝ)*L+1) := by
    have c : (K:ℝ) < exp ((v.kappa:ℝ)*L)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [exp_add]
    nlinarith only [c,ex,mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (exp_pos ((v.kappa:ℝ)*L)).le]
  have logK : log K ≤ (v.kappa:ℝ)*L+1 := (log_le_log kn his).trans_eq (log_exp _)
  have factor : 2*(2+log K) ≤ 9/100*L := by linarith only [logK,kL,hL]
  have mcap := m.trans (mul_le_mul (mul_le_mul_of_nonneg_left qmass (exp_pos _).le)
    (pow_le_pow_left₀ (by linarith only [log_nonneg posN]) logbound 3)
    (by positivity) (by unfold threshold; positivity))
  have total := (PhysicalAC.ac_mass (PhysicalAC.low (blockSignal v n) (threshold n)) ((n:ℝ)^2) (2*n) K).trans
    (mul_le_mul factor mcap (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have t := tariff hL
  rw [show (9/100:ℝ)*L*exp (93/200*L)*(11/1000)*(21/200*L)^3 =
    9/100*L*(threshold n*(11/1000)*(21/200*L)^3) by unfold threshold; dsimp [L];ring] at t
  have paid := total.trans t
  have nt : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have x : exp (L/2) = n := by change exp (log ((n:ℝ)^2)/2) = n; rw [log_pow];norm_num;exact exp_log nt
  rw [x] at paid
  apply paid.trans_eq
  change _ = ((1-((0:ℚ):ℝ))*(2*n)/(((267/500:ℚ):ℝ)*L))*(1/1000000:ℝ)
  push_cast
  ring

theorem low_paid_of_pe (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v ∈ rows) (ly : v.layout=.ge) :
    OnRow r fun n => smallAC v n ≤ r.unitMass n*(1/1000000:ℝ) :=
  low_paid_from (PrimeBand.expBlockReciprocal_of_pe pe) v hv ly

theorem nonzero_from_high (rate : Rate48) (v : Entry) (hv : v ∈ rows) (ly : v.layout=.ge)
    (upper : OnRow r fun n => remainingAC v n ≤
      r.unitMass n*((B v).oscillation-cap v-(1/1000000:ℚ))) :
    NonzeroJob v.layout r (B v) v.rad v.kappa (cap v) := by
  intro n hn hrow
  rw [ly]
  have split := PhysicalAC.ac_split (blockSignal v n)
    (fun i => (blockSignal v n).modulus i ≤ threshold n) ((n:ℝ)^2) (2*n) (freqOrder v.kappa n)
  have a := low_paid_from rate v hv ly n hn hrow
  have b := upper n hn hrow
  change _ ≤ smallAC v n+remainingAC v n at split
  apply split.trans
  push_cast at b ⊢
  linarith only [a,b]

theorem nonzero_of_high_of_pe (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v ∈ rows) (ly : v.layout=.ge)
    (upper : OnRow r fun n => remainingAC v n ≤
      r.unitMass n*((B v).oscillation-cap v-(1/1000000:ℚ))) :
    NonzeroJob v.layout r (B v) v.rad v.kappa (cap v) :=
  nonzero_from_high (PrimeBand.expBlockReciprocal_of_pe pe) v hv ly upper

#print axioms low_paid_of_pe
#print axioms nonzero_of_high_of_pe
end
end PrimeAlternative.K1Ray



