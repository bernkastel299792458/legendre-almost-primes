import LegendreP2.Proofs.H28.PriceLattice
import LegendreP2.Proofs.H28.PriceGram
import LegendreP2.Proofs.G28.TightData
import LegendreP2.Proofs.G12.Support
import LegendreP2.Interval.Exp
import LegendreP2.Proofs.H28.MomentMass
import LegendreP2.Proofs.H28.PriceMesh

/-! S7 §IV. The signed zero-moment bound, its primary hard-window charge, and its secondary square. -/

/-! S7 §IV. Turn a signed zero-moment estimate on the actual support
into the allocated positive height of one hard-window cell. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

def HardMomentBudget (row : BandRow) (rad cut M : ℚ) : Prop :=
  OnRow row fun n =>
    let R := row.cut n rad
    let S := gramSupport R (row.cut n cut)
    (gram S)^2*(∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤ (M:ℝ)*R^2

def hardGap (v : PrimaryWitness) (s : AbelStep) : ℚ := s.hi+2*v.radius-25/26
def hardFactor (v : PrimaryWitness) (s : AbelStep) : ℚ :=
  (expPoint 16 (max (hardGap v s*176.28) (hardGap v s*176.8))).hi
def hardPrice (v : PrimaryWitness) (s : AbelStep) (M : ℚ) : ℚ :=
  oddAmplitude tightRow s.lo*M*hardFactor v s/(2*v.slope^2*176.28)

theorem absorbSignedMass {N R : ℝ} (n0 : 0 ≤ N) (nR : N ≤ R) (large : (10:ℝ)^16 ≤ R) :
    1.396*N^2+1408*N*Real.sqrt N+257234*N ≤ 1.397*R^2 := by
  have r0 := n0.trans nR
  have root : (10:ℝ)^8 ≤ Real.sqrt R :=
    (Real.le_sqrt (by norm_num) r0).mpr (by norm_num at large ⊢; exact large)
  have rx := Real.sq_sqrt r0
  have loss := mul_le_mul_of_nonneg_right (show (1408:ℝ) ≤ 0.0009*Real.sqrt R by
    linarith only [root]) (Real.sqrt_nonneg R)
  have second : 1408*Real.sqrt R ≤ 0.0009*R := by nlinarith only [loss,rx]
  have tail : 257234 ≤ (0.0001:ℝ)*R := by linarith only [large]
  calc
    _ ≤ 1.396*R^2+1408*R*Real.sqrt R+257234*R := by
      gcongr
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left second r0,mul_le_mul_of_nonneg_left tail r0]

def LargeSignedZero : Prop :=
    ∀ (S : Finset ℕ), divClosed S → ∀ (N : ℕ), 11 ≤ N → (∀ u ∈ S, u ≤ N) →
      (gram S)^2*(∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤
        1.396*(N:ℝ)^2+1408*(N:ℝ)*Real.sqrt N+257234*N

theorem hardBudget_of_signed (row : BandRow) (rad cut : ℚ)
    (large : OnRow row fun n => (10:ℝ)^16 ≤ row.cut n rad)
    (signed : LargeSignedZero) :
    HardMomentBudget row rad cut 1.397 := by
  intro n hn hc
  let R := row.cut n rad
  let S := gramSupport R (row.cut n cut)
  let N := ⌊R⌋₊
  have lb := large n hn hc
  change (10:ℝ)^16 ≤ R at lb
  have rp : 1 < R := by linarith only [lb]
  have lim : 11 ≤ N := Nat.le_floor (show (11:ℝ) ≤ R by linarith only [lb])
  have each (u : ℕ) (hu : u ∈ S) : u ≤ N := Nat.le_floor
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hu).1)).le
  have closed : divClosed S := G12.support_divClosed rp
  have bound := signed S closed N lim each
  apply bound.trans
  simpa only [Rat.cast_ofScientific] using
    absorbSignedMass (Nat.cast_nonneg N) (Nat.floor_le (zero_lt_one.trans rp).le) lb

theorem hardRemainderNorm (r : BandRow) (hard : r.delta=0) (n q : ℕ) (rad cut : ℚ) :
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    |(OuterKernel.square rad cut 1).remainderAt r n q| ≤ ((r.kernel n).W-(r.kernel n).w q)*
      (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) := by
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let W := (r.kernel n).W-(r.kernel n).w q
  let E := fun m : ℕ => latticeError ((n:ℝ)^2) (2*n) ((q:ℝ)*m) 0 (r.delta:ℝ)
  have nn : 0 ≤ W := sub_nonneg.mpr (min_le_left _ _)
  have one (m : ℕ) : |E m| ≤ 1 := by
    simpa [E,hard] using (hardLatticeError_le_one ((n:ℝ)^2) (2*n) ((q:ℝ)*m) 0)
  change |W*(↑(1:ℚ):ℝ)*(∑ m ∈ lcmSupport S, lcmCoeff S (selbergCoeff S) m*E m)| ≤ _
  rw [Rat.cast_one,mul_one,abs_mul,abs_of_nonneg nn]
  apply mul_le_mul_of_nonneg_left _ nn
  apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro m _
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left (one m) (abs_nonneg (lcmCoeff S (selbergCoeff S) m))

theorem priceHardMoment339 (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (valid : OnRow tightRow fun n => (tightRow.kernel n).Valid)
    (v : PrimaryWitness) (s : AbelStep) (M fee : ℚ)
    (wc : restrictedSlabOK v.radius v.cut 176.28 176.8 (v.slope-v.radius) v.gram)
    (pos : 0 < v.slope ∧ 0 ≤ s.lo ∧ 0 ≤ M)
    (tariff : hardPrice v s M ≤ fee)
    (moment : HardMomentBudget tightRow v.radius v.cut M) :
    OnRow tightRow (fun n => ∀ q ∈ LegendreInputs.primesLT (tightRow.cut n s.hi),
      tightRow.cut n s.lo ≤ (q:ℝ) →
      |(OuterKernel.square v.radius v.cut 1).remainderAt tightRow n q| ≤ tightRow.unitMass n*fee/q) := by
  intro n hn hc q hq hl
  let ell := (tightRow.tau:ℝ)*logX n
  let R := tightRow.cut n v.radius
  let S := gramSupport R (tightRow.cut n v.cut)
  let W := (tightRow.kernel n).W-(tightRow.kernel n).w q
  let A := (oddAmplitude tightRow s.lo:ℝ)
  have low : 339 ≤ logX n := by exact_mod_cast hc.1
  have high : logX n ≤ 340 := by exact_mod_cast hc.2 340 (by decide +kernel)
  have form : ell=(13/25)*logX n := by
    dsimp [ell]; rw [show tightRow.tau=13/25 by decide +kernel]; push_cast; rfl
  have l : 176.28 ≤ ell := by linarith only [form,low]
  have u : ell ≤ 176.8 := by linarith only [form,high]
  have ep : 0 < ell := by linarith only [l]
  have rp : 0 < (n:ℝ) := by exact_mod_cast hn
  have qp : 0 < (q:ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hq).2.pos
  have sp : 0 < (v.slope:ℝ) := Rat.cast_pos.mpr pos.1
  have mp : 0 ≤ (M:ℝ) := Rat.cast_nonneg.mpr pos.2.2
  have ec (b : ℚ) : tightRow.cut n b = Real.exp ((b:ℝ)*ell) := by
    change Real.exp ell ^ (b:ℝ) = _
    rw [← Real.exp_mul,mul_comm]
  have G := restrictedSlab_lower h sq _ _ _ _ _ _ wc ell (by exact_mod_cast l) (by exact_mod_cast u)
  simp only [← ec,Rat.cast_sub,add_sub_cancel] at G
  have den : (v.slope:ℝ)*ell ≤ gram S := by convert G using 1 <;> ring
  have wp : 0 ≤ W := sub_nonneg.mpr (min_le_left _ _)
  have amp : W ≤ A := amplitude_le tightRow n q s (valid n hn hc) (Nat.mem_primesBelow.mp hq).2.pos pos.2.1 hl
  have ap := wp.trans amp
  let err := |(OuterKernel.square v.radius v.cut 1).remainderAt tightRow n q|
  have covered : (gram S)^2*err ≤ A*((M:ℝ)*R^2) := by
    have hard := hardRemainderNorm tightRow (by decide +kernel) n q v.radius v.cut
    calc
      _ ≤ (gram S)^2*(W*∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) :=
        mul_le_mul_of_nonneg_left hard (sq_nonneg _)
      _ = W*((gram S)^2*∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) := by ring
      _ ≤ _ := mul_le_mul amp (moment n hn hc)
        (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) ap
  have cheap : err*((v.slope:ℝ)*ell)^2 ≤ A*((M:ℝ)*R^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos sp ep).le den 2) (abs_nonneg _)).trans
      ((mul_comm err ((gram S)^2)).le.trans covered)
  let E := (hardFactor v s:ℝ)
  let gap := (hardGap v s:ℝ)
  have epos : 0 ≤ E := (Real.exp_pos _).le.trans (expPoint_sound 16 _).2
  have expB : Real.exp (gap*ell) ≤ E := by
    apply le_trans (Real.exp_le_exp.mpr ?_) (expPoint_sound 16 _).2
    change _ ≤ (↑(max (hardGap v s*176.28) (hardGap v s*176.8)):ℝ)
    push_cast
    rcases le_total 0 gap with g | g
    · exact (mul_le_mul_of_nonneg_left u g).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left l g).trans (le_max_left _ _)
  have logn : Real.log n = (25/26)*ell := by
    have lx : logX n = 2*Real.log n := by simp [logX,Real.log_pow]
    linarith only [lx,form]
  have boundQ := (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hq).1).le
  rw [ec] at boundQ
  have geo : R^2*(q:ℝ) ≤ (n:ℝ)*E := by
    have geom : R^2*Real.exp ((s.hi:ℝ)*ell) = (n:ℝ)*Real.exp (gap*ell) := by
      rw [show R=tightRow.cut n v.radius from rfl,ec,pow_two,← Real.exp_add,← Real.exp_add,
        ← Real.exp_log rp,← Real.exp_add,logn]
      congr 1
      dsimp [gap,hardGap]; push_cast; ring
    exact (mul_le_mul_of_nonneg_left boundQ (sq_nonneg R)).trans
      (geom.le.trans (mul_le_mul_of_nonneg_left expB rp.le))
  have weight := mul_le_mul_of_nonneg_left geo (mul_nonneg ap mp)
  have price : err*q ≤ (n:ℝ)*A*M*E/((v.slope:ℝ)*ell)^2 := by
    apply (le_div_iff₀ (pow_pos (mul_pos sp ep) 2)).mpr
    calc
      _ = (err*((v.slope:ℝ)*ell)^2)*q := by ring
      _ ≤ (A*((M:ℝ)*R^2))*q := mul_le_mul_of_nonneg_right cheap qp.le
      _ = (A*M)*(R^2*q) := by ring
      _ ≤ (A*M)*(n*E) := weight
      _ = _ := by ring
  have fee' := (Rat.cast_le (K := ℝ)).mpr tariff
  unfold hardPrice at fee'
  push_cast at fee'
  have den2 : 0 < 2*(v.slope:ℝ)^2*176.28 := by positivity
  have den3 : 2*(v.slope:ℝ)^2*176.28 ≤ 2*(v.slope:ℝ)^2*ell :=
    mul_le_mul_of_nonneg_left l (by positivity)
  have smaller : A*M*E/(2*(v.slope:ℝ)^2*ell) ≤ (fee:ℝ) :=
    (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg ap mp) epos) den2 den3).trans fee'
  have unit : tightRow.unitMass n = 2*(n:ℝ)/ell := by
    unfold BandRow.unitMass; rw [show tightRow.delta=0 by decide +kernel]; simp [ell]
  apply (le_div_iff₀ qp).mpr
  apply price.trans
  rw [unit]
  calc
    _ = (2*(n:ℝ)/ell)*(A*M*E/(2*(v.slope:ℝ)^2*ell)) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left smaller (by positivity)

#print axioms hardRemainderNorm
#print axioms hardBudget_of_signed
#print axioms priceHardMoment339

theorem absoluteSigned339 (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (valid : OnRow tightRow fun n => (tightRow.kernel n).Valid) (signed : LargeSignedZero)
    (j : BlockJob) (v : PrimaryWitness) (s : AbelStep) (fee : ℚ)
    (point : j.model = .pointwise) (ok : squareCellOK tightRow s v.radius v.cut = true)
    (wc : restrictedSlabOK v.radius v.cut 176.28 176.8 (v.slope-v.radius) v.gram)
    (bounds : 0 < v.slope ∧ 0 ≤ s.lo ∧ 0.22 ≤ v.radius ∧ hardPrice v s 1.397 ≤ fee)
    (tariff : SquareTariff tightRow {s with height := s.height-fee} v.radius v.cut) :
    PrimeHeightJob tightRow j s := by
  have large : OnRow tightRow fun n => (10:ℝ)^16 ≤ tightRow.cut n v.radius := by
    intro n _ hc
    let ell := (tightRow.tau:ℝ)*logX n
    have l : 339 ≤ logX n := by exact_mod_cast hc.1
    have form : ell = (13/25)*logX n := by
      dsimp [ell]; rw [show tightRow.tau=13/25 by decide +kernel]; push_cast; rfl
    have rlo := (Rat.cast_le (K := ℝ)).mpr bounds.2.2.1
    rw [Rat.cast_ofScientific] at rlo
    have small := mul_le_mul_of_nonneg_right rlo (by linarith only [l,form] : 0 ≤ ell)
    change _ ≤ Real.exp ell ^ (v.radius:ℝ)
    rw [← Real.exp_mul,mul_comm ell]
    apply (by interval_cert 56 32 : (10:ℝ)^16 < Real.exp 38).le.trans
    exact Real.exp_le_exp.mpr (by linarith only [small,l,form])
  exact absoluteCell_of_tariff sq tightRow j s v.radius v.cut fee point ok (by decide +kernel) valid tariff
    (priceHardMoment339 h sq valid v s 1.397 fee wc ⟨bounds.1,bounds.2.1,by decide +kernel⟩
      bounds.2.2.2 (hardBudget_of_signed tightRow v.radius v.cut large signed))

#print axioms absoluteSigned339
end
end LegendreP2.Proofs.H28

/-! S7 §IV. The common zero-moment estimate used by all unsigned
outer prices and by the positive remaining Rosser marks. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton

theorem largeSignedPrice : LargeSignedZero := by
  intro S closed N hN support
  convert signedMassBound S closed N hN support using 1 <;> ring

#print axioms largeSignedPrice
end LegendreP2.Proofs.H28

/-! S7 §IV. Large secondary squares whose signed moment can be used
after recovering the Gram factor from G15's exact support. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

def SecondaryReceipt.signedNorm (s : SecondaryReceipt) : ℚ :=
  1.397*(s.bound:ℚ)^2/s.gram^2

theorem secondarySignedReceipt (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (signed : LargeSignedZero) (s : SecondaryReceipt) (ok : s.check) (q : ℕ)
    (qcut : Real.exp s.cutLog ≤ q) (large : 10^16 ≤ s.bound) :
    let S := gramSupport (Real.exp s.radiusLog) (Real.exp s.cutLog)
    divClosed S ∧ (∀ d ∈ S, ∀ p ∈ d.primeFactors, (p:ℝ)<q) ∧
      (0 < (s.gram:ℝ) ∧ (s.gram:ℝ) ≤ gram S) ∧
      (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤ (s.signedNorm:ℝ) := by
  obtain ⟨closed,cut,gram,_⟩ := secondaryReceipt_sound h sq s ok q qcut
  let S := gramSupport (Real.exp s.radiusLog) (Real.exp s.cutLog)
  have cap := (expPoint_sound 16 s.radiusLog).2.trans (Rat.cast_le.mpr ok.2.2.2)
  rw [Rat.cast_natCast] at cap
  have dim : ∀ p∈S,p ≤ s.bound := by
    intro p pp
    exact_mod_cast (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp pp).1)).le.trans cap
  have dom := signed S closed s.bound ((by decide : 11 ≤ 10^16).trans large) dim
  have absorb := absorbSignedMass (Nat.cast_nonneg s.bound) (le_refl _) (by exact_mod_cast large)
  have f : 0 ≤ ∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m| := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨closed,cut,gram,?_⟩
  unfold SecondaryReceipt.signedNorm; push_cast
  apply (le_div_iff₀ (sq_pos_of_pos gram.1)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ gram.1.le gram.2 2) f).trans (dom.trans absorb)

#print axioms secondarySignedReceipt
end
end LegendreP2.Proofs.H28
