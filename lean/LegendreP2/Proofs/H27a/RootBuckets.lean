import LegendreP2.Proofs.H27a.PrimeAxis
import LegendreP2.Proofs.H27a.Euler
import LegendreP2.Proofs.H23.PrimeTable
import LegendreP2.Proofs.G27.TightAbelCalc

/-! S8 SMOOTH_PROOF, half-logarithm prime buckets. Finite buckets use the
kernel-checked prime list below 65536. Analytic buckets use strict prime
harmonic prefixes at both endpoints. -/
noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

def logBucket (z : ℝ) (j : ℕ) : Finset ℕ :=
  (oddPrimes z).filter fun p => (j:ℝ)/2 ≤ Real.log p ∧ Real.log p < ((j:ℝ)+1)/2

def BucketBound (j : ℕ) (W : ℚ) : Prop := ∀ z : ℝ,
  ∑ p ∈ logBucket z j, Real.log p / p ≤ (W:ℝ)

def primeLogFee (p : ℕ) : ℕ :=
  (((p^256).log2+1)*69315*10^5+256*p-1)/(256*p)

private theorem primeLogFee_ge {p : ℕ} (hp : p.Prime) :
    Real.log p / p ≤ (primeLogFee p : ℝ)/10^10 := by
  let m := (p^256).log2+1
  have hnat : p^256 ≤ 2^m := Nat.lt_log2_self.le
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have H := Real.log_le_log (by positivity : 0 < (p:ℝ)^256)
    (show (p:ℝ)^256 ≤ (2:ℝ)^m by exact_mod_cast hnat)
  rw [Real.log_pow,Real.log_pow] at H
  have hb : Real.log 2 ≤ 69315/100000 := by
    have price : (tightLogBox 2).hi ≤ 69315/100000 := by decide +kernel
    have K := (tightLogBox_sound (q := 2) (by decide)).2.trans (Rat.cast_le.mpr price)
    norm_num at K ⊢
    exact K
  have cap : m*69315*10^5 ≤ (primeLogFee p)*(256*p) := by
    let d := 256*p
    let f := m*69315*10^5
    have dpos : 0 < d := Nat.mul_pos (by decide) hp.pos
    change f ≤ ((f+d-1)/d)*d
    have hn := Nat.mod_lt (f+d-1) dpos
    have he := Nat.mod_add_div (f+d-1) d
    rw [Nat.mul_comm d] at he
    omega
  have cap' : (m:ℝ)*69315*10^5 ≤ (primeLogFee p:ℝ)*(256*p) := by exact_mod_cast cap
  rw [div_le_div_iff₀ ppos (by norm_num)]
  norm_num only [Nat.cast_ofNat] at H
  nlinarith only [H, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) m),cap']

theorem finiteBucket {j a b : ℕ} {W : ℚ} (hb : b ≤ 65536)
    (ha : a = 3 ∨ 0 < a ∧ (tightLogBox (a-1:ℕ)).hi < (j:ℚ)/2)
    (hbpos : 0 < b) (hend : ((j:ℚ)+1)/2 ≤ (tightLogBox b).lo)
    (hfee : (((H23.primeList a b).map primeLogFee).sum:ℚ)/10^10 ≤ W) : BucketBound j W := by
  intro z
  let ps := H23.primeList a b
  have hsub : logBucket z j ⊆ ps.toFinset := by
    intro p hp
    obtain ⟨hz,lo,hi⟩ := mem_filter.mp hp
    obtain ⟨_,pp,p3⟩ := mem_filter.mp hz
    apply List.mem_toFinset.mpr
    apply (H23.mem_primeList hb).mpr
    refine ⟨?_,?_,pp⟩
    · rcases ha with rfl | ⟨ha,haa⟩
      · omega
      · by_contra! lt
        have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
        have ha' : p ≤ a-1 := by omega
        have hapos : 0 < a-1 := lt_of_lt_of_le pp.pos ha'
        have H := (tightLogBox_sound (q := (a-1:ℕ)) (by exact_mod_cast hapos)).2
        have HL := (Rat.cast_lt (K:=ℝ)).mpr haa
        simp only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at HL
        simp only [Rat.cast_natCast] at H
        linarith only [lo,HL,H,Real.log_le_log ppos (Nat.cast_le.mpr ha')]
    · by_contra! le
      have H := (tightLogBox_sound (q := (b:ℚ)) (by exact_mod_cast hbpos)).1
      simp only [Rat.cast_natCast] at H
      have HL := (Rat.cast_le (K:=ℝ)).mpr hend
      simp only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,Rat.cast_natCast] at HL
      linarith only [hi, H, HL, Real.log_le_log (Nat.cast_pos.mpr hbpos) (Nat.cast_le.mpr le)]
  have hf : ∑ p ∈ logBucket z j, Real.log p / p ≤ ∑ p ∈ ps.toFinset, (primeLogFee p:ℝ)/10^10 := by
    apply le_trans (sum_le_sum (g := fun p => (primeLogFee p:ℝ)/10^10)
      (fun p hp => primeLogFee_ge (mem_filter.mp (mem_filter.mp hp).1).2.1)) _
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  apply hf.trans
  rw [← sum_div]
  have hh := List.sum_toFinset primeLogFee (H23.nodup_primeList a b)
  have hh' : (∑ p ∈ ps.toFinset, primeLogFee p) = (ps.map primeLogFee).sum := hh
  change (((ps.map primeLogFee).sum:ℕ):ℚ)/10^10 ≤ W at hfee
  rw [← hh'] at hfee
  simpa only [Rat.cast_div,Rat.cast_natCast,Nat.cast_sum,Rat.cast_sum,Rat.cast_pow,Rat.cast_ofNat] using
    ((Rat.cast_le (K:=ℝ)).mpr hfee)

def analyticBucketFee (j : ℕ) : ℚ :=
  let a := (j:ℚ)/2
  let b := ((j:ℚ)+1)/2
  b*((tightLogBox (b/a)).hi+endpointRate a/a^3+endpointRate b/b^3)

theorem analyticBucket (pe : LegendreInputs.PrimeEstimates) {j : ℕ} (hj : 14 ≤ j) :
    BucketBound j (analyticBucketFee j) := by
  intro z
  let a : ℚ := j/2
  let b : ℚ := ((j:ℚ)+1)/2
  let x := Real.exp (a:ℝ)
  let y := Real.exp (b:ℝ)
  have ha : (7:ℚ) ≤ a := by
    dsimp only [a]
    have hj' : (14:ℚ) ≤ (j:ℚ) := by exact_mod_cast hj
    linarith
  have hb : a ≤ b := by dsimp [a,b]; linarith
  have ap : (0:ℝ) < (a:ℝ) := Rat.cast_pos.mpr (by linarith)
  have bp : (0:ℝ) < (b:ℝ) := Rat.cast_pos.mpr (by linarith)
  have logx : Real.log x = (a:ℝ) := Real.log_exp _
  have logy : Real.log y = (b:ℝ) := Real.log_exp _
  have xy : x ≤ y := Real.exp_le_exp.mpr (Rat.cast_le.mpr hb)
  have sub : logBucket z j ⊆ axisPrimes x y := by
    intro p hp
    obtain ⟨hz,lo,hi⟩ := mem_filter.mp hp
    have pp := (mem_filter.mp hz).2.1
    have pp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
    apply mem_filter.mpr
    refine ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ?_, pp⟩, ?_⟩
    · exact (Real.log_lt_iff_lt_exp pp0).mp (by simpa [b] using hi)
    · exact (Real.le_log_iff_exp_le pp0).mp (by simpa [a] using lo)
  have mass := strict_mass (Real.exp_pos _).le xy
  have lo := abs_le.mp (endpointRate_sound pe ha (Real.exp_pos _) logx.ge)
  have hi := abs_le.mp (endpointRate_sound pe (ha.trans hb) (Real.exp_pos _) logy.ge)
  have ratio := (tightLogBox_sound (q := b/a) (div_pos (by linarith) (by linarith))).2
  rw [Rat.cast_div,Real.log_div bp.ne' ap.ne'] at ratio
  simp only [LegendreInputs.center,Real.log_exp] at lo hi
  have hH : LegendreInputs.Hleft y - LegendreInputs.Hleft x ≤
      ((tightLogBox (b/a)).hi:ℝ)+((endpointRate a/a^3:ℚ):ℝ)+((endpointRate b/b^3:ℚ):ℝ) := by
    linarith only [lo.1,hi.2,ratio]
  apply le_trans (sum_le_sum (g := fun p : ℕ => (b:ℝ)*(p:ℝ)⁻¹) (fun p hp => by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [b] using (mem_filter.mp hp).2.2.le)) _
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mul_nonneg bp.le (by positivity))) _
  rw [← mul_sum,← mass]
  simpa only [analyticBucketFee, a,b,Rat.cast_add,Rat.cast_mul] using mul_le_mul_of_nonneg_left hH bp.le

end LegendreP2.Proofs.H27a
