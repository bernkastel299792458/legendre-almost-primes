import LegendreP2.Proofs.G25.MarkedColumn
import LegendreP2.Proofs.G25.ColumnSupport

/-! L7, S8 SMOOTH_PROOF. Identify the signed main terms of the two actual
odd-lattice polynomials with G09's densityMain. The mark contributes 1/p;
the lattice of spacing 2d contributes the factor one half of the full mass. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private theorem sum_by_modulus {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (c : ι → ℝ) (f : ℕ → ℝ) :
    (∑ v ∈ S.image d, (∑ s ∈ S.filter (d · = v), c s) * f v) =
      ∑ s ∈ S, c s * f (d s) := by
  classical
  simp_rw [sum_mul]
  calc
    _ = ∑ v ∈ S.image d, ∑ s ∈ S.filter (d · = v), c s * f (d s) := by
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro s hs
      rw [(mem_filter.mp hs).2]
    _ = _ := sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem d) _

theorem rootPolynomial_main (k : Greaves) (tags : ℕ → ℝ) (Y : ℝ) (n : ℕ) (δ : ℝ) :
    (rootPolynomial k tags Y).main n δ =
      (1-δ)*(n:ℝ)*k.W*densityMain .lower (oddPrimes k.Z) tags Y := by
  classical
  let S := (oddPrimes k.Z).powerset
  let c := subsetCoeff .lower tags Y
  change (∑ d ∈ S.image subsetModulus, (k.W * ∑ s ∈ S.filter (subsetModulus · = d), c s) *
    ((1-δ)*(2*n)/((2*d:ℕ):ℝ))) = _
  calc
    _ = k.W * ∑ s ∈ S, c s * ((1-δ)*(2*n)/((2*subsetModulus s:ℕ):ℝ)) := by
      simp_rw [mul_assoc]
      rw [← mul_sum,sum_by_modulus]
    _ = _ := by
      rw [show (1-δ)*(n:ℝ)*k.W = k.W*((1-δ)*n) by ring,
        mul_assoc k.W ((1-δ)*n) _]
      apply congrArg (k.W * ·)
      rw [densityMain,mul_sum]
      apply sum_congr rfl
      intro s hs
      have hd : (∏ p ∈ s, (p:ℝ)) ≠ 0 := by
        simpa only [subsetModulus,Nat.cast_prod] using
          (Nat.cast_ne_zero (R := ℝ)).mpr (subsetModulus_pos k.Z hs).ne'
      simp only [subsetModulus,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_prod,c]
      field_simp [hd] <;> ring

theorem markedPolynomial_main (k : Greaves) (tags : ℕ → ℕ → ℝ)
    (Y : ℕ → ℝ) (n : ℕ) (δ : ℝ) :
    (markedPolynomial k tags Y).main n δ =
      (1-δ)*(n:ℝ)*∑ p ∈ markedPrimes k,
        (k.w p / p)*densityMain .lower (oddPrimes k.Z) (tags p) (Y p) := by
  classical
  unfold OddPolynomial.main markedPolynomial
  dsimp only
  rw [sum_by_modulus]
  change (∑ x ∈ markedPrimes k ×ˢ (oddPrimes k.Z).powerset,
    (k.w x.1 * subsetCoeff .lower (tags x.1) (Y x.1) x.2) *
    ((1-δ)*(2*n)/((2*(x.1*subsetModulus x.2):ℕ):ℝ))) = _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.1.ne_zero
  rw [densityMain,← mul_assoc ((1-δ)*(n:ℝ)) (k.w p/p) _,mul_sum]
  apply sum_congr rfl
  intro s hs
  have hd : (∏ q ∈ s, (q:ℝ)) ≠ 0 := by
    simpa only [subsetModulus,Nat.cast_prod] using
      (Nat.cast_ne_zero (R := ℝ)).mpr (subsetModulus_pos k.Z hs).ne'
  simp only [subsetModulus,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_prod]
  field_simp [hd,hp0] <;> ring

/-- Triangle inequality after collecting equal products p*d. The term
from each marked prime then has the full R25 support discount at 2pd. -/
theorem markedPolynomial_fee_le_count (rs : RosserAPI) (k : Greaves)
    (tags : ℕ → ℕ → ℝ) (Y : ℕ → ℝ)
    (hY : ∀ p ∈ markedPrimes k, 100 ≤ Y p)
    (hZ : ∀ p ∈ markedPrimes k, k.Z ≤ Real.sqrt (Y p))
    (ht : ∀ p ∈ markedPrimes k, ∀ q ∈ oddPrimes k.Z, Real.log q ≤ tags p q)
    (hs : ∀ p ∈ markedPrimes k, ∀ q ∈ oddPrimes k.Z, q ≤ 7 →
      (1.12288:ℝ)/oddEuler q ≤ tags p q)
    (n : ℕ) (δ : ℝ) (hd : 0 ≤ δ) :
    (markedPolynomial k tags Y).fee n δ ≤
      ∑ p ∈ markedPrimes k, |k.w p| * (roughModuliCount k.Z (0.10331*Y p) *
        min 1 (2*(p:ℝ)*(0.10331*Y p)/(4*δ*(2*n)))) := by
  classical
  let T := markedPrimes k ×ˢ (oddPrimes k.Z).powerset
  let d (x : ℕ × Finset ℕ) := x.1*subsetModulus x.2
  let c (x : ℕ × Finset ℕ) := k.w x.1 * subsetCoeff .lower (tags x.1) (Y x.1) x.2
  let f (a : ℕ) := min (1:ℝ) ((2*(a:ℝ))/(4*δ*(2*n)))
  have fq (a : ℕ) : 0 ≤ f a := le_min zero_le_one (by positivity)
  change (∑ v ∈ T.image d, |∑ x ∈ T.filter (d · = v), c x| *
    min 1 (((2*v:ℕ):ℝ)/(4*δ*(2*n)))) ≤ _
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ ∑ v ∈ T.image d, (∑ x ∈ T.filter (d · = v), |c x|) * f v := by
      apply sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (fq v)
    _ = ∑ x ∈ T, |c x| * f (d x) := sum_by_modulus T d (fun x => |c x|) f
    _ = ∑ p ∈ markedPrimes k, |k.w p| * ∑ s ∈ (oddPrimes k.Z).powerset,
        |subsetCoeff .lower (tags p) (Y p) s| * min 1 (2*(p:ℝ)*subsetModulus s/(4*δ*(2*n))) := by
      rw [show T = markedPrimes k ×ˢ (oddPrimes k.Z).powerset from rfl,sum_product]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      simp only [c,f,d,Nat.cast_mul,abs_mul,mul_assoc]
    _ ≤ _ := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (singleTree_fee_le_count rs k.Z (Y p) (tags p) (hY p hp) (hZ p hp)
        (ht p hp) (hs p hp) p n δ hd) (abs_nonneg _)

end
end LegendreP2.Proofs.G25
