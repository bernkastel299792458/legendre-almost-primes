import LegendreP2.Proofs.G25.ColumnJobs
import LegendreP2.Rosser.Divisors

/-! S8 SMOOTH_PROOF, used by L7. Bound the full absolute error of one
lower tree by the actual odd squarefree support count. The marked case
uses the spacing 2*p*d, including repeated prime factors of the product. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private theorem primesOfSubset (Z : ℝ) {s : Finset ℕ} (hs : s ∈ (oddPrimes Z).powerset)
    (p : ℕ) (hp : p ∈ s) : p.Prime :=
  (mem_filter.mp (mem_powerset.mp hs hp)).2.1

theorem subsetModulus_injOn (Z : ℝ) : Set.InjOn subsetModulus (oddPrimes Z).powerset := by
  intro s hs t ht heq
  change s ∈ (oddPrimes Z).powerset at hs
  change t ∈ (oddPrimes Z).powerset at ht
  exact (Nat.primeFactors_prod (primesOfSubset Z hs)).symm.trans
    ((congrArg Nat.primeFactors heq).trans (Nat.primeFactors_prod (primesOfSubset Z ht)))

/-- Count and price the kept terms. The count on the right is exactly the
object controlled by R5, including the empty product. -/
theorem singleTree_fee_le_count (rs : RosserAPI) (Z Y : ℝ) (tags : ℕ → ℝ)
    (hY : 100 ≤ Y) (hZ : Z ≤ Real.sqrt Y)
    (ht : ∀ q ∈ oddPrimes Z, Real.log q ≤ tags q)
    (hsmall : ∀ q ∈ oddPrimes Z, q ≤ 7 → (1.12288:ℝ)/oddEuler q ≤ tags q)
    (p n : ℕ) (δ : ℝ) (hd : 0 ≤ δ) :
    (∑ s ∈ (oddPrimes Z).powerset, |subsetCoeff .lower tags Y s| *
      min 1 (2*(p:ℝ)*subsetModulus s/(4*δ*(2*n)))) ≤
      roughModuliCount Z (0.10331*Y) * min 1 (2*(p:ℝ)*(0.10331*Y)/(4*δ*(2*n))) := by
  classical
  let P := (oddPrimes Z).powerset
  let T := P.filter (kept .lower tags Y)
  let A : ℝ := 0.10331*Y
  let fee (d : ℝ) := min 1 (2*(p:ℝ)*d/(4*δ*(2*n)))
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hY]
  have fee_mono : Monotone fee := fun _ _ hab =>
    min_le_min_left _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab (by positivity)) (by positivity))
  have bound (s : Finset ℕ) (hs : s ∈ T) : (subsetModulus s : ℝ) < A := by
    obtain ⟨hs',hk⟩ := mem_filter.mp hs
    have hsub := mem_powerset.mp hs'
    have hh := rs.support .lower Z Y s tags hY (fun _ => hZ) hsub
      (fun q hq => ht q (hsub hq)) (fun q hq => hsmall q (hsub hq)) hk
    simpa only [subsetModulus,Nat.cast_prod] using hh
  have hcount : (T.card : ℝ) ≤ roughModuliCount Z A := by
    unfold roughModuliCount
    apply Nat.cast_le.mpr
    rw [← card_image_of_injOn (f := subsetModulus)
      ((subsetModulus_injOn Z).mono (show (T : Set (Finset ℕ)) ⊆ P from
        fun _ hs => (mem_filter.mp hs).1))]
    apply card_le_card
    rintro d hd'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd'
    have hs' : s ∈ (oddPrimes Z).powerset := (mem_filter.mp hs).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨subsetModulus_pos _ hs',Nat.le_floor (bound s hs).le⟩,
      subsetModulus_odd _ hs',LegendreP2.Rosser.squarefree_prime_prod s (primesOfSubset Z hs'),?_⟩
    intro q hq
    change q ∈ (∏ q ∈ s,q).primeFactors at hq
    rw [Nat.primeFactors_prod (primesOfSubset Z hs')] at hq
    exact Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_powerset.mp hs' hq)).1)
  have heq : (∑ s ∈ P, |subsetCoeff .lower tags Y s| * fee (subsetModulus s)) =
      ∑ s ∈ T, fee (subsetModulus s) := by
    rw [show T = P.filter (kept .lower tags Y) from rfl,sum_filter]
    apply sum_congr rfl
    intro s hs
    by_cases h : kept .lower tags Y s <;> simp [subsetCoeff,h,abs_pow]
  change (∑ s ∈ P, |subsetCoeff .lower tags Y s| * fee (subsetModulus s)) ≤
    roughModuliCount Z A * fee A
  rw [heq]
  calc
    _ ≤ ∑ _s ∈ T, fee A := sum_le_sum (fun s hs => fee_mono (bound s hs).le)
    _ = (T.card : ℝ)*fee A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (le_min zero_le_one (by positivity))

/-- For the actual root polynomial the product index has a unique prime
subset. This transports the termwise fee to its original grouped form. -/
theorem rootPolynomial_fee_le_count (rs : RosserAPI) (k : Greaves) (Y : ℝ) (tags : ℕ → ℝ)
    (hY : 100 ≤ Y) (hZ : k.Z ≤ Real.sqrt Y)
    (ht : ∀ q ∈ oddPrimes k.Z, Real.log q ≤ tags q)
    (hsmall : ∀ q ∈ oddPrimes k.Z, q ≤ 7 → (1.12288:ℝ)/oddEuler q ≤ tags q)
    (n : ℕ) (δ : ℝ) (hd : 0 ≤ δ) :
    (rootPolynomial k tags Y).fee n δ ≤ |k.W| * (roughModuliCount k.Z (0.10331*Y) *
      min 1 (2*(0.10331*Y)/(4*δ*(2*n)))) := by
  classical
  let S := (oddPrimes k.Z).powerset
  let c := subsetCoeff .lower tags Y
  have hbound := singleTree_fee_le_count rs k.Z Y tags hY hZ ht hsmall 1 n δ hd
  simp only [Nat.cast_one,mul_one] at hbound
  change (∑ d ∈ S.image subsetModulus,
    |k.W * ∑ s ∈ S.filter (subsetModulus · = d), c s| *
      min 1 (((2*d:ℕ):ℝ)/(4*δ*(2*n)))) ≤ _
  rw [sum_image (subsetModulus_injOn k.Z)]
  calc
    _ = |k.W| * ∑ s ∈ S, |c s| * min 1 (2*(subsetModulus s:ℝ)/(4*δ*(2*n))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      have he : S.filter (subsetModulus · = subsetModulus s) = {s} := by
        ext t
        rw [mem_filter,mem_singleton]
        exact ⟨fun ⟨ht',h⟩ => subsetModulus_injOn k.Z ht' hs h,
          fun h => by subst t; exact ⟨hs,rfl⟩⟩
      rw [he,sum_singleton,abs_mul]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

end
end LegendreP2.Proofs.G25
