import LegendreP2.Proofs.G27.OddLattice

/-! S5 MAIN_S5, S7 EXTENSION_PROOF §4 and S8 SMOOTH_PROOF. Bound an
absolute Rosser remainder using the number of distinct supported odd
squarefree moduli and the hard or trapezoidal odd-lattice amplitude. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

private def accepted (side : TreeSide) (tags : ℕ → ℝ) (b Y : ℝ) : Finset (Finset ℕ) := by
  classical
  exact (oddPrimes b).powerset.filter (kept side tags Y)

def ModulusCap (side : TreeSide) (tags : ℕ → ℝ) (b Y cap : ℝ) : Prop :=
  ∀ S ⊆ oddPrimes b, kept side tags Y S → (∏ q ∈ S, (q : ℝ)) ≤ cap

theorem modulusCap_of_support (support : type_of% tag_support) (side : TreeSide)
    (tags : ℕ → ℝ) (b Y : ℝ) (hY : 100 ≤ Y) (hb : side = .lower → b ≤ Real.sqrt Y)
    (ht : ∀ q ∈ oddPrimes b, Real.log q ≤ tags q)
    (hsmall : ∀ q ∈ oddPrimes b, q ≤ 7 → (1.12288:ℝ)/oddEuler q ≤ tags q) :
    ModulusCap side tags b Y (0.10331 * Y) :=
  fun S hS hkept => (support side b Y S tags hY hb hS (fun q hq => ht q (hS hq))
    (fun q hq => hsmall q (hS hq)) hkept).le

private theorem accepted_card (side : TreeSide) (tags : ℕ → ℝ) (b Y cap : ℝ)
    (hc : ModulusCap side tags b Y cap) :
    ((accepted side tags b Y).card : ℝ) ≤ roughModuliCount b cap := by
  classical
  let d (S : Finset ℕ) := ∏ q ∈ S, q
  have hpr {S : Finset ℕ} (hS : S ∈ accepted side tags b Y) :
      ∀ q ∈ S, q.Prime := fun _ hq =>
    (mem_filter.mp (mem_powerset.mp (mem_filter.mp hS).1 hq)).2.1
  unfold roughModuliCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn d
  · intro S hS
    have hsubset := mem_powerset.mp (mem_filter.mp hS).1
    have hpf : (d S).primeFactors = S := Nat.primeFactors_prod (hpr hS)
    have hpos : 0 < d S := Finset.prod_pos fun q hq => (hpr hS q hq).pos
    have hcast : ((d S : ℕ) : ℝ) = ∏ q ∈ S, (q:ℝ) := by simp [d]
    have hodd : Odd (d S) := Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      fun q hq => (hpr hS q hq).odd_of_ne_two
        (ne_of_gt (mem_filter.mp (hsubset hq)).2.2)
    have hsq : Squarefree (d S) := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun q hq => (hpr hS q hq).squarefree)
      intro q hq r hr hqr
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr hS q hq) (hpr hS r hr)).mpr hqr)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, Nat.le_floor ?_⟩, hodd, hsq, ?_⟩
    · rw [hcast]
      exact hc S hsubset (mem_filter.mp hS).2
    · intro q hq
      rw [hpf] at hq
      exact Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (hsubset hq)).1)
  · intro S hS T hT he
    simpa only [d, Nat.primeFactors_prod (hpr hS), Nat.primeFactors_prod (hpr hT)] using
      congrArg Nat.primeFactors he

def modulusAmplitude (n p : ℕ) (δ cap : ℝ) : ℝ :=
  if δ = 0 then 1 else min 1 (2*((p:ℝ)*cap)/(4*δ*(2*n)))

private theorem lattice_hard (x h d θ : ℝ) : |latticeError x h d θ 0| ≤ 1 := by
  simp only [latticeError, ite_true]
  apply abs_le.mpr
  constructor <;> linarith [Int.fract_nonneg (x/d+θ), Int.fract_lt_one (x/d+θ),
    Int.fract_nonneg ((x+h)/d+θ), Int.fract_lt_one ((x+h)/d+θ)]

private theorem treeLatticeError_aux (side : TreeSide)
    (n p : ℕ) (δ b : ℝ) (tags : ℕ → ℝ) (Y cap : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) (hcap : 0 ≤ cap)
    (hc : ModulusCap side tags b Y cap) (smooth : δ ≠ 0 → type_of% lattice_smooth) :
    |treeLatticeError side n δ p b tags Y| ≤ roughModuliCount b cap * modulusAmplitude n p δ cap := by
  classical
  have hδ₀ := hδ.1
  let err (S : Finset ℕ) := latticeError ((n:ℝ)^2) (2*n)
    (2*((p:ℝ)*(∏ q ∈ S, (q:ℝ)))) (-(1/2)) δ
  let K := accepted side tags b Y
  have he : treeLatticeError side n δ p b tags Y = ∑ S ∈ K, subsetCoeff side tags Y S * err S := by
    unfold treeLatticeError
    change _ = ∑ S ∈ (oddPrimes b).powerset.filter (kept side tags Y), _
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro S hS
    by_cases h : kept side tags Y S <;> simp [subsetCoeff, h, err]
  have hamp : 0 ≤ modulusAmplitude n p δ cap := by
    unfold modulusAmplitude
    split
    · norm_num
    · apply le_min (by norm_num)
      positivity
  rw [he]
  calc
    _ ≤ ∑ S ∈ K, |subsetCoeff side tags Y S * err S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ K, modulusAmplitude n p δ cap := by
      apply sum_le_sum
      intro S hS
      have hsubset := mem_powerset.mp (mem_filter.mp hS).1
      have hkept := (mem_filter.mp hS).2
      rw [abs_mul]
      simp only [subsetCoeff, hkept, ite_true, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      by_cases hzero : δ = 0
      · subst δ
        simpa only [err, modulusAmplitude, ite_true] using
          lattice_hard ((n:ℝ)^2) (2*n) (2*((p:ℝ)*(∏ q ∈ S, (q:ℝ)))) (-(1/2))
      · have hprod : 0 < ∏ q ∈ S, (q:ℝ) := Finset.prod_pos fun q hq =>
          by exact_mod_cast (mem_filter.mp (hsubset hq)).2.1.pos
        have h := smooth hzero ((n:ℝ)^2) (2*n) (2*((p:ℝ)*(∏ q ∈ S, (q:ℝ)))) (-(1/2)) δ
          (by positivity) (by positivity) ⟨lt_of_le_of_ne hδ.1 (Ne.symm hzero), hδ.2⟩
        apply h.trans
        simp only [modulusAmplitude, hzero, ite_false]
        apply min_le_min_left
        apply div_le_div_of_nonneg_right _ (by positivity)
        gcongr
        exact hc S hsubset hkept
    _ = (K.card : ℝ) * modulusAmplitude n p δ cap := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (accepted_card side tags b Y cap hc) hamp

theorem treeLatticeError_le (smooth : type_of% lattice_smooth) (side : TreeSide)
    (n p : ℕ) (δ b : ℝ) (tags : ℕ → ℝ) (Y cap : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) (hcap : 0 ≤ cap)
    (hc : ModulusCap side tags b Y cap) :
    |treeLatticeError side n δ p b tags Y| ≤ roughModuliCount b cap * modulusAmplitude n p δ cap :=
  treeLatticeError_aux side n p δ b tags Y cap hn hp hδ hcap hc (fun _ => smooth)

theorem treeLatticeError_hard (side : TreeSide) (n p : ℕ) (b : ℝ) (tags : ℕ → ℝ) (Y cap : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hcap : 0 ≤ cap) (hc : ModulusCap side tags b Y cap) :
    |treeLatticeError side n 0 p b tags Y| ≤ roughModuliCount b cap := by
  simpa [modulusAmplitude] using treeLatticeError_aux side n p 0 b tags Y cap hn hp
    (by norm_num) hcap hc (fun h => (h rfl).elim)

end LegendreP2.Proofs.G27
