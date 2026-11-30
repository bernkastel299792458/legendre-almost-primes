import LegendreP2.Proofs.G27.SupportFee
import LegendreP2.Skeleton.Oscillation

/-! S7 FOURIER_PROOF §4. Reindex a fixed Rosser tree by the actual odd
squarefree denominator. The prime axis lies inside the denominator axis in
all 34 selected root blocks on [339,340]. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def treeDen (S : Finset ℕ) := ∏ q ∈ S, q

def treeDenominators (side : TreeSide) (b : ℝ) (t : ℕ → ℝ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (((oddPrimes b).powerset.filter (kept side t Y)).image treeDen)

def treeWeight (side : TreeSide) (t : ℕ → ℝ) (Y : ℝ) (d : ℕ) : ℝ :=
  subsetCoeff side t Y d.primeFactors

private theorem den_factors {b : ℝ} {S : Finset ℕ} (hs : S ⊆ oddPrimes b) :
    (treeDen S).primeFactors = S :=
  Nat.primeFactors_prod fun q hq => (mem_filter.mp (hs hq)).2.1

theorem treeDen_mem {side : TreeSide} {t : ℕ → ℝ} {b Y cap : ℝ}
    (hc : ModulusCap side t b Y cap) {d : ℕ} (hd : d ∈ treeDenominators side b t Y) :
    0 < d ∧ Odd d ∧ (d : ℝ) ≤ cap ∧ |treeWeight side t Y d| = 1 := by
  classical
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
  obtain ⟨hs, hk⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hs
  refine ⟨prod_pos fun q hq => (mem_filter.mp (hsub hq)).2.1.pos, ?_, ?_, ?_⟩
  · exact prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun q hq =>
      (mem_filter.mp (hsub hq)).2.1.odd_of_ne_two (ne_of_gt (mem_filter.mp (hsub hq)).2.2)
  · simpa [treeDen] using hc S hsub hk
  · simp [treeWeight, den_factors hsub, subsetCoeff, hk]

def hardTreeSum (I J : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ I, ∑ p ∈ J, w d * latticeError ((n:ℝ)^2) (2*n) (2*((p:ℝ)*d)) (-(1/2)) 0

/-- Reindex before taking the absolute value. In particular the signed
coefficient has the same value for all primes in J. -/
theorem hardTreeSum_eq (side : TreeSide) (b : ℝ) (t : ℕ → ℝ) (Y : ℝ)
    (n : ℕ) (J : Finset ℕ) :
    (∑ p ∈ J, treeLatticeError side n 0 p b t Y) =
      hardTreeSum (treeDenominators side b t Y) J (treeWeight side t Y) n := by
  classical
  unfold hardTreeSum treeDenominators treeLatticeError
  rw [sum_comm (s := J), sum_image, sum_filter]
  · apply sum_congr rfl
    intro S hS
    have hs := mem_powerset.mp hS
    by_cases hk : kept side t Y S
    · have hpf : (∏ q ∈ S, q).primeFactors = S := den_factors hs
      simp [hk, treeWeight, treeDen, hpf]
    · simp [hk, subsetCoeff]
  · intro S hS T hT he
    have hs := mem_powerset.mp (mem_filter.mp hS).1
    have ht := mem_powerset.mp (mem_filter.mp hT).1
    simpa only [den_factors hs, den_factors ht] using congrArg Nat.primeFactors he

private theorem hardSaw (n d p : ℕ) :
    latticeError ((n:ℝ)^2) (2*n) (2*((p:ℝ)*d)) (-(1/2)) 0 =
      saw (((n:ℝ)^2/2)/((d:ℝ)*p) - 1/2) -
        saw ((((n:ℝ)^2/2+n)/((d:ℝ)*p)) - 1/2) := by
  unfold latticeError saw
  simp only [ite_true]
  rw [show (n:ℝ)^2/(2*(p*d)) = ((n:ℝ)^2/2)/(d*p) by
    rw [div_div, mul_comm (p:ℝ) d],
    show ((n:ℝ)^2+2*n)/(2*(p*d)) = ((n:ℝ)^2/2+n)/(d*p) by
      rw [show (n:ℝ)^2/2+n = ((n:ℝ)^2+2*n)/2 by ring, div_div, mul_comm (p:ℝ) d]]
  rfl

theorem hardTreeSum_cast (I J : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    (hardTreeSum I J w n : ℂ) =
      sawSum I J (fun d => (w d : ℂ)) (fun _ => 1) ((n:ℝ)^2/2) (-(1/2)) -
      sawSum I J (fun d => (w d : ℂ)) (fun _ => 1) ((n:ℝ)^2/2+n) (-(1/2)) := by
  classical
  simp only [hardTreeSum, hardSaw, sawSum, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_sub, mul_one, mul_sub, sum_sub_distrib]
  rfl

/-- The shell containing d has cap/2^(j+1) < d ≤ cap/2^j, so its boundary
convention agrees with oddAxis even when a cut is integral. -/
def denShell (cap : ℝ) (d : ℕ) : ℕ := by
  classical
  exact if h : 1 ≤ cap / (d : ℝ) then
    (exists_nat_pow_near h (show (1:ℝ)<2 by norm_num)).choose else 0

theorem denShell_spec {cap : ℝ} {d : ℕ} (hd : 0 < d) (hc : (d:ℝ) ≤ cap) :
    let u := cap / (2:ℝ)^denShell cap d
    u/2 < d ∧ (d:ℝ) ≤ u := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h : 1 ≤ cap / (d:ℝ) := (one_le_div hd').mpr hc
  have hp := (exists_nat_pow_near h (show (1:ℝ)<2 by norm_num)).choose_spec
  let j := denShell cap d
  have hz : (2:ℝ)^j ≤ cap / d ∧ cap / d < 2^(j+1) := by
    simpa only [j, denShell, dif_pos h] using hp
  have hlo := (le_div_iff₀ hd').mp hz.1
  have hhi := (div_lt_iff₀ hd').mp hz.2
  change (cap / (2:ℝ)^j)/2 < d ∧ (d:ℝ) ≤ cap / 2^j
  constructor
  · apply (div_lt_iff₀ (by norm_num)).mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    rw [pow_succ] at hhi
    linarith only [hhi, show (2:ℝ)^j*2*d = d*2*2^j by ring]
  · apply (le_div_iff₀ (by positivity)).mpr
    rwa [mul_comm]

def denSlice (D : Finset ℕ) (cap : ℝ) (j : ℕ) :=
  D.filter fun d => denShell cap d = j

theorem hardTreeSum_split (D J : Finset ℕ) (cap : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    hardTreeSum D J w n =
      ∑ j ∈ D.image (denShell cap), hardTreeSum (denSlice D cap j) J w n := by
  classical
  unfold hardTreeSum denSlice
  exact (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (denShell cap)) _).symm

end LegendreP2.Proofs.G27
