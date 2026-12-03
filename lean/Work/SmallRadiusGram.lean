import LegendreP2.Proofs.K3.Primes
import LegendreP2.Proofs.K3.GramK3

namespace LegendreP2.Proofs.S8SmallGram
open Finset LegendreP2.Skeleton K3
open private gram_floor from LegendreP2.Proofs.K2.GramFloor
open private subProds_prop from LegendreP2.Proofs.K3.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 150000

/-- Lower-bound a restricted Gram sum by walking only permitted primes. -/
theorem restrictedWalk (R C S : ℕ) (L : List ℕ) (hp : ∀ p∈L, p.Prime) (order : L.Pairwise (· < ·))
    (cut : ∀ p∈L, p<C) (hR : 1<R) (hS : 0<S) (g : ℚ) (test : g*S ≤ walk R S L 1 1) :
    (g:ℝ) ≤ gram (gramSupport (R:ℝ) C) := by
  have sub : (subProds L).filter (fun m => 1*m<R) ⊆ gramSupport (R:ℝ) C := by
    intro m hm
    obtain ⟨inL, size⟩ := mem_filter.mp hm
    obtain ⟨pos,sq,primes⟩ := subProds_prop L hp order m inL
    rw [one_mul] at size
    simp only [gramSupport,mem_filter,mem_range,Nat.ceil_natCast]
    refine ⟨size,pos,sq,fun p pp => ?_⟩
    exact_mod_cast cut p (primes p (Nat.prime_of_mem_primeFactors pp) (Nat.dvd_of_mem_primeFactors pp))
  have hw := walk_le R S L hp order 1 one_pos squarefree_one
    (fun q hq hd => (hp q hq).one_lt.ne' (Nat.dvd_one.mp hd)) hR
  rw [Nat.totient_one] at hw
  have mass := sum_le_sum_of_subset_of_nonneg sub
    (f:=fun m : ℕ => ((m.totient:ℕ):ℝ)⁻¹) (fun _ _ _ => by positivity)
  simp only [one_mul] at hw mass
  have scale : (0:ℝ)<S := by exact_mod_cast hS
  have right : (g:ℝ)*S ≤ S * gram (gramSupport (R:ℝ) C) := by
    have left : (g:ℝ)*S ≤ walk R S L 1 1 := by exact_mod_cast test
    apply left.trans (hw.trans (mul_le_mul_of_nonneg_left _ scale.le))
    simpa [gram] using mass
  nlinarith

/-- A continuous small-radius fallback which is independent of an exact-table hit. -/
def bonus (R : ℕ) : ℚ :=
  if 4000≤R then 1.275 else if 3000≤R then 1.265 else if 2000≤R then 1.246
  else if 1500≤R then 1.228 else if 1000≤R then 1.195 else if 750≤R then 1.161
  else if 500≤R then 1.101 else if 300≤R then 0.987 else if 200≤R then 0.855
  else if 100≤R then 0.526 else 0

theorem radius_bonus (R : ℕ) (hR : 1≤R) :
    Real.log R + (bonus R:ℝ) ≤ gram (gramSupport (R:ℝ) R) := by
  unfold bonus
  split
  next h => exact gram_floor R 4000 61 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 3000 53 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 2000 43 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 1500 37 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 1000 31 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 750 23 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 500 19 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 300 17 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 200 13 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  split
  next h => exact gram_floor R 100 7 _ (by decide) (by exact_mod_cast h) (by decide) (by decide) (by decide) (by decide +kernel)
  simpa using G13.full_gram_log_lower (R:ℝ) (by exact_mod_cast hR)

#print axioms restrictedWalk
#print axioms radius_bonus
end LegendreP2.Proofs.S8SmallGram
