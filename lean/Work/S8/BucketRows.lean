import S8.BucketGram

namespace ClosedCusp.BucketGram
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxHeartbeats 0

structure Row where
  prime : ℕ
  shift : ℕ
  values : Array ℕ

def top (base : Array ℕ) : List Row → Array ℕ
  | [] => base
  | r::_ => r.values

def stages (bounds base : Array ℕ) : List Row → Bool
  | [] => true
  | r::rs => check bounds (top base rs) r.values r.prime r.shift && stages bounds base rs

theorem rows {scale : ℕ} {bounds base : Array ℕ} {ps : List ℕ} (rs : List Row)
    (primes : ∀ q ∈ rs.map Row.prime ++ ps, q.Prime)
    (sorted : (rs.map Row.prime ++ ps).Pairwise (· < ·))
    (initial : Valid scale bounds base ps) (ok : stages bounds base rs=true) :
    Valid scale bounds (top base rs) (rs.map Row.prime ++ ps) := by
  induction rs with
  | nil => exact initial
  | cons r rs ih =>
    simp only [stages,Bool.and_eq_true] at ok
    obtain ⟨hstep,hrest⟩ := ok
    change (r.prime :: (rs.map Row.prime ++ ps)).Pairwise (· < ·) at sorted
    obtain ⟨below,tail⟩ := List.pairwise_cons.mp sorted
    have rest : ∀ q ∈ rs.map Row.prime ++ ps, q.Prime :=
      fun q hq => primes q (List.mem_cons_of_mem _ hq)
    exact step (primes r.prime (List.mem_cons_self ..)) rest tail below (ih rest tail hrest) hstep

theorem quote {scale i C : ℕ} {ps : List ℕ} {bounds values : Array ℕ} {price : ℚ}
    (valid : Valid scale bounds values ps) (primes : ∀ q∈ps,q.Prime) (sorted : ps.Pairwise (· < ·))
    (cut : ∀ q∈ps,q<C) (positive : 0 < scale) (index : i < bounds.size)
    (paid : price*(scale:ℚ) ≤ (atNat values i:ℚ)) :
    (price:ℝ) ≤ gram (gramSupport (atNat bounds i:ℝ) C) := by
  have price_le : (price:ℝ)*(scale:ℝ) ≤ (atNat values i:ℝ) := by exact_mod_cast paid
  have mass := (price_le.trans (valid i index)).trans
    (mul_le_mul_of_nonneg_left (full primes sorted cut) (Nat.cast_nonneg scale))
  rw [mul_comm (scale:ℝ)] at mass
  exact le_of_mul_le_mul_right mass (Nat.cast_pos.mpr positive)

#print axioms rows
#print axioms quote
end ClosedCusp.BucketGram
