import S8.BucketRows

namespace ClosedCusp.BucketGram
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.K3 Finset
open private subProds_prop from LegendreP2.Proofs.K3.Walk
set_option maxHeartbeats 0

theorem subProds_perm {xs ys : List ℕ} (h : xs.Perm ys) : subProds xs = subProds ys := by
  classical
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [subProds,ih]
  | swap x y l =>
    simp only [subProds,image_union,image_image,Function.comp_def,Nat.mul_left_comm,union_assoc,union_left_comm,union_comm]
  | trans _ _ a b => exact a.trans b

theorem larger {p : ℕ} {ps : List ℕ} (pp : p.Prime) (primes : ∀ q∈ps,q.Prime)
    (sorted : ps.Pairwise (· > ·)) (bigger : ∀ q∈ps,p>q) :
    ∀ m∈subProds ps, ¬p∣m := by
  intro m hm div
  have hp := subProds_prop ps.reverse (fun q h=>primes q (List.mem_reverse.mp h))
    (List.pairwise_reverse.mpr sorted) m ((subProds_perm (List.reverse_perm ps)).symm ▸ hm)
  exact (Nat.lt_irrefl p) (bigger p (List.mem_reverse.mp (hp.2.2 p pp div)))

theorem increasingRows {scale : ℕ} {bounds base : Array ℕ} {ps : List ℕ} (rs : List Row)
    (primes : ∀ q ∈ rs.map Row.prime ++ ps, q.Prime)
    (sorted : (rs.map Row.prime ++ ps).Pairwise (· > ·))
    (initial : Valid scale bounds base ps) (ok : stages bounds base rs=true) :
    Valid scale bounds (top base rs) (rs.map Row.prime ++ ps) := by
  induction rs with
  | nil => exact initial
  | cons r rs ih =>
    simp only [stages,Bool.and_eq_true] at ok
    change (r.prime :: (rs.map Row.prime ++ ps)).Pairwise (· > ·) at sorted
    obtain ⟨bigger,tail⟩ := List.pairwise_cons.mp sorted
    have rest : ∀ q ∈ rs.map Row.prime ++ ps, q.Prime :=
      fun q hq => primes q (List.mem_cons_of_mem _ hq)
    have pp := primes r.prime (List.mem_cons_self ..)
    exact step_free pp (larger pp rest tail bigger) (ih rest tail ok.2) ok.1

theorem increasingQuote {scale i C : ℕ} {ps : List ℕ} {bounds values : Array ℕ} {price : ℚ}
    (valid : Valid scale bounds values ps) (primes : ∀ q∈ps,q.Prime) (sorted : ps.Pairwise (· > ·))
    (cut : ∀ q∈ps,q<C) (positive : 0 < scale) (index : i < bounds.size)
    (paid : price*(scale:ℚ) ≤ (atNat values i:ℚ)) :
    (price:ℝ) ≤ gram (gramSupport (atNat bounds i:ℝ) C) := by
  apply quote (ps:=ps.reverse) (values:=values) (scale:=scale) _ (fun q h=>primes q (List.mem_reverse.mp h))
    (List.pairwise_reverse.mpr sorted) (fun q h=>cut q (List.mem_reverse.mp h)) positive index paid
  intro j hj
  simpa only [partialMass,subProds_perm (List.reverse_perm ps)] using valid j hj

#print axioms increasingRows
#print axioms increasingQuote
end ClosedCusp.BucketGram
