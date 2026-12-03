import NestedPhysical
import MixedZero

namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton G25 Finset
open private phase_bilinear from MixedPhase
open private support_axis from MixedZero
set_option maxHeartbeats 0
noncomputable section

theorem three_singleton (S T U : Finset ℕ) (tu : U⊆T) (p : ℕ) (α β : ℝ) :
    1+nested S T α (blend T U β) p =
      (1-α)*(1+selbergCoeff S p) + α*(1-β)*(1+supported T (selbergCoeff T) p) +
        α*β*(1+supported U (selbergCoeff U) p) := by
  classical
  by_cases h : p∈T
  · simp only [nested,blend,supported,if_pos h]; ring
  · have u : p∉U := fun hu => h (tu hu)
    simp only [nested,blend,supported,if_neg h,if_neg u]; ring

theorem innerAxis (T U : Finset ℕ) (tu : U ⊆ T) (β : ℝ) (bp : 0≤β) (b1 : β≤1) :
    (∑ d∈T, |blend T U β d|) ≤
      (1-β)*(∑ d∈T, |selbergCoeff T d|)+β*(∑ d∈U, |selbergCoeff U d|) := by
  classical
  have extSum : (∑ d∈T, |supported U (selbergCoeff U) d|) = ∑ d∈U, |selbergCoeff U d| := by
    rw [←sum_subset tu (f:=fun d => |supported U (selbergCoeff U) d|) (by
      intro d _ hn; simp [supported,hn])]
    exact sum_congr rfl fun d hd => by simp [supported,hd]
  calc
    _ ≤ ∑ d∈T, ((1-β)*|selbergCoeff T d|+β*|supported U (selbergCoeff U) d|) := by
      apply sum_le_sum; intro d _
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr b1),abs_of_nonneg bp])
    _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum,extSum]

theorem nestedPhaseCap (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (hn : 0<n) (hq : 0<q)
    (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2)
    (S T U : Finset ℕ) (hs : divClosed S) (st : T⊆S) (tu : U⊆T)
    (α β R A B old : ℝ) (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1)
    (ar : (∑ d∈S, |selbergCoeff S d|) ≤ R) (atM : (∑ d∈T, |selbergCoeff T d|) ≤ A)
    (atU : (∑ d∈U, |selbergCoeff U d|) ≤ B) (primary : squarePhase r n q S≤old) :
    phase r n q S (nested S T α (blend T U β)) ≤
      (1-α)^2*old + 2*α*(1-α)*R*((1-β)*A+β*B) + α^2*((1-β)*A+β*B)^2 := by
  let f := blend T U β
  let F := err r n q
  let X := (1-β)*A+β*B
  have given : (∑ d∈T, |f d|) ≤ X := (innerAxis T U tu β bp b1).trans
    (add_le_add (mul_le_mul_of_nonneg_left atM (sub_nonneg.mpr b1)) (mul_le_mul_of_nonneg_left atU bp))
  have zp : 0 ≤ ∑ d∈T, |f d| := sum_nonneg fun _ _ => abs_nonneg _
  have rp := (sum_nonneg (fun d (_ : d∈S) => abs_nonneg (selbergCoeff S d))).trans ar
  have cap (d e : ℕ) (dm : d∈S) (em : e∈S) : |F d e| ≤ 1 := by
    exact (G16.lattice_smooth _ _ _ _ _ (by positivity)
      (Nat.cast_pos.mpr (Nat.mul_pos hq (Nat.lcm_pos (hs.2.1 d dm).1 (hs.2.1 e em).1))) hd).trans (min_le_left _ _)
  have cr : bilinear S T (selbergCoeff S) f F ≤ R*X := by
    have h := (le_abs_self _).trans (cross S T (selbergCoeff S) f F 1 (fun d dm e em => cap d e dm (st em)))
    rw [mul_one] at h
    exact h.trans (mul_le_mul ar given zp rp)
  have sec : phase r n q T f ≤ X^2 := by
    rw [phase_bilinear sq]
    have h := (le_abs_self _).trans (cross T T f f F 1 (fun d dm e em => cap d e (st dm) (st em)))
    rw [mul_one] at h
    exact h.trans (by simpa only [pow_two] using mul_le_mul given given zp (zp.trans given))
  have pos : 0≤2*α*(1-α) := by have hb := sub_nonneg.mpr a1; positivity
  rw [nested_phase sq r n q S T st α f]
  have sum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left primary (sq_nonneg (1-α)))
    (mul_le_mul_of_nonneg_left cr pos)) (mul_le_mul_of_nonneg_left sec (sq_nonneg α))
  exact sum.trans_eq (by dsimp [X]; ring)

#print axioms innerAxis
#print axioms nestedPhaseCap
#print axioms three_singleton
end
end LegendreP2.Proofs.S8Mixed
