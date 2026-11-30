import LegendreP2.Skeleton.SieveSquare
import LegendreP2.Selberg.Optimal
import LegendreP2.Selberg.WeightBound

/-!
# G1. The optimal Selberg square

This proves the four assertions in the skeleton using the weights of
S1 `KERNELS.md`, §Selberg, and V3 `R3_AUDIT.md`, §3. The first three come
from F6. Orthogonality follows by minimizing along each normalized line.
-/

open Finset LegendreP2.Skeleton

namespace LegendreP2.Proofs.G12

private theorem gramForm_perturb (S : Finset ℕ) (w f : ℕ → ℝ) (t : ℝ) :
    gramForm S (fun d => w d + t * f d) (fun d => w d + t * f d) =
      gramForm S w w + (2 * gramForm S w f) * t + gramForm S f f * (t * t) := by
  have hsym : gramForm S f w = gramForm S w f := by
    unfold gramForm
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    rw [Nat.lcm_comm, mul_comm]
  calc
    _ = gramForm S w w + t * gramForm S w f + t * gramForm S f w +
        (t * t) * gramForm S f f := by
      unfold gramForm
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      ring
    _ = _ := by rw [hsym]; ring

theorem optimal_square (S : Finset ℕ) (hS : divClosed S) :
    selbergCoeff S 1 = 1 ∧ (∀ d ∈ S, |selbergCoeff S d| ≤ 1) ∧
    gramForm S (selbergCoeff S) (selbergCoeff S) = 1/gram S ∧
    (∀ f : ℕ → ℝ, f 1 = 0 → gramForm S (selbergCoeff S) f = 0) := by
  have hgram : gram S = Selberg.gram S := by simp only [gram, Selberg.gram, one_div]
  have hcoeff : selbergCoeff S = Selberg.weight S := by
    funext d
    simp only [selbergCoeff, Selberg.weight, Selberg.dual, hgram, mul_div_assoc]
  have hsq (d : ℕ) (hd : d ∈ S) := (hS.2.1 d hd).2
  have hone := Selberg.weight_one S hS.1 hsq
  have heq : gramForm S (Selberg.weight S) (Selberg.weight S) = 1 / Selberg.gram S :=
    Selberg.quadratic_eq S hS.1 hS.2.2 hsq
  rw [hcoeff, hgram]
  refine ⟨hone, fun _ hd => Selberg.abs_weight_le_one S hS.2.2 hsq hd, heq, ?_⟩
  intro f hf
  let w := Selberg.weight S
  have hpoly (t : ℝ) :
      0 ≤ gramForm S f f * (t * t) + (2 * gramForm S w f) * t + 0 := by
    have hnormalized : w 1 + t * f 1 = 1 := by simp [w, hone, hf]
    have hmin : 1 / Selberg.gram S ≤
        gramForm S (fun d => w d + t * f d) (fun d => w d + t * f d) :=
      Selberg.quadratic_min S hS.1 hS.2.2 hsq _ hnormalized
    rw [gramForm_perturb, show gramForm S w w = _ from heq] at hmin
    linarith
  have hdisc := discrim_le_zero hpoly
  simp only [discrim, mul_zero, sub_zero] at hdisc
  have hz := le_antisymm hdisc (sq_nonneg _)
  simpa using hz

end LegendreP2.Proofs.G12