import LegendreP2.Proofs.K3.GramGrid
import LegendreP2.Proofs.K3.GramFloor3
import LegendreP2.Proofs.K2.Quote

/-! K3, S1 SINGLETON (1).  The sharpened Gram floor used by the K3 checker, in the same shape as
K2's `GramBandA.gramBound` (`log R + bonus R ≤ gram (gramSupport R R)`):

* `R ≥ 5·10⁶ / 2·10⁶ / 10⁶ / 5·10⁵`: analytic floors 1.3276 / 1.3272 / 1.3266 / 1.325
  (`GramFloor3`: H25A argument with base primes ≤ 13 and insertions up to 997);
* `R` on the checkpoint grid `round(500·1.1ᵏ) < 5·10⁵`: exact finite-prefix floors (`GramGrid`),
  `b_R = W_R/10¹² − l_R` with `W_R` a kernel-evaluated depth-first sum and `l_R ≥ log R`;
* any other `R ≥ 5000`: K2's banded floor; otherwise `0` (`log R ≤ G(R)`). -/

noncomputable section
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.K3.GramK3

/-- Kernel-friendly association-list lookup. -/
def lookupQ (R : ℕ) (L : List (ℕ × ℚ)) : Option ℚ :=
  List.rec (motive := fun _ => Option ℚ) none
    (fun e _ ih => cond (Nat.beq e.1 R) (some e.2) ih) L

theorem lookupQ_mem : ∀ (L : List (ℕ × ℚ)) (R : ℕ) (b : ℚ), lookupQ R L = some b → (R, b) ∈ L
  | [], _, _, h => by cases h
  | e :: L, R, b, h => by
    have h' : cond (Nat.beq e.1 R) (some e.2) (lookupQ R L) = some b := h
    cases hb : Nat.beq e.1 R
    · rw [hb] at h'
      exact List.mem_cons_of_mem _ (lookupQ_mem L R b h')
    · rw [hb] at h'
      have h1 : e.1 = R := Nat.eq_of_beq_eq_true hb
      have h2 : e.2 = b := Option.some.inj h'
      have : e = (R, b) := Prod.ext h1 h2
      rw [this]
      exact List.mem_cons_self

/-- Below the analytic range: table value on the grid, otherwise K2's band or 0. -/
def tabOr (R : ℕ) : ℚ :=
  match lookupQ R GramGrid.gridTab with
  | some b => b
  | none => if 5000 ≤ R then LegendreP2.Proofs.K2.GramBandA.bonus R else 0

def bonus3 (R : ℕ) : ℚ :=
  if 5000000 ≤ R then 3319/2500 else if 2000000 ≤ R then 1659/1250
  else if 1000000 ≤ R then 6633/5000 else if 500000 ≤ R then 53/40 else tabOr R

theorem tabOr_bound (R : ℕ) (h : 1 ≤ R) :
    Real.log R + (tabOr R : ℝ) ≤ gram (gramSupport (R : ℝ) R) := by
  unfold tabOr
  cases hl : lookupQ R GramGrid.gridTab with
  | some b =>
    simpa using GramGrid.gridTab_ok (R, b) (lookupQ_mem _ R b hl)
  | none =>
    simp only
    split
    next h5 => exact LegendreP2.Proofs.K2.GramBandA.gramBound R h5
    next =>
      simpa using LegendreP2.Proofs.G13.full_gram_log_lower (R : ℝ) (by exact_mod_cast h)

/-- The K3 Gram floor (drop-in replacement for `GramBandA.gramBound`). -/
theorem gramBound3 (R : ℕ) (h : 1 ≤ R) :
    Real.log R + (bonus3 R : ℝ) ≤ gram (gramSupport (R : ℝ) R) := by
  unfold bonus3
  split
  next h1 => exact GramFloor3.fivemil R (by exact_mod_cast h1)
  next =>
    split
    next h2 => exact GramFloor3.twomil R (by exact_mod_cast h2)
    next =>
      split
      next h3 => exact GramFloor3.mil R (by exact_mod_cast h3)
      next =>
        split
        next h4 => exact GramFloor3.half R (by exact_mod_cast h4)
        next => exact tabOr_bound R h

#print axioms gramBound3
end LegendreP2.Proofs.K3.GramK3
