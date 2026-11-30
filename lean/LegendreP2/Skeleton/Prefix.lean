import LegendreP2.Skeleton.Core

/-!
# Direct finite prefix and the optional sparse two-prime-chain checker

The main chain uses one prime or prime-product witness for each of the 11,789
windows (L0 §5, F2). S9, PREFIX9_PROOF.md gives the alternate block checker.
-/
namespace LegendreP2.Skeleton

/-- The factor 1 denotes a one-prime witness. Repeated prime factors are allowed. -/
structure DirectWitness where
  p : ℕ
  q : ℕ
  deriving Inhabited

def directCheck (n : ℕ) (w : DirectWitness) : Bool :=
  decide (w.p.Prime ∧ (w.q = 1 ∨ w.q.Prime) ∧
    n ^ 2 < w.p * w.q ∧ w.p * w.q < (n + 1) ^ 2)

theorem directCheck_sound {n : ℕ} {w : DirectWitness} (hw : directCheck n w = true) :
    Good n := by
  have ⟨hp, hq, hl, hu⟩ := of_decide_eq_true (p :=
    w.p.Prime ∧ (w.q = 1 ∨ w.q.Prime) ∧ n ^ 2 < w.p * w.q ∧
      w.p * w.q < (n + 1) ^ 2) hw
  refine ⟨_, hl, hu, ?_⟩
  rcases hq with h | h
  · simp [h, ArithmeticFunction.cardFactors_apply_prime hp]
  · rw [ArithmeticFunction.cardFactors_mul hp.ne_zero h.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime h]

/-- C-prefix. L0 BLUEPRINT §5, prefix_probe.py; V8 short prefix and F2 BRIEF.
Dependencies: none. Estimate 200–900 lines plus witness literals. Difficulty low
(kernel time is separate). Check row i against window i+1, including the final row. -/
theorem directPrefixData :
    ∃ ws : Array DirectWitness, ws.size = 11789 ∧
      ∀ i : Fin 11789, directCheck (i.val + 1) (ws[i.val]?.getD default) = true := by
  sorry

theorem prefixWitness (n : ℕ) (hn : 1 ≤ n) (hs : n < 11790) : Good n := by
  obtain ⟨ws, _, h⟩ := directPrefixData
  let i : Fin 11789 := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by dsimp [i]; omega
  simpa only [hi] using directCheck_sound (h i)

/-- Each adjacent pair is checked once. Both lists include their end anchors. -/
structure PrimeBlock where
  lo : ℕ
  hi : ℕ
  k : ℕ
  span : ℕ
  coarse : List ℕ
  fine : List ℕ

def PrimeBlock.check (b : PrimeBlock) : Bool :=
  let T := b.k * b.hi
  match b.coarse.head?, b.coarse.getLast?, b.fine.head?, b.fine.getLast? with
  | some q₀, some q₁, some p₀, some p₁ =>
    decide (0 < b.lo ∧ b.lo ≤ b.hi ∧ 0 < b.k ∧
      q₀ * T ≤ b.lo ^ 2 ∧ b.hi ^ 2 < q₁ * T ∧ p₀ ≤ T ∧ T + b.span < p₁) &&
    b.coarse.all (fun q => decide q.Prime) && b.fine.all (fun p => decide p.Prime) &&
    (b.coarse.zip b.coarse.tail).all (fun (q,r) =>
      decide (q < r ∧ T * (r-q) ≤ b.span * q)) &&
    (b.fine.zip b.fine.tail).all (fun (p,r) => decide (p < r ∧ r-p ≤ 2*b.k))
  | _, _, _, _ => false

/-- C-chain. S9 PREFIX9_PROOF §每个闭块; sparse variant L0 BLUEPRINT §5.
Dependencies: directCheck_sound (last prime-product step). Estimate 180–400
lines. Difficulty medium. The bracketing successors are strictly greater even
when a search coordinate itself is prime. Used by the proposed L=40 extension. -/
theorem primeBlock_sound (b : PrimeBlock) (hc : b.check = true) (n : ℕ)
    (hl : b.lo ≤ n) (hu : n ≤ b.hi) : Good n := by
  sorry

end LegendreP2.Skeleton
