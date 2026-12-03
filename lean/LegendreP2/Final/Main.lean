import LegendreP2.Final.Low66
import LegendreP2.Final.S8Positive
import LegendreP2.Final.K1Positive
import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Proofs.Q3.K1Pos

/-! Q1 · New assembly: finite prefix to L = 66, S9 from row 23, S8 on [130,339],
K1's nine rows on [339,∞).

Proved inputs wired in here: F2b `seam_range_66`/`log_lower_66`; H23 (all-tag
columns of rows 23–30, through `Assembly.s9FromReceipts`); H25 and K2–K4 (paid
S9 cells, `s9PaidIndices`); H27a (S8 positive columns); H27b + G27 (positive
columns of K1 rows 6–8); Q2 (S9 hybrid grants of rows 31–37,
`Q2.s9LowReceiptsHybrid`, entering through `Assembly.LowReceipts`); Q3 (positive
registrations of K1 rows 0–5, `Q3.k1Pos`). The proved analytic interfaces (`rosserAPI`,
`selbergAPI`, `fourierAPI`, `wheelAPI`, `tail_power`, G24 wheel lemmas) are
supplied internally. `PrimeEstimates` stays as a premise of the S8/K1 fields because
it is derived from `Dusart56` (the old `main_of_receipts` arguments have the same form).

The three remaining structures are the only hypotheses besides `Dusart56`. -/

namespace LegendreP2.Final

open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

/-- S9 negative column: every frozen outer cell of rows 23–37 (`[66,130]`) on the
list of cells not yet paid in Lean (`s9Unpaid i`, the complement of `s9PaidIndices i`). -/
structure S9Neg : Prop where
  cells : ∀ i : Fin 38, 23 ≤ i.val → ∀ j ∈ s9Unpaid i, H25.PaidIndex i j

/-- S8 negative column: an outer plan with a complete negative registration for
each of the 54 S8 rows `[130,339]`. -/
structure S8Neg : Prop where
  rows : LegendreInputs.PrimeEstimates →
    ∀ r ∈ s8Rows, ∃ p : OuterPlan, NegativeRegistration r p

/-- Items in progress in other tasks of this session. -/
structure Pending : Prop where
  /-- Negative registrations of all nine K1 rows (`[339,∞)`). -/
  k1Neg : LegendreInputs.PrimeEstimates →
    ∀ r ∈ k1Rows, ∃ p : OuterPlan, NegativeRegistration r p

theorem k1Positive (h : LegendreInputs.PrimeEstimates)
    (pos : ∀ r ∈ k1S8Rows, ∃ p : PositiveReceipt, PositiveRegistration r p) :
    ∀ r ∈ k1Rows, ∃ p : PositiveReceipt, PositiveRegistration r p := by
  intro r hr
  rcases List.mem_append.mp hr with h8 | h5
  · exact pos r h8
  · exact k1S5Positive h r h5

/-- Everything with `130 ≤ logX n`: S8 table up to 339, K1 table from 339. -/
theorem upper66 (h : LegendreInputs.PrimeEstimates) (s8 : S8Neg) (p : Pending)
    (n : ℕ) (hn : 1 ≤ n) (hl : 130 ≤ logX n) : Good n := by
  by_cases h339 : logX n ≤ 339
  · exact rowsWitness s8Rows 130 (some 339) (upperRowsChecked .s8) (upperCoverage .s8) h
      (s8Positive h) (s8.rows h) n hn (by exact_mod_cast hl)
      (by intro t ht; cases ht; exact_mod_cast h339)
  · exact rowsWitness k1Rows 339 none k1RowsChecked k1Coverage h
      (k1Positive h (Proofs.Q3.k1Pos h)) (p.k1Neg h) n hn
      (by have := le_of_not_ge h339; exact_mod_cast this) (by simp)

/-- `Assembly.main_of_windows`, restated here so that this file does not import
`Assembly.Main` (whose `HighRemaining` pulls in the superseded G28 tight-row modules). -/
theorem main_of_windows66 (first : Fin 38) (cutoff : ℕ)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < cutoff → Good n)
    (seam : ∀ n : ℕ, cutoff ≤ n → ((frozenRow first).band.lo : ℝ) ≤ logX n)
    (low : ∀ n : ℕ, 1 ≤ n → ((frozenRow first).band.lo : ℝ) ≤ logX n →
      logX n ≤ 130 → Good n)
    (high : ∀ n : ℕ, 1 ≤ n → 130 ≤ logX n → Good n) : LegendreAlmostPrime := by
  intro n hn
  by_cases small : n < cutoff
  · exact finitePart n hn small
  by_cases atLow : logX n ≤ 130
  · exact low n hn (seam n (Nat.le_of_not_gt small)) atLow
  · exact high n hn (le_of_not_ge atLow)

/-- `main_pending_of_finite` with K2–K4's paid row-36 cells also as a premise
(closure without K2–K4; used for the con-ron replay, whose fuel runs out on K3.Primes). -/
theorem main_pending_of_finite_k (kpaid : K4Paid)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < 214643579785917 → Good n)
    (seamPart : ∀ n : ℕ, 214643579785917 ≤ n → (66 : ℝ) ≤ logX n)
    (h : LegendreInputs.Dusart56) (s9 : S9Neg) (s8 : S8Neg) (p : Pending) :
    LegendreAlmostPrime := by
  have pe := Assembly.derive h
  refine main_of_windows66 23 214643579785917 finitePart ?_
    (s9From66 kpaid pe s9.cells)
    (upper66 pe s8 p)
  intro n hn
  rw [frozenRow23_lo]
  exact (by norm_num : ((66 : ℚ) : ℝ) = 66).le.trans (seamPart n hn)

/-- The assembly with the finite prefix and its seam as explicit premises. Its proof
closure contains no `Finite2` declaration; `main_pending` instantiates the two
premises with F2b's `seam_range_66` and `log_lower_66`. -/
theorem main_pending_of_finite
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < 214643579785917 → Good n)
    (seamPart : ∀ n : ℕ, 214643579785917 ≤ n → (66 : ℝ) ≤ logX n)
    (h : LegendreInputs.Dusart56) (s9 : S9Neg) (s8 : S8Neg) (p : Pending) :
    LegendreAlmostPrime :=
  main_pending_of_finite_k K4.Row37K4.paid_all finitePart seamPart h s9 s8 p

theorem main_pending (h : LegendreInputs.Dusart56) (s9 : S9Neg) (s8 : S8Neg) (p : Pending) :
    LegendreAlmostPrime :=
  main_pending_of_finite finite66 (fun n hn => Finite2.log_lower_66 n hn) h s9 s8 p

theorem main_pending_dusart (h : LegendreP2.Dusart56) (s9 : S9Neg) (s8 : S8Neg) (p : Pending) :
    LegendreAlmostPrime :=
  main_pending (Proofs.G03.dusart56_iff.mpr h) s9 s8 p

end LegendreP2.Final
