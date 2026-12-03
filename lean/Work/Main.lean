import S9UnderEstimates
import S9High.CompletedRows
import ExtendedPrimePrefix
import OddFinal
import Row24Good
import R25Good
import R26Good
import R27Good
import R28Good
import OriginalRich226

namespace ConsecutiveSquares
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

/-- The original finite proof and the first fully paid analytic row meet at logX = 66. -/
theorem through70_by_sieve (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n)
    (h : logX n ≤ 70) : Good n := by
  by_cases early : n < 214643579785917
  · exact Final.finite66 n hn early
  · apply ClearedRow24.good pe n hn
    refine ⟨Final.seam66 n (by omega),?_⟩
    intro t ht
    have eq : (70:ℚ) = t := Option.mem_some_iff.mp ht
    subst t
    exact_mod_cast h

/-- F2b's finite result and the signed-knot row 25 overlap at the real endpoint 70. -/
theorem through74 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 74) :
    Good n := by
  by_cases early : logX n ≤ 70
  · exact through70_by_sieve pe n hn early
  · apply ClearedRow25.good pe n hn
    refine ⟨?_,?_⟩
    · exact_mod_cast (le_of_not_ge early)
    · intro t ht
      have eq : (74:ℚ) = t := Option.mem_some_iff.mp ht
      subst t
      exact_mod_cast h

/-- The fully certified row 26 extends the consecutive interval. -/
theorem through78 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 78) :
    Good n := by
  by_cases early : logX n ≤ 74
  · exact through74 pe n hn early
  · apply ClearedRow26.good pe n hn
    refine ⟨?_,?_⟩
    · exact_mod_cast (le_of_not_ge early)
    · intro t ht
      have eq : (78:ℚ) = t := Option.mem_some_iff.mp ht
      subst t
      exact_mod_cast h

private theorem extend (i : Fin 38) (a b : ℚ) (low : (frozenRow i).band.lo = a)
    (high : (frozenRow i).band.hi = some b) (earlier : ∀ n : ℕ, 1 ≤ n → logX n ≤ (a:ℝ) → Good n)
    (row : Extension.RowGoal i) (n : ℕ) (hn : 1 ≤ n) (hc : logX n ≤ (b:ℝ)) : Good n := by
  by_cases small : logX n ≤ (a:ℝ)
  · exact earlier n hn small
  · apply row n hn
    refine ⟨?_,?_⟩
    · rw [low]; exact le_of_not_ge small
    · intro t ht
      rw [high] at ht
      obtain rfl := Option.mem_some_iff.mp ht
      exact hc

theorem through83 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 83) : Good n := by
  apply extend 26 78 83 (by decide +kernel) (by decide +kernel) _ (ClearedRow27.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through78 pe m hm (by exact_mod_cast hc)

theorem through88 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 88) : Good n := by
  apply extend 27 83 88 (by decide +kernel) (by decide +kernel) _ (ClearedRow28.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through83 pe m hm (by exact_mod_cast hc)

theorem through94 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 94) : Good n := by
  apply extend 28 88 94 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row29.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through88 pe m hm (by exact_mod_cast hc)

theorem through100 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 100) : Good n := by
  apply extend 29 94 100 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row30.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through94 pe m hm (by exact_mod_cast hc)

theorem through105 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 105) : Good n := by
  apply extend 30 100 105 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row31.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through100 pe m hm (by exact_mod_cast hc)

theorem through108 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 108) : Good n := by
  apply extend 31 105 108 (by decide +kernel) (by decide +kernel) _ (S9FrozenTable.Row32.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through105 pe m hm (by exact_mod_cast hc)

theorem through112 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 112) : Good n := by
  apply extend 32 108 112 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row33.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through108 pe m hm (by exact_mod_cast hc)

theorem through114 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 114) : Good n := by
  apply extend 33 112 114 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row34.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through112 pe m hm (by exact_mod_cast hc)

theorem through118 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 118) : Good n := by
  apply extend 34 114 118 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row35.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through114 pe m hm (by exact_mod_cast hc)

theorem through122 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 122) : Good n := by
  apply extend 35 118 122 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row36.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through118 pe m hm (by exact_mod_cast hc)

theorem through125 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 125) : Good n := by
  apply extend 36 122 125 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row37.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through122 pe m hm (by exact_mod_cast hc)

theorem through130 (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (h : logX n ≤ 130) : Good n := by
  apply extend 37 125 130 (by decide +kernel) (by decide +kernel) _ (S9Reprice.Row38.good pe) n hn (by exact_mod_cast h)
  intro m hm hc
  exact through125 pe m hm (by exact_mod_cast hc)

private theorem toCap (i : Fin 38) (cap : ℚ) (n : ℕ) (hc : (frozenRow i).band.Contains (logX n))
    (bounded : (frozenRow i).band.hi.any (fun q => decide (q ≤ cap)) = true) : logX n ≤ (cap:ℝ) := by
  cases eq : (frozenRow i).band.hi with
  | none => simp [eq] at bounded
  | some q =>
    have hq : q ≤ cap := of_decide_eq_true (by simpa only [eq,Option.any_some] using bounded)
    exact (hc.2 q (by simp [eq])).trans ((Rat.cast_le (K:=ℝ)).mpr hq)

#print axioms through70_by_sieve
#print axioms through74
#print axioms through78
#print axioms through83
#print axioms through88
#print axioms through94
#print axioms through100
#print axioms through105
#print axioms through108
#print axioms through112
#print axioms through114
#print axioms through118
#print axioms through122
#print axioms through125
#print axioms through130
end ConsecutiveSquares
