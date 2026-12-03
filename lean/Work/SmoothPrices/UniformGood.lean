import SmoothPrices.UniformRows
import SmoothPrices.AllRows
namespace K1Next.SmoothPrices.Uniform
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly
noncomputable section
def Oscillations := ∀ (i : Fin 6) (j : ℕ) (b : BlockJob), (multiPlan i).jobs[j]?=some b → b.model≠.pointwise → OscillationJob (Q4.k1Row i.val) (job b)
theorem height (pe : LegendreInputs.PrimeEstimates) (i : Fin 6) : ∀b∈(base i).jobs,∀s∈b.block.steps, PrimeHeightJob (Q4.k1Row i.val) b s := by
  fin_cases i
  · exact Row0.fullPrice pe
  · exact Row1.fullPrice pe
  · exact Row2.fullPrice pe
  · exact Row3.fullPrice pe
  · exact Row4.fullPrice pe
  · exact Row5.fullPrice pe
theorem onRow (pe : LegendreInputs.PrimeEstimates) (osc : Oscillations) (i : Fin 6) (n : ℕ) (hn : 1≤n) (hc : (Q4.k1Row i.val).Contains (logX n)) : Good n :=
  Ledger.good pe _ (Q4.k1Row_mem i.val (by omega)) (plan (base i)) (debit i) (admissible i) (checked i) (strict i) (price (height pe i)) (fromOriginal (multiPlan i) (values i) (osc i)) n hn hc
theorem good (pe : LegendreInputs.PrimeEstimates) (osc : Oscillations) (n : ℕ) (hn : 1≤n) (lo : 339≤logX n) : Good n := by
  by_cases h0 : logX n≤372
  · apply onRow pe osc 0 n hn
    change (339:ℝ)≤logX n ∧ ∀c:ℚ,some (372:ℚ)=some c → logX n≤(c:ℝ)
    exact ⟨lo,by intro c eq;cases eq;exact_mod_cast h0⟩
  by_cases h1 : logX n≤413
  · apply onRow pe osc 1 n hn
    change (372:ℝ)≤logX n ∧ ∀c:ℚ,some (413:ℚ)=some c → logX n≤(c:ℝ)
    exact ⟨(lt_of_not_ge h0).le,by intro c eq;cases eq;exact_mod_cast h1⟩
  by_cases h2 : logX n≤455
  · apply onRow pe osc 2 n hn
    change (413:ℝ)≤logX n ∧ ∀c:ℚ,some (455:ℚ)=some c → logX n≤(c:ℝ)
    exact ⟨(lt_of_not_ge h1).le,by intro c eq;cases eq;exact_mod_cast h2⟩
  by_cases h3 : logX n≤493
  · apply onRow pe osc 3 n hn
    change (455:ℝ)≤logX n ∧ ∀c:ℚ,some (493:ℚ)=some c → logX n≤(c:ℝ)
    exact ⟨(lt_of_not_ge h2).le,by intro c eq;cases eq;exact_mod_cast h3⟩
  by_cases h4 : logX n≤537
  · apply onRow pe osc 4 n hn
    change (493:ℝ)≤logX n ∧ ∀c:ℚ,some (537:ℚ)=some c → logX n≤(c:ℝ)
    exact ⟨(lt_of_not_ge h3).le,by intro c eq;cases eq;exact_mod_cast h4⟩
  by_cases h5 : logX n≤565
  · apply onRow pe osc 5 n hn
    change (537:ℝ)≤logX n ∧ ∀c:ℚ,some (565:ℚ)=some c → logX n≤(c:ℝ)
    exact ⟨(lt_of_not_ge h4).le,by intro c eq;cases eq;exact_mod_cast h5⟩
  exact K1Next.Wide.HardComplete.good pe n hn (lt_of_not_ge h5).le
#print axioms good
end
end K1Next.SmoothPrices.Uniform
