import LegendreP2.Proofs.H27b.MarkedLocal
import LegendreP2.Proofs.H27b.FiniteMarkedShell

/-! S5 ASSEMBLY §§2,4. On a finite row, discharge all Fourier blocks at
their own even cutoff, and the absolute blocks at their local support levels. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27
noncomputable section

def markedHalf (rule : MarkedRules) (c : S5Cell) : ℕ := 2^((rule c).2.1-1)

def markedFiniteTest (i : S5Index) (right : ℚ) (book : S5Cell → MarkedBlock)
    (rule : MarkedRules) (c : S5Cell) : Bool :=
  c.method.isAbsolute || finiteMarkedShellCheck (s5Row i) right c (rule c).1
    (markAmp (s5Row i) c.hi) (markedMoney (book c).fee) (rule c).2.2 (markedHalf rule c)

theorem markedFiniteCells (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (f : FourierAPI) (i : S5Index) (right : ℚ) (book : S5Cell → MarkedBlock)
    (rule : MarkedRules) (rightEq : (s5Row i).hi = some right)
    (sieve : (s5Grid i).marked.all (markedLocalTest i book rule) = true)
    (prices : (s5Grid i).marked.all (markedFiniteTest i right book rule) = true) :
    ∀ c ∈ (s5Grid i).marked, S5MarkedCell i (markedModel i book) c := by
  intro c hc
  apply markedLocal_sound pe rs f i book rule c (List.all_eq_true.mp sieve _ hc)
    (fun _ => 2*markedHalf rule c)
  · intro _ _
    change 0 < (2:ℕ)*2^((rule c).2.1-1)
    positivity
  · intro hf
    have test := List.all_eq_true.mp prices c hc
    simp only [markedFiniteTest,hf,Bool.false_or] at test
    exact finiteMarkedShell_paid pe i right rightEq c _ _ _ _ _ test

end
end LegendreP2.Proofs.H27b
