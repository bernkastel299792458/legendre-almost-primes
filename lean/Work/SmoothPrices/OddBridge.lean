import SmoothPrices.UniformRow0
import S8.SmoothOddAll

namespace K1Next.SmoothPrices.Uniform
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000

def SquaresOn (i : Fin 6) : Prop :=
  ∀ (j : ℕ) (b : BlockJob), (multiPlan i).jobs[j]? = some b →
    square b = true → SquareOsc (Q4.k1Row i.val) b

private def accounted (i : Fin 6) (j : ℕ) : Bool :=
  match (multiPlan i).jobs[j]? with
  | none => false
  | some b => square b || decide (b.model = .pointwise) || (ClosedCusp.SmoothOddAll.indices i).contains j

private theorem account (i : Fin 6) :
    (List.range (multiPlan i).jobs.length).all (accounted i) = true := by
  fin_cases i <;> decide +kernel

theorem oddAndSquares (pe : LegendreInputs.PrimeEstimates) (i : Fin 6) (squares : SquaresOn i)
    (j : ℕ) (b : BlockJob) (atJob : (multiPlan i).jobs[j]? = some b)
    (nonpoint : b.model ≠ .pointwise) : OscillationJob (Q4.k1Row i.val) (job b) := by
  apply paidOsc (squares j b atJob)
  intro nonsquare
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atJob
  have hz := List.all_eq_true.mp (account i) j (List.mem_range.mpr bound)
  have odd : j ∈ ClosedCusp.SmoothOddAll.indices i := by
    simpa [accounted,atJob,nonsquare,nonpoint] using hz
  exact ClosedCusp.SmoothOddAll.paid pe i j odd b atJob

theorem row0OfSquares (pe : LegendreInputs.PrimeEstimates) (squares : SquaresOn 0)
    (n : ℕ) (hn : 1 ≤ n) (hc : Row0.r.Contains (logX n)) : Good n :=
  row0 pe (oddAndSquares pe 0 squares) n hn hc

#print axioms oddAndSquares
#print axioms row0OfSquares
end
end K1Next.SmoothPrices.Uniform
