import S8.SmoothWindow0
import S8.SmoothWindow1
import S8.SmoothWindow2
import S8.SmoothWindow3
import S8.SmoothWindow4
import S8.SmoothWindow5
namespace ClosedCusp.SmoothOddAll
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
def indices (i : Fin 6) : List ℕ := match i with
  | ⟨0,_⟩ => SmoothWindow0.indices
  | ⟨1,_⟩ => SmoothWindow1.indices
  | ⟨2,_⟩ => SmoothWindow2.indices
  | ⟨3,_⟩ => SmoothWindow3.indices
  | ⟨4,_⟩ => SmoothWindow4.indices
  | _ => SmoothWindow5.indices
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : Fin 6) (j : ℕ) (hj : j∈indices i) (b : BlockJob)
    (eq : (multiPlan i).jobs[j]?=some b) : OscillationJob (Q4.k1Row i.val) b := by
  fin_cases i
  · exact SmoothWindow0.paid pe j hj b eq
  · exact SmoothWindow1.paid pe j hj b eq
  · exact SmoothWindow2.paid pe j hj b eq
  · exact SmoothWindow3.paid pe j hj b eq
  · exact SmoothWindow4.paid pe j hj b eq
  · exact SmoothWindow5.paid pe j hj b eq
#print axioms paid
end ClosedCusp.SmoothOddAll
