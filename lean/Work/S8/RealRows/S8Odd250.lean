import S8.RealRows.S8Odd250Part0
import S8.RealRows.S8Odd250Part4
import MultiRemaining
namespace ClosedCusp.S8Odd250
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 100, 101, 102]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row250.plan.jobs[j]? = some b) : OscillationJob ActualS8Row250.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row250.job0=b := Option.some.inj hb
    exact id ▸ S8Odd250Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row250.job1=b := Option.some.inj hb
    exact id ▸ S8Odd250Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row250.job2=b := Option.some.inj hb
    exact id ▸ S8Odd250Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row250.job3=b := Option.some.inj hb
    exact id ▸ S8Odd250Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row250.job100=b := Option.some.inj hb
    exact id ▸ S8Odd250Part4.paid100 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row250.job101=b := Option.some.inj hb
    exact id ▸ S8Odd250Part4.paid101 pe
  subst j
  have id : ActualS8Row250.job102=b := Option.some.inj hb
  exact id ▸ S8Odd250Part4.paid102 pe
#print axioms paid
end ClosedCusp.S8Odd250
