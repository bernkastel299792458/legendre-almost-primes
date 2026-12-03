import S8.RealRows.S8Odd254Part0
import S8.RealRows.S8Odd254Part4
import MultiRemaining
namespace ClosedCusp.S8Odd254
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 100, 101, 102, 103]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row254.plan.jobs[j]? = some b) : OscillationJob ActualS8Row254.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row254.job0=b := Option.some.inj hb
    exact id ▸ S8Odd254Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row254.job1=b := Option.some.inj hb
    exact id ▸ S8Odd254Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row254.job2=b := Option.some.inj hb
    exact id ▸ S8Odd254Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row254.job3=b := Option.some.inj hb
    exact id ▸ S8Odd254Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row254.job100=b := Option.some.inj hb
    exact id ▸ S8Odd254Part4.paid100 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row254.job101=b := Option.some.inj hb
    exact id ▸ S8Odd254Part4.paid101 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row254.job102=b := Option.some.inj hb
    exact id ▸ S8Odd254Part4.paid102 pe
  subst j
  have id : ActualS8Row254.job103=b := Option.some.inj hb
  exact id ▸ S8Odd254Part4.paid103 pe
#print axioms paid
end ClosedCusp.S8Odd254
