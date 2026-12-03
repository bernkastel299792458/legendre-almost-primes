import S8.RealRows.S8Odd237Part0
import S8.RealRows.S8Odd237Part4
import S8.RealRows.S8Odd237Part8
import MultiRemaining
namespace ClosedCusp.S8Odd237
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 64, 65, 66, 67, 68]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row237.plan.jobs[j]? = some b) : OscillationJob ActualS8Row237.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job0=b := Option.some.inj hb
    exact id ▸ S8Odd237Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job1=b := Option.some.inj hb
    exact id ▸ S8Odd237Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job2=b := Option.some.inj hb
    exact id ▸ S8Odd237Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job3=b := Option.some.inj hb
    exact id ▸ S8Odd237Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job64=b := Option.some.inj hb
    exact id ▸ S8Odd237Part4.paid64 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job65=b := Option.some.inj hb
    exact id ▸ S8Odd237Part4.paid65 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job66=b := Option.some.inj hb
    exact id ▸ S8Odd237Part4.paid66 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row237.job67=b := Option.some.inj hb
    exact id ▸ S8Odd237Part4.paid67 pe
  subst j
  have id : ActualS8Row237.job68=b := Option.some.inj hb
  exact id ▸ S8Odd237Part8.paid68 pe
#print axioms paid
end ClosedCusp.S8Odd237
