import S8.RealRows.S8Odd244Part0
import S8.RealRows.S8Odd244Part4
import S8.RealRows.S8Odd244Part8
import MultiRemaining
namespace ClosedCusp.S8Odd244
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 64, 65, 66, 67, 68, 69]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row244.plan.jobs[j]? = some b) : OscillationJob ActualS8Row244.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job0=b := Option.some.inj hb
    exact id ▸ S8Odd244Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job1=b := Option.some.inj hb
    exact id ▸ S8Odd244Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job2=b := Option.some.inj hb
    exact id ▸ S8Odd244Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job3=b := Option.some.inj hb
    exact id ▸ S8Odd244Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job64=b := Option.some.inj hb
    exact id ▸ S8Odd244Part4.paid64 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job65=b := Option.some.inj hb
    exact id ▸ S8Odd244Part4.paid65 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job66=b := Option.some.inj hb
    exact id ▸ S8Odd244Part4.paid66 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job67=b := Option.some.inj hb
    exact id ▸ S8Odd244Part4.paid67 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row244.job68=b := Option.some.inj hb
    exact id ▸ S8Odd244Part8.paid68 pe
  subst j
  have id : ActualS8Row244.job69=b := Option.some.inj hb
  exact id ▸ S8Odd244Part8.paid69 pe
#print axioms paid
end ClosedCusp.S8Odd244
