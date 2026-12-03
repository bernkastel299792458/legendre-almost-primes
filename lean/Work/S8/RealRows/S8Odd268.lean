import S8.RealRows.S8Odd268Part0
import S8.RealRows.S8Odd268Part4
import S8.RealRows.S8Odd268Part8
import S8.RealRows.S8Odd268Part12
import S8.RealRows.S8Odd268Part16
import MultiRemaining
namespace ClosedCusp.S8Odd268
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 99, 100, 101, 102, 103]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row268.plan.jobs[j]? = some b) : OscillationJob ActualS8Row268.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job0=b := Option.some.inj hb
    exact id ▸ S8Odd268Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job1=b := Option.some.inj hb
    exact id ▸ S8Odd268Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job2=b := Option.some.inj hb
    exact id ▸ S8Odd268Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job3=b := Option.some.inj hb
    exact id ▸ S8Odd268Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job4=b := Option.some.inj hb
    exact id ▸ S8Odd268Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job5=b := Option.some.inj hb
    exact id ▸ S8Odd268Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job6=b := Option.some.inj hb
    exact id ▸ S8Odd268Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job7=b := Option.some.inj hb
    exact id ▸ S8Odd268Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job8=b := Option.some.inj hb
    exact id ▸ S8Odd268Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job9=b := Option.some.inj hb
    exact id ▸ S8Odd268Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job10=b := Option.some.inj hb
    exact id ▸ S8Odd268Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job11=b := Option.some.inj hb
    exact id ▸ S8Odd268Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job99=b := Option.some.inj hb
    exact id ▸ S8Odd268Part12.paid99 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job100=b := Option.some.inj hb
    exact id ▸ S8Odd268Part12.paid100 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job101=b := Option.some.inj hb
    exact id ▸ S8Odd268Part12.paid101 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row268.job102=b := Option.some.inj hb
    exact id ▸ S8Odd268Part12.paid102 pe
  subst j
  have id : ActualS8Row268.job103=b := Option.some.inj hb
  exact id ▸ S8Odd268Part16.paid103 pe
#print axioms paid
end ClosedCusp.S8Odd268
