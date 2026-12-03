import S8.RealRows.S8Odd325Part0
import S8.RealRows.S8Odd325Part4
import S8.RealRows.S8Odd325Part8
import S8.RealRows.S8Odd325Part12
import S8.RealRows.S8Odd325Part16
import S8.RealRows.S8Odd325Part20
import MultiRemaining
namespace ClosedCusp.S8Odd325
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 107, 108, 109, 110, 111, 112, 113, 114]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row325.plan.jobs[j]? = some b) : OscillationJob ActualS8Row325.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job0=b := Option.some.inj hb
    exact id ▸ S8Odd325Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job1=b := Option.some.inj hb
    exact id ▸ S8Odd325Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job2=b := Option.some.inj hb
    exact id ▸ S8Odd325Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job3=b := Option.some.inj hb
    exact id ▸ S8Odd325Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job4=b := Option.some.inj hb
    exact id ▸ S8Odd325Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job5=b := Option.some.inj hb
    exact id ▸ S8Odd325Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job6=b := Option.some.inj hb
    exact id ▸ S8Odd325Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job7=b := Option.some.inj hb
    exact id ▸ S8Odd325Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job8=b := Option.some.inj hb
    exact id ▸ S8Odd325Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job9=b := Option.some.inj hb
    exact id ▸ S8Odd325Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job10=b := Option.some.inj hb
    exact id ▸ S8Odd325Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job11=b := Option.some.inj hb
    exact id ▸ S8Odd325Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job12=b := Option.some.inj hb
    exact id ▸ S8Odd325Part12.paid12 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job13=b := Option.some.inj hb
    exact id ▸ S8Odd325Part12.paid13 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job14=b := Option.some.inj hb
    exact id ▸ S8Odd325Part12.paid14 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job107=b := Option.some.inj hb
    exact id ▸ S8Odd325Part12.paid107 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job108=b := Option.some.inj hb
    exact id ▸ S8Odd325Part16.paid108 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job109=b := Option.some.inj hb
    exact id ▸ S8Odd325Part16.paid109 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job110=b := Option.some.inj hb
    exact id ▸ S8Odd325Part16.paid110 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job111=b := Option.some.inj hb
    exact id ▸ S8Odd325Part16.paid111 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job112=b := Option.some.inj hb
    exact id ▸ S8Odd325Part20.paid112 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row325.job113=b := Option.some.inj hb
    exact id ▸ S8Odd325Part20.paid113 pe
  subst j
  have id : ActualS8Row325.job114=b := Option.some.inj hb
  exact id ▸ S8Odd325Part20.paid114 pe
#print axioms paid
end ClosedCusp.S8Odd325
