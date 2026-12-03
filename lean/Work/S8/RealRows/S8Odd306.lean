import S8.RealRows.S8Odd306Part0
import S8.RealRows.S8Odd306Part4
import S8.RealRows.S8Odd306Part8
import S8.RealRows.S8Odd306Part12
import S8.RealRows.S8Odd306Part16
import S8.RealRows.S8Odd306Part20
import MultiRemaining
namespace ClosedCusp.S8Odd306
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 106, 107, 108, 109, 110, 111, 112, 113]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row306.plan.jobs[j]? = some b) : OscillationJob ActualS8Row306.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job0=b := Option.some.inj hb
    exact id ▸ S8Odd306Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job1=b := Option.some.inj hb
    exact id ▸ S8Odd306Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job2=b := Option.some.inj hb
    exact id ▸ S8Odd306Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job3=b := Option.some.inj hb
    exact id ▸ S8Odd306Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job4=b := Option.some.inj hb
    exact id ▸ S8Odd306Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job5=b := Option.some.inj hb
    exact id ▸ S8Odd306Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job6=b := Option.some.inj hb
    exact id ▸ S8Odd306Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job7=b := Option.some.inj hb
    exact id ▸ S8Odd306Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job8=b := Option.some.inj hb
    exact id ▸ S8Odd306Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job9=b := Option.some.inj hb
    exact id ▸ S8Odd306Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job10=b := Option.some.inj hb
    exact id ▸ S8Odd306Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job11=b := Option.some.inj hb
    exact id ▸ S8Odd306Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job12=b := Option.some.inj hb
    exact id ▸ S8Odd306Part12.paid12 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job106=b := Option.some.inj hb
    exact id ▸ S8Odd306Part12.paid106 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job107=b := Option.some.inj hb
    exact id ▸ S8Odd306Part12.paid107 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job108=b := Option.some.inj hb
    exact id ▸ S8Odd306Part12.paid108 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job109=b := Option.some.inj hb
    exact id ▸ S8Odd306Part16.paid109 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job110=b := Option.some.inj hb
    exact id ▸ S8Odd306Part16.paid110 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job111=b := Option.some.inj hb
    exact id ▸ S8Odd306Part16.paid111 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row306.job112=b := Option.some.inj hb
    exact id ▸ S8Odd306Part16.paid112 pe
  subst j
  have id : ActualS8Row306.job113=b := Option.some.inj hb
  exact id ▸ S8Odd306Part20.paid113 pe
#print axioms paid
end ClosedCusp.S8Odd306
