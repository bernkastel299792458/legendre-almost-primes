import S8.RealRows.S8Odd290Part0
import S8.RealRows.S8Odd290Part4
import S8.RealRows.S8Odd290Part8
import S8.RealRows.S8Odd290Part12
import S8.RealRows.S8Odd290Part16
import MultiRemaining
namespace ClosedCusp.S8Odd290
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 103, 104, 105, 106, 107, 108, 109]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row290.plan.jobs[j]? = some b) : OscillationJob ActualS8Row290.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job0=b := Option.some.inj hb
    exact id ▸ S8Odd290Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job1=b := Option.some.inj hb
    exact id ▸ S8Odd290Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job2=b := Option.some.inj hb
    exact id ▸ S8Odd290Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job3=b := Option.some.inj hb
    exact id ▸ S8Odd290Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job4=b := Option.some.inj hb
    exact id ▸ S8Odd290Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job5=b := Option.some.inj hb
    exact id ▸ S8Odd290Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job6=b := Option.some.inj hb
    exact id ▸ S8Odd290Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job7=b := Option.some.inj hb
    exact id ▸ S8Odd290Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job8=b := Option.some.inj hb
    exact id ▸ S8Odd290Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job9=b := Option.some.inj hb
    exact id ▸ S8Odd290Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job10=b := Option.some.inj hb
    exact id ▸ S8Odd290Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job11=b := Option.some.inj hb
    exact id ▸ S8Odd290Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job12=b := Option.some.inj hb
    exact id ▸ S8Odd290Part12.paid12 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job103=b := Option.some.inj hb
    exact id ▸ S8Odd290Part12.paid103 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job104=b := Option.some.inj hb
    exact id ▸ S8Odd290Part12.paid104 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job105=b := Option.some.inj hb
    exact id ▸ S8Odd290Part12.paid105 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job106=b := Option.some.inj hb
    exact id ▸ S8Odd290Part16.paid106 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job107=b := Option.some.inj hb
    exact id ▸ S8Odd290Part16.paid107 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row290.job108=b := Option.some.inj hb
    exact id ▸ S8Odd290Part16.paid108 pe
  subst j
  have id : ActualS8Row290.job109=b := Option.some.inj hb
  exact id ▸ S8Odd290Part16.paid109 pe
#print axioms paid
end ClosedCusp.S8Odd290
