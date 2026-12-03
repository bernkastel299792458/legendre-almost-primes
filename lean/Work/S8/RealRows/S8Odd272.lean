import S8.RealRows.S8Odd272Part0
import S8.RealRows.S8Odd272Part4
import S8.RealRows.S8Odd272Part8
import S8.RealRows.S8Odd272Part12
import S8.RealRows.S8Odd272Part16
import MultiRemaining
namespace ClosedCusp.S8Odd272
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 101, 102, 103, 104, 105, 106]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : ActualS8Row272.plan.jobs[j]? = some b) : OscillationJob ActualS8Row272.row b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job0=b := Option.some.inj hb
    exact id ▸ S8Odd272Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job1=b := Option.some.inj hb
    exact id ▸ S8Odd272Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job2=b := Option.some.inj hb
    exact id ▸ S8Odd272Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job3=b := Option.some.inj hb
    exact id ▸ S8Odd272Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job4=b := Option.some.inj hb
    exact id ▸ S8Odd272Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job5=b := Option.some.inj hb
    exact id ▸ S8Odd272Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job6=b := Option.some.inj hb
    exact id ▸ S8Odd272Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job7=b := Option.some.inj hb
    exact id ▸ S8Odd272Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job8=b := Option.some.inj hb
    exact id ▸ S8Odd272Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job9=b := Option.some.inj hb
    exact id ▸ S8Odd272Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job10=b := Option.some.inj hb
    exact id ▸ S8Odd272Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job11=b := Option.some.inj hb
    exact id ▸ S8Odd272Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job101=b := Option.some.inj hb
    exact id ▸ S8Odd272Part12.paid101 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job102=b := Option.some.inj hb
    exact id ▸ S8Odd272Part12.paid102 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job103=b := Option.some.inj hb
    exact id ▸ S8Odd272Part12.paid103 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job104=b := Option.some.inj hb
    exact id ▸ S8Odd272Part12.paid104 pe
  rcases hj with rfl | hj
  · have id : ActualS8Row272.job105=b := Option.some.inj hb
    exact id ▸ S8Odd272Part16.paid105 pe
  subst j
  have id : ActualS8Row272.job106=b := Option.some.inj hb
  exact id ▸ S8Odd272Part16.paid106 pe
#print axioms paid
end ClosedCusp.S8Odd272
