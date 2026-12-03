import S8.SmoothWindow3Part0
import S8.SmoothWindow3Part4
import S8.SmoothWindow3Part8
import S8.SmoothWindow3Part12
import S8.SmoothWindow3Part16
import S8.SmoothWindow3Part20
import MultiRemaining
namespace ClosedCusp.SmoothWindow3
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 107, 108, 109, 110, 111, 112, 113, 114]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : (multiPlan 3).jobs[j]? = some b) : OscillationJob (Q4.k1Row 3) b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : Q4.job03_0=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_1=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_2=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_3=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_4=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_5=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_6=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_7=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_8=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_9=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_10=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_11=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_12=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part12.paid12 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_13=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part12.paid13 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_14=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part12.paid14 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_107=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part12.paid107 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_108=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part16.paid108 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_109=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part16.paid109 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_110=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part16.paid110 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_111=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part16.paid111 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_112=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part20.paid112 pe
  rcases hj with rfl | hj
  · have id : Q4.job03_113=b := Option.some.inj hb
    exact id ▸ SmoothWindow3Part20.paid113 pe
  subst j
  have id : Q4.job03_114=b := Option.some.inj hb
  exact id ▸ SmoothWindow3Part20.paid114 pe
#print axioms paid
end ClosedCusp.SmoothWindow3
