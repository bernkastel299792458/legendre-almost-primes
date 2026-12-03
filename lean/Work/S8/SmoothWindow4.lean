import S8.SmoothWindow4Part0
import S8.SmoothWindow4Part4
import S8.SmoothWindow4Part8
import S8.SmoothWindow4Part12
import S8.SmoothWindow4Part16
import S8.SmoothWindow4Part20
import MultiRemaining
namespace ClosedCusp.SmoothWindow4
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 107, 108, 109, 110, 111, 112, 113, 114]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : (multiPlan 4).jobs[j]? = some b) : OscillationJob (Q4.k1Row 4) b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : Q4.job04_0=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_1=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_2=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_3=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_4=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_5=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_6=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_7=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_8=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_9=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_10=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_11=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_12=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part12.paid12 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_13=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part12.paid13 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_14=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part12.paid14 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_107=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part12.paid107 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_108=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part16.paid108 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_109=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part16.paid109 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_110=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part16.paid110 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_111=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part16.paid111 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_112=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part20.paid112 pe
  rcases hj with rfl | hj
  · have id : Q4.job04_113=b := Option.some.inj hb
    exact id ▸ SmoothWindow4Part20.paid113 pe
  subst j
  have id : Q4.job04_114=b := Option.some.inj hb
  exact id ▸ SmoothWindow4Part20.paid114 pe
#print axioms paid
end ClosedCusp.SmoothWindow4
