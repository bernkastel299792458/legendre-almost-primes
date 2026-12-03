import S8.SmoothWindow0Part0
import S8.SmoothWindow0Part4
import S8.SmoothWindow0Part8
import S8.SmoothWindow0Part12
import S8.SmoothWindow0Part16
import S8.SmoothWindow0Part20
import MultiRemaining
namespace ClosedCusp.SmoothWindow0
open LegendreP2.Skeleton LegendreP2.Proofs K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 107, 108, 109, 110, 111, 112, 113, 114]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈indices) (b : BlockJob)
    (hb : (multiPlan 0).jobs[j]? = some b) : OscillationJob (Q4.k1Row 0) b := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | hj
  · have id : Q4.job00_0=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part0.paid0 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_1=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part0.paid1 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_2=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part0.paid2 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_3=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part0.paid3 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_4=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part4.paid4 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_5=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part4.paid5 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_6=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part4.paid6 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_7=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part4.paid7 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_8=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part8.paid8 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_9=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part8.paid9 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_10=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part8.paid10 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_11=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part8.paid11 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_12=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part12.paid12 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_13=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part12.paid13 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_14=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part12.paid14 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_107=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part12.paid107 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_108=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part16.paid108 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_109=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part16.paid109 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_110=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part16.paid110 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_111=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part16.paid111 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_112=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part20.paid112 pe
  rcases hj with rfl | hj
  · have id : Q4.job00_113=b := Option.some.inj hb
    exact id ▸ SmoothWindow0Part20.paid113 pe
  subst j
  have id : Q4.job00_114=b := Option.some.inj hb
  exact id ▸ SmoothWindow0Part20.paid114 pe
#print axioms paid
end ClosedCusp.SmoothWindow0
