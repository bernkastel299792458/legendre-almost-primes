import Height226

namespace ClosedCusp.Height226
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28

def lowerHalf (s : AbelStep) : AbelStep := {s with hi := (s.lo+s.hi)/2}
def upperHalf (s : AbelStep) : AbelStep := {s with lo := (s.lo+s.hi)/2}

theorem join_halves (r : BandRow) (j : BlockJob) (s : AbelStep)
    (left : PrimeHeightJob r j (lowerHalf s)) (right : PrimeHeightJob r j (upperHalf s)) :
    PrimeHeightJob r j s := by
  intro n hn hc q hq hstart
  by_cases small : (q:ℝ) < r.cut n ((s.lo+s.hi)/2)
  · have prime := (Nat.mem_primesBelow.mp hq).2
    exact left n hn hc q (Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr small,prime⟩) hstart
  · exact right n hn hc q hq (le_of_not_gt small)

theorem pay_profile (j : BlockJob) (s : AbelStep) (model : j.model = .pointwise)
    (ok : profileTest Block16.row 228 s = true) (high : 1 ≤ 2*Block16.row.a+s.lo) :
    PrimeHeightJob Block16.row j s := by
  intro n hn hc q hq hstart
  have h := profileTest_paid (r:=Block16.row) (e:=s) (hi:=228) rfl ok high n hn hc q hq hstart
  simpa only [model,OuterKernel.remainderAt,add_zero] using h

#print axioms join_halves
end ClosedCusp.Height226
