import RowWheel
import S8.RealRows.ActualS8Row306
import Caps67u1
namespace ClosedCusp.HighWheel.Wheel306At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row306
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ154K1 : List (ℕ×ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(210,43),(218,46),(222,47)]
theorem paidJ154K1 : PrimeHeightJob row job154 (job154.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ154K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ154K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job154 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ154K1
def capsJ155K0 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(156,33),(162,35),(168,36),(182,38)]
theorem paidJ155K0 : PrimeHeightJob row job155 (job155.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ155K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ155K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job155 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ155K0
def capsJ156K0 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(145,31)]
theorem paidJ156K0 : PrimeHeightJob row job156 (job156.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K0
def capsJ156K1 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(110,24),(120,26),(136,29),(145,31)]
theorem paidJ156K1 : PrimeHeightJob row job156 (job156.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 325 rfl .leaf
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K1
end ClosedCusp.HighWheel.Wheel306At36
