import RowWheel
import S8.RealRows.ActualS8Row325
import Caps67u1
namespace ClosedCusp.HighWheel.Wheel325At36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row325
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ156K0 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(175,37)]
theorem paidJ156K0 : PrimeHeightJob row job156 (job156.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K0
def capsJ156K1 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(146,31),(156,33),(162,35),(168,36),(175,37)]
theorem paidJ156K1 : PrimeHeightJob row job156 (job156.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ156K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ156K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job156 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ156K1
def capsJ157K0 : List (ℕ×ℕ) := [(100,23),(110,24),(120,26),(136,29),(138,30)]
theorem paidJ157K0 : PrimeHeightJob row job157 (job157.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K0
def capsJ157K1 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24),(114,25)]
theorem paidJ157K1 : PrimeHeightJob row job157 (job157.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ157K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ157K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 339 rfl .leaf
    job157 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ157K1
end ClosedCusp.HighWheel.Wheel325At36
