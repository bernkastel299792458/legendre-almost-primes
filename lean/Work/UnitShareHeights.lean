import UnitSharePlan
import SmoothFullFee
import PrimeUnits
namespace ClosedCusp.UnitHeight
open LegendreP2.Skeleton LegendreP2.Proofs G28 SmoothFee
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
private theorem valid : OnRow Block16.row (fun n => (Block16.row.kernel n).Valid) :=
  fun n hn h => (G21.band_geometry Block16.row n hn h (by decide +kernel) Block16.row_degree).1
private def witness29 : FullFee := ⟨(160475911033333333333333612781/769992704000000000000001331200), (223/20000), (40821/5000), (25626/3125)⟩
private theorem check29 : witness29.check Block16.row 228 job226_29.block.steps = true := by decide +kernel
theorem block29 (s : AbelStep) (hs : s ∈ job226_29.block.steps) : PrimeHeightJob Block16.row (UnitShare.full job226_29) s :=
  fullFee_sound Block16.row (UnitShare.full job226_29) 228 witness29 rfl check29 valid s hs
private def witness31 : FullFee := ⟨(157355684033333333333333607431/769992704000000000000001331200), (223/20000), (400273/50000), (100511/12500)⟩
private theorem check31 : witness31.check Block16.row 228 job226_31.block.steps = true := by decide +kernel
theorem block31 (s : AbelStep) (hs : s ∈ job226_31.block.steps) : PrimeHeightJob Block16.row (UnitShare.full job226_31) s :=
  fullFee_sound Block16.row (UnitShare.full job226_31) 228 witness31 rfl check31 valid s hs
private def witness32 : FullFee := ⟨(51758510900000000000000090177/256664234666666666666667110400), (223/20000), (789963/100000), (396729/50000)⟩
private theorem check32 : witness32.check Block16.row 228 job226_32.block.steps = true := by decide +kernel
theorem block32 (s : AbelStep) (hs : s ∈ job226_32.block.steps) : PrimeHeightJob Block16.row (UnitShare.full job226_32) s :=
  fullFee_sound Block16.row (UnitShare.full job226_32) 228 witness32 rfl check32 valid s hs
def covered : List BlockJob := [job226_29, job226_31, job226_32]
theorem actual (j : BlockJob) (hj : j ∈ covered) (s : AbelStep) (hs : s ∈ j.block.steps) : PrimeHeightJob Block16.row (UnitShare.full j) s := by
  simp only [covered,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact block29 s hs
  · exact block31 s hs
  · exact block32 s hs
theorem count : (covered.map (fun j => j.block.steps.length)).sum = 55 := rfl
#print axioms actual
#print axioms count
end ClosedCusp.UnitHeight
