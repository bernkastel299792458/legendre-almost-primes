import LowRemaining
import Charted226Range0From0To3Joined
import Charted226Range0From12To15Joined
import Charted226Range0From4To7Joined
import Charted226Range0From8To11Joined
import MixedFast226Range7From0To34P0
import MixedFast226Range7From0To34P15
import MixedFast226Range7From0To34P20
import MixedFast226Range7From0To34P25
import MixedFast226Range8From0To87P0
import MixedFast226Range8From0To87P11
import MixedFast226Range8From0To87P16
import MixedFast226Range8From0To87P18
import MixedFast226Range8From0To87P23
import MixedFast226Range8From0To87P25
import MixedFast226Range8From0To87P27
import MixedFast226Range8From0To87P33
import MixedFast226Range8From0To87P37
import MixedFast226Range8From0To87P41
import MixedFast226Range8From0To87P45
import MixedFast226Range8From0To87P49
import MixedFast226Range8From0To87P55
import MixedFast226Range8From0To87P60
import MixedFast226Range8From0To87P66
import MixedFast226Range8From0To87P84
import MixedHarmonic226Block2Cell0Joined
import Triple226Range1From6To9
namespace ClosedCusp.MixedRows
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 150000
set_option maxHeartbeats 0
structure Entry where
  job : BlockJob
  step : AbelStep
  paid : LegendreInputs.PrimeEstimates → PrimeHeightJob Block16.row job step
def book : List Entry := [
  ⟨job226_0, Charted226Range0From0To3.e0, Charted226Range0From0To3.paid0⟩,
  ⟨job226_0, Charted226Range0From0To3.e1, Charted226Range0From0To3.paid1⟩,
  ⟨job226_0, Charted226Range0From0To3.e2, Charted226Range0From0To3.paid2⟩,
  ⟨job226_0, Charted226Range0From0To3.e3, Charted226Range0From0To3.paid3⟩,
  ⟨job226_0, Charted226Range0From4To7.e4, Charted226Range0From4To7.paid4⟩,
  ⟨job226_0, Charted226Range0From4To7.e5, Charted226Range0From4To7.paid5⟩,
  ⟨job226_0, Charted226Range0From4To7.e6, Charted226Range0From4To7.paid6⟩,
  ⟨job226_0, Charted226Range0From4To7.e7, Charted226Range0From4To7.paid7⟩,
  ⟨job226_0, Charted226Range0From8To11.e8, Charted226Range0From8To11.paid8⟩,
  ⟨job226_0, Charted226Range0From8To11.e9, Charted226Range0From8To11.paid9⟩,
  ⟨job226_0, Charted226Range0From8To11.e10, Charted226Range0From8To11.paid10⟩,
  ⟨job226_0, Charted226Range0From8To11.e11, Charted226Range0From8To11.paid11⟩,
  ⟨job226_0, Charted226Range0From12To15.e12, Charted226Range0From12To15.paid12⟩,
  ⟨job226_0, Charted226Range0From12To15.e13, Charted226Range0From12To15.paid13⟩,
  ⟨job226_0, Charted226Range0From12To15.e14, Charted226Range0From12To15.paid14⟩,
  ⟨job226_0, Charted226Range0From12To15.e15, Charted226Range0From12To15.paid15⟩,
  ⟨job226_1, Triple226Range1From6To9.e6, Triple226Range1From6To9.paid6⟩,
  ⟨job226_1, Triple226Range1From6To9.e7, Triple226Range1From6To9.paid7⟩,
  ⟨job226_1, Triple226Range1From6To9.e8, Triple226Range1From6To9.paid8⟩,
  ⟨job226_1, Triple226Range1From6To9.e9, Triple226Range1From6To9.paid9⟩,
  ⟨job226_2, MixedHarmonic226Block2Cell0.entry, MixedHarmonic226Block2Cell0.paid⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e0, MixedFast226Range7From0To34.paid0⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e1, MixedFast226Range7From0To34.paid1⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e2, MixedFast226Range7From0To34.paid2⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e3, MixedFast226Range7From0To34.paid3⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e4, MixedFast226Range7From0To34.paid4⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e5, MixedFast226Range7From0To34.paid5⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e6, MixedFast226Range7From0To34.paid6⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e7, MixedFast226Range7From0To34.paid7⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e8, MixedFast226Range7From0To34.paid8⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e9, MixedFast226Range7From0To34.paid9⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e10, MixedFast226Range7From0To34.paid10⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e11, MixedFast226Range7From0To34.paid11⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e12, MixedFast226Range7From0To34.paid12⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e13, MixedFast226Range7From0To34.paid13⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e14, MixedFast226Range7From0To34.paid14⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e15, MixedFast226Range7From0To34.paid15⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e16, MixedFast226Range7From0To34.paid16⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e17, MixedFast226Range7From0To34.paid17⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e18, MixedFast226Range7From0To34.paid18⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e19, MixedFast226Range7From0To34.paid19⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e20, MixedFast226Range7From0To34.paid20⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e21, MixedFast226Range7From0To34.paid21⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e22, MixedFast226Range7From0To34.paid22⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e23, MixedFast226Range7From0To34.paid23⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e24, MixedFast226Range7From0To34.paid24⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e25, MixedFast226Range7From0To34.paid25⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e26, MixedFast226Range7From0To34.paid26⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e27, MixedFast226Range7From0To34.paid27⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e28, MixedFast226Range7From0To34.paid28⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e29, MixedFast226Range7From0To34.paid29⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e30, MixedFast226Range7From0To34.paid30⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e31, MixedFast226Range7From0To34.paid31⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e32, MixedFast226Range7From0To34.paid32⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e33, MixedFast226Range7From0To34.paid33⟩,
  ⟨job226_7, MixedFast226Range7From0To34.e34, MixedFast226Range7From0To34.paid34⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e0, MixedFast226Range8From0To87.paid0⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e1, MixedFast226Range8From0To87.paid1⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e2, MixedFast226Range8From0To87.paid2⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e3, MixedFast226Range8From0To87.paid3⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e4, MixedFast226Range8From0To87.paid4⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e5, MixedFast226Range8From0To87.paid5⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e6, MixedFast226Range8From0To87.paid6⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e7, MixedFast226Range8From0To87.paid7⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e8, MixedFast226Range8From0To87.paid8⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e9, MixedFast226Range8From0To87.paid9⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e10, MixedFast226Range8From0To87.paid10⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e11, MixedFast226Range8From0To87.paid11⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e12, MixedFast226Range8From0To87.paid12⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e13, MixedFast226Range8From0To87.paid13⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e14, MixedFast226Range8From0To87.paid14⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e15, MixedFast226Range8From0To87.paid15⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e16, MixedFast226Range8From0To87.paid16⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e17, MixedFast226Range8From0To87.paid17⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e18, MixedFast226Range8From0To87.paid18⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e19, MixedFast226Range8From0To87.paid19⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e20, MixedFast226Range8From0To87.paid20⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e21, MixedFast226Range8From0To87.paid21⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e22, MixedFast226Range8From0To87.paid22⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e23, MixedFast226Range8From0To87.paid23⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e24, MixedFast226Range8From0To87.paid24⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e25, MixedFast226Range8From0To87.paid25⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e26, MixedFast226Range8From0To87.paid26⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e27, MixedFast226Range8From0To87.paid27⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e28, MixedFast226Range8From0To87.paid28⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e29, MixedFast226Range8From0To87.paid29⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e30, MixedFast226Range8From0To87.paid30⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e31, MixedFast226Range8From0To87.paid31⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e32, MixedFast226Range8From0To87.paid32⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e33, MixedFast226Range8From0To87.paid33⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e34, MixedFast226Range8From0To87.paid34⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e35, MixedFast226Range8From0To87.paid35⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e36, MixedFast226Range8From0To87.paid36⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e37, MixedFast226Range8From0To87.paid37⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e38, MixedFast226Range8From0To87.paid38⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e39, MixedFast226Range8From0To87.paid39⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e40, MixedFast226Range8From0To87.paid40⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e41, MixedFast226Range8From0To87.paid41⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e42, MixedFast226Range8From0To87.paid42⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e43, MixedFast226Range8From0To87.paid43⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e44, MixedFast226Range8From0To87.paid44⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e45, MixedFast226Range8From0To87.paid45⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e46, MixedFast226Range8From0To87.paid46⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e47, MixedFast226Range8From0To87.paid47⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e48, MixedFast226Range8From0To87.paid48⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e49, MixedFast226Range8From0To87.paid49⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e50, MixedFast226Range8From0To87.paid50⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e51, MixedFast226Range8From0To87.paid51⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e52, MixedFast226Range8From0To87.paid52⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e53, MixedFast226Range8From0To87.paid53⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e54, MixedFast226Range8From0To87.paid54⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e55, MixedFast226Range8From0To87.paid55⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e56, MixedFast226Range8From0To87.paid56⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e57, MixedFast226Range8From0To87.paid57⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e58, MixedFast226Range8From0To87.paid58⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e59, MixedFast226Range8From0To87.paid59⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e60, MixedFast226Range8From0To87.paid60⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e61, MixedFast226Range8From0To87.paid61⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e62, MixedFast226Range8From0To87.paid62⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e63, MixedFast226Range8From0To87.paid63⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e64, MixedFast226Range8From0To87.paid64⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e65, MixedFast226Range8From0To87.paid65⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e66, MixedFast226Range8From0To87.paid66⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e67, MixedFast226Range8From0To87.paid67⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e68, MixedFast226Range8From0To87.paid68⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e69, MixedFast226Range8From0To87.paid69⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e70, MixedFast226Range8From0To87.paid70⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e71, MixedFast226Range8From0To87.paid71⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e72, MixedFast226Range8From0To87.paid72⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e73, MixedFast226Range8From0To87.paid73⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e74, MixedFast226Range8From0To87.paid74⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e75, MixedFast226Range8From0To87.paid75⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e76, MixedFast226Range8From0To87.paid76⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e77, MixedFast226Range8From0To87.paid77⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e78, MixedFast226Range8From0To87.paid78⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e79, MixedFast226Range8From0To87.paid79⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e80, MixedFast226Range8From0To87.paid80⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e81, MixedFast226Range8From0To87.paid81⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e82, MixedFast226Range8From0To87.paid82⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e83, MixedFast226Range8From0To87.paid83⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e84, MixedFast226Range8From0To87.paid84⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e85, MixedFast226Range8From0To87.paid85⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e86, MixedFast226Range8From0To87.paid86⟩,
  ⟨job226_8, MixedFast226Range8From0To87.e87, MixedFast226Range8From0To87.paid87⟩]
def cells := book.map (fun k=>(k.job,k.step))
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (s : AbelStep) (h : (j,s)∈cells) : PrimeHeightJob Block16.row j s := by
  obtain ⟨e,_,eq⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact e.paid pe
structure Remaining : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    r ≠ Low130.row → r ≠ Low135.row → r ≠ Low140.row → r ≠ Low145.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  low130 : LegendreInputs.PrimeEstimates → ∀ i < 2142, ¬ LowS8.Already i → PrimeHeightJob Low130.row Low130.job (Low130.step i)
  low135 : LegendreInputs.PrimeEstimates → ∀ i < 2149, PrimeHeightJob Low135.row Low135.job (Low135.step i)
  low140 : LegendreInputs.PrimeEstimates → ∀ i < 2155, PrimeHeightJob Low140.row Low140.job (Low140.step i)
  low145 : LegendreInputs.PrimeEstimates → ∀ i < 2200, PrimeHeightJob Low145.row Low145.job (Low145.step i)
  pointHeights : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → (j,s) ∉ WheelCells.receipts → (j,s) ∉ Reprice.changed →
    (j,s) ∉ OriginalRich.cells → (j,s) ∉ cells → PrimeHeightJob Block16.row j s

theorem Remaining.toLow (h : Remaining) : LowS8.Remaining := by
  refine ⟨h.otherRows,h.low130,h.low135,h.low140,h.low145,?_⟩
  intro pe j hj pt s hs a b c d
  by_cases v : (j,s)∈cells
  · exact paid pe j s v
  · exact h.pointHeights pe j hj pt s hs a b c d v
theorem Remaining.toS8Neg (h : Remaining) : S8Neg := h.toLow.toS8Neg
#print axioms Remaining.toS8Neg
end ClosedCusp.MixedRows
