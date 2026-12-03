import PairPack950_0
import PairPack950_3
import PairPack950_6
import PairPack950_9
import PairPack950_12
import PriceCensus
import Fees950_0
import ResFee950_0
import CloseFee950_0
import CloseFee950_6
import CloseFee950_12
import ActualOdd950_0
import ActualOdd950_8
import MarkRows950_0
import MarkRows950_4
namespace K1Next.Wide.Prices.AllPrices950
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def tickets : List (Ticket Ray.r Ray.terminalPlan) :=
  (Fees950_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees950_0.paid v.val v.property⟩) ++
  (ResFee950_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>ResFee950_0.paid pe v.val v.property⟩) ++
  (CloseFee950_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee950_0.paid pe v.val v.property⟩) ++
  (CloseFee950_6.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee950_6.paid pe v.val v.property⟩) ++
  (CloseFee950_12.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee950_12.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd950_0.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd950_0.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd950_8.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd950_8.paid pe v.val v.property⟩) ++
  [⟨0,none,fun pe=>MovingMarks.Scale950J0.paid pe⟩,
   ⟨1,none,fun pe=>MovingMarks.Scale950J1.paid pe⟩,
   ⟨2,none,fun pe=>MovingMarks.Scale950J2.paid pe⟩,
   ⟨3,none,fun pe=>MovingMarks.Scale950J3.paid pe⟩,
   ⟨4,none,fun pe=>MovingMarks.Scale950J4.paid pe⟩,
   ⟨5,none,fun pe=>MovingMarks.Scale950J5.paid pe⟩,
   ⟨6,none,fun pe=>MovingMarks.Scale950J6.paid pe⟩] ++
  [⟨7,none,fun pe=>SquareMarks.B950J7.paid pe⟩,
   ⟨8,none,fun pe=>SquareMarks.B950J8.paid pe⟩,
   ⟨9,none,fun pe=>SquareMarks.B950J9.paid pe⟩,
   ⟨10,none,fun pe=>SquareMarks.B950J10.paid pe⟩,
   ⟨11,none,fun pe=>SquareMarks.B950J11.paid pe⟩,
   ⟨12,none,fun pe=>SquareMarks.B950J12.paid pe⟩,
   ⟨13,none,fun pe=>SquareMarks.B950J13.paid pe⟩,
   ⟨14,none,fun pe=>SquareMarks.B950J14.paid pe⟩,
   ⟨15,none,fun pe=>SquareMarks.B950J15.paid pe⟩,
   ⟨16,none,fun pe=>SquareMarks.B950J16.paid pe⟩,
   ⟨17,none,fun pe=>SquareMarks.B950J17.paid pe⟩,
   ⟨18,none,fun pe=>SquareMarks.B950J18.paid pe⟩,
   ⟨19,none,fun pe=>SquareMarks.B950J19.paid pe⟩,
   ⟨20,none,fun pe=>SquareMarks.B950J20.paid pe⟩,
   ⟨21,none,fun pe=>SquareMarks.B950J21.paid pe⟩,
   ⟨22,none,fun pe=>SquareMarks.B950J22.paid pe⟩,
   ⟨23,none,fun pe=>SquareMarks.B950J23.paid pe⟩,
   ⟨24,none,fun pe=>SquareMarks.B950J24.paid pe⟩,
   ⟨25,none,fun pe=>SquareMarks.B950J25.paid pe⟩,
   ⟨26,none,fun pe=>SquareMarks.B950J26.paid pe⟩,
   ⟨27,none,fun pe=>SquareMarks.B950J27.paid pe⟩,
   ⟨28,none,fun pe=>SquareMarks.B950J28.paid pe⟩,
   ⟨29,none,fun pe=>SquareMarks.B950J29.paid pe⟩,
   ⟨30,none,fun pe=>SquareMarks.B950J30.paid pe⟩,
   ⟨31,none,fun pe=>SquareMarks.B950J31.paid pe⟩,
   ⟨32,none,fun pe=>SquareMarks.B950J32.paid pe⟩,
   ⟨33,none,fun pe=>SquareMarks.B950J33.paid pe⟩,
   ⟨34,none,fun pe=>SquareMarks.B950J34.paid pe⟩,
   ⟨35,none,fun pe=>SquareMarks.B950J35.paid pe⟩,
   ⟨36,none,fun pe=>SquareMarks.B950J36.paid pe⟩,
   ⟨37,none,fun pe=>SquareMarks.B950J37.paid pe⟩,
   ⟨38,none,fun pe=>SquareMarks.B950J38.paid pe⟩,
   ⟨39,none,fun pe=>SquareMarks.B950J39.paid pe⟩,
   ⟨40,none,fun pe=>SquareMarks.B950J40.paid pe⟩,
   ⟨41,none,fun pe=>SquareMarks.B950J41.paid pe⟩,
   ⟨42,none,fun pe=>SquareMarks.B950J42.paid pe⟩,
   ⟨43,none,fun pe=>SquareMarks.B950J43.paid pe⟩,
   ⟨44,none,fun pe=>SquareMarks.B950J44.paid pe⟩,
   ⟨45,none,fun pe=>SquareMarks.B950J45.paid pe⟩,
   ⟨46,none,fun pe=>SquareMarks.B950J46.paid pe⟩,
   ⟨47,none,fun pe=>SquareMarks.B950J47.paid pe⟩,
   ⟨48,none,fun pe=>SquareMarks.B950J48.paid pe⟩,
   ⟨49,none,fun pe=>SquareMarks.B950J49.paid pe⟩]
theorem checked : all tickets 87 = true := by decide +kernel
theorem original (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : j<87) (b : BlockJob) (idx : Ray.terminalPlan.jobs[j]?=some b) :
    ∀ s∈b.block.steps, PrimeHeightJob Ray.r b s := paid checked pe j low b idx
#print axioms original
end
end K1Next.Wide.Prices.AllPrices950
