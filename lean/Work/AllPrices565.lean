import PairPack565_0
import PairPack565_3
import PairPack565_6
import PriceCensus
import Fees565_0
import Fees565_8
import Fees565_16
import Fees565_24
import Fees565_32
import Fees565_40
import Fees565_48
import Fees565_56
import Fees565_64
import Extra565_0
import Extra565_8
import ResFee565_0
import ResFee565_6
import CloseFee565_0
import ActualOdd565_0
import ActualOdd565_8
import ActualOdd565_16
import ActualOdd565_24
import MarkRows565_0
import MarkRows565_4
import MarkRows565_8
import MarkRows565_12
namespace K1Next.Wide.Prices.AllPrices565
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def tickets : List (Ticket r565 plan565) :=
  (Fees565_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_0.paid v.val v.property⟩) ++
  (Fees565_8.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_8.paid v.val v.property⟩) ++
  (Fees565_16.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_16.paid v.val v.property⟩) ++
  (Fees565_24.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_24.paid v.val v.property⟩) ++
  (Fees565_32.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_32.paid v.val v.property⟩) ++
  (Fees565_40.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_40.paid v.val v.property⟩) ++
  (Fees565_48.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_48.paid v.val v.property⟩) ++
  (Fees565_56.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_56.paid v.val v.property⟩) ++
  (Fees565_64.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees565_64.paid v.val v.property⟩) ++
  (Extra565_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Extra565_0.paid v.val v.property⟩) ++
  (Extra565_8.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Extra565_8.paid v.val v.property⟩) ++
  (ResFee565_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>ResFee565_0.paid pe v.val v.property⟩) ++
  (ResFee565_6.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>ResFee565_6.paid pe v.val v.property⟩) ++
  (CloseFee565_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee565_0.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd565_0.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd565_0.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd565_8.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd565_8.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd565_16.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd565_16.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd565_24.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd565_24.paid pe v.val v.property⟩) ++
  [⟨0,none,fun pe=>MovingMarks.Scale565J0.paid pe⟩,
   ⟨1,none,fun pe=>MovingMarks.Scale565J1.paid pe⟩,
   ⟨2,none,fun pe=>MovingMarks.Scale565J2.paid pe⟩,
   ⟨3,none,fun pe=>MovingMarks.Scale565J3.paid pe⟩,
   ⟨4,none,fun pe=>MovingMarks.Scale565J4.paid pe⟩,
   ⟨5,none,fun pe=>MovingMarks.Scale565J5.paid pe⟩,
   ⟨6,none,fun pe=>MovingMarks.Scale565J6.paid pe⟩,
   ⟨7,none,fun pe=>MovingMarks.Scale565J7.paid pe⟩,
   ⟨8,none,fun pe=>MovingMarks.Scale565J8.paid pe⟩,
   ⟨9,none,fun pe=>MovingMarks.Scale565J9.paid pe⟩,
   ⟨10,none,fun pe=>MovingMarks.Scale565J10.paid pe⟩,
   ⟨11,none,fun pe=>MovingMarks.Scale565J11.paid pe⟩,
   ⟨12,none,fun pe=>MovingMarks.Scale565J12.paid pe⟩,
   ⟨13,none,fun pe=>MovingMarks.Scale565J13.paid pe⟩,
   ⟨14,none,fun pe=>MovingMarks.Scale565J14.paid pe⟩,
   ⟨15,none,fun pe=>MovingMarks.Scale565J15.paid pe⟩] ++
  [⟨16,none,fun pe=>SquareMarks.B565J16.paid pe⟩,
   ⟨17,none,fun pe=>SquareMarks.B565J17.paid pe⟩,
   ⟨18,none,fun pe=>SquareMarks.B565J18.paid pe⟩,
   ⟨19,none,fun pe=>SquareMarks.B565J19.paid pe⟩,
   ⟨20,none,fun pe=>SquareMarks.B565J20.paid pe⟩,
   ⟨21,none,fun pe=>SquareMarks.B565J21.paid pe⟩,
   ⟨22,none,fun pe=>SquareMarks.B565J22.paid pe⟩,
   ⟨23,none,fun pe=>SquareMarks.B565J23.paid pe⟩,
   ⟨24,none,fun pe=>SquareMarks.B565J24.paid pe⟩,
   ⟨25,none,fun pe=>SquareMarks.B565J25.paid pe⟩,
   ⟨26,none,fun pe=>SquareMarks.B565J26.paid pe⟩,
   ⟨27,none,fun pe=>SquareMarks.B565J27.paid pe⟩,
   ⟨28,none,fun pe=>SquareMarks.B565J28.paid pe⟩,
   ⟨29,none,fun pe=>SquareMarks.B565J29.paid pe⟩,
   ⟨30,none,fun pe=>SquareMarks.B565J30.paid pe⟩,
   ⟨31,none,fun pe=>SquareMarks.B565J31.paid pe⟩,
   ⟨32,none,fun pe=>SquareMarks.B565J32.paid pe⟩,
   ⟨33,none,fun pe=>SquareMarks.B565J33.paid pe⟩,
   ⟨34,none,fun pe=>SquareMarks.B565J34.paid pe⟩,
   ⟨35,none,fun pe=>SquareMarks.B565J35.paid pe⟩,
   ⟨36,none,fun pe=>SquareMarks.B565J36.paid pe⟩,
   ⟨37,none,fun pe=>SquareMarks.B565J37.paid pe⟩,
   ⟨38,none,fun pe=>SquareMarks.B565J38.paid pe⟩,
   ⟨39,none,fun pe=>SquareMarks.B565J39.paid pe⟩,
   ⟨40,none,fun pe=>SquareMarks.B565J40.paid pe⟩,
   ⟨41,none,fun pe=>SquareMarks.B565J41.paid pe⟩]
theorem checked : all tickets 161 = true := by decide +kernel
theorem original (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : j<161) (b : BlockJob) (idx : plan565.jobs[j]?=some b) :
    ∀ s∈b.block.steps, PrimeHeightJob r565 b s := paid checked pe j low b idx
#print axioms original
end
end K1Next.Wide.Prices.AllPrices565
