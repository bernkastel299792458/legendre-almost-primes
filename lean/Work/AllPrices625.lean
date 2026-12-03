import PairPack625_0
import PairPack625_3
import PairPack625_6
import PairPack625_9
import PriceCensus
import Fees625_0
import Fees625_8
import Fees625_16
import Fees625_24
import Fees625_32
import Extra625_0
import ResFee625_0
import ResFee625_6
import ResFee625_12
import CloseFee625_0
import CloseFee625_6
import CloseFee625_12
import CloseFee625_18
import ActualOdd625_0
import ActualOdd625_8
import ActualOdd625_16
import MarkRows625_0
import MarkRows625_4
import MarkRows625_8
namespace K1Next.Wide.Prices.AllPrices625
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def tickets : List (Ticket r625 plan625) :=
  (Fees625_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees625_0.paid v.val v.property⟩) ++
  (Fees625_8.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees625_8.paid v.val v.property⟩) ++
  (Fees625_16.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees625_16.paid v.val v.property⟩) ++
  (Fees625_24.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees625_24.paid v.val v.property⟩) ++
  (Fees625_32.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Fees625_32.paid v.val v.property⟩) ++
  (Extra625_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>Extra625_0.paid v.val v.property⟩) ++
  (ResFee625_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>ResFee625_0.paid pe v.val v.property⟩) ++
  (ResFee625_6.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>ResFee625_6.paid pe v.val v.property⟩) ++
  (ResFee625_12.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>ResFee625_12.paid pe v.val v.property⟩) ++
  (CloseFee625_0.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee625_0.paid pe v.val v.property⟩) ++
  (CloseFee625_6.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee625_6.paid pe v.val v.property⟩) ++
  (CloseFee625_12.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee625_12.paid pe v.val v.property⟩) ++
  (CloseFee625_18.entries.attach.map fun v => ⟨v.val.idx,v.val.pick,fun pe=>CloseFee625_18.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd625_0.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd625_0.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd625_8.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd625_8.paid pe v.val v.property⟩) ++
  (OddFees.ActualOdd625_16.rows.attach.map fun v=>⟨v.val.idx,none,fun pe=>OddFees.ActualOdd625_16.paid pe v.val v.property⟩) ++
  [⟨0,none,fun pe=>MovingMarks.Scale625J0.paid pe⟩,
   ⟨1,none,fun pe=>MovingMarks.Scale625J1.paid pe⟩,
   ⟨2,none,fun pe=>MovingMarks.Scale625J2.paid pe⟩,
   ⟨3,none,fun pe=>MovingMarks.Scale625J3.paid pe⟩,
   ⟨4,none,fun pe=>MovingMarks.Scale625J4.paid pe⟩,
   ⟨5,none,fun pe=>MovingMarks.Scale625J5.paid pe⟩,
   ⟨6,none,fun pe=>MovingMarks.Scale625J6.paid pe⟩,
   ⟨7,none,fun pe=>MovingMarks.Scale625J7.paid pe⟩,
   ⟨8,none,fun pe=>MovingMarks.Scale625J8.paid pe⟩,
   ⟨9,none,fun pe=>MovingMarks.Scale625J9.paid pe⟩,
   ⟨10,none,fun pe=>MovingMarks.Scale625J10.paid pe⟩] ++
  [⟨11,none,fun pe=>SquareMarks.B625J11.paid pe⟩,
   ⟨12,none,fun pe=>SquareMarks.B625J12.paid pe⟩,
   ⟨13,none,fun pe=>SquareMarks.B625J13.paid pe⟩,
   ⟨14,none,fun pe=>SquareMarks.B625J14.paid pe⟩,
   ⟨15,none,fun pe=>SquareMarks.B625J15.paid pe⟩,
   ⟨16,none,fun pe=>SquareMarks.B625J16.paid pe⟩,
   ⟨17,none,fun pe=>SquareMarks.B625J17.paid pe⟩,
   ⟨18,none,fun pe=>SquareMarks.B625J18.paid pe⟩,
   ⟨19,none,fun pe=>SquareMarks.B625J19.paid pe⟩,
   ⟨20,none,fun pe=>SquareMarks.B625J20.paid pe⟩,
   ⟨21,none,fun pe=>SquareMarks.B625J21.paid pe⟩,
   ⟨22,none,fun pe=>SquareMarks.B625J22.paid pe⟩,
   ⟨23,none,fun pe=>SquareMarks.B625J23.paid pe⟩,
   ⟨24,none,fun pe=>SquareMarks.B625J24.paid pe⟩,
   ⟨25,none,fun pe=>SquareMarks.B625J25.paid pe⟩,
   ⟨26,none,fun pe=>SquareMarks.B625J26.paid pe⟩,
   ⟨27,none,fun pe=>SquareMarks.B625J27.paid pe⟩,
   ⟨28,none,fun pe=>SquareMarks.B625J28.paid pe⟩,
   ⟨29,none,fun pe=>SquareMarks.B625J29.paid pe⟩,
   ⟨30,none,fun pe=>SquareMarks.B625J30.paid pe⟩,
   ⟨31,none,fun pe=>SquareMarks.B625J31.paid pe⟩,
   ⟨32,none,fun pe=>SquareMarks.B625J32.paid pe⟩,
   ⟨33,none,fun pe=>SquareMarks.B625J33.paid pe⟩,
   ⟨34,none,fun pe=>SquareMarks.B625J34.paid pe⟩,
   ⟨35,none,fun pe=>SquareMarks.B625J35.paid pe⟩,
   ⟨36,none,fun pe=>SquareMarks.B625J36.paid pe⟩,
   ⟨37,none,fun pe=>SquareMarks.B625J37.paid pe⟩,
   ⟨38,none,fun pe=>SquareMarks.B625J38.paid pe⟩,
   ⟨39,none,fun pe=>SquareMarks.B625J39.paid pe⟩]
theorem checked : all tickets 139 = true := by decide +kernel
theorem original (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : j<139) (b : BlockJob) (idx : plan625.jobs[j]?=some b) :
    ∀ s∈b.block.steps, PrimeHeightJob r625 b s := paid checked pe j low b idx
#print axioms original
end
end K1Next.Wide.Prices.AllPrices625
