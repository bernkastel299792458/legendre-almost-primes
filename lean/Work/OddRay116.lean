import ParityRay
import ParityPrice
import OddRayData
import LegendreP2.Proofs.H28.WheelBase468
import LegendreP2.Proofs.H28.WheelPeriod210_00
import LegendreP2.Proofs.H28.WheelPeriod30030_01
import LegendreP2.Proofs.H28.WheelSquare210B74
import LegendreP2.Proofs.H28.WheelSquare210B84
import LegendreP2.Proofs.H28.WheelSquare210B95
import LegendreP2.Proofs.H28.WheelSquare30030B1664
import LegendreP2.Proofs.H28.WheelSquare30030B1872
namespace K1Next
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail.Ray
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
namespace OddRay

private theorem s116_0L0 : PrimeHeightJob (wheelSubrow r 950 1253) b116 s116_0 :=
   wheelSquare_price _ _ _ 1253 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1253 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_0L1 : PrimeHeightJob (wheelSubrow r 1253 1366) b116 s116_0 :=
   wheelSquare_price _ _ _ 1366 (2*(LegendreP2.Interval.expPoint 32 (1253*(1/2-r.tau*s116_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1253 1366 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_0L2 : PrimeHeightJob (wheelSubrow r 1366 1376) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1376 (2*(LegendreP2.Interval.expPoint 32 (1366*(1/2-r.tau*s116_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1366 1376 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L3 : PrimeHeightJob (wheelSubrow r 1376 1397) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1397 (2*(LegendreP2.Interval.expPoint 32 (1376*(1/2-r.tau*s116_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1376 1397 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L4 : PrimeHeightJob (wheelSubrow r 1397 1434) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1434 (2*(LegendreP2.Interval.expPoint 32 (1397*(1/2-r.tau*s116_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1397 1434 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L5 : PrimeHeightJob (wheelSubrow r 1434 1478) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1478 (2*(LegendreP2.Interval.expPoint 32 (1434*(1/2-r.tau*s116_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1434 1478 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L6 : PrimeHeightJob (wheelSubrow r 1478 1527) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1527 (2*(LegendreP2.Interval.expPoint 32 (1478*(1/2-r.tau*s116_0.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1478 1527 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L7 : PrimeHeightJob (wheelSubrow r 1527 1581) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1581 (2*(LegendreP2.Interval.expPoint 32 (1527*(1/2-r.tau*s116_0.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1527 1581 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L8 : PrimeHeightJob (wheelSubrow r 1581 1642) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1642 (2*(LegendreP2.Interval.expPoint 32 (1581*(1/2-r.tau*s116_0.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1581 1642 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L9 : PrimeHeightJob (wheelSubrow r 1642 1726) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1726 (2*(LegendreP2.Interval.expPoint 32 (1642*(1/2-r.tau*s116_0.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1642 1726 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L10 : PrimeHeightJob (wheelSubrow r 1726 1813) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1813 (2*(LegendreP2.Interval.expPoint 32 (1726*(1/2-r.tau*s116_0.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1726 1813 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L11 : PrimeHeightJob (wheelSubrow r 1813 1909) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 1909 (2*(LegendreP2.Interval.expPoint 32 (1813*(1/2-r.tau*s116_0.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1813 1909 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L12 : PrimeHeightJob (wheelSubrow r 1909 2029) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 2029 (2*(LegendreP2.Interval.expPoint 32 (1909*(1/2-r.tau*s116_0.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1909 2029 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L13 : PrimeHeightJob (wheelSubrow r 2029 2166) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 2166 (2*(LegendreP2.Interval.expPoint 32 (2029*(1/2-r.tau*s116_0.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2029 2166 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L14 : PrimeHeightJob (wheelSubrow r 2166 2309) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 2309 (2*(LegendreP2.Interval.expPoint 32 (2166*(1/2-r.tau*s116_0.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2166 2309 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L15 : PrimeHeightJob (wheelSubrow r 2309 2470) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 2470 (2*(LegendreP2.Interval.expPoint 32 (2309*(1/2-r.tau*s116_0.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2309 2470 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L16 : PrimeHeightJob (wheelSubrow r 2470 2649) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 2649 (2*(LegendreP2.Interval.expPoint 32 (2470*(1/2-r.tau*s116_0.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2470 2649 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L17 : PrimeHeightJob (wheelSubrow r 2649 2840) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 2840 (2*(LegendreP2.Interval.expPoint 32 (2649*(1/2-r.tau*s116_0.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2649 2840 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L18 : PrimeHeightJob (wheelSubrow r 2840 3042) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 3042 (2*(LegendreP2.Interval.expPoint 32 (2840*(1/2-r.tau*s116_0.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2840 3042 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L19 : PrimeHeightJob (wheelSubrow r 3042 3254) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 3254 (2*(LegendreP2.Interval.expPoint 32 (3042*(1/2-r.tau*s116_0.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3042 3254 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L20 : PrimeHeightJob (wheelSubrow r 3254 3492) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 3492 (2*(LegendreP2.Interval.expPoint 32 (3254*(1/2-r.tau*s116_0.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3254 3492 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L21 : PrimeHeightJob (wheelSubrow r 3492 3743) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 3743 (2*(LegendreP2.Interval.expPoint 32 (3492*(1/2-r.tau*s116_0.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3492 3743 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0L22 : PrimeHeightJob (wheelSubrow r 3743 4000) b116 s116_0 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3743*(1/2-r.tau*s116_0.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3743 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_0Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_0 :=
  (wheelSubrow_join r 950 1813 4000 b116 s116_0 (wheelSubrow_join r 950 1434 1813 b116 s116_0 (wheelSubrow_join r 950 1366 1434 b116 s116_0 (wheelSubrow_join r 950 1253 1366 b116 s116_0 s116_0L0 s116_0L1) (wheelSubrow_join r 1366 1376 1434 b116 s116_0 s116_0L2 (wheelSubrow_join r 1376 1397 1434 b116 s116_0 s116_0L3 s116_0L4))) (wheelSubrow_join r 1434 1581 1813 b116 s116_0 (wheelSubrow_join r 1434 1478 1581 b116 s116_0 s116_0L5 (wheelSubrow_join r 1478 1527 1581 b116 s116_0 s116_0L6 s116_0L7)) (wheelSubrow_join r 1581 1642 1813 b116 s116_0 s116_0L8 (wheelSubrow_join r 1642 1726 1813 b116 s116_0 s116_0L9 s116_0L10)))) (wheelSubrow_join r 1813 2649 4000 b116 s116_0 (wheelSubrow_join r 1813 2166 2649 b116 s116_0 (wheelSubrow_join r 1813 1909 2166 b116 s116_0 s116_0L11 (wheelSubrow_join r 1909 2029 2166 b116 s116_0 s116_0L12 s116_0L13)) (wheelSubrow_join r 2166 2309 2649 b116 s116_0 s116_0L14 (wheelSubrow_join r 2309 2470 2649 b116 s116_0 s116_0L15 s116_0L16))) (wheelSubrow_join r 2649 3254 4000 b116 s116_0 (wheelSubrow_join r 2649 2840 3254 b116 s116_0 s116_0L17 (wheelSubrow_join r 2840 3042 3254 b116 s116_0 s116_0L18 s116_0L19)) (wheelSubrow_join r 3254 3492 4000 b116 s116_0 s116_0L20 (wheelSubrow_join r 3492 3743 4000 b116 s116_0 s116_0L21 s116_0L22)))))
private theorem s116_0Paid : PrimeHeightJob r b116 s116_0 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_0Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_0 4000 (14239/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_1L0 : PrimeHeightJob (wheelSubrow r 950 1253) b116 s116_1 :=
   wheelSquare_price _ _ _ 1253 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1253 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_1L1 : PrimeHeightJob (wheelSubrow r 1253 1388) b116 s116_1 :=
   wheelSquare_price _ _ _ 1388 (2*(LegendreP2.Interval.expPoint 32 (1253*(1/2-r.tau*s116_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1253 1388 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_1L2 : PrimeHeightJob (wheelSubrow r 1388 1404) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1404 (2*(LegendreP2.Interval.expPoint 32 (1388*(1/2-r.tau*s116_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1388 1404 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L3 : PrimeHeightJob (wheelSubrow r 1404 1436) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1436 (2*(LegendreP2.Interval.expPoint 32 (1404*(1/2-r.tau*s116_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1404 1436 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L4 : PrimeHeightJob (wheelSubrow r 1436 1483) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1483 (2*(LegendreP2.Interval.expPoint 32 (1436*(1/2-r.tau*s116_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1436 1483 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L5 : PrimeHeightJob (wheelSubrow r 1483 1525) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1525 (2*(LegendreP2.Interval.expPoint 32 (1483*(1/2-r.tau*s116_1.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1483 1525 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L6 : PrimeHeightJob (wheelSubrow r 1525 1586) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1586 (2*(LegendreP2.Interval.expPoint 32 (1525*(1/2-r.tau*s116_1.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1525 1586 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L7 : PrimeHeightJob (wheelSubrow r 1586 1644) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1644 (2*(LegendreP2.Interval.expPoint 32 (1586*(1/2-r.tau*s116_1.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1586 1644 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L8 : PrimeHeightJob (wheelSubrow r 1644 1712) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1712 (2*(LegendreP2.Interval.expPoint 32 (1644*(1/2-r.tau*s116_1.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1644 1712 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L9 : PrimeHeightJob (wheelSubrow r 1712 1815) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1815 (2*(LegendreP2.Interval.expPoint 32 (1712*(1/2-r.tau*s116_1.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1712 1815 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L10 : PrimeHeightJob (wheelSubrow r 1815 1922) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 1922 (2*(LegendreP2.Interval.expPoint 32 (1815*(1/2-r.tau*s116_1.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1815 1922 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L11 : PrimeHeightJob (wheelSubrow r 1922 2038) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 2038 (2*(LegendreP2.Interval.expPoint 32 (1922*(1/2-r.tau*s116_1.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1922 2038 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L12 : PrimeHeightJob (wheelSubrow r 2038 2179) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 2179 (2*(LegendreP2.Interval.expPoint 32 (2038*(1/2-r.tau*s116_1.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2038 2179 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L13 : PrimeHeightJob (wheelSubrow r 2179 2324) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 2324 (2*(LegendreP2.Interval.expPoint 32 (2179*(1/2-r.tau*s116_1.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2179 2324 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L14 : PrimeHeightJob (wheelSubrow r 2324 2495) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 2495 (2*(LegendreP2.Interval.expPoint 32 (2324*(1/2-r.tau*s116_1.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2324 2495 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L15 : PrimeHeightJob (wheelSubrow r 2495 2682) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 2682 (2*(LegendreP2.Interval.expPoint 32 (2495*(1/2-r.tau*s116_1.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2495 2682 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L16 : PrimeHeightJob (wheelSubrow r 2682 2883) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 2883 (2*(LegendreP2.Interval.expPoint 32 (2682*(1/2-r.tau*s116_1.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2682 2883 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L17 : PrimeHeightJob (wheelSubrow r 2883 3094) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 3094 (2*(LegendreP2.Interval.expPoint 32 (2883*(1/2-r.tau*s116_1.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2883 3094 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L18 : PrimeHeightJob (wheelSubrow r 3094 3322) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 3322 (2*(LegendreP2.Interval.expPoint 32 (3094*(1/2-r.tau*s116_1.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3094 3322 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L19 : PrimeHeightJob (wheelSubrow r 3322 3569) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 3569 (2*(LegendreP2.Interval.expPoint 32 (3322*(1/2-r.tau*s116_1.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3322 3569 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L20 : PrimeHeightJob (wheelSubrow r 3569 3839) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 3839 (2*(LegendreP2.Interval.expPoint 32 (3569*(1/2-r.tau*s116_1.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3569 3839 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1L21 : PrimeHeightJob (wheelSubrow r 3839 4000) b116 s116_1 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3839*(1/2-r.tau*s116_1.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3839 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_1Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_1 :=
  (wheelSubrow_join r 950 1922 4000 b116 s116_1 (wheelSubrow_join r 950 1483 1922 b116 s116_1 (wheelSubrow_join r 950 1388 1483 b116 s116_1 (wheelSubrow_join r 950 1253 1388 b116 s116_1 s116_1L0 s116_1L1) (wheelSubrow_join r 1388 1404 1483 b116 s116_1 s116_1L2 (wheelSubrow_join r 1404 1436 1483 b116 s116_1 s116_1L3 s116_1L4))) (wheelSubrow_join r 1483 1644 1922 b116 s116_1 (wheelSubrow_join r 1483 1525 1644 b116 s116_1 s116_1L5 (wheelSubrow_join r 1525 1586 1644 b116 s116_1 s116_1L6 s116_1L7)) (wheelSubrow_join r 1644 1712 1922 b116 s116_1 s116_1L8 (wheelSubrow_join r 1712 1815 1922 b116 s116_1 s116_1L9 s116_1L10)))) (wheelSubrow_join r 1922 2682 4000 b116 s116_1 (wheelSubrow_join r 1922 2179 2682 b116 s116_1 (wheelSubrow_join r 1922 2038 2179 b116 s116_1 s116_1L11 s116_1L12) (wheelSubrow_join r 2179 2324 2682 b116 s116_1 s116_1L13 (wheelSubrow_join r 2324 2495 2682 b116 s116_1 s116_1L14 s116_1L15))) (wheelSubrow_join r 2682 3322 4000 b116 s116_1 (wheelSubrow_join r 2682 2883 3322 b116 s116_1 s116_1L16 (wheelSubrow_join r 2883 3094 3322 b116 s116_1 s116_1L17 s116_1L18)) (wheelSubrow_join r 3322 3569 4000 b116 s116_1 s116_1L19 (wheelSubrow_join r 3569 3839 4000 b116 s116_1 s116_1L20 s116_1L21)))))
private theorem s116_1Paid : PrimeHeightJob r b116 s116_1 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_1Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_1 4000 (14031/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_2L0 : PrimeHeightJob (wheelSubrow r 950 1242) b116 s116_2 :=
   wheelSquare_price _ _ _ 1242 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1242 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_2L1 : PrimeHeightJob (wheelSubrow r 1242 1404) b116 s116_2 :=
   wheelSquare_price _ _ _ 1404 (2*(LegendreP2.Interval.expPoint 32 (1242*(1/2-r.tau*s116_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1242 1404 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_2L2 : PrimeHeightJob (wheelSubrow r 1404 1412) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1412 (2*(LegendreP2.Interval.expPoint 32 (1404*(1/2-r.tau*s116_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1404 1412 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L3 : PrimeHeightJob (wheelSubrow r 1412 1430) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1430 (2*(LegendreP2.Interval.expPoint 32 (1412*(1/2-r.tau*s116_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1412 1430 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L4 : PrimeHeightJob (wheelSubrow r 1430 1464) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1464 (2*(LegendreP2.Interval.expPoint 32 (1430*(1/2-r.tau*s116_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1430 1464 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L5 : PrimeHeightJob (wheelSubrow r 1464 1510) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1510 (2*(LegendreP2.Interval.expPoint 32 (1464*(1/2-r.tau*s116_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1464 1510 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L6 : PrimeHeightJob (wheelSubrow r 1510 1554) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1554 (2*(LegendreP2.Interval.expPoint 32 (1510*(1/2-r.tau*s116_2.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1510 1554 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L7 : PrimeHeightJob (wheelSubrow r 1554 1613) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1613 (2*(LegendreP2.Interval.expPoint 32 (1554*(1/2-r.tau*s116_2.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1554 1613 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L8 : PrimeHeightJob (wheelSubrow r 1613 1671) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1671 (2*(LegendreP2.Interval.expPoint 32 (1613*(1/2-r.tau*s116_2.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1613 1671 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L9 : PrimeHeightJob (wheelSubrow r 1671 1740) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1740 (2*(LegendreP2.Interval.expPoint 32 (1671*(1/2-r.tau*s116_2.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1671 1740 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L10 : PrimeHeightJob (wheelSubrow r 1740 1840) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1840 (2*(LegendreP2.Interval.expPoint 32 (1740*(1/2-r.tau*s116_2.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1740 1840 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L11 : PrimeHeightJob (wheelSubrow r 1840 1944) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 1944 (2*(LegendreP2.Interval.expPoint 32 (1840*(1/2-r.tau*s116_2.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1840 1944 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L12 : PrimeHeightJob (wheelSubrow r 1944 2051) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 2051 (2*(LegendreP2.Interval.expPoint 32 (1944*(1/2-r.tau*s116_2.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1944 2051 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L13 : PrimeHeightJob (wheelSubrow r 2051 2181) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 2181 (2*(LegendreP2.Interval.expPoint 32 (2051*(1/2-r.tau*s116_2.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2051 2181 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L14 : PrimeHeightJob (wheelSubrow r 2181 2329) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 2329 (2*(LegendreP2.Interval.expPoint 32 (2181*(1/2-r.tau*s116_2.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2181 2329 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L15 : PrimeHeightJob (wheelSubrow r 2329 2490) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 2490 (2*(LegendreP2.Interval.expPoint 32 (2329*(1/2-r.tau*s116_2.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2329 2490 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L16 : PrimeHeightJob (wheelSubrow r 2490 2654) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 2654 (2*(LegendreP2.Interval.expPoint 32 (2490*(1/2-r.tau*s116_2.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2490 2654 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L17 : PrimeHeightJob (wheelSubrow r 2654 2841) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 2841 (2*(LegendreP2.Interval.expPoint 32 (2654*(1/2-r.tau*s116_2.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2654 2841 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L18 : PrimeHeightJob (wheelSubrow r 2841 3040) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 3040 (2*(LegendreP2.Interval.expPoint 32 (2841*(1/2-r.tau*s116_2.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2841 3040 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L19 : PrimeHeightJob (wheelSubrow r 3040 3253) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 3253 (2*(LegendreP2.Interval.expPoint 32 (3040*(1/2-r.tau*s116_2.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3040 3253 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L20 : PrimeHeightJob (wheelSubrow r 3253 3492) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 3492 (2*(LegendreP2.Interval.expPoint 32 (3253*(1/2-r.tau*s116_2.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3253 3492 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L21 : PrimeHeightJob (wheelSubrow r 3492 3739) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 3739 (2*(LegendreP2.Interval.expPoint 32 (3492*(1/2-r.tau*s116_2.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3492 3739 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2L22 : PrimeHeightJob (wheelSubrow r 3739 4000) b116 s116_2 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3739*(1/2-r.tau*s116_2.hi))).lo) 40 (Parity.pointCoef 40) (Parity.dyadicMoment 40 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3739 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_2Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_2 :=
  (wheelSubrow_join r 950 1840 4000 b116 s116_2 (wheelSubrow_join r 950 1464 1840 b116 s116_2 (wheelSubrow_join r 950 1404 1464 b116 s116_2 (wheelSubrow_join r 950 1242 1404 b116 s116_2 s116_2L0 s116_2L1) (wheelSubrow_join r 1404 1412 1464 b116 s116_2 s116_2L2 (wheelSubrow_join r 1412 1430 1464 b116 s116_2 s116_2L3 s116_2L4))) (wheelSubrow_join r 1464 1613 1840 b116 s116_2 (wheelSubrow_join r 1464 1510 1613 b116 s116_2 s116_2L5 (wheelSubrow_join r 1510 1554 1613 b116 s116_2 s116_2L6 s116_2L7)) (wheelSubrow_join r 1613 1671 1840 b116 s116_2 s116_2L8 (wheelSubrow_join r 1671 1740 1840 b116 s116_2 s116_2L9 s116_2L10)))) (wheelSubrow_join r 1840 2654 4000 b116 s116_2 (wheelSubrow_join r 1840 2181 2654 b116 s116_2 (wheelSubrow_join r 1840 1944 2181 b116 s116_2 s116_2L11 (wheelSubrow_join r 1944 2051 2181 b116 s116_2 s116_2L12 s116_2L13)) (wheelSubrow_join r 2181 2329 2654 b116 s116_2 s116_2L14 (wheelSubrow_join r 2329 2490 2654 b116 s116_2 s116_2L15 s116_2L16))) (wheelSubrow_join r 2654 3253 4000 b116 s116_2 (wheelSubrow_join r 2654 2841 3253 b116 s116_2 s116_2L17 (wheelSubrow_join r 2841 3040 3253 b116 s116_2 s116_2L18 s116_2L19)) (wheelSubrow_join r 3253 3492 4000 b116 s116_2 s116_2L20 (wheelSubrow_join r 3492 3739 4000 b116 s116_2 s116_2L21 s116_2L22)))))
private theorem s116_2Paid : PrimeHeightJob r b116 s116_2 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_2Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_2 4000 (6911/500000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_3L0 : PrimeHeightJob (wheelSubrow r 950 1233) b116 s116_3 :=
   wheelSquare_price _ _ _ 1233 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1233 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_3L1 : PrimeHeightJob (wheelSubrow r 1233 1427) b116 s116_3 :=
   wheelSquare_price _ _ _ 1427 (2*(LegendreP2.Interval.expPoint 32 (1233*(1/2-r.tau*s116_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1233 1427 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_3L2 : PrimeHeightJob (wheelSubrow r 1427 1442) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1442 (2*(LegendreP2.Interval.expPoint 32 (1427*(1/2-r.tau*s116_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1427 1442 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L3 : PrimeHeightJob (wheelSubrow r 1442 1473) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1473 (2*(LegendreP2.Interval.expPoint 32 (1442*(1/2-r.tau*s116_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1442 1473 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L4 : PrimeHeightJob (wheelSubrow r 1473 1521) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1521 (2*(LegendreP2.Interval.expPoint 32 (1473*(1/2-r.tau*s116_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1473 1521 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L5 : PrimeHeightJob (wheelSubrow r 1521 1565) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1565 (2*(LegendreP2.Interval.expPoint 32 (1521*(1/2-r.tau*s116_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1521 1565 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L6 : PrimeHeightJob (wheelSubrow r 1565 1628) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1628 (2*(LegendreP2.Interval.expPoint 32 (1565*(1/2-r.tau*s116_3.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1565 1628 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L7 : PrimeHeightJob (wheelSubrow r 1628 1686) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1686 (2*(LegendreP2.Interval.expPoint 32 (1628*(1/2-r.tau*s116_3.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1628 1686 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L8 : PrimeHeightJob (wheelSubrow r 1686 1754) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1754 (2*(LegendreP2.Interval.expPoint 32 (1686*(1/2-r.tau*s116_3.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1686 1754 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L9 : PrimeHeightJob (wheelSubrow r 1754 1861) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1861 (2*(LegendreP2.Interval.expPoint 32 (1754*(1/2-r.tau*s116_3.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1754 1861 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L10 : PrimeHeightJob (wheelSubrow r 1861 1973) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 1973 (2*(LegendreP2.Interval.expPoint 32 (1861*(1/2-r.tau*s116_3.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1861 1973 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L11 : PrimeHeightJob (wheelSubrow r 1973 2087) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 2087 (2*(LegendreP2.Interval.expPoint 32 (1973*(1/2-r.tau*s116_3.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1973 2087 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L12 : PrimeHeightJob (wheelSubrow r 2087 2228) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 2228 (2*(LegendreP2.Interval.expPoint 32 (2087*(1/2-r.tau*s116_3.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2087 2228 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L13 : PrimeHeightJob (wheelSubrow r 2228 2382) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 2382 (2*(LegendreP2.Interval.expPoint 32 (2228*(1/2-r.tau*s116_3.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2228 2382 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L14 : PrimeHeightJob (wheelSubrow r 2382 2558) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 2558 (2*(LegendreP2.Interval.expPoint 32 (2382*(1/2-r.tau*s116_3.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2382 2558 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L15 : PrimeHeightJob (wheelSubrow r 2558 2750) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 2750 (2*(LegendreP2.Interval.expPoint 32 (2558*(1/2-r.tau*s116_3.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2558 2750 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L16 : PrimeHeightJob (wheelSubrow r 2750 2957) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 2957 (2*(LegendreP2.Interval.expPoint 32 (2750*(1/2-r.tau*s116_3.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2750 2957 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L17 : PrimeHeightJob (wheelSubrow r 2957 3178) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 3178 (2*(LegendreP2.Interval.expPoint 32 (2957*(1/2-r.tau*s116_3.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2957 3178 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L18 : PrimeHeightJob (wheelSubrow r 3178 3410) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 3410 (2*(LegendreP2.Interval.expPoint 32 (3178*(1/2-r.tau*s116_3.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3178 3410 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L19 : PrimeHeightJob (wheelSubrow r 3410 3668) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 3668 (2*(LegendreP2.Interval.expPoint 32 (3410*(1/2-r.tau*s116_3.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3410 3668 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L20 : PrimeHeightJob (wheelSubrow r 3668 3947) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 3947 (2*(LegendreP2.Interval.expPoint 32 (3668*(1/2-r.tau*s116_3.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3668 3947 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3L21 : PrimeHeightJob (wheelSubrow r 3947 4000) b116 s116_3 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3947*(1/2-r.tau*s116_3.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3947 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_3Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_3 :=
  (wheelSubrow_join r 950 1973 4000 b116 s116_3 (wheelSubrow_join r 950 1521 1973 b116 s116_3 (wheelSubrow_join r 950 1427 1521 b116 s116_3 (wheelSubrow_join r 950 1233 1427 b116 s116_3 s116_3L0 s116_3L1) (wheelSubrow_join r 1427 1442 1521 b116 s116_3 s116_3L2 (wheelSubrow_join r 1442 1473 1521 b116 s116_3 s116_3L3 s116_3L4))) (wheelSubrow_join r 1521 1686 1973 b116 s116_3 (wheelSubrow_join r 1521 1565 1686 b116 s116_3 s116_3L5 (wheelSubrow_join r 1565 1628 1686 b116 s116_3 s116_3L6 s116_3L7)) (wheelSubrow_join r 1686 1754 1973 b116 s116_3 s116_3L8 (wheelSubrow_join r 1754 1861 1973 b116 s116_3 s116_3L9 s116_3L10)))) (wheelSubrow_join r 1973 2750 4000 b116 s116_3 (wheelSubrow_join r 1973 2228 2750 b116 s116_3 (wheelSubrow_join r 1973 2087 2228 b116 s116_3 s116_3L11 s116_3L12) (wheelSubrow_join r 2228 2382 2750 b116 s116_3 s116_3L13 (wheelSubrow_join r 2382 2558 2750 b116 s116_3 s116_3L14 s116_3L15))) (wheelSubrow_join r 2750 3410 4000 b116 s116_3 (wheelSubrow_join r 2750 2957 3410 b116 s116_3 s116_3L16 (wheelSubrow_join r 2957 3178 3410 b116 s116_3 s116_3L17 s116_3L18)) (wheelSubrow_join r 3410 3668 4000 b116 s116_3 s116_3L19 (wheelSubrow_join r 3668 3947 4000 b116 s116_3 s116_3L20 s116_3L21)))))
private theorem s116_3Paid : PrimeHeightJob r b116 s116_3 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_3Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_3 4000 (6807/500000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_4L0 : PrimeHeightJob (wheelSubrow r 950 1211) b116 s116_4 :=
   wheelSquare_price _ _ _ 1211 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1211 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_4L1 : PrimeHeightJob (wheelSubrow r 1211 1441) b116 s116_4 :=
   wheelSquare_price _ _ _ 1441 (2*(LegendreP2.Interval.expPoint 32 (1211*(1/2-r.tau*s116_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1211 1441 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_4L2 : PrimeHeightJob (wheelSubrow r 1441 1448) b116 s116_4 :=
   wheelSquare_price _ _ _ 1448 (2*(LegendreP2.Interval.expPoint 32 (1441*(1/2-r.tau*s116_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1441 1448 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_4L3 : PrimeHeightJob (wheelSubrow r 1448 1459) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1459 (2*(LegendreP2.Interval.expPoint 32 (1448*(1/2-r.tau*s116_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1448 1459 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L4 : PrimeHeightJob (wheelSubrow r 1459 1482) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1482 (2*(LegendreP2.Interval.expPoint 32 (1459*(1/2-r.tau*s116_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1459 1482 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L5 : PrimeHeightJob (wheelSubrow r 1482 1522) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1522 (2*(LegendreP2.Interval.expPoint 32 (1482*(1/2-r.tau*s116_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1482 1522 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L6 : PrimeHeightJob (wheelSubrow r 1522 1568) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1568 (2*(LegendreP2.Interval.expPoint 32 (1522*(1/2-r.tau*s116_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1522 1568 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L7 : PrimeHeightJob (wheelSubrow r 1568 1621) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1621 (2*(LegendreP2.Interval.expPoint 32 (1568*(1/2-r.tau*s116_4.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1568 1621 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L8 : PrimeHeightJob (wheelSubrow r 1621 1677) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1677 (2*(LegendreP2.Interval.expPoint 32 (1621*(1/2-r.tau*s116_4.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1621 1677 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L9 : PrimeHeightJob (wheelSubrow r 1677 1742) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1742 (2*(LegendreP2.Interval.expPoint 32 (1677*(1/2-r.tau*s116_4.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1677 1742 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L10 : PrimeHeightJob (wheelSubrow r 1742 1833) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1833 (2*(LegendreP2.Interval.expPoint 32 (1742*(1/2-r.tau*s116_4.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1742 1833 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L11 : PrimeHeightJob (wheelSubrow r 1833 1929) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 1929 (2*(LegendreP2.Interval.expPoint 32 (1833*(1/2-r.tau*s116_4.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1833 1929 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L12 : PrimeHeightJob (wheelSubrow r 1929 2036) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 2036 (2*(LegendreP2.Interval.expPoint 32 (1929*(1/2-r.tau*s116_4.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1929 2036 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L13 : PrimeHeightJob (wheelSubrow r 2036 2170) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 2170 (2*(LegendreP2.Interval.expPoint 32 (2036*(1/2-r.tau*s116_4.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2036 2170 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L14 : PrimeHeightJob (wheelSubrow r 2170 2313) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 2313 (2*(LegendreP2.Interval.expPoint 32 (2170*(1/2-r.tau*s116_4.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2170 2313 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L15 : PrimeHeightJob (wheelSubrow r 2313 2475) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 2475 (2*(LegendreP2.Interval.expPoint 32 (2313*(1/2-r.tau*s116_4.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2313 2475 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L16 : PrimeHeightJob (wheelSubrow r 2475 2636) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 2636 (2*(LegendreP2.Interval.expPoint 32 (2475*(1/2-r.tau*s116_4.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2475 2636 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L17 : PrimeHeightJob (wheelSubrow r 2636 2822) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 2822 (2*(LegendreP2.Interval.expPoint 32 (2636*(1/2-r.tau*s116_4.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2636 2822 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L18 : PrimeHeightJob (wheelSubrow r 2822 3021) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 3021 (2*(LegendreP2.Interval.expPoint 32 (2822*(1/2-r.tau*s116_4.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2822 3021 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L19 : PrimeHeightJob (wheelSubrow r 3021 3231) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 3231 (2*(LegendreP2.Interval.expPoint 32 (3021*(1/2-r.tau*s116_4.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3021 3231 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L20 : PrimeHeightJob (wheelSubrow r 3231 3461) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 3461 (2*(LegendreP2.Interval.expPoint 32 (3231*(1/2-r.tau*s116_4.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3231 3461 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L21 : PrimeHeightJob (wheelSubrow r 3461 3712) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 3712 (2*(LegendreP2.Interval.expPoint 32 (3461*(1/2-r.tau*s116_4.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3461 3712 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L22 : PrimeHeightJob (wheelSubrow r 3712 3983) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 3983 (2*(LegendreP2.Interval.expPoint 32 (3712*(1/2-r.tau*s116_4.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3712 3983 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4L23 : PrimeHeightJob (wheelSubrow r 3983 4000) b116 s116_4 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3983*(1/2-r.tau*s116_4.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3983 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_4Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_4 :=
  (wheelSubrow_join r 950 1929 4000 b116 s116_4 (wheelSubrow_join r 950 1522 1929 b116 s116_4 (wheelSubrow_join r 950 1448 1522 b116 s116_4 (wheelSubrow_join r 950 1211 1448 b116 s116_4 s116_4L0 (wheelSubrow_join r 1211 1441 1448 b116 s116_4 s116_4L1 s116_4L2)) (wheelSubrow_join r 1448 1459 1522 b116 s116_4 s116_4L3 (wheelSubrow_join r 1459 1482 1522 b116 s116_4 s116_4L4 s116_4L5))) (wheelSubrow_join r 1522 1677 1929 b116 s116_4 (wheelSubrow_join r 1522 1568 1677 b116 s116_4 s116_4L6 (wheelSubrow_join r 1568 1621 1677 b116 s116_4 s116_4L7 s116_4L8)) (wheelSubrow_join r 1677 1742 1929 b116 s116_4 s116_4L9 (wheelSubrow_join r 1742 1833 1929 b116 s116_4 s116_4L10 s116_4L11)))) (wheelSubrow_join r 1929 2822 4000 b116 s116_4 (wheelSubrow_join r 1929 2313 2822 b116 s116_4 (wheelSubrow_join r 1929 2036 2313 b116 s116_4 s116_4L12 (wheelSubrow_join r 2036 2170 2313 b116 s116_4 s116_4L13 s116_4L14)) (wheelSubrow_join r 2313 2475 2822 b116 s116_4 s116_4L15 (wheelSubrow_join r 2475 2636 2822 b116 s116_4 s116_4L16 s116_4L17))) (wheelSubrow_join r 2822 3461 4000 b116 s116_4 (wheelSubrow_join r 2822 3021 3461 b116 s116_4 s116_4L18 (wheelSubrow_join r 3021 3231 3461 b116 s116_4 s116_4L19 s116_4L20)) (wheelSubrow_join r 3461 3712 4000 b116 s116_4 s116_4L21 (wheelSubrow_join r 3712 3983 4000 b116 s116_4 s116_4L22 s116_4L23)))))
private theorem s116_4Paid : PrimeHeightJob r b116 s116_4 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_4Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_4 4000 (6703/500000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_5L0 : PrimeHeightJob (wheelSubrow r 950 1187) b116 s116_5 :=
   wheelSquare_price _ _ _ 1187 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1187 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_5L1 : PrimeHeightJob (wheelSubrow r 1187 1458) b116 s116_5 :=
   wheelSquare_price _ _ _ 1458 (2*(LegendreP2.Interval.expPoint 32 (1187*(1/2-r.tau*s116_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1187 1458 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_5L2 : PrimeHeightJob (wheelSubrow r 1458 1471) b116 s116_5 :=
   wheelSquare_price _ _ _ 1471 (2*(LegendreP2.Interval.expPoint 32 (1458*(1/2-r.tau*s116_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1458 1471 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_5L3 : PrimeHeightJob (wheelSubrow r 1471 1484) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1484 (2*(LegendreP2.Interval.expPoint 32 (1471*(1/2-r.tau*s116_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1471 1484 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L4 : PrimeHeightJob (wheelSubrow r 1484 1511) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1511 (2*(LegendreP2.Interval.expPoint 32 (1484*(1/2-r.tau*s116_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1484 1511 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L5 : PrimeHeightJob (wheelSubrow r 1511 1555) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1555 (2*(LegendreP2.Interval.expPoint 32 (1511*(1/2-r.tau*s116_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1511 1555 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L6 : PrimeHeightJob (wheelSubrow r 1555 1601) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1601 (2*(LegendreP2.Interval.expPoint 32 (1555*(1/2-r.tau*s116_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1555 1601 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L7 : PrimeHeightJob (wheelSubrow r 1601 1659) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1659 (2*(LegendreP2.Interval.expPoint 32 (1601*(1/2-r.tau*s116_5.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1601 1659 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L8 : PrimeHeightJob (wheelSubrow r 1659 1713) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1713 (2*(LegendreP2.Interval.expPoint 32 (1659*(1/2-r.tau*s116_5.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1659 1713 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L9 : PrimeHeightJob (wheelSubrow r 1713 1781) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1781 (2*(LegendreP2.Interval.expPoint 32 (1713*(1/2-r.tau*s116_5.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1713 1781 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L10 : PrimeHeightJob (wheelSubrow r 1781 1881) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1881 (2*(LegendreP2.Interval.expPoint 32 (1781*(1/2-r.tau*s116_5.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1781 1881 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L11 : PrimeHeightJob (wheelSubrow r 1881 1990) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 1990 (2*(LegendreP2.Interval.expPoint 32 (1881*(1/2-r.tau*s116_5.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1881 1990 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L12 : PrimeHeightJob (wheelSubrow r 1990 2111) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 2111 (2*(LegendreP2.Interval.expPoint 32 (1990*(1/2-r.tau*s116_5.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1990 2111 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L13 : PrimeHeightJob (wheelSubrow r 2111 2249) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 2249 (2*(LegendreP2.Interval.expPoint 32 (2111*(1/2-r.tau*s116_5.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2111 2249 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L14 : PrimeHeightJob (wheelSubrow r 2249 2399) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 2399 (2*(LegendreP2.Interval.expPoint 32 (2249*(1/2-r.tau*s116_5.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2249 2399 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L15 : PrimeHeightJob (wheelSubrow r 2399 2564) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 2564 (2*(LegendreP2.Interval.expPoint 32 (2399*(1/2-r.tau*s116_5.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2399 2564 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L16 : PrimeHeightJob (wheelSubrow r 2564 2747) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 2747 (2*(LegendreP2.Interval.expPoint 32 (2564*(1/2-r.tau*s116_5.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2564 2747 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L17 : PrimeHeightJob (wheelSubrow r 2747 2948) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 2948 (2*(LegendreP2.Interval.expPoint 32 (2747*(1/2-r.tau*s116_5.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2747 2948 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L18 : PrimeHeightJob (wheelSubrow r 2948 3163) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 3163 (2*(LegendreP2.Interval.expPoint 32 (2948*(1/2-r.tau*s116_5.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2948 3163 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L19 : PrimeHeightJob (wheelSubrow r 3163 3384) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 3384 (2*(LegendreP2.Interval.expPoint 32 (3163*(1/2-r.tau*s116_5.hi))).lo) 32 (Parity.pointCoef 32) (Parity.dyadicMoment 32 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3163 3384 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L20 : PrimeHeightJob (wheelSubrow r 3384 3631) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 3631 (2*(LegendreP2.Interval.expPoint 32 (3384*(1/2-r.tau*s116_5.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3384 3631 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L21 : PrimeHeightJob (wheelSubrow r 3631 3888) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 3888 (2*(LegendreP2.Interval.expPoint 32 (3631*(1/2-r.tau*s116_5.hi))).lo) 37 (Parity.pointCoef 37) (Parity.dyadicMoment 37 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3631 3888 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5L22 : PrimeHeightJob (wheelSubrow r 3888 4000) b116 s116_5 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3888*(1/2-r.tau*s116_5.hi))).lo) 40 (Parity.pointCoef 40) (Parity.dyadicMoment 40 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3888 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_5Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_5 :=
  (wheelSubrow_join r 950 1881 4000 b116 s116_5 (wheelSubrow_join r 950 1511 1881 b116 s116_5 (wheelSubrow_join r 950 1458 1511 b116 s116_5 (wheelSubrow_join r 950 1187 1458 b116 s116_5 s116_5L0 s116_5L1) (wheelSubrow_join r 1458 1471 1511 b116 s116_5 s116_5L2 (wheelSubrow_join r 1471 1484 1511 b116 s116_5 s116_5L3 s116_5L4))) (wheelSubrow_join r 1511 1659 1881 b116 s116_5 (wheelSubrow_join r 1511 1555 1659 b116 s116_5 s116_5L5 (wheelSubrow_join r 1555 1601 1659 b116 s116_5 s116_5L6 s116_5L7)) (wheelSubrow_join r 1659 1713 1881 b116 s116_5 s116_5L8 (wheelSubrow_join r 1713 1781 1881 b116 s116_5 s116_5L9 s116_5L10)))) (wheelSubrow_join r 1881 2747 4000 b116 s116_5 (wheelSubrow_join r 1881 2249 2747 b116 s116_5 (wheelSubrow_join r 1881 1990 2249 b116 s116_5 s116_5L11 (wheelSubrow_join r 1990 2111 2249 b116 s116_5 s116_5L12 s116_5L13)) (wheelSubrow_join r 2249 2399 2747 b116 s116_5 s116_5L14 (wheelSubrow_join r 2399 2564 2747 b116 s116_5 s116_5L15 s116_5L16))) (wheelSubrow_join r 2747 3384 4000 b116 s116_5 (wheelSubrow_join r 2747 2948 3384 b116 s116_5 s116_5L17 (wheelSubrow_join r 2948 3163 3384 b116 s116_5 s116_5L18 s116_5L19)) (wheelSubrow_join r 3384 3631 4000 b116 s116_5 s116_5L20 (wheelSubrow_join r 3631 3888 4000 b116 s116_5 s116_5L21 s116_5L22)))))
private theorem s116_5Paid : PrimeHeightJob r b116 s116_5 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_5Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_5 4000 (13197/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_6L0 : PrimeHeightJob (wheelSubrow r 950 1157) b116 s116_6 :=
   wheelSquare_price _ _ _ 1157 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1157 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_6L1 : PrimeHeightJob (wheelSubrow r 1157 1469) b116 s116_6 :=
   wheelSquare_price _ _ _ 1469 (2*(LegendreP2.Interval.expPoint 32 (1157*(1/2-r.tau*s116_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1157 1469 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_6L2 : PrimeHeightJob (wheelSubrow r 1469 1494) b116 s116_6 :=
   wheelSquare_price _ _ _ 1494 (2*(LegendreP2.Interval.expPoint 32 (1469*(1/2-r.tau*s116_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1469 1494 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_6L3 : PrimeHeightJob (wheelSubrow r 1494 1510) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1510 (2*(LegendreP2.Interval.expPoint 32 (1494*(1/2-r.tau*s116_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1494 1510 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L4 : PrimeHeightJob (wheelSubrow r 1510 1542) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1542 (2*(LegendreP2.Interval.expPoint 32 (1510*(1/2-r.tau*s116_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1510 1542 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L5 : PrimeHeightJob (wheelSubrow r 1542 1591) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1591 (2*(LegendreP2.Interval.expPoint 32 (1542*(1/2-r.tau*s116_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1542 1591 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L6 : PrimeHeightJob (wheelSubrow r 1591 1635) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1635 (2*(LegendreP2.Interval.expPoint 32 (1591*(1/2-r.tau*s116_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1591 1635 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L7 : PrimeHeightJob (wheelSubrow r 1635 1698) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1698 (2*(LegendreP2.Interval.expPoint 32 (1635*(1/2-r.tau*s116_6.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1635 1698 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L8 : PrimeHeightJob (wheelSubrow r 1698 1753) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1753 (2*(LegendreP2.Interval.expPoint 32 (1698*(1/2-r.tau*s116_6.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1698 1753 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L9 : PrimeHeightJob (wheelSubrow r 1753 1823) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1823 (2*(LegendreP2.Interval.expPoint 32 (1753*(1/2-r.tau*s116_6.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1753 1823 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L10 : PrimeHeightJob (wheelSubrow r 1823 1931) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 1931 (2*(LegendreP2.Interval.expPoint 32 (1823*(1/2-r.tau*s116_6.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1823 1931 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L11 : PrimeHeightJob (wheelSubrow r 1931 2047) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 2047 (2*(LegendreP2.Interval.expPoint 32 (1931*(1/2-r.tau*s116_6.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1931 2047 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L12 : PrimeHeightJob (wheelSubrow r 2047 2169) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 2169 (2*(LegendreP2.Interval.expPoint 32 (2047*(1/2-r.tau*s116_6.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2047 2169 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L13 : PrimeHeightJob (wheelSubrow r 2169 2304) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 2304 (2*(LegendreP2.Interval.expPoint 32 (2169*(1/2-r.tau*s116_6.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2169 2304 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L14 : PrimeHeightJob (wheelSubrow r 2304 2464) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 2464 (2*(LegendreP2.Interval.expPoint 32 (2304*(1/2-r.tau*s116_6.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2304 2464 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L15 : PrimeHeightJob (wheelSubrow r 2464 2633) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 2633 (2*(LegendreP2.Interval.expPoint 32 (2464*(1/2-r.tau*s116_6.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2464 2633 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L16 : PrimeHeightJob (wheelSubrow r 2633 2815) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 2815 (2*(LegendreP2.Interval.expPoint 32 (2633*(1/2-r.tau*s116_6.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2633 2815 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L17 : PrimeHeightJob (wheelSubrow r 2815 3018) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 3018 (2*(LegendreP2.Interval.expPoint 32 (2815*(1/2-r.tau*s116_6.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2815 3018 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L18 : PrimeHeightJob (wheelSubrow r 3018 3232) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 3232 (2*(LegendreP2.Interval.expPoint 32 (3018*(1/2-r.tau*s116_6.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3018 3232 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L19 : PrimeHeightJob (wheelSubrow r 3232 3466) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 3466 (2*(LegendreP2.Interval.expPoint 32 (3232*(1/2-r.tau*s116_6.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3232 3466 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L20 : PrimeHeightJob (wheelSubrow r 3466 3724) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 3724 (2*(LegendreP2.Interval.expPoint 32 (3466*(1/2-r.tau*s116_6.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3466 3724 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6L21 : PrimeHeightJob (wheelSubrow r 3724 4000) b116 s116_6 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3724*(1/2-r.tau*s116_6.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3724 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_6Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_6 :=
  (wheelSubrow_join r 950 1931 4000 b116 s116_6 (wheelSubrow_join r 950 1542 1931 b116 s116_6 (wheelSubrow_join r 950 1469 1542 b116 s116_6 (wheelSubrow_join r 950 1157 1469 b116 s116_6 s116_6L0 s116_6L1) (wheelSubrow_join r 1469 1494 1542 b116 s116_6 s116_6L2 (wheelSubrow_join r 1494 1510 1542 b116 s116_6 s116_6L3 s116_6L4))) (wheelSubrow_join r 1542 1698 1931 b116 s116_6 (wheelSubrow_join r 1542 1591 1698 b116 s116_6 s116_6L5 (wheelSubrow_join r 1591 1635 1698 b116 s116_6 s116_6L6 s116_6L7)) (wheelSubrow_join r 1698 1753 1931 b116 s116_6 s116_6L8 (wheelSubrow_join r 1753 1823 1931 b116 s116_6 s116_6L9 s116_6L10)))) (wheelSubrow_join r 1931 2633 4000 b116 s116_6 (wheelSubrow_join r 1931 2169 2633 b116 s116_6 (wheelSubrow_join r 1931 2047 2169 b116 s116_6 s116_6L11 s116_6L12) (wheelSubrow_join r 2169 2304 2633 b116 s116_6 s116_6L13 (wheelSubrow_join r 2304 2464 2633 b116 s116_6 s116_6L14 s116_6L15))) (wheelSubrow_join r 2633 3232 4000 b116 s116_6 (wheelSubrow_join r 2633 2815 3232 b116 s116_6 s116_6L16 (wheelSubrow_join r 2815 3018 3232 b116 s116_6 s116_6L17 s116_6L18)) (wheelSubrow_join r 3232 3466 4000 b116 s116_6 s116_6L19 (wheelSubrow_join r 3466 3724 4000 b116 s116_6 s116_6L20 s116_6L21)))))
private theorem s116_6Paid : PrimeHeightJob r b116 s116_6 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_6Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_6 4000 (12989/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_7L0 : PrimeHeightJob (wheelSubrow r 950 1118) b116 s116_7 :=
   wheelSquare_price _ _ _ 1118 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1118 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_7L1 : PrimeHeightJob (wheelSubrow r 1118 1462) b116 s116_7 :=
   wheelSquare_price _ _ _ 1462 (2*(LegendreP2.Interval.expPoint 32 (1118*(1/2-r.tau*s116_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1118 1462 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_7L2 : PrimeHeightJob (wheelSubrow r 1462 1518) b116 s116_7 :=
   wheelSquare_price _ _ _ 1518 (2*(LegendreP2.Interval.expPoint 32 (1462*(1/2-r.tau*s116_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1462 1518 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_7L3 : PrimeHeightJob (wheelSubrow r 1518 1536) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1536 (2*(LegendreP2.Interval.expPoint 32 (1518*(1/2-r.tau*s116_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1518 1536 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L4 : PrimeHeightJob (wheelSubrow r 1536 1571) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1571 (2*(LegendreP2.Interval.expPoint 32 (1536*(1/2-r.tau*s116_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1536 1571 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L5 : PrimeHeightJob (wheelSubrow r 1571 1622) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1622 (2*(LegendreP2.Interval.expPoint 32 (1571*(1/2-r.tau*s116_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1571 1622 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L6 : PrimeHeightJob (wheelSubrow r 1622 1667) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1667 (2*(LegendreP2.Interval.expPoint 32 (1622*(1/2-r.tau*s116_7.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1622 1667 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L7 : PrimeHeightJob (wheelSubrow r 1667 1733) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1733 (2*(LegendreP2.Interval.expPoint 32 (1667*(1/2-r.tau*s116_7.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1667 1733 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L8 : PrimeHeightJob (wheelSubrow r 1733 1795) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1795 (2*(LegendreP2.Interval.expPoint 32 (1733*(1/2-r.tau*s116_7.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1733 1795 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L9 : PrimeHeightJob (wheelSubrow r 1795 1865) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1865 (2*(LegendreP2.Interval.expPoint 32 (1795*(1/2-r.tau*s116_7.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1795 1865 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L10 : PrimeHeightJob (wheelSubrow r 1865 1977) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 1977 (2*(LegendreP2.Interval.expPoint 32 (1865*(1/2-r.tau*s116_7.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1865 1977 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L11 : PrimeHeightJob (wheelSubrow r 1977 2094) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 2094 (2*(LegendreP2.Interval.expPoint 32 (1977*(1/2-r.tau*s116_7.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1977 2094 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L12 : PrimeHeightJob (wheelSubrow r 2094 2214) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 2214 (2*(LegendreP2.Interval.expPoint 32 (2094*(1/2-r.tau*s116_7.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2094 2214 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L13 : PrimeHeightJob (wheelSubrow r 2214 2360) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 2360 (2*(LegendreP2.Interval.expPoint 32 (2214*(1/2-r.tau*s116_7.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2214 2360 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L14 : PrimeHeightJob (wheelSubrow r 2360 2523) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 2523 (2*(LegendreP2.Interval.expPoint 32 (2360*(1/2-r.tau*s116_7.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2360 2523 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L15 : PrimeHeightJob (wheelSubrow r 2523 2706) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 2706 (2*(LegendreP2.Interval.expPoint 32 (2523*(1/2-r.tau*s116_7.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2523 2706 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L16 : PrimeHeightJob (wheelSubrow r 2706 2903) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 2903 (2*(LegendreP2.Interval.expPoint 32 (2706*(1/2-r.tau*s116_7.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2706 2903 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L17 : PrimeHeightJob (wheelSubrow r 2903 3116) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 3116 (2*(LegendreP2.Interval.expPoint 32 (2903*(1/2-r.tau*s116_7.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2903 3116 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L18 : PrimeHeightJob (wheelSubrow r 3116 3350) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 3350 (2*(LegendreP2.Interval.expPoint 32 (3116*(1/2-r.tau*s116_7.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3116 3350 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L19 : PrimeHeightJob (wheelSubrow r 3350 3594) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 3594 (2*(LegendreP2.Interval.expPoint 32 (3350*(1/2-r.tau*s116_7.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3350 3594 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L20 : PrimeHeightJob (wheelSubrow r 3594 3864) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 3864 (2*(LegendreP2.Interval.expPoint 32 (3594*(1/2-r.tau*s116_7.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3594 3864 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7L21 : PrimeHeightJob (wheelSubrow r 3864 4000) b116 s116_7 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3864*(1/2-r.tau*s116_7.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3864 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_7Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_7 :=
  (wheelSubrow_join r 950 1977 4000 b116 s116_7 (wheelSubrow_join r 950 1571 1977 b116 s116_7 (wheelSubrow_join r 950 1462 1571 b116 s116_7 (wheelSubrow_join r 950 1118 1462 b116 s116_7 s116_7L0 s116_7L1) (wheelSubrow_join r 1462 1518 1571 b116 s116_7 s116_7L2 (wheelSubrow_join r 1518 1536 1571 b116 s116_7 s116_7L3 s116_7L4))) (wheelSubrow_join r 1571 1733 1977 b116 s116_7 (wheelSubrow_join r 1571 1622 1733 b116 s116_7 s116_7L5 (wheelSubrow_join r 1622 1667 1733 b116 s116_7 s116_7L6 s116_7L7)) (wheelSubrow_join r 1733 1795 1977 b116 s116_7 s116_7L8 (wheelSubrow_join r 1795 1865 1977 b116 s116_7 s116_7L9 s116_7L10)))) (wheelSubrow_join r 1977 2706 4000 b116 s116_7 (wheelSubrow_join r 1977 2214 2706 b116 s116_7 (wheelSubrow_join r 1977 2094 2214 b116 s116_7 s116_7L11 s116_7L12) (wheelSubrow_join r 2214 2360 2706 b116 s116_7 s116_7L13 (wheelSubrow_join r 2360 2523 2706 b116 s116_7 s116_7L14 s116_7L15))) (wheelSubrow_join r 2706 3350 4000 b116 s116_7 (wheelSubrow_join r 2706 2903 3350 b116 s116_7 s116_7L16 (wheelSubrow_join r 2903 3116 3350 b116 s116_7 s116_7L17 s116_7L18)) (wheelSubrow_join r 3350 3594 4000 b116 s116_7 s116_7L19 (wheelSubrow_join r 3594 3864 4000 b116 s116_7 s116_7L20 s116_7L21)))))
private theorem s116_7Paid : PrimeHeightJob r b116 s116_7 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_7Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_7 4000 (12781/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_8L0 : PrimeHeightJob (wheelSubrow r 950 1071) b116 s116_8 :=
   wheelSquare_price _ _ _ 1071 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1071 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_8L1 : PrimeHeightJob (wheelSubrow r 1071 1416) b116 s116_8 :=
   wheelSquare_price _ _ _ 1416 (2*(LegendreP2.Interval.expPoint 32 (1071*(1/2-r.tau*s116_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1071 1416 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_8L2 : PrimeHeightJob (wheelSubrow r 1416 1542) b116 s116_8 :=
   wheelSquare_price _ _ _ 1542 (2*(LegendreP2.Interval.expPoint 32 (1416*(1/2-r.tau*s116_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1416 1542 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_8L3 : PrimeHeightJob (wheelSubrow r 1542 1560) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 1560 (2*(LegendreP2.Interval.expPoint 32 (1542*(1/2-r.tau*s116_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1542 1560 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L4 : PrimeHeightJob (wheelSubrow r 1560 1596) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 1596 (2*(LegendreP2.Interval.expPoint 32 (1560*(1/2-r.tau*s116_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1560 1596 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L5 : PrimeHeightJob (wheelSubrow r 1596 1648) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 1648 (2*(LegendreP2.Interval.expPoint 32 (1596*(1/2-r.tau*s116_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1596 1648 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L6 : PrimeHeightJob (wheelSubrow r 1648 1694) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 1694 (2*(LegendreP2.Interval.expPoint 32 (1648*(1/2-r.tau*s116_8.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1648 1694 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L7 : PrimeHeightJob (wheelSubrow r 1694 1761) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 1761 (2*(LegendreP2.Interval.expPoint 32 (1694*(1/2-r.tau*s116_8.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1694 1761 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L8 : PrimeHeightJob (wheelSubrow r 1761 1825) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 1825 (2*(LegendreP2.Interval.expPoint 32 (1761*(1/2-r.tau*s116_8.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1761 1825 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L9 : PrimeHeightJob (wheelSubrow r 1825 1898) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 1898 (2*(LegendreP2.Interval.expPoint 32 (1825*(1/2-r.tau*s116_8.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1825 1898 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L10 : PrimeHeightJob (wheelSubrow r 1898 2011) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 2011 (2*(LegendreP2.Interval.expPoint 32 (1898*(1/2-r.tau*s116_8.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1898 2011 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L11 : PrimeHeightJob (wheelSubrow r 2011 2130) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 2130 (2*(LegendreP2.Interval.expPoint 32 (2011*(1/2-r.tau*s116_8.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2011 2130 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L12 : PrimeHeightJob (wheelSubrow r 2130 2252) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 2252 (2*(LegendreP2.Interval.expPoint 32 (2130*(1/2-r.tau*s116_8.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2130 2252 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L13 : PrimeHeightJob (wheelSubrow r 2252 2402) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 2402 (2*(LegendreP2.Interval.expPoint 32 (2252*(1/2-r.tau*s116_8.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2252 2402 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L14 : PrimeHeightJob (wheelSubrow r 2402 2567) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 2567 (2*(LegendreP2.Interval.expPoint 32 (2402*(1/2-r.tau*s116_8.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2402 2567 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L15 : PrimeHeightJob (wheelSubrow r 2567 2754) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 2754 (2*(LegendreP2.Interval.expPoint 32 (2567*(1/2-r.tau*s116_8.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2567 2754 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L16 : PrimeHeightJob (wheelSubrow r 2754 2956) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 2956 (2*(LegendreP2.Interval.expPoint 32 (2754*(1/2-r.tau*s116_8.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2754 2956 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L17 : PrimeHeightJob (wheelSubrow r 2956 3175) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 3175 (2*(LegendreP2.Interval.expPoint 32 (2956*(1/2-r.tau*s116_8.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2956 3175 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L18 : PrimeHeightJob (wheelSubrow r 3175 3413) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 3413 (2*(LegendreP2.Interval.expPoint 32 (3175*(1/2-r.tau*s116_8.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3175 3413 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L19 : PrimeHeightJob (wheelSubrow r 3413 3657) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 3657 (2*(LegendreP2.Interval.expPoint 32 (3413*(1/2-r.tau*s116_8.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3413 3657 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L20 : PrimeHeightJob (wheelSubrow r 3657 3932) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 3932 (2*(LegendreP2.Interval.expPoint 32 (3657*(1/2-r.tau*s116_8.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3657 3932 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8L21 : PrimeHeightJob (wheelSubrow r 3932 4000) b116 s116_8 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3932*(1/2-r.tau*s116_8.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3932 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_8Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_8 :=
  (wheelSubrow_join r 950 2011 4000 b116 s116_8 (wheelSubrow_join r 950 1596 2011 b116 s116_8 (wheelSubrow_join r 950 1416 1596 b116 s116_8 (wheelSubrow_join r 950 1071 1416 b116 s116_8 s116_8L0 s116_8L1) (wheelSubrow_join r 1416 1542 1596 b116 s116_8 s116_8L2 (wheelSubrow_join r 1542 1560 1596 b116 s116_8 s116_8L3 s116_8L4))) (wheelSubrow_join r 1596 1761 2011 b116 s116_8 (wheelSubrow_join r 1596 1648 1761 b116 s116_8 s116_8L5 (wheelSubrow_join r 1648 1694 1761 b116 s116_8 s116_8L6 s116_8L7)) (wheelSubrow_join r 1761 1825 2011 b116 s116_8 s116_8L8 (wheelSubrow_join r 1825 1898 2011 b116 s116_8 s116_8L9 s116_8L10)))) (wheelSubrow_join r 2011 2754 4000 b116 s116_8 (wheelSubrow_join r 2011 2252 2754 b116 s116_8 (wheelSubrow_join r 2011 2130 2252 b116 s116_8 s116_8L11 s116_8L12) (wheelSubrow_join r 2252 2402 2754 b116 s116_8 s116_8L13 (wheelSubrow_join r 2402 2567 2754 b116 s116_8 s116_8L14 s116_8L15))) (wheelSubrow_join r 2754 3413 4000 b116 s116_8 (wheelSubrow_join r 2754 2956 3413 b116 s116_8 s116_8L16 (wheelSubrow_join r 2956 3175 3413 b116 s116_8 s116_8L17 s116_8L18)) (wheelSubrow_join r 3413 3657 4000 b116 s116_8 s116_8L19 (wheelSubrow_join r 3657 3932 4000 b116 s116_8 s116_8L20 s116_8L21)))))
private theorem s116_8Paid : PrimeHeightJob r b116 s116_8 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_8Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_8 4000 (3143/250000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_9L0 : PrimeHeightJob (wheelSubrow r 950 1048) b116 s116_9 :=
   wheelSquare_price _ _ _ 1048 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1048 admissible degree (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s116_9L1 : PrimeHeightJob (wheelSubrow r 1048 1365) b116 s116_9 :=
   wheelSquare_price _ _ _ 1365 (2*(LegendreP2.Interval.expPoint 32 (1048*(1/2-r.tau*s116_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1048 1365 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_9L2 : PrimeHeightJob (wheelSubrow r 1365 1564) b116 s116_9 :=
   wheelSquare_price _ _ _ 1564 (2*(LegendreP2.Interval.expPoint 32 (1365*(1/2-r.tau*s116_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1365 1564 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_9L3 : PrimeHeightJob (wheelSubrow r 1564 1578) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 1578 (2*(LegendreP2.Interval.expPoint 32 (1564*(1/2-r.tau*s116_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1564 1578 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L4 : PrimeHeightJob (wheelSubrow r 1578 1607) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 1607 (2*(LegendreP2.Interval.expPoint 32 (1578*(1/2-r.tau*s116_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1578 1607 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L5 : PrimeHeightJob (wheelSubrow r 1607 1655) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 1655 (2*(LegendreP2.Interval.expPoint 32 (1607*(1/2-r.tau*s116_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1607 1655 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L6 : PrimeHeightJob (wheelSubrow r 1655 1705) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 1705 (2*(LegendreP2.Interval.expPoint 32 (1655*(1/2-r.tau*s116_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1655 1705 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L7 : PrimeHeightJob (wheelSubrow r 1705 1769) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 1769 (2*(LegendreP2.Interval.expPoint 32 (1705*(1/2-r.tau*s116_9.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1705 1769 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L8 : PrimeHeightJob (wheelSubrow r 1769 1827) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 1827 (2*(LegendreP2.Interval.expPoint 32 (1769*(1/2-r.tau*s116_9.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1769 1827 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L9 : PrimeHeightJob (wheelSubrow r 1827 1901) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 1901 (2*(LegendreP2.Interval.expPoint 32 (1827*(1/2-r.tau*s116_9.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1827 1901 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L10 : PrimeHeightJob (wheelSubrow r 1901 2012) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 2012 (2*(LegendreP2.Interval.expPoint 32 (1901*(1/2-r.tau*s116_9.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1901 2012 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L11 : PrimeHeightJob (wheelSubrow r 2012 2133) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 2133 (2*(LegendreP2.Interval.expPoint 32 (2012*(1/2-r.tau*s116_9.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2012 2133 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L12 : PrimeHeightJob (wheelSubrow r 2133 2263) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 2263 (2*(LegendreP2.Interval.expPoint 32 (2133*(1/2-r.tau*s116_9.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2133 2263 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L13 : PrimeHeightJob (wheelSubrow r 2263 2407) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 2407 (2*(LegendreP2.Interval.expPoint 32 (2263*(1/2-r.tau*s116_9.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2263 2407 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L14 : PrimeHeightJob (wheelSubrow r 2407 2573) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 2573 (2*(LegendreP2.Interval.expPoint 32 (2407*(1/2-r.tau*s116_9.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2407 2573 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L15 : PrimeHeightJob (wheelSubrow r 2573 2743) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 2743 (2*(LegendreP2.Interval.expPoint 32 (2573*(1/2-r.tau*s116_9.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2573 2743 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L16 : PrimeHeightJob (wheelSubrow r 2743 2939) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 2939 (2*(LegendreP2.Interval.expPoint 32 (2743*(1/2-r.tau*s116_9.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2743 2939 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L17 : PrimeHeightJob (wheelSubrow r 2939 3154) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 3154 (2*(LegendreP2.Interval.expPoint 32 (2939*(1/2-r.tau*s116_9.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2939 3154 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L18 : PrimeHeightJob (wheelSubrow r 3154 3382) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 3382 (2*(LegendreP2.Interval.expPoint 32 (3154*(1/2-r.tau*s116_9.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3154 3382 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L19 : PrimeHeightJob (wheelSubrow r 3382 3623) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 3623 (2*(LegendreP2.Interval.expPoint 32 (3382*(1/2-r.tau*s116_9.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3382 3623 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L20 : PrimeHeightJob (wheelSubrow r 3623 3894) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 3894 (2*(LegendreP2.Interval.expPoint 32 (3623*(1/2-r.tau*s116_9.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3623 3894 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9L21 : PrimeHeightJob (wheelSubrow r 3894 4000) b116 s116_9 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3894*(1/2-r.tau*s116_9.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3894 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_9Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_9 :=
  (wheelSubrow_join r 950 2012 4000 b116 s116_9 (wheelSubrow_join r 950 1607 2012 b116 s116_9 (wheelSubrow_join r 950 1365 1607 b116 s116_9 (wheelSubrow_join r 950 1048 1365 b116 s116_9 s116_9L0 s116_9L1) (wheelSubrow_join r 1365 1564 1607 b116 s116_9 s116_9L2 (wheelSubrow_join r 1564 1578 1607 b116 s116_9 s116_9L3 s116_9L4))) (wheelSubrow_join r 1607 1769 2012 b116 s116_9 (wheelSubrow_join r 1607 1655 1769 b116 s116_9 s116_9L5 (wheelSubrow_join r 1655 1705 1769 b116 s116_9 s116_9L6 s116_9L7)) (wheelSubrow_join r 1769 1827 2012 b116 s116_9 s116_9L8 (wheelSubrow_join r 1827 1901 2012 b116 s116_9 s116_9L9 s116_9L10)))) (wheelSubrow_join r 2012 2743 4000 b116 s116_9 (wheelSubrow_join r 2012 2263 2743 b116 s116_9 (wheelSubrow_join r 2012 2133 2263 b116 s116_9 s116_9L11 s116_9L12) (wheelSubrow_join r 2263 2407 2743 b116 s116_9 s116_9L13 (wheelSubrow_join r 2407 2573 2743 b116 s116_9 s116_9L14 s116_9L15))) (wheelSubrow_join r 2743 3382 4000 b116 s116_9 (wheelSubrow_join r 2743 2939 3382 b116 s116_9 s116_9L16 (wheelSubrow_join r 2939 3154 3382 b116 s116_9 s116_9L17 s116_9L18)) (wheelSubrow_join r 3382 3623 4000 b116 s116_9 s116_9L19 (wheelSubrow_join r 3623 3894 4000 b116 s116_9 s116_9L20 s116_9L21)))))
private theorem s116_9Paid : PrimeHeightJob r b116 s116_9 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_9Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_9 4000 (3091/250000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_10L0 : PrimeHeightJob (wheelSubrow r 950 1064) b116 s116_10 :=
   wheelSquare_price _ _ _ 1064 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1064 admissible degree (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s116_10L1 : PrimeHeightJob (wheelSubrow r 1064 1383) b116 s116_10 :=
   wheelSquare_price _ _ _ 1383 (2*(LegendreP2.Interval.expPoint 32 (1064*(1/2-r.tau*s116_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1064 1383 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_10L2 : PrimeHeightJob (wheelSubrow r 1383 1587) b116 s116_10 :=
   wheelSquare_price _ _ _ 1587 (2*(LegendreP2.Interval.expPoint 32 (1383*(1/2-r.tau*s116_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1383 1587 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_10L3 : PrimeHeightJob (wheelSubrow r 1587 1596) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1596 (2*(LegendreP2.Interval.expPoint 32 (1587*(1/2-r.tau*s116_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1587 1596 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L4 : PrimeHeightJob (wheelSubrow r 1596 1616) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1616 (2*(LegendreP2.Interval.expPoint 32 (1596*(1/2-r.tau*s116_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1596 1616 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L5 : PrimeHeightJob (wheelSubrow r 1616 1654) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1654 (2*(LegendreP2.Interval.expPoint 32 (1616*(1/2-r.tau*s116_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1616 1654 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L6 : PrimeHeightJob (wheelSubrow r 1654 1706) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1706 (2*(LegendreP2.Interval.expPoint 32 (1654*(1/2-r.tau*s116_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1654 1706 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L7 : PrimeHeightJob (wheelSubrow r 1706 1755) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1755 (2*(LegendreP2.Interval.expPoint 32 (1706*(1/2-r.tau*s116_10.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1706 1755 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L8 : PrimeHeightJob (wheelSubrow r 1755 1822) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1822 (2*(LegendreP2.Interval.expPoint 32 (1755*(1/2-r.tau*s116_10.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1755 1822 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L9 : PrimeHeightJob (wheelSubrow r 1822 1887) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1887 (2*(LegendreP2.Interval.expPoint 32 (1822*(1/2-r.tau*s116_10.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1822 1887 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L10 : PrimeHeightJob (wheelSubrow r 1887 1962) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 1962 (2*(LegendreP2.Interval.expPoint 32 (1887*(1/2-r.tau*s116_10.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1887 1962 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L11 : PrimeHeightJob (wheelSubrow r 1962 2076) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 2076 (2*(LegendreP2.Interval.expPoint 32 (1962*(1/2-r.tau*s116_10.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1962 2076 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L12 : PrimeHeightJob (wheelSubrow r 2076 2195) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 2195 (2*(LegendreP2.Interval.expPoint 32 (2076*(1/2-r.tau*s116_10.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2076 2195 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L13 : PrimeHeightJob (wheelSubrow r 2195 2318) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 2318 (2*(LegendreP2.Interval.expPoint 32 (2195*(1/2-r.tau*s116_10.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2195 2318 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L14 : PrimeHeightJob (wheelSubrow r 2318 2465) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 2465 (2*(LegendreP2.Interval.expPoint 32 (2318*(1/2-r.tau*s116_10.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2318 2465 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L15 : PrimeHeightJob (wheelSubrow r 2465 2633) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 2633 (2*(LegendreP2.Interval.expPoint 32 (2465*(1/2-r.tau*s116_10.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2465 2633 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L16 : PrimeHeightJob (wheelSubrow r 2633 2815) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 2815 (2*(LegendreP2.Interval.expPoint 32 (2633*(1/2-r.tau*s116_10.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2633 2815 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L17 : PrimeHeightJob (wheelSubrow r 2815 3002) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 3002 (2*(LegendreP2.Interval.expPoint 32 (2815*(1/2-r.tau*s116_10.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2815 3002 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L18 : PrimeHeightJob (wheelSubrow r 3002 3214) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 3214 (2*(LegendreP2.Interval.expPoint 32 (3002*(1/2-r.tau*s116_10.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3002 3214 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L19 : PrimeHeightJob (wheelSubrow r 3214 3439) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 3439 (2*(LegendreP2.Interval.expPoint 32 (3214*(1/2-r.tau*s116_10.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3214 3439 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L20 : PrimeHeightJob (wheelSubrow r 3439 3681) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 3681 (2*(LegendreP2.Interval.expPoint 32 (3439*(1/2-r.tau*s116_10.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3439 3681 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L21 : PrimeHeightJob (wheelSubrow r 3681 3952) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 3952 (2*(LegendreP2.Interval.expPoint 32 (3681*(1/2-r.tau*s116_10.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3681 3952 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10L22 : PrimeHeightJob (wheelSubrow r 3952 4000) b116 s116_10 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3952*(1/2-r.tau*s116_10.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3952 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_10Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_10 :=
  (wheelSubrow_join r 950 1962 4000 b116 s116_10 (wheelSubrow_join r 950 1616 1962 b116 s116_10 (wheelSubrow_join r 950 1383 1616 b116 s116_10 (wheelSubrow_join r 950 1064 1383 b116 s116_10 s116_10L0 s116_10L1) (wheelSubrow_join r 1383 1587 1616 b116 s116_10 s116_10L2 (wheelSubrow_join r 1587 1596 1616 b116 s116_10 s116_10L3 s116_10L4))) (wheelSubrow_join r 1616 1755 1962 b116 s116_10 (wheelSubrow_join r 1616 1654 1755 b116 s116_10 s116_10L5 (wheelSubrow_join r 1654 1706 1755 b116 s116_10 s116_10L6 s116_10L7)) (wheelSubrow_join r 1755 1822 1962 b116 s116_10 s116_10L8 (wheelSubrow_join r 1822 1887 1962 b116 s116_10 s116_10L9 s116_10L10)))) (wheelSubrow_join r 1962 2815 4000 b116 s116_10 (wheelSubrow_join r 1962 2318 2815 b116 s116_10 (wheelSubrow_join r 1962 2076 2318 b116 s116_10 s116_10L11 (wheelSubrow_join r 2076 2195 2318 b116 s116_10 s116_10L12 s116_10L13)) (wheelSubrow_join r 2318 2465 2815 b116 s116_10 s116_10L14 (wheelSubrow_join r 2465 2633 2815 b116 s116_10 s116_10L15 s116_10L16))) (wheelSubrow_join r 2815 3439 4000 b116 s116_10 (wheelSubrow_join r 2815 3002 3439 b116 s116_10 s116_10L17 (wheelSubrow_join r 3002 3214 3439 b116 s116_10 s116_10L18 s116_10L19)) (wheelSubrow_join r 3439 3681 4000 b116 s116_10 s116_10L20 (wheelSubrow_join r 3681 3952 4000 b116 s116_10 s116_10L21 s116_10L22)))))
private theorem s116_10Paid : PrimeHeightJob r b116 s116_10 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_10Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_10 4000 (3039/250000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_11L0 : PrimeHeightJob (wheelSubrow r 950 1080) b116 s116_11 :=
   wheelSquare_price _ _ _ 1080 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1080 admissible degree (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s116_11L1 : PrimeHeightJob (wheelSubrow r 1080 1401) b116 s116_11 :=
   wheelSquare_price _ _ _ 1401 (2*(LegendreP2.Interval.expPoint 32 (1080*(1/2-r.tau*s116_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1080 1401 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_11L2 : PrimeHeightJob (wheelSubrow r 1401 1612) b116 s116_11 :=
   wheelSquare_price _ _ _ 1612 (2*(LegendreP2.Interval.expPoint 32 (1401*(1/2-r.tau*s116_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1401 1612 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_11L3 : PrimeHeightJob (wheelSubrow r 1612 1618) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1618 (2*(LegendreP2.Interval.expPoint 32 (1612*(1/2-r.tau*s116_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1612 1618 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L4 : PrimeHeightJob (wheelSubrow r 1618 1632) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1632 (2*(LegendreP2.Interval.expPoint 32 (1618*(1/2-r.tau*s116_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1618 1632 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L5 : PrimeHeightJob (wheelSubrow r 1632 1661) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1661 (2*(LegendreP2.Interval.expPoint 32 (1632*(1/2-r.tau*s116_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1632 1661 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L6 : PrimeHeightJob (wheelSubrow r 1661 1708) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1708 (2*(LegendreP2.Interval.expPoint 32 (1661*(1/2-r.tau*s116_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1661 1708 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L7 : PrimeHeightJob (wheelSubrow r 1708 1757) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1757 (2*(LegendreP2.Interval.expPoint 32 (1708*(1/2-r.tau*s116_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1708 1757 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L8 : PrimeHeightJob (wheelSubrow r 1757 1818) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1818 (2*(LegendreP2.Interval.expPoint 32 (1757*(1/2-r.tau*s116_11.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1757 1818 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L9 : PrimeHeightJob (wheelSubrow r 1818 1878) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1878 (2*(LegendreP2.Interval.expPoint 32 (1818*(1/2-r.tau*s116_11.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1818 1878 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L10 : PrimeHeightJob (wheelSubrow r 1878 1951) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 1951 (2*(LegendreP2.Interval.expPoint 32 (1878*(1/2-r.tau*s116_11.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1878 1951 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L11 : PrimeHeightJob (wheelSubrow r 1951 2055) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 2055 (2*(LegendreP2.Interval.expPoint 32 (1951*(1/2-r.tau*s116_11.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1951 2055 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L12 : PrimeHeightJob (wheelSubrow r 2055 2167) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 2167 (2*(LegendreP2.Interval.expPoint 32 (2055*(1/2-r.tau*s116_11.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2055 2167 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L13 : PrimeHeightJob (wheelSubrow r 2167 2293) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 2293 (2*(LegendreP2.Interval.expPoint 32 (2167*(1/2-r.tau*s116_11.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2167 2293 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L14 : PrimeHeightJob (wheelSubrow r 2293 2446) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 2446 (2*(LegendreP2.Interval.expPoint 32 (2293*(1/2-r.tau*s116_11.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2293 2446 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L15 : PrimeHeightJob (wheelSubrow r 2446 2596) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 2596 (2*(LegendreP2.Interval.expPoint 32 (2446*(1/2-r.tau*s116_11.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2446 2596 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L16 : PrimeHeightJob (wheelSubrow r 2596 2779) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 2779 (2*(LegendreP2.Interval.expPoint 32 (2596*(1/2-r.tau*s116_11.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2596 2779 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L17 : PrimeHeightJob (wheelSubrow r 2779 2969) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 2969 (2*(LegendreP2.Interval.expPoint 32 (2779*(1/2-r.tau*s116_11.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2779 2969 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L18 : PrimeHeightJob (wheelSubrow r 2969 3165) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 3165 (2*(LegendreP2.Interval.expPoint 32 (2969*(1/2-r.tau*s116_11.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2969 3165 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L19 : PrimeHeightJob (wheelSubrow r 3165 3381) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 3381 (2*(LegendreP2.Interval.expPoint 32 (3165*(1/2-r.tau*s116_11.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3165 3381 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L20 : PrimeHeightJob (wheelSubrow r 3381 3610) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 3610 (2*(LegendreP2.Interval.expPoint 32 (3381*(1/2-r.tau*s116_11.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3381 3610 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L21 : PrimeHeightJob (wheelSubrow r 3610 3867) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 3867 (2*(LegendreP2.Interval.expPoint 32 (3610*(1/2-r.tau*s116_11.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3610 3867 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11L22 : PrimeHeightJob (wheelSubrow r 3867 4000) b116 s116_11 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3867*(1/2-r.tau*s116_11.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3867 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_11Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_11 :=
  (wheelSubrow_join r 950 1951 4000 b116 s116_11 (wheelSubrow_join r 950 1632 1951 b116 s116_11 (wheelSubrow_join r 950 1401 1632 b116 s116_11 (wheelSubrow_join r 950 1080 1401 b116 s116_11 s116_11L0 s116_11L1) (wheelSubrow_join r 1401 1612 1632 b116 s116_11 s116_11L2 (wheelSubrow_join r 1612 1618 1632 b116 s116_11 s116_11L3 s116_11L4))) (wheelSubrow_join r 1632 1757 1951 b116 s116_11 (wheelSubrow_join r 1632 1661 1757 b116 s116_11 s116_11L5 (wheelSubrow_join r 1661 1708 1757 b116 s116_11 s116_11L6 s116_11L7)) (wheelSubrow_join r 1757 1818 1951 b116 s116_11 s116_11L8 (wheelSubrow_join r 1818 1878 1951 b116 s116_11 s116_11L9 s116_11L10)))) (wheelSubrow_join r 1951 2779 4000 b116 s116_11 (wheelSubrow_join r 1951 2293 2779 b116 s116_11 (wheelSubrow_join r 1951 2055 2293 b116 s116_11 s116_11L11 (wheelSubrow_join r 2055 2167 2293 b116 s116_11 s116_11L12 s116_11L13)) (wheelSubrow_join r 2293 2446 2779 b116 s116_11 s116_11L14 (wheelSubrow_join r 2446 2596 2779 b116 s116_11 s116_11L15 s116_11L16))) (wheelSubrow_join r 2779 3381 4000 b116 s116_11 (wheelSubrow_join r 2779 2969 3381 b116 s116_11 s116_11L17 (wheelSubrow_join r 2969 3165 3381 b116 s116_11 s116_11L18 s116_11L19)) (wheelSubrow_join r 3381 3610 4000 b116 s116_11 s116_11L20 (wheelSubrow_join r 3610 3867 4000 b116 s116_11 s116_11L21 s116_11L22)))))
private theorem s116_11Paid : PrimeHeightJob r b116 s116_11 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_11Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_11 4000 (11951/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_12L0 : PrimeHeightJob (wheelSubrow r 950 1101) b116 s116_12 :=
   wheelSquare_price _ _ _ 1101 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1101 admissible degree (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s116_12L1 : PrimeHeightJob (wheelSubrow r 1101 1434) b116 s116_12 :=
   wheelSquare_price _ _ _ 1434 (2*(LegendreP2.Interval.expPoint 32 (1101*(1/2-r.tau*s116_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1101 1434 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_12L2 : PrimeHeightJob (wheelSubrow r 1434 1643) b116 s116_12 :=
   wheelSquare_price _ _ _ 1643 (2*(LegendreP2.Interval.expPoint 32 (1434*(1/2-r.tau*s116_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1434 1643 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_12L3 : PrimeHeightJob (wheelSubrow r 1643 1658) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 1658 (2*(LegendreP2.Interval.expPoint 32 (1643*(1/2-r.tau*s116_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1643 1658 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L4 : PrimeHeightJob (wheelSubrow r 1658 1690) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 1690 (2*(LegendreP2.Interval.expPoint 32 (1658*(1/2-r.tau*s116_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1658 1690 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L5 : PrimeHeightJob (wheelSubrow r 1690 1742) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 1742 (2*(LegendreP2.Interval.expPoint 32 (1690*(1/2-r.tau*s116_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1690 1742 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L6 : PrimeHeightJob (wheelSubrow r 1742 1795) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 1795 (2*(LegendreP2.Interval.expPoint 32 (1742*(1/2-r.tau*s116_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1742 1795 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L7 : PrimeHeightJob (wheelSubrow r 1795 1864) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 1864 (2*(LegendreP2.Interval.expPoint 32 (1795*(1/2-r.tau*s116_12.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1795 1864 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L8 : PrimeHeightJob (wheelSubrow r 1864 1923) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 1923 (2*(LegendreP2.Interval.expPoint 32 (1864*(1/2-r.tau*s116_12.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1864 1923 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L9 : PrimeHeightJob (wheelSubrow r 1923 2002) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 2002 (2*(LegendreP2.Interval.expPoint 32 (1923*(1/2-r.tau*s116_12.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1923 2002 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L10 : PrimeHeightJob (wheelSubrow r 2002 2120) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 2120 (2*(LegendreP2.Interval.expPoint 32 (2002*(1/2-r.tau*s116_12.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2002 2120 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L11 : PrimeHeightJob (wheelSubrow r 2120 2248) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 2248 (2*(LegendreP2.Interval.expPoint 32 (2120*(1/2-r.tau*s116_12.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2120 2248 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L12 : PrimeHeightJob (wheelSubrow r 2248 2385) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 2385 (2*(LegendreP2.Interval.expPoint 32 (2248*(1/2-r.tau*s116_12.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2248 2385 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L13 : PrimeHeightJob (wheelSubrow r 2385 2534) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 2534 (2*(LegendreP2.Interval.expPoint 32 (2385*(1/2-r.tau*s116_12.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2385 2534 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L14 : PrimeHeightJob (wheelSubrow r 2534 2711) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 2711 (2*(LegendreP2.Interval.expPoint 32 (2534*(1/2-r.tau*s116_12.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2534 2711 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L15 : PrimeHeightJob (wheelSubrow r 2711 2897) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 2897 (2*(LegendreP2.Interval.expPoint 32 (2711*(1/2-r.tau*s116_12.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2711 2897 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L16 : PrimeHeightJob (wheelSubrow r 2897 3100) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 3100 (2*(LegendreP2.Interval.expPoint 32 (2897*(1/2-r.tau*s116_12.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2897 3100 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L17 : PrimeHeightJob (wheelSubrow r 3100 3324) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 3324 (2*(LegendreP2.Interval.expPoint 32 (3100*(1/2-r.tau*s116_12.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3100 3324 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L18 : PrimeHeightJob (wheelSubrow r 3324 3561) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 3561 (2*(LegendreP2.Interval.expPoint 32 (3324*(1/2-r.tau*s116_12.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3324 3561 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L19 : PrimeHeightJob (wheelSubrow r 3561 3821) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 3821 (2*(LegendreP2.Interval.expPoint 32 (3561*(1/2-r.tau*s116_12.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3561 3821 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12L20 : PrimeHeightJob (wheelSubrow r 3821 4000) b116 s116_12 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3821*(1/2-r.tau*s116_12.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3821 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_12Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_12 :=
  (wheelSubrow_join r 950 2002 4000 b116 s116_12 (wheelSubrow_join r 950 1690 2002 b116 s116_12 (wheelSubrow_join r 950 1434 1690 b116 s116_12 (wheelSubrow_join r 950 1101 1434 b116 s116_12 s116_12L0 s116_12L1) (wheelSubrow_join r 1434 1643 1690 b116 s116_12 s116_12L2 (wheelSubrow_join r 1643 1658 1690 b116 s116_12 s116_12L3 s116_12L4))) (wheelSubrow_join r 1690 1795 2002 b116 s116_12 (wheelSubrow_join r 1690 1742 1795 b116 s116_12 s116_12L5 s116_12L6) (wheelSubrow_join r 1795 1864 2002 b116 s116_12 s116_12L7 (wheelSubrow_join r 1864 1923 2002 b116 s116_12 s116_12L8 s116_12L9)))) (wheelSubrow_join r 2002 2711 4000 b116 s116_12 (wheelSubrow_join r 2002 2248 2711 b116 s116_12 (wheelSubrow_join r 2002 2120 2248 b116 s116_12 s116_12L10 s116_12L11) (wheelSubrow_join r 2248 2385 2711 b116 s116_12 s116_12L12 (wheelSubrow_join r 2385 2534 2711 b116 s116_12 s116_12L13 s116_12L14))) (wheelSubrow_join r 2711 3324 4000 b116 s116_12 (wheelSubrow_join r 2711 2897 3324 b116 s116_12 s116_12L15 (wheelSubrow_join r 2897 3100 3324 b116 s116_12 s116_12L16 s116_12L17)) (wheelSubrow_join r 3324 3561 4000 b116 s116_12 s116_12L18 (wheelSubrow_join r 3561 3821 4000 b116 s116_12 s116_12L19 s116_12L20)))))
private theorem s116_12Paid : PrimeHeightJob r b116 s116_12 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_12Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_12 4000 (11743/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_13L0 : PrimeHeightJob (wheelSubrow r 950 1119) b116 s116_13 :=
   wheelSquare_price _ _ _ 1119 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1119 admissible degree (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s116_13L1 : PrimeHeightJob (wheelSubrow r 1119 1457) b116 s116_13 :=
   wheelSquare_price _ _ _ 1457 (2*(LegendreP2.Interval.expPoint 32 (1119*(1/2-r.tau*s116_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1119 1457 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_13L2 : PrimeHeightJob (wheelSubrow r 1457 1672) b116 s116_13 :=
   wheelSquare_price _ _ _ 1672 (2*(LegendreP2.Interval.expPoint 32 (1457*(1/2-r.tau*s116_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1457 1672 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_13L3 : PrimeHeightJob (wheelSubrow r 1672 1688) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 1688 (2*(LegendreP2.Interval.expPoint 32 (1672*(1/2-r.tau*s116_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1672 1688 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L4 : PrimeHeightJob (wheelSubrow r 1688 1721) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 1721 (2*(LegendreP2.Interval.expPoint 32 (1688*(1/2-r.tau*s116_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1688 1721 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L5 : PrimeHeightJob (wheelSubrow r 1721 1774) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 1774 (2*(LegendreP2.Interval.expPoint 32 (1721*(1/2-r.tau*s116_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1721 1774 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L6 : PrimeHeightJob (wheelSubrow r 1774 1827) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 1827 (2*(LegendreP2.Interval.expPoint 32 (1774*(1/2-r.tau*s116_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1774 1827 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L7 : PrimeHeightJob (wheelSubrow r 1827 1897) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 1897 (2*(LegendreP2.Interval.expPoint 32 (1827*(1/2-r.tau*s116_13.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1827 1897 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L8 : PrimeHeightJob (wheelSubrow r 1897 1956) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 1956 (2*(LegendreP2.Interval.expPoint 32 (1897*(1/2-r.tau*s116_13.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1897 1956 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L9 : PrimeHeightJob (wheelSubrow r 1956 2036) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 2036 (2*(LegendreP2.Interval.expPoint 32 (1956*(1/2-r.tau*s116_13.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1956 2036 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L10 : PrimeHeightJob (wheelSubrow r 2036 2156) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 2156 (2*(LegendreP2.Interval.expPoint 32 (2036*(1/2-r.tau*s116_13.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2036 2156 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L11 : PrimeHeightJob (wheelSubrow r 2156 2286) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 2286 (2*(LegendreP2.Interval.expPoint 32 (2156*(1/2-r.tau*s116_13.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2156 2286 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L12 : PrimeHeightJob (wheelSubrow r 2286 2425) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 2425 (2*(LegendreP2.Interval.expPoint 32 (2286*(1/2-r.tau*s116_13.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2286 2425 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L13 : PrimeHeightJob (wheelSubrow r 2425 2577) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 2577 (2*(LegendreP2.Interval.expPoint 32 (2425*(1/2-r.tau*s116_13.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2425 2577 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L14 : PrimeHeightJob (wheelSubrow r 2577 2757) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 2757 (2*(LegendreP2.Interval.expPoint 32 (2577*(1/2-r.tau*s116_13.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2577 2757 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L15 : PrimeHeightJob (wheelSubrow r 2757 2945) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 2945 (2*(LegendreP2.Interval.expPoint 32 (2757*(1/2-r.tau*s116_13.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2757 2945 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L16 : PrimeHeightJob (wheelSubrow r 2945 3151) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 3151 (2*(LegendreP2.Interval.expPoint 32 (2945*(1/2-r.tau*s116_13.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2945 3151 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L17 : PrimeHeightJob (wheelSubrow r 3151 3380) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 3380 (2*(LegendreP2.Interval.expPoint 32 (3151*(1/2-r.tau*s116_13.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3151 3380 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L18 : PrimeHeightJob (wheelSubrow r 3380 3622) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 3622 (2*(LegendreP2.Interval.expPoint 32 (3380*(1/2-r.tau*s116_13.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3380 3622 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L19 : PrimeHeightJob (wheelSubrow r 3622 3886) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 3886 (2*(LegendreP2.Interval.expPoint 32 (3622*(1/2-r.tau*s116_13.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3622 3886 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13L20 : PrimeHeightJob (wheelSubrow r 3886 4000) b116 s116_13 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3886*(1/2-r.tau*s116_13.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3886 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_13Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_13 :=
  (wheelSubrow_join r 950 2036 4000 b116 s116_13 (wheelSubrow_join r 950 1721 2036 b116 s116_13 (wheelSubrow_join r 950 1457 1721 b116 s116_13 (wheelSubrow_join r 950 1119 1457 b116 s116_13 s116_13L0 s116_13L1) (wheelSubrow_join r 1457 1672 1721 b116 s116_13 s116_13L2 (wheelSubrow_join r 1672 1688 1721 b116 s116_13 s116_13L3 s116_13L4))) (wheelSubrow_join r 1721 1827 2036 b116 s116_13 (wheelSubrow_join r 1721 1774 1827 b116 s116_13 s116_13L5 s116_13L6) (wheelSubrow_join r 1827 1897 2036 b116 s116_13 s116_13L7 (wheelSubrow_join r 1897 1956 2036 b116 s116_13 s116_13L8 s116_13L9)))) (wheelSubrow_join r 2036 2757 4000 b116 s116_13 (wheelSubrow_join r 2036 2286 2757 b116 s116_13 (wheelSubrow_join r 2036 2156 2286 b116 s116_13 s116_13L10 s116_13L11) (wheelSubrow_join r 2286 2425 2757 b116 s116_13 s116_13L12 (wheelSubrow_join r 2425 2577 2757 b116 s116_13 s116_13L13 s116_13L14))) (wheelSubrow_join r 2757 3380 4000 b116 s116_13 (wheelSubrow_join r 2757 2945 3380 b116 s116_13 s116_13L15 (wheelSubrow_join r 2945 3151 3380 b116 s116_13 s116_13L16 s116_13L17)) (wheelSubrow_join r 3380 3622 4000 b116 s116_13 s116_13L18 (wheelSubrow_join r 3622 3886 4000 b116 s116_13 s116_13L19 s116_13L20)))))
private theorem s116_13Paid : PrimeHeightJob r b116 s116_13 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_13Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_13 4000 (2307/200000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s116_14L0 : PrimeHeightJob (wheelSubrow r 950 1139) b116 s116_14 :=
   wheelSquare_price _ _ _ 1139 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s116_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1139 admissible degree (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s116_14L1 : PrimeHeightJob (wheelSubrow r 1139 1485) b116 s116_14 :=
   wheelSquare_price _ _ _ 1485 (2*(LegendreP2.Interval.expPoint 32 (1139*(1/2-r.tau*s116_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1139 1485 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s116_14L2 : PrimeHeightJob (wheelSubrow r 1485 1703) b116 s116_14 :=
   wheelSquare_price _ _ _ 1703 (2*(LegendreP2.Interval.expPoint 32 (1485*(1/2-r.tau*s116_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1485 1703 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s116_14L3 : PrimeHeightJob (wheelSubrow r 1703 1724) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 1724 (2*(LegendreP2.Interval.expPoint 32 (1703*(1/2-r.tau*s116_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1703 1724 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L4 : PrimeHeightJob (wheelSubrow r 1724 1766) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 1766 (2*(LegendreP2.Interval.expPoint 32 (1724*(1/2-r.tau*s116_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1724 1766 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L5 : PrimeHeightJob (wheelSubrow r 1766 1826) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 1826 (2*(LegendreP2.Interval.expPoint 32 (1766*(1/2-r.tau*s116_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1766 1826 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L6 : PrimeHeightJob (wheelSubrow r 1826 1883) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 1883 (2*(LegendreP2.Interval.expPoint 32 (1826*(1/2-r.tau*s116_14.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1826 1883 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L7 : PrimeHeightJob (wheelSubrow r 1883 1959) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 1959 (2*(LegendreP2.Interval.expPoint 32 (1883*(1/2-r.tau*s116_14.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1883 1959 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L8 : PrimeHeightJob (wheelSubrow r 1959 2038) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 2038 (2*(LegendreP2.Interval.expPoint 32 (1959*(1/2-r.tau*s116_14.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1959 2038 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L9 : PrimeHeightJob (wheelSubrow r 2038 2145) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 2145 (2*(LegendreP2.Interval.expPoint 32 (2038*(1/2-r.tau*s116_14.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2038 2145 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L10 : PrimeHeightJob (wheelSubrow r 2145 2259) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 2259 (2*(LegendreP2.Interval.expPoint 32 (2145*(1/2-r.tau*s116_14.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2145 2259 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L11 : PrimeHeightJob (wheelSubrow r 2259 2387) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 2387 (2*(LegendreP2.Interval.expPoint 32 (2259*(1/2-r.tau*s116_14.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2259 2387 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L12 : PrimeHeightJob (wheelSubrow r 2387 2551) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 2551 (2*(LegendreP2.Interval.expPoint 32 (2387*(1/2-r.tau*s116_14.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2387 2551 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L13 : PrimeHeightJob (wheelSubrow r 2551 2727) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 2727 (2*(LegendreP2.Interval.expPoint 32 (2551*(1/2-r.tau*s116_14.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2551 2727 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L14 : PrimeHeightJob (wheelSubrow r 2727 2929) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 2929 (2*(LegendreP2.Interval.expPoint 32 (2727*(1/2-r.tau*s116_14.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2727 2929 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L15 : PrimeHeightJob (wheelSubrow r 2929 3142) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 3142 (2*(LegendreP2.Interval.expPoint 32 (2929*(1/2-r.tau*s116_14.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2929 3142 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L16 : PrimeHeightJob (wheelSubrow r 3142 3373) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 3373 (2*(LegendreP2.Interval.expPoint 32 (3142*(1/2-r.tau*s116_14.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3142 3373 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L17 : PrimeHeightJob (wheelSubrow r 3373 3628) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 3628 (2*(LegendreP2.Interval.expPoint 32 (3373*(1/2-r.tau*s116_14.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3373 3628 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L18 : PrimeHeightJob (wheelSubrow r 3628 3903) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 3903 (2*(LegendreP2.Interval.expPoint 32 (3628*(1/2-r.tau*s116_14.hi))).lo) 32 (Parity.pointCoef 32) (Parity.dyadicMoment 32 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3628 3903 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14L19 : PrimeHeightJob (wheelSubrow r 3903 4000) b116 s116_14 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3903*(1/2-r.tau*s116_14.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3903 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s116_14Head : PrimeHeightJob (wheelSubrow r 950 4000) b116 s116_14 :=
  (wheelSubrow_join r 950 2145 4000 b116 s116_14 (wheelSubrow_join r 950 1766 2145 b116 s116_14 (wheelSubrow_join r 950 1485 1766 b116 s116_14 (wheelSubrow_join r 950 1139 1485 b116 s116_14 s116_14L0 s116_14L1) (wheelSubrow_join r 1485 1703 1766 b116 s116_14 s116_14L2 (wheelSubrow_join r 1703 1724 1766 b116 s116_14 s116_14L3 s116_14L4))) (wheelSubrow_join r 1766 1883 2145 b116 s116_14 (wheelSubrow_join r 1766 1826 1883 b116 s116_14 s116_14L5 s116_14L6) (wheelSubrow_join r 1883 1959 2145 b116 s116_14 s116_14L7 (wheelSubrow_join r 1959 2038 2145 b116 s116_14 s116_14L8 s116_14L9)))) (wheelSubrow_join r 2145 2929 4000 b116 s116_14 (wheelSubrow_join r 2145 2387 2929 b116 s116_14 (wheelSubrow_join r 2145 2259 2387 b116 s116_14 s116_14L10 s116_14L11) (wheelSubrow_join r 2387 2551 2929 b116 s116_14 s116_14L12 (wheelSubrow_join r 2551 2727 2929 b116 s116_14 s116_14L13 s116_14L14))) (wheelSubrow_join r 2929 3373 4000 b116 s116_14 (wheelSubrow_join r 2929 3142 3373 b116 s116_14 s116_14L15 s116_14L16) (wheelSubrow_join r 3373 3628 4000 b116 s116_14 s116_14L17 (wheelSubrow_join r 3628 3903 4000 b116 s116_14 s116_14L18 s116_14L19)))))
private theorem s116_14Paid : PrimeHeightJob r b116 s116_14 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s116_14Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s116_14 4000 (5663/500000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
theorem complete116 : (∀ s∈b116.block.steps, PrimeHeightJob r b116 s) ∧ OscillationJob r b116 := by
  constructor
  · intro s hs
    change s∈[s116_0,s116_1,s116_2,s116_3,s116_4,s116_5,s116_6,s116_7,s116_8,s116_9,s116_10,s116_11,s116_12,s116_13,s116_14] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s116_0Paid
    · exact s116_1Paid
    · exact s116_2Paid
    · exact s116_3Paid
    · exact s116_4Paid
    · exact s116_5Paid
    · exact s116_6Paid
    · exact s116_7Paid
    · exact s116_8Paid
    · exact s116_9Paid
    · exact s116_10Paid
    · exact s116_11Paid
    · exact s116_12Paid
    · exact s116_13Paid
    · exact s116_14Paid
  · intro n hn hc
    exact pointwiseOsc r n b116.block (G21.band_geometry r n hn hc admissible degree).2.2.le (by decide +kernel)
#print axioms complete116
end OddRay
end
end K1Next
