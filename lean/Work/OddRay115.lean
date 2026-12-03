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

private theorem s115_0L0 : PrimeHeightJob (wheelSubrow r 950 1128) b115 s115_0 :=
   wheelSquare_price _ _ _ 1128 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1128 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_0L1 : PrimeHeightJob (wheelSubrow r 1128 1139) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1139 (2*(LegendreP2.Interval.expPoint 32 (1128*(1/2-r.tau*s115_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1128 1139 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L2 : PrimeHeightJob (wheelSubrow r 1139 1162) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1162 (2*(LegendreP2.Interval.expPoint 32 (1139*(1/2-r.tau*s115_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1139 1162 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L3 : PrimeHeightJob (wheelSubrow r 1162 1199) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1199 (2*(LegendreP2.Interval.expPoint 32 (1162*(1/2-r.tau*s115_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1162 1199 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L4 : PrimeHeightJob (wheelSubrow r 1199 1236) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1236 (2*(LegendreP2.Interval.expPoint 32 (1199*(1/2-r.tau*s115_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1199 1236 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L5 : PrimeHeightJob (wheelSubrow r 1236 1285) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1285 (2*(LegendreP2.Interval.expPoint 32 (1236*(1/2-r.tau*s115_0.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1236 1285 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L6 : PrimeHeightJob (wheelSubrow r 1285 1329) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1329 (2*(LegendreP2.Interval.expPoint 32 (1285*(1/2-r.tau*s115_0.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1285 1329 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L7 : PrimeHeightJob (wheelSubrow r 1329 1384) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1384 (2*(LegendreP2.Interval.expPoint 32 (1329*(1/2-r.tau*s115_0.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1329 1384 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L8 : PrimeHeightJob (wheelSubrow r 1384 1469) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1469 (2*(LegendreP2.Interval.expPoint 32 (1384*(1/2-r.tau*s115_0.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1384 1469 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L9 : PrimeHeightJob (wheelSubrow r 1469 1558) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1558 (2*(LegendreP2.Interval.expPoint 32 (1469*(1/2-r.tau*s115_0.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1469 1558 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L10 : PrimeHeightJob (wheelSubrow r 1558 1650) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1650 (2*(LegendreP2.Interval.expPoint 32 (1558*(1/2-r.tau*s115_0.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1558 1650 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L11 : PrimeHeightJob (wheelSubrow r 1650 1761) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1761 (2*(LegendreP2.Interval.expPoint 32 (1650*(1/2-r.tau*s115_0.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1650 1761 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L12 : PrimeHeightJob (wheelSubrow r 1761 1884) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 1884 (2*(LegendreP2.Interval.expPoint 32 (1761*(1/2-r.tau*s115_0.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1761 1884 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L13 : PrimeHeightJob (wheelSubrow r 1884 2024) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 2024 (2*(LegendreP2.Interval.expPoint 32 (1884*(1/2-r.tau*s115_0.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1884 2024 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L14 : PrimeHeightJob (wheelSubrow r 2024 2176) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 2176 (2*(LegendreP2.Interval.expPoint 32 (2024*(1/2-r.tau*s115_0.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2024 2176 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L15 : PrimeHeightJob (wheelSubrow r 2176 2341) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 2341 (2*(LegendreP2.Interval.expPoint 32 (2176*(1/2-r.tau*s115_0.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2176 2341 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L16 : PrimeHeightJob (wheelSubrow r 2341 2517) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 2517 (2*(LegendreP2.Interval.expPoint 32 (2341*(1/2-r.tau*s115_0.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2341 2517 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L17 : PrimeHeightJob (wheelSubrow r 2517 2703) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 2703 (2*(LegendreP2.Interval.expPoint 32 (2517*(1/2-r.tau*s115_0.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2517 2703 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L18 : PrimeHeightJob (wheelSubrow r 2703 2907) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 2907 (2*(LegendreP2.Interval.expPoint 32 (2703*(1/2-r.tau*s115_0.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2703 2907 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L19 : PrimeHeightJob (wheelSubrow r 2907 3129) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 3129 (2*(LegendreP2.Interval.expPoint 32 (2907*(1/2-r.tau*s115_0.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2907 3129 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L20 : PrimeHeightJob (wheelSubrow r 3129 3367) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 3367 (2*(LegendreP2.Interval.expPoint 32 (3129*(1/2-r.tau*s115_0.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3129 3367 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L21 : PrimeHeightJob (wheelSubrow r 3367 3616) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 3616 (2*(LegendreP2.Interval.expPoint 32 (3367*(1/2-r.tau*s115_0.hi))).lo) 45 (Parity.pointCoef 45) (Parity.dyadicMoment 45 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3367 3616 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L22 : PrimeHeightJob (wheelSubrow r 3616 3891) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 3891 (2*(LegendreP2.Interval.expPoint 32 (3616*(1/2-r.tau*s115_0.hi))).lo) 49 (Parity.pointCoef 49) (Parity.dyadicMoment 49 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3616 3891 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0L23 : PrimeHeightJob (wheelSubrow r 3891 4000) b115 s115_0 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3891*(1/2-r.tau*s115_0.hi))).lo) 53 (Parity.pointCoef 53) (Parity.dyadicMoment 53 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3891 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_0Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_0 :=
  (wheelSubrow_join r 950 1761 4000 b115 s115_0 (wheelSubrow_join r 950 1285 1761 b115 s115_0 (wheelSubrow_join r 950 1162 1285 b115 s115_0 (wheelSubrow_join r 950 1128 1162 b115 s115_0 s115_0L0 (wheelSubrow_join r 1128 1139 1162 b115 s115_0 s115_0L1 s115_0L2)) (wheelSubrow_join r 1162 1199 1285 b115 s115_0 s115_0L3 (wheelSubrow_join r 1199 1236 1285 b115 s115_0 s115_0L4 s115_0L5))) (wheelSubrow_join r 1285 1469 1761 b115 s115_0 (wheelSubrow_join r 1285 1329 1469 b115 s115_0 s115_0L6 (wheelSubrow_join r 1329 1384 1469 b115 s115_0 s115_0L7 s115_0L8)) (wheelSubrow_join r 1469 1558 1761 b115 s115_0 s115_0L9 (wheelSubrow_join r 1558 1650 1761 b115 s115_0 s115_0L10 s115_0L11)))) (wheelSubrow_join r 1761 2703 4000 b115 s115_0 (wheelSubrow_join r 1761 2176 2703 b115 s115_0 (wheelSubrow_join r 1761 1884 2176 b115 s115_0 s115_0L12 (wheelSubrow_join r 1884 2024 2176 b115 s115_0 s115_0L13 s115_0L14)) (wheelSubrow_join r 2176 2341 2703 b115 s115_0 s115_0L15 (wheelSubrow_join r 2341 2517 2703 b115 s115_0 s115_0L16 s115_0L17))) (wheelSubrow_join r 2703 3367 4000 b115 s115_0 (wheelSubrow_join r 2703 2907 3367 b115 s115_0 s115_0L18 (wheelSubrow_join r 2907 3129 3367 b115 s115_0 s115_0L19 s115_0L20)) (wheelSubrow_join r 3367 3616 4000 b115 s115_0 s115_0L21 (wheelSubrow_join r 3616 3891 4000 b115 s115_0 s115_0L22 s115_0L23)))))
private theorem s115_0Paid : PrimeHeightJob r b115 s115_0 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_0Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_0 4000 (4341/250000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_1L0 : PrimeHeightJob (wheelSubrow r 950 1137) b115 s115_1 :=
   wheelSquare_price _ _ _ 1137 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1137 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_1L1 : PrimeHeightJob (wheelSubrow r 1137 1142) b115 s115_1 :=
   wheelSquare_price _ _ _ 1142 (2*(LegendreP2.Interval.expPoint 32 (1137*(1/2-r.tau*s115_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1137 1142 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_1L2 : PrimeHeightJob (wheelSubrow r 1142 1151) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1151 (2*(LegendreP2.Interval.expPoint 32 (1142*(1/2-r.tau*s115_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1142 1151 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L3 : PrimeHeightJob (wheelSubrow r 1151 1170) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1170 (2*(LegendreP2.Interval.expPoint 32 (1151*(1/2-r.tau*s115_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1151 1170 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L4 : PrimeHeightJob (wheelSubrow r 1170 1203) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1203 (2*(LegendreP2.Interval.expPoint 32 (1170*(1/2-r.tau*s115_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1170 1203 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L5 : PrimeHeightJob (wheelSubrow r 1203 1239) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1239 (2*(LegendreP2.Interval.expPoint 32 (1203*(1/2-r.tau*s115_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1203 1239 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L6 : PrimeHeightJob (wheelSubrow r 1239 1282) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1282 (2*(LegendreP2.Interval.expPoint 32 (1239*(1/2-r.tau*s115_1.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1239 1282 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L7 : PrimeHeightJob (wheelSubrow r 1282 1326) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1326 (2*(LegendreP2.Interval.expPoint 32 (1282*(1/2-r.tau*s115_1.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1282 1326 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L8 : PrimeHeightJob (wheelSubrow r 1326 1378) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1378 (2*(LegendreP2.Interval.expPoint 32 (1326*(1/2-r.tau*s115_1.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1326 1378 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L9 : PrimeHeightJob (wheelSubrow r 1378 1453) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1453 (2*(LegendreP2.Interval.expPoint 32 (1378*(1/2-r.tau*s115_1.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1378 1453 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L10 : PrimeHeightJob (wheelSubrow r 1453 1534) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1534 (2*(LegendreP2.Interval.expPoint 32 (1453*(1/2-r.tau*s115_1.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1453 1534 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L11 : PrimeHeightJob (wheelSubrow r 1534 1625) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1625 (2*(LegendreP2.Interval.expPoint 32 (1534*(1/2-r.tau*s115_1.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1534 1625 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L12 : PrimeHeightJob (wheelSubrow r 1625 1734) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1734 (2*(LegendreP2.Interval.expPoint 32 (1625*(1/2-r.tau*s115_1.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1625 1734 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L13 : PrimeHeightJob (wheelSubrow r 1734 1841) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1841 (2*(LegendreP2.Interval.expPoint 32 (1734*(1/2-r.tau*s115_1.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1734 1841 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L14 : PrimeHeightJob (wheelSubrow r 1841 1972) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 1972 (2*(LegendreP2.Interval.expPoint 32 (1841*(1/2-r.tau*s115_1.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1841 1972 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L15 : PrimeHeightJob (wheelSubrow r 1972 2112) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 2112 (2*(LegendreP2.Interval.expPoint 32 (1972*(1/2-r.tau*s115_1.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1972 2112 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L16 : PrimeHeightJob (wheelSubrow r 2112 2262) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 2262 (2*(LegendreP2.Interval.expPoint 32 (2112*(1/2-r.tau*s115_1.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2112 2262 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L17 : PrimeHeightJob (wheelSubrow r 2262 2426) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 2426 (2*(LegendreP2.Interval.expPoint 32 (2262*(1/2-r.tau*s115_1.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2262 2426 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L18 : PrimeHeightJob (wheelSubrow r 2426 2604) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 2604 (2*(LegendreP2.Interval.expPoint 32 (2426*(1/2-r.tau*s115_1.hi))).lo) 32 (Parity.pointCoef 32) (Parity.dyadicMoment 32 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2426 2604 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L19 : PrimeHeightJob (wheelSubrow r 2604 2786) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 2786 (2*(LegendreP2.Interval.expPoint 32 (2604*(1/2-r.tau*s115_1.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2604 2786 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L20 : PrimeHeightJob (wheelSubrow r 2786 2991) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 2991 (2*(LegendreP2.Interval.expPoint 32 (2786*(1/2-r.tau*s115_1.hi))).lo) 37 (Parity.pointCoef 37) (Parity.dyadicMoment 37 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2786 2991 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L21 : PrimeHeightJob (wheelSubrow r 2991 3207) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 3207 (2*(LegendreP2.Interval.expPoint 32 (2991*(1/2-r.tau*s115_1.hi))).lo) 40 (Parity.pointCoef 40) (Parity.dyadicMoment 40 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2991 3207 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L22 : PrimeHeightJob (wheelSubrow r 3207 3437) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 3437 (2*(LegendreP2.Interval.expPoint 32 (3207*(1/2-r.tau*s115_1.hi))).lo) 43 (Parity.pointCoef 43) (Parity.dyadicMoment 43 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3207 3437 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L23 : PrimeHeightJob (wheelSubrow r 3437 3688) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 3688 (2*(LegendreP2.Interval.expPoint 32 (3437*(1/2-r.tau*s115_1.hi))).lo) 46 (Parity.pointCoef 46) (Parity.dyadicMoment 46 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3437 3688 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L24 : PrimeHeightJob (wheelSubrow r 3688 3955) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 3955 (2*(LegendreP2.Interval.expPoint 32 (3688*(1/2-r.tau*s115_1.hi))).lo) 49 (Parity.pointCoef 49) (Parity.dyadicMoment 49 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3688 3955 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1L25 : PrimeHeightJob (wheelSubrow r 3955 4000) b115 s115_1 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3955*(1/2-r.tau*s115_1.hi))).lo) 53 (Parity.pointCoef 53) (Parity.dyadicMoment 53 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3955 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_1Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_1 :=
  (wheelSubrow_join r 950 1734 4000 b115 s115_1 (wheelSubrow_join r 950 1239 1734 b115 s115_1 (wheelSubrow_join r 950 1151 1239 b115 s115_1 (wheelSubrow_join r 950 1137 1151 b115 s115_1 s115_1L0 (wheelSubrow_join r 1137 1142 1151 b115 s115_1 s115_1L1 s115_1L2)) (wheelSubrow_join r 1151 1170 1239 b115 s115_1 s115_1L3 (wheelSubrow_join r 1170 1203 1239 b115 s115_1 s115_1L4 s115_1L5))) (wheelSubrow_join r 1239 1378 1734 b115 s115_1 (wheelSubrow_join r 1239 1282 1378 b115 s115_1 s115_1L6 (wheelSubrow_join r 1282 1326 1378 b115 s115_1 s115_1L7 s115_1L8)) (wheelSubrow_join r 1378 1534 1734 b115 s115_1 (wheelSubrow_join r 1378 1453 1534 b115 s115_1 s115_1L9 s115_1L10) (wheelSubrow_join r 1534 1625 1734 b115 s115_1 s115_1L11 s115_1L12)))) (wheelSubrow_join r 1734 2604 4000 b115 s115_1 (wheelSubrow_join r 1734 2112 2604 b115 s115_1 (wheelSubrow_join r 1734 1841 2112 b115 s115_1 s115_1L13 (wheelSubrow_join r 1841 1972 2112 b115 s115_1 s115_1L14 s115_1L15)) (wheelSubrow_join r 2112 2262 2604 b115 s115_1 s115_1L16 (wheelSubrow_join r 2262 2426 2604 b115 s115_1 s115_1L17 s115_1L18))) (wheelSubrow_join r 2604 3207 4000 b115 s115_1 (wheelSubrow_join r 2604 2786 3207 b115 s115_1 s115_1L19 (wheelSubrow_join r 2786 2991 3207 b115 s115_1 s115_1L20 s115_1L21)) (wheelSubrow_join r 3207 3688 4000 b115 s115_1 (wheelSubrow_join r 3207 3437 3688 b115 s115_1 s115_1L22 s115_1L23) (wheelSubrow_join r 3688 3955 4000 b115 s115_1 s115_1L24 s115_1L25)))))
private theorem s115_1Paid : PrimeHeightJob r b115 s115_1 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_1Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_1 4000 (4289/250000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_2L0 : PrimeHeightJob (wheelSubrow r 950 1151) b115 s115_2 :=
   wheelSquare_price _ _ _ 1151 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1151 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_2L1 : PrimeHeightJob (wheelSubrow r 1151 1158) b115 s115_2 :=
   wheelSquare_price _ _ _ 1158 (2*(LegendreP2.Interval.expPoint 32 (1151*(1/2-r.tau*s115_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1151 1158 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_2L2 : PrimeHeightJob (wheelSubrow r 1158 1173) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1173 (2*(LegendreP2.Interval.expPoint 32 (1158*(1/2-r.tau*s115_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1158 1173 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L3 : PrimeHeightJob (wheelSubrow r 1173 1202) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1202 (2*(LegendreP2.Interval.expPoint 32 (1173*(1/2-r.tau*s115_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1173 1202 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L4 : PrimeHeightJob (wheelSubrow r 1202 1242) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1242 (2*(LegendreP2.Interval.expPoint 32 (1202*(1/2-r.tau*s115_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1202 1242 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L5 : PrimeHeightJob (wheelSubrow r 1242 1281) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1281 (2*(LegendreP2.Interval.expPoint 32 (1242*(1/2-r.tau*s115_2.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1242 1281 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L6 : PrimeHeightJob (wheelSubrow r 1281 1332) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1332 (2*(LegendreP2.Interval.expPoint 32 (1281*(1/2-r.tau*s115_2.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1281 1332 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L7 : PrimeHeightJob (wheelSubrow r 1332 1385) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1385 (2*(LegendreP2.Interval.expPoint 32 (1332*(1/2-r.tau*s115_2.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1332 1385 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L8 : PrimeHeightJob (wheelSubrow r 1385 1457) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1457 (2*(LegendreP2.Interval.expPoint 32 (1385*(1/2-r.tau*s115_2.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1385 1457 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L9 : PrimeHeightJob (wheelSubrow r 1457 1534) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1534 (2*(LegendreP2.Interval.expPoint 32 (1457*(1/2-r.tau*s115_2.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1457 1534 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L10 : PrimeHeightJob (wheelSubrow r 1534 1620) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1620 (2*(LegendreP2.Interval.expPoint 32 (1534*(1/2-r.tau*s115_2.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1534 1620 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L11 : PrimeHeightJob (wheelSubrow r 1620 1729) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1729 (2*(LegendreP2.Interval.expPoint 32 (1620*(1/2-r.tau*s115_2.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1620 1729 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L12 : PrimeHeightJob (wheelSubrow r 1729 1848) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1848 (2*(LegendreP2.Interval.expPoint 32 (1729*(1/2-r.tau*s115_2.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1729 1848 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L13 : PrimeHeightJob (wheelSubrow r 1848 1983) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 1983 (2*(LegendreP2.Interval.expPoint 32 (1848*(1/2-r.tau*s115_2.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1848 1983 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L14 : PrimeHeightJob (wheelSubrow r 1983 2123) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 2123 (2*(LegendreP2.Interval.expPoint 32 (1983*(1/2-r.tau*s115_2.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1983 2123 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L15 : PrimeHeightJob (wheelSubrow r 2123 2270) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 2270 (2*(LegendreP2.Interval.expPoint 32 (2123*(1/2-r.tau*s115_2.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2123 2270 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L16 : PrimeHeightJob (wheelSubrow r 2270 2428) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 2428 (2*(LegendreP2.Interval.expPoint 32 (2270*(1/2-r.tau*s115_2.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2270 2428 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L17 : PrimeHeightJob (wheelSubrow r 2428 2605) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 2605 (2*(LegendreP2.Interval.expPoint 32 (2428*(1/2-r.tau*s115_2.hi))).lo) 32 (Parity.pointCoef 32) (Parity.dyadicMoment 32 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2428 2605 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L18 : PrimeHeightJob (wheelSubrow r 2605 2802) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 2802 (2*(LegendreP2.Interval.expPoint 32 (2605*(1/2-r.tau*s115_2.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2605 2802 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L19 : PrimeHeightJob (wheelSubrow r 2802 3010) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 3010 (2*(LegendreP2.Interval.expPoint 32 (2802*(1/2-r.tau*s115_2.hi))).lo) 37 (Parity.pointCoef 37) (Parity.dyadicMoment 37 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2802 3010 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L20 : PrimeHeightJob (wheelSubrow r 3010 3226) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 3226 (2*(LegendreP2.Interval.expPoint 32 (3010*(1/2-r.tau*s115_2.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3010 3226 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L21 : PrimeHeightJob (wheelSubrow r 3226 3462) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 3462 (2*(LegendreP2.Interval.expPoint 32 (3226*(1/2-r.tau*s115_2.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3226 3462 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L22 : PrimeHeightJob (wheelSubrow r 3462 3716) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 3716 (2*(LegendreP2.Interval.expPoint 32 (3462*(1/2-r.tau*s115_2.hi))).lo) 46 (Parity.pointCoef 46) (Parity.dyadicMoment 46 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3462 3716 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L23 : PrimeHeightJob (wheelSubrow r 3716 3997) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 3997 (2*(LegendreP2.Interval.expPoint 32 (3716*(1/2-r.tau*s115_2.hi))).lo) 49 (Parity.pointCoef 49) (Parity.dyadicMoment 49 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3716 3997 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2L24 : PrimeHeightJob (wheelSubrow r 3997 4000) b115 s115_2 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3997*(1/2-r.tau*s115_2.hi))).lo) 53 (Parity.pointCoef 53) (Parity.dyadicMoment 53 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3997 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_2Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_2 :=
  (wheelSubrow_join r 950 1729 4000 b115 s115_2 (wheelSubrow_join r 950 1281 1729 b115 s115_2 (wheelSubrow_join r 950 1173 1281 b115 s115_2 (wheelSubrow_join r 950 1151 1173 b115 s115_2 s115_2L0 (wheelSubrow_join r 1151 1158 1173 b115 s115_2 s115_2L1 s115_2L2)) (wheelSubrow_join r 1173 1202 1281 b115 s115_2 s115_2L3 (wheelSubrow_join r 1202 1242 1281 b115 s115_2 s115_2L4 s115_2L5))) (wheelSubrow_join r 1281 1457 1729 b115 s115_2 (wheelSubrow_join r 1281 1332 1457 b115 s115_2 s115_2L6 (wheelSubrow_join r 1332 1385 1457 b115 s115_2 s115_2L7 s115_2L8)) (wheelSubrow_join r 1457 1534 1729 b115 s115_2 s115_2L9 (wheelSubrow_join r 1534 1620 1729 b115 s115_2 s115_2L10 s115_2L11)))) (wheelSubrow_join r 1729 2605 4000 b115 s115_2 (wheelSubrow_join r 1729 2123 2605 b115 s115_2 (wheelSubrow_join r 1729 1848 2123 b115 s115_2 s115_2L12 (wheelSubrow_join r 1848 1983 2123 b115 s115_2 s115_2L13 s115_2L14)) (wheelSubrow_join r 2123 2270 2605 b115 s115_2 s115_2L15 (wheelSubrow_join r 2270 2428 2605 b115 s115_2 s115_2L16 s115_2L17))) (wheelSubrow_join r 2605 3226 4000 b115 s115_2 (wheelSubrow_join r 2605 2802 3226 b115 s115_2 s115_2L18 (wheelSubrow_join r 2802 3010 3226 b115 s115_2 s115_2L19 s115_2L20)) (wheelSubrow_join r 3226 3716 4000 b115 s115_2 (wheelSubrow_join r 3226 3462 3716 b115 s115_2 s115_2L21 s115_2L22) (wheelSubrow_join r 3716 3997 4000 b115 s115_2 s115_2L23 s115_2L24)))))
private theorem s115_2Paid : PrimeHeightJob r b115 s115_2 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_2Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_2 4000 (16947/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_3L0 : PrimeHeightJob (wheelSubrow r 950 1165) b115 s115_3 :=
   wheelSquare_price _ _ _ 1165 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1165 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_3L1 : PrimeHeightJob (wheelSubrow r 1165 1173) b115 s115_3 :=
   wheelSquare_price _ _ _ 1173 (2*(LegendreP2.Interval.expPoint 32 (1165*(1/2-r.tau*s115_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1165 1173 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_3L2 : PrimeHeightJob (wheelSubrow r 1173 1190) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1190 (2*(LegendreP2.Interval.expPoint 32 (1173*(1/2-r.tau*s115_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1173 1190 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L3 : PrimeHeightJob (wheelSubrow r 1190 1223) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1223 (2*(LegendreP2.Interval.expPoint 32 (1190*(1/2-r.tau*s115_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1190 1223 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L4 : PrimeHeightJob (wheelSubrow r 1223 1265) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1265 (2*(LegendreP2.Interval.expPoint 32 (1223*(1/2-r.tau*s115_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1223 1265 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L5 : PrimeHeightJob (wheelSubrow r 1265 1311) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1311 (2*(LegendreP2.Interval.expPoint 32 (1265*(1/2-r.tau*s115_3.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1265 1311 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L6 : PrimeHeightJob (wheelSubrow r 1311 1361) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1361 (2*(LegendreP2.Interval.expPoint 32 (1311*(1/2-r.tau*s115_3.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1311 1361 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L7 : PrimeHeightJob (wheelSubrow r 1361 1419) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1419 (2*(LegendreP2.Interval.expPoint 32 (1361*(1/2-r.tau*s115_3.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1361 1419 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L8 : PrimeHeightJob (wheelSubrow r 1419 1504) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1504 (2*(LegendreP2.Interval.expPoint 32 (1419*(1/2-r.tau*s115_3.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1419 1504 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L9 : PrimeHeightJob (wheelSubrow r 1504 1597) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1597 (2*(LegendreP2.Interval.expPoint 32 (1504*(1/2-r.tau*s115_3.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1504 1597 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L10 : PrimeHeightJob (wheelSubrow r 1597 1697) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1697 (2*(LegendreP2.Interval.expPoint 32 (1597*(1/2-r.tau*s115_3.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1597 1697 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L11 : PrimeHeightJob (wheelSubrow r 1697 1806) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1806 (2*(LegendreP2.Interval.expPoint 32 (1697*(1/2-r.tau*s115_3.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1697 1806 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L12 : PrimeHeightJob (wheelSubrow r 1806 1935) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 1935 (2*(LegendreP2.Interval.expPoint 32 (1806*(1/2-r.tau*s115_3.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1806 1935 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L13 : PrimeHeightJob (wheelSubrow r 1935 2074) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 2074 (2*(LegendreP2.Interval.expPoint 32 (1935*(1/2-r.tau*s115_3.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1935 2074 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L14 : PrimeHeightJob (wheelSubrow r 2074 2220) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 2220 (2*(LegendreP2.Interval.expPoint 32 (2074*(1/2-r.tau*s115_3.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2074 2220 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L15 : PrimeHeightJob (wheelSubrow r 2220 2378) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 2378 (2*(LegendreP2.Interval.expPoint 32 (2220*(1/2-r.tau*s115_3.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2220 2378 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L16 : PrimeHeightJob (wheelSubrow r 2378 2551) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 2551 (2*(LegendreP2.Interval.expPoint 32 (2378*(1/2-r.tau*s115_3.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2378 2551 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L17 : PrimeHeightJob (wheelSubrow r 2551 2747) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 2747 (2*(LegendreP2.Interval.expPoint 32 (2551*(1/2-r.tau*s115_3.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2551 2747 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L18 : PrimeHeightJob (wheelSubrow r 2747 2946) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 2946 (2*(LegendreP2.Interval.expPoint 32 (2747*(1/2-r.tau*s115_3.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2747 2946 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L19 : PrimeHeightJob (wheelSubrow r 2946 3171) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 3171 (2*(LegendreP2.Interval.expPoint 32 (2946*(1/2-r.tau*s115_3.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2946 3171 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L20 : PrimeHeightJob (wheelSubrow r 3171 3413) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 3413 (2*(LegendreP2.Interval.expPoint 32 (3171*(1/2-r.tau*s115_3.hi))).lo) 41 (Parity.pointCoef 41) (Parity.dyadicMoment 41 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3171 3413 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L21 : PrimeHeightJob (wheelSubrow r 3413 3667) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 3667 (2*(LegendreP2.Interval.expPoint 32 (3413*(1/2-r.tau*s115_3.hi))).lo) 44 (Parity.pointCoef 44) (Parity.dyadicMoment 44 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3413 3667 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L22 : PrimeHeightJob (wheelSubrow r 3667 3946) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 3946 (2*(LegendreP2.Interval.expPoint 32 (3667*(1/2-r.tau*s115_3.hi))).lo) 48 (Parity.pointCoef 48) (Parity.dyadicMoment 48 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3667 3946 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3L23 : PrimeHeightJob (wheelSubrow r 3946 4000) b115 s115_3 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3946*(1/2-r.tau*s115_3.hi))).lo) 51 (Parity.pointCoef 51) (Parity.dyadicMoment 51 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3946 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_3Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_3 :=
  (wheelSubrow_join r 950 1806 4000 b115 s115_3 (wheelSubrow_join r 950 1311 1806 b115 s115_3 (wheelSubrow_join r 950 1190 1311 b115 s115_3 (wheelSubrow_join r 950 1165 1190 b115 s115_3 s115_3L0 (wheelSubrow_join r 1165 1173 1190 b115 s115_3 s115_3L1 s115_3L2)) (wheelSubrow_join r 1190 1223 1311 b115 s115_3 s115_3L3 (wheelSubrow_join r 1223 1265 1311 b115 s115_3 s115_3L4 s115_3L5))) (wheelSubrow_join r 1311 1504 1806 b115 s115_3 (wheelSubrow_join r 1311 1361 1504 b115 s115_3 s115_3L6 (wheelSubrow_join r 1361 1419 1504 b115 s115_3 s115_3L7 s115_3L8)) (wheelSubrow_join r 1504 1597 1806 b115 s115_3 s115_3L9 (wheelSubrow_join r 1597 1697 1806 b115 s115_3 s115_3L10 s115_3L11)))) (wheelSubrow_join r 1806 2747 4000 b115 s115_3 (wheelSubrow_join r 1806 2220 2747 b115 s115_3 (wheelSubrow_join r 1806 1935 2220 b115 s115_3 s115_3L12 (wheelSubrow_join r 1935 2074 2220 b115 s115_3 s115_3L13 s115_3L14)) (wheelSubrow_join r 2220 2378 2747 b115 s115_3 s115_3L15 (wheelSubrow_join r 2378 2551 2747 b115 s115_3 s115_3L16 s115_3L17))) (wheelSubrow_join r 2747 3413 4000 b115 s115_3 (wheelSubrow_join r 2747 2946 3413 b115 s115_3 s115_3L18 (wheelSubrow_join r 2946 3171 3413 b115 s115_3 s115_3L19 s115_3L20)) (wheelSubrow_join r 3413 3667 4000 b115 s115_3 s115_3L21 (wheelSubrow_join r 3667 3946 4000 b115 s115_3 s115_3L22 s115_3L23)))))
private theorem s115_3Paid : PrimeHeightJob r b115 s115_3 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_3Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_3 4000 (16739/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_4L0 : PrimeHeightJob (wheelSubrow r 950 1174) b115 s115_4 :=
   wheelSquare_price _ _ _ 1174 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1174 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_4L1 : PrimeHeightJob (wheelSubrow r 1174 1185) b115 s115_4 :=
   wheelSquare_price _ _ _ 1185 (2*(LegendreP2.Interval.expPoint 32 (1174*(1/2-r.tau*s115_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1174 1185 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_4L2 : PrimeHeightJob (wheelSubrow r 1185 1197) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1197 (2*(LegendreP2.Interval.expPoint 32 (1185*(1/2-r.tau*s115_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1185 1197 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L3 : PrimeHeightJob (wheelSubrow r 1197 1222) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1222 (2*(LegendreP2.Interval.expPoint 32 (1197*(1/2-r.tau*s115_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1197 1222 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L4 : PrimeHeightJob (wheelSubrow r 1222 1260) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1260 (2*(LegendreP2.Interval.expPoint 32 (1222*(1/2-r.tau*s115_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1222 1260 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L5 : PrimeHeightJob (wheelSubrow r 1260 1295) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1295 (2*(LegendreP2.Interval.expPoint 32 (1260*(1/2-r.tau*s115_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1260 1295 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L6 : PrimeHeightJob (wheelSubrow r 1295 1344) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1344 (2*(LegendreP2.Interval.expPoint 32 (1295*(1/2-r.tau*s115_4.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1295 1344 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L7 : PrimeHeightJob (wheelSubrow r 1344 1385) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1385 (2*(LegendreP2.Interval.expPoint 32 (1344*(1/2-r.tau*s115_4.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1344 1385 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L8 : PrimeHeightJob (wheelSubrow r 1385 1441) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1441 (2*(LegendreP2.Interval.expPoint 32 (1385*(1/2-r.tau*s115_4.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1385 1441 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L9 : PrimeHeightJob (wheelSubrow r 1441 1525) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1525 (2*(LegendreP2.Interval.expPoint 32 (1441*(1/2-r.tau*s115_4.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1441 1525 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L10 : PrimeHeightJob (wheelSubrow r 1525 1616) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1616 (2*(LegendreP2.Interval.expPoint 32 (1525*(1/2-r.tau*s115_4.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1525 1616 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L11 : PrimeHeightJob (wheelSubrow r 1616 1714) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1714 (2*(LegendreP2.Interval.expPoint 32 (1616*(1/2-r.tau*s115_4.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1616 1714 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L12 : PrimeHeightJob (wheelSubrow r 1714 1822) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1822 (2*(LegendreP2.Interval.expPoint 32 (1714*(1/2-r.tau*s115_4.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1714 1822 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L13 : PrimeHeightJob (wheelSubrow r 1822 1948) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 1948 (2*(LegendreP2.Interval.expPoint 32 (1822*(1/2-r.tau*s115_4.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1822 1948 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L14 : PrimeHeightJob (wheelSubrow r 1948 2077) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 2077 (2*(LegendreP2.Interval.expPoint 32 (1948*(1/2-r.tau*s115_4.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1948 2077 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L15 : PrimeHeightJob (wheelSubrow r 2077 2224) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 2224 (2*(LegendreP2.Interval.expPoint 32 (2077*(1/2-r.tau*s115_4.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2077 2224 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L16 : PrimeHeightJob (wheelSubrow r 2224 2386) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 2386 (2*(LegendreP2.Interval.expPoint 32 (2224*(1/2-r.tau*s115_4.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2224 2386 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L17 : PrimeHeightJob (wheelSubrow r 2386 2558) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 2558 (2*(LegendreP2.Interval.expPoint 32 (2386*(1/2-r.tau*s115_4.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2386 2558 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L18 : PrimeHeightJob (wheelSubrow r 2558 2739) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 2739 (2*(LegendreP2.Interval.expPoint 32 (2558*(1/2-r.tau*s115_4.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2558 2739 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L19 : PrimeHeightJob (wheelSubrow r 2739 2943) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 2943 (2*(LegendreP2.Interval.expPoint 32 (2739*(1/2-r.tau*s115_4.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2739 2943 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L20 : PrimeHeightJob (wheelSubrow r 2943 3156) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 3156 (2*(LegendreP2.Interval.expPoint 32 (2943*(1/2-r.tau*s115_4.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2943 3156 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L21 : PrimeHeightJob (wheelSubrow r 3156 3381) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 3381 (2*(LegendreP2.Interval.expPoint 32 (3156*(1/2-r.tau*s115_4.hi))).lo) 40 (Parity.pointCoef 40) (Parity.dyadicMoment 40 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3156 3381 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L22 : PrimeHeightJob (wheelSubrow r 3381 3623) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 3623 (2*(LegendreP2.Interval.expPoint 32 (3381*(1/2-r.tau*s115_4.hi))).lo) 43 (Parity.pointCoef 43) (Parity.dyadicMoment 43 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3381 3623 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L23 : PrimeHeightJob (wheelSubrow r 3623 3885) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 3885 (2*(LegendreP2.Interval.expPoint 32 (3623*(1/2-r.tau*s115_4.hi))).lo) 47 (Parity.pointCoef 47) (Parity.dyadicMoment 47 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3623 3885 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4L24 : PrimeHeightJob (wheelSubrow r 3885 4000) b115 s115_4 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3885*(1/2-r.tau*s115_4.hi))).lo) 50 (Parity.pointCoef 50) (Parity.dyadicMoment 50 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3885 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_4Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_4 :=
  (wheelSubrow_join r 950 1714 4000 b115 s115_4 (wheelSubrow_join r 950 1295 1714 b115 s115_4 (wheelSubrow_join r 950 1197 1295 b115 s115_4 (wheelSubrow_join r 950 1174 1197 b115 s115_4 s115_4L0 (wheelSubrow_join r 1174 1185 1197 b115 s115_4 s115_4L1 s115_4L2)) (wheelSubrow_join r 1197 1222 1295 b115 s115_4 s115_4L3 (wheelSubrow_join r 1222 1260 1295 b115 s115_4 s115_4L4 s115_4L5))) (wheelSubrow_join r 1295 1441 1714 b115 s115_4 (wheelSubrow_join r 1295 1344 1441 b115 s115_4 s115_4L6 (wheelSubrow_join r 1344 1385 1441 b115 s115_4 s115_4L7 s115_4L8)) (wheelSubrow_join r 1441 1525 1714 b115 s115_4 s115_4L9 (wheelSubrow_join r 1525 1616 1714 b115 s115_4 s115_4L10 s115_4L11)))) (wheelSubrow_join r 1714 2558 4000 b115 s115_4 (wheelSubrow_join r 1714 2077 2558 b115 s115_4 (wheelSubrow_join r 1714 1822 2077 b115 s115_4 s115_4L12 (wheelSubrow_join r 1822 1948 2077 b115 s115_4 s115_4L13 s115_4L14)) (wheelSubrow_join r 2077 2224 2558 b115 s115_4 s115_4L15 (wheelSubrow_join r 2224 2386 2558 b115 s115_4 s115_4L16 s115_4L17))) (wheelSubrow_join r 2558 3156 4000 b115 s115_4 (wheelSubrow_join r 2558 2739 3156 b115 s115_4 s115_4L18 (wheelSubrow_join r 2739 2943 3156 b115 s115_4 s115_4L19 s115_4L20)) (wheelSubrow_join r 3156 3623 4000 b115 s115_4 (wheelSubrow_join r 3156 3381 3623 b115 s115_4 s115_4L21 s115_4L22) (wheelSubrow_join r 3623 3885 4000 b115 s115_4 s115_4L23 s115_4L24)))))
private theorem s115_4Paid : PrimeHeightJob r b115 s115_4 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_4Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_4 4000 (16531/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_5L0 : PrimeHeightJob (wheelSubrow r 950 1185) b115 s115_5 :=
   wheelSquare_price _ _ _ 1185 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1185 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_5L1 : PrimeHeightJob (wheelSubrow r 1185 1198) b115 s115_5 :=
   wheelSquare_price _ _ _ 1198 (2*(LegendreP2.Interval.expPoint 32 (1185*(1/2-r.tau*s115_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1185 1198 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_5L2 : PrimeHeightJob (wheelSubrow r 1198 1207) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1207 (2*(LegendreP2.Interval.expPoint 32 (1198*(1/2-r.tau*s115_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1198 1207 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L3 : PrimeHeightJob (wheelSubrow r 1207 1226) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1226 (2*(LegendreP2.Interval.expPoint 32 (1207*(1/2-r.tau*s115_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1207 1226 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L4 : PrimeHeightJob (wheelSubrow r 1226 1259) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1259 (2*(LegendreP2.Interval.expPoint 32 (1226*(1/2-r.tau*s115_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1226 1259 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L5 : PrimeHeightJob (wheelSubrow r 1259 1297) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1297 (2*(LegendreP2.Interval.expPoint 32 (1259*(1/2-r.tau*s115_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1259 1297 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L6 : PrimeHeightJob (wheelSubrow r 1297 1340) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1340 (2*(LegendreP2.Interval.expPoint 32 (1297*(1/2-r.tau*s115_5.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1297 1340 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L7 : PrimeHeightJob (wheelSubrow r 1340 1387) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1387 (2*(LegendreP2.Interval.expPoint 32 (1340*(1/2-r.tau*s115_5.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1340 1387 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L8 : PrimeHeightJob (wheelSubrow r 1387 1441) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1441 (2*(LegendreP2.Interval.expPoint 32 (1387*(1/2-r.tau*s115_5.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1387 1441 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L9 : PrimeHeightJob (wheelSubrow r 1441 1516) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1516 (2*(LegendreP2.Interval.expPoint 32 (1441*(1/2-r.tau*s115_5.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1441 1516 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L10 : PrimeHeightJob (wheelSubrow r 1516 1595) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1595 (2*(LegendreP2.Interval.expPoint 32 (1516*(1/2-r.tau*s115_5.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1516 1595 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L11 : PrimeHeightJob (wheelSubrow r 1595 1683) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1683 (2*(LegendreP2.Interval.expPoint 32 (1595*(1/2-r.tau*s115_5.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1595 1683 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L12 : PrimeHeightJob (wheelSubrow r 1683 1794) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1794 (2*(LegendreP2.Interval.expPoint 32 (1683*(1/2-r.tau*s115_5.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1683 1794 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L13 : PrimeHeightJob (wheelSubrow r 1794 1913) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 1913 (2*(LegendreP2.Interval.expPoint 32 (1794*(1/2-r.tau*s115_5.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1794 1913 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L14 : PrimeHeightJob (wheelSubrow r 1913 2047) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 2047 (2*(LegendreP2.Interval.expPoint 32 (1913*(1/2-r.tau*s115_5.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1913 2047 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L15 : PrimeHeightJob (wheelSubrow r 2047 2180) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 2180 (2*(LegendreP2.Interval.expPoint 32 (2047*(1/2-r.tau*s115_5.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2047 2180 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L16 : PrimeHeightJob (wheelSubrow r 2180 2335) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 2335 (2*(LegendreP2.Interval.expPoint 32 (2180*(1/2-r.tau*s115_5.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2180 2335 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L17 : PrimeHeightJob (wheelSubrow r 2335 2501) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 2501 (2*(LegendreP2.Interval.expPoint 32 (2335*(1/2-r.tau*s115_5.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2335 2501 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L18 : PrimeHeightJob (wheelSubrow r 2501 2675) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 2675 (2*(LegendreP2.Interval.expPoint 32 (2501*(1/2-r.tau*s115_5.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2501 2675 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L19 : PrimeHeightJob (wheelSubrow r 2675 2866) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 2866 (2*(LegendreP2.Interval.expPoint 32 (2675*(1/2-r.tau*s115_5.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2675 2866 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L20 : PrimeHeightJob (wheelSubrow r 2866 3074) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 3074 (2*(LegendreP2.Interval.expPoint 32 (2866*(1/2-r.tau*s115_5.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2866 3074 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L21 : PrimeHeightJob (wheelSubrow r 3074 3299) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 3299 (2*(LegendreP2.Interval.expPoint 32 (3074*(1/2-r.tau*s115_5.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3074 3299 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L22 : PrimeHeightJob (wheelSubrow r 3299 3539) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 3539 (2*(LegendreP2.Interval.expPoint 32 (3299*(1/2-r.tau*s115_5.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3299 3539 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L23 : PrimeHeightJob (wheelSubrow r 3539 3798) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 3798 (2*(LegendreP2.Interval.expPoint 32 (3539*(1/2-r.tau*s115_5.hi))).lo) 45 (Parity.pointCoef 45) (Parity.dyadicMoment 45 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3539 3798 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5L24 : PrimeHeightJob (wheelSubrow r 3798 4000) b115 s115_5 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3798*(1/2-r.tau*s115_5.hi))).lo) 48 (Parity.pointCoef 48) (Parity.dyadicMoment 48 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3798 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_5Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_5 :=
  (wheelSubrow_join r 950 1683 4000 b115 s115_5 (wheelSubrow_join r 950 1297 1683 b115 s115_5 (wheelSubrow_join r 950 1207 1297 b115 s115_5 (wheelSubrow_join r 950 1185 1207 b115 s115_5 s115_5L0 (wheelSubrow_join r 1185 1198 1207 b115 s115_5 s115_5L1 s115_5L2)) (wheelSubrow_join r 1207 1226 1297 b115 s115_5 s115_5L3 (wheelSubrow_join r 1226 1259 1297 b115 s115_5 s115_5L4 s115_5L5))) (wheelSubrow_join r 1297 1441 1683 b115 s115_5 (wheelSubrow_join r 1297 1340 1441 b115 s115_5 s115_5L6 (wheelSubrow_join r 1340 1387 1441 b115 s115_5 s115_5L7 s115_5L8)) (wheelSubrow_join r 1441 1516 1683 b115 s115_5 s115_5L9 (wheelSubrow_join r 1516 1595 1683 b115 s115_5 s115_5L10 s115_5L11)))) (wheelSubrow_join r 1683 2501 4000 b115 s115_5 (wheelSubrow_join r 1683 2047 2501 b115 s115_5 (wheelSubrow_join r 1683 1794 2047 b115 s115_5 s115_5L12 (wheelSubrow_join r 1794 1913 2047 b115 s115_5 s115_5L13 s115_5L14)) (wheelSubrow_join r 2047 2180 2501 b115 s115_5 s115_5L15 (wheelSubrow_join r 2180 2335 2501 b115 s115_5 s115_5L16 s115_5L17))) (wheelSubrow_join r 2501 3074 4000 b115 s115_5 (wheelSubrow_join r 2501 2675 3074 b115 s115_5 s115_5L18 (wheelSubrow_join r 2675 2866 3074 b115 s115_5 s115_5L19 s115_5L20)) (wheelSubrow_join r 3074 3539 4000 b115 s115_5 (wheelSubrow_join r 3074 3299 3539 b115 s115_5 s115_5L21 s115_5L22) (wheelSubrow_join r 3539 3798 4000 b115 s115_5 s115_5L23 s115_5L24)))))
private theorem s115_5Paid : PrimeHeightJob r b115 s115_5 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_5Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_5 4000 (8161/500000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_6L0 : PrimeHeightJob (wheelSubrow r 950 1197) b115 s115_6 :=
   wheelSquare_price _ _ _ 1197 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1197 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_6L1 : PrimeHeightJob (wheelSubrow r 1197 1214) b115 s115_6 :=
   wheelSquare_price _ _ _ 1214 (2*(LegendreP2.Interval.expPoint 32 (1197*(1/2-r.tau*s115_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1197 1214 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_6L2 : PrimeHeightJob (wheelSubrow r 1214 1225) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1225 (2*(LegendreP2.Interval.expPoint 32 (1214*(1/2-r.tau*s115_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1214 1225 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L3 : PrimeHeightJob (wheelSubrow r 1225 1248) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1248 (2*(LegendreP2.Interval.expPoint 32 (1225*(1/2-r.tau*s115_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1225 1248 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L4 : PrimeHeightJob (wheelSubrow r 1248 1285) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1285 (2*(LegendreP2.Interval.expPoint 32 (1248*(1/2-r.tau*s115_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1248 1285 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L5 : PrimeHeightJob (wheelSubrow r 1285 1323) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1323 (2*(LegendreP2.Interval.expPoint 32 (1285*(1/2-r.tau*s115_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1285 1323 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L6 : PrimeHeightJob (wheelSubrow r 1323 1372) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1372 (2*(LegendreP2.Interval.expPoint 32 (1323*(1/2-r.tau*s115_6.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1323 1372 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L7 : PrimeHeightJob (wheelSubrow r 1372 1416) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1416 (2*(LegendreP2.Interval.expPoint 32 (1372*(1/2-r.tau*s115_6.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1372 1416 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L8 : PrimeHeightJob (wheelSubrow r 1416 1473) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1473 (2*(LegendreP2.Interval.expPoint 32 (1416*(1/2-r.tau*s115_6.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1416 1473 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L9 : PrimeHeightJob (wheelSubrow r 1473 1558) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1558 (2*(LegendreP2.Interval.expPoint 32 (1473*(1/2-r.tau*s115_6.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1473 1558 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L10 : PrimeHeightJob (wheelSubrow r 1558 1650) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1650 (2*(LegendreP2.Interval.expPoint 32 (1558*(1/2-r.tau*s115_6.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1558 1650 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L11 : PrimeHeightJob (wheelSubrow r 1650 1751) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1751 (2*(LegendreP2.Interval.expPoint 32 (1650*(1/2-r.tau*s115_6.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1650 1751 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L12 : PrimeHeightJob (wheelSubrow r 1751 1863) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1863 (2*(LegendreP2.Interval.expPoint 32 (1751*(1/2-r.tau*s115_6.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1751 1863 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L13 : PrimeHeightJob (wheelSubrow r 1863 1990) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 1990 (2*(LegendreP2.Interval.expPoint 32 (1863*(1/2-r.tau*s115_6.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1863 1990 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L14 : PrimeHeightJob (wheelSubrow r 1990 2123) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 2123 (2*(LegendreP2.Interval.expPoint 32 (1990*(1/2-r.tau*s115_6.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1990 2123 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L15 : PrimeHeightJob (wheelSubrow r 2123 2275) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 2275 (2*(LegendreP2.Interval.expPoint 32 (2123*(1/2-r.tau*s115_6.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2123 2275 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L16 : PrimeHeightJob (wheelSubrow r 2275 2441) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 2441 (2*(LegendreP2.Interval.expPoint 32 (2275*(1/2-r.tau*s115_6.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2275 2441 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L17 : PrimeHeightJob (wheelSubrow r 2441 2618) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 2618 (2*(LegendreP2.Interval.expPoint 32 (2441*(1/2-r.tau*s115_6.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2441 2618 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L18 : PrimeHeightJob (wheelSubrow r 2618 2799) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 2799 (2*(LegendreP2.Interval.expPoint 32 (2618*(1/2-r.tau*s115_6.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2618 2799 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L19 : PrimeHeightJob (wheelSubrow r 2799 3006) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 3006 (2*(LegendreP2.Interval.expPoint 32 (2799*(1/2-r.tau*s115_6.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2799 3006 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L20 : PrimeHeightJob (wheelSubrow r 3006 3216) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 3216 (2*(LegendreP2.Interval.expPoint 32 (3006*(1/2-r.tau*s115_6.hi))).lo) 37 (Parity.pointCoef 37) (Parity.dyadicMoment 37 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3006 3216 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L21 : PrimeHeightJob (wheelSubrow r 3216 3452) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 3452 (2*(LegendreP2.Interval.expPoint 32 (3216*(1/2-r.tau*s115_6.hi))).lo) 40 (Parity.pointCoef 40) (Parity.dyadicMoment 40 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3216 3452 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L22 : PrimeHeightJob (wheelSubrow r 3452 3704) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 3704 (2*(LegendreP2.Interval.expPoint 32 (3452*(1/2-r.tau*s115_6.hi))).lo) 43 (Parity.pointCoef 43) (Parity.dyadicMoment 43 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3452 3704 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L23 : PrimeHeightJob (wheelSubrow r 3704 3966) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 3966 (2*(LegendreP2.Interval.expPoint 32 (3704*(1/2-r.tau*s115_6.hi))).lo) 46 (Parity.pointCoef 46) (Parity.dyadicMoment 46 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3704 3966 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6L24 : PrimeHeightJob (wheelSubrow r 3966 4000) b115 s115_6 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3966*(1/2-r.tau*s115_6.hi))).lo) 50 (Parity.pointCoef 50) (Parity.dyadicMoment 50 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3966 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_6Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_6 :=
  (wheelSubrow_join r 950 1751 4000 b115 s115_6 (wheelSubrow_join r 950 1323 1751 b115 s115_6 (wheelSubrow_join r 950 1225 1323 b115 s115_6 (wheelSubrow_join r 950 1197 1225 b115 s115_6 s115_6L0 (wheelSubrow_join r 1197 1214 1225 b115 s115_6 s115_6L1 s115_6L2)) (wheelSubrow_join r 1225 1248 1323 b115 s115_6 s115_6L3 (wheelSubrow_join r 1248 1285 1323 b115 s115_6 s115_6L4 s115_6L5))) (wheelSubrow_join r 1323 1473 1751 b115 s115_6 (wheelSubrow_join r 1323 1372 1473 b115 s115_6 s115_6L6 (wheelSubrow_join r 1372 1416 1473 b115 s115_6 s115_6L7 s115_6L8)) (wheelSubrow_join r 1473 1558 1751 b115 s115_6 s115_6L9 (wheelSubrow_join r 1558 1650 1751 b115 s115_6 s115_6L10 s115_6L11)))) (wheelSubrow_join r 1751 2618 4000 b115 s115_6 (wheelSubrow_join r 1751 2123 2618 b115 s115_6 (wheelSubrow_join r 1751 1863 2123 b115 s115_6 s115_6L12 (wheelSubrow_join r 1863 1990 2123 b115 s115_6 s115_6L13 s115_6L14)) (wheelSubrow_join r 2123 2275 2618 b115 s115_6 s115_6L15 (wheelSubrow_join r 2275 2441 2618 b115 s115_6 s115_6L16 s115_6L17))) (wheelSubrow_join r 2618 3216 4000 b115 s115_6 (wheelSubrow_join r 2618 2799 3216 b115 s115_6 s115_6L18 (wheelSubrow_join r 2799 3006 3216 b115 s115_6 s115_6L19 s115_6L20)) (wheelSubrow_join r 3216 3704 4000 b115 s115_6 (wheelSubrow_join r 3216 3452 3704 b115 s115_6 s115_6L21 s115_6L22) (wheelSubrow_join r 3704 3966 4000 b115 s115_6 s115_6L23 s115_6L24)))))
private theorem s115_6Paid : PrimeHeightJob r b115 s115_6 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_6Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_6 4000 (8057/500000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_7L0 : PrimeHeightJob (wheelSubrow r 950 1209) b115 s115_7 :=
   wheelSquare_price _ _ _ 1209 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1209 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_7L1 : PrimeHeightJob (wheelSubrow r 1209 1230) b115 s115_7 :=
   wheelSquare_price _ _ _ 1230 (2*(LegendreP2.Interval.expPoint 32 (1209*(1/2-r.tau*s115_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1209 1230 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_7L2 : PrimeHeightJob (wheelSubrow r 1230 1243) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1243 (2*(LegendreP2.Interval.expPoint 32 (1230*(1/2-r.tau*s115_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1230 1243 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L3 : PrimeHeightJob (wheelSubrow r 1243 1269) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1269 (2*(LegendreP2.Interval.expPoint 32 (1243*(1/2-r.tau*s115_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1243 1269 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L4 : PrimeHeightJob (wheelSubrow r 1269 1309) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1309 (2*(LegendreP2.Interval.expPoint 32 (1269*(1/2-r.tau*s115_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1269 1309 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L5 : PrimeHeightJob (wheelSubrow r 1309 1346) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1346 (2*(LegendreP2.Interval.expPoint 32 (1309*(1/2-r.tau*s115_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1309 1346 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L6 : PrimeHeightJob (wheelSubrow r 1346 1398) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1398 (2*(LegendreP2.Interval.expPoint 32 (1346*(1/2-r.tau*s115_7.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1346 1398 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L7 : PrimeHeightJob (wheelSubrow r 1398 1443) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1443 (2*(LegendreP2.Interval.expPoint 32 (1398*(1/2-r.tau*s115_7.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1398 1443 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L8 : PrimeHeightJob (wheelSubrow r 1443 1501) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1501 (2*(LegendreP2.Interval.expPoint 32 (1443*(1/2-r.tau*s115_7.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1443 1501 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L9 : PrimeHeightJob (wheelSubrow r 1501 1590) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1590 (2*(LegendreP2.Interval.expPoint 32 (1501*(1/2-r.tau*s115_7.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1501 1590 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L10 : PrimeHeightJob (wheelSubrow r 1590 1686) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1686 (2*(LegendreP2.Interval.expPoint 32 (1590*(1/2-r.tau*s115_7.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1590 1686 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L11 : PrimeHeightJob (wheelSubrow r 1686 1786) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1786 (2*(LegendreP2.Interval.expPoint 32 (1686*(1/2-r.tau*s115_7.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1686 1786 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L12 : PrimeHeightJob (wheelSubrow r 1786 1897) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 1897 (2*(LegendreP2.Interval.expPoint 32 (1786*(1/2-r.tau*s115_7.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1786 1897 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L13 : PrimeHeightJob (wheelSubrow r 1897 2029) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 2029 (2*(LegendreP2.Interval.expPoint 32 (1897*(1/2-r.tau*s115_7.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1897 2029 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L14 : PrimeHeightJob (wheelSubrow r 2029 2169) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 2169 (2*(LegendreP2.Interval.expPoint 32 (2029*(1/2-r.tau*s115_7.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2029 2169 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L15 : PrimeHeightJob (wheelSubrow r 2169 2318) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 2318 (2*(LegendreP2.Interval.expPoint 32 (2169*(1/2-r.tau*s115_7.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2169 2318 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L16 : PrimeHeightJob (wheelSubrow r 2318 2485) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 2485 (2*(LegendreP2.Interval.expPoint 32 (2318*(1/2-r.tau*s115_7.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2318 2485 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L17 : PrimeHeightJob (wheelSubrow r 2485 2661) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 2661 (2*(LegendreP2.Interval.expPoint 32 (2485*(1/2-r.tau*s115_7.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2485 2661 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L18 : PrimeHeightJob (wheelSubrow r 2661 2854) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 2854 (2*(LegendreP2.Interval.expPoint 32 (2661*(1/2-r.tau*s115_7.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2661 2854 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L19 : PrimeHeightJob (wheelSubrow r 2854 3067) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 3067 (2*(LegendreP2.Interval.expPoint 32 (2854*(1/2-r.tau*s115_7.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2854 3067 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L20 : PrimeHeightJob (wheelSubrow r 3067 3295) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 3295 (2*(LegendreP2.Interval.expPoint 32 (3067*(1/2-r.tau*s115_7.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3067 3295 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L21 : PrimeHeightJob (wheelSubrow r 3295 3537) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 3537 (2*(LegendreP2.Interval.expPoint 32 (3295*(1/2-r.tau*s115_7.hi))).lo) 41 (Parity.pointCoef 41) (Parity.dyadicMoment 41 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3295 3537 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L22 : PrimeHeightJob (wheelSubrow r 3537 3799) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 3799 (2*(LegendreP2.Interval.expPoint 32 (3537*(1/2-r.tau*s115_7.hi))).lo) 44 (Parity.pointCoef 44) (Parity.dyadicMoment 44 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3537 3799 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7L23 : PrimeHeightJob (wheelSubrow r 3799 4000) b115 s115_7 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3799*(1/2-r.tau*s115_7.hi))).lo) 47 (Parity.pointCoef 47) (Parity.dyadicMoment 47 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3799 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_7Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_7 :=
  (wheelSubrow_join r 950 1786 4000 b115 s115_7 (wheelSubrow_join r 950 1346 1786 b115 s115_7 (wheelSubrow_join r 950 1243 1346 b115 s115_7 (wheelSubrow_join r 950 1209 1243 b115 s115_7 s115_7L0 (wheelSubrow_join r 1209 1230 1243 b115 s115_7 s115_7L1 s115_7L2)) (wheelSubrow_join r 1243 1269 1346 b115 s115_7 s115_7L3 (wheelSubrow_join r 1269 1309 1346 b115 s115_7 s115_7L4 s115_7L5))) (wheelSubrow_join r 1346 1501 1786 b115 s115_7 (wheelSubrow_join r 1346 1398 1501 b115 s115_7 s115_7L6 (wheelSubrow_join r 1398 1443 1501 b115 s115_7 s115_7L7 s115_7L8)) (wheelSubrow_join r 1501 1590 1786 b115 s115_7 s115_7L9 (wheelSubrow_join r 1590 1686 1786 b115 s115_7 s115_7L10 s115_7L11)))) (wheelSubrow_join r 1786 2661 4000 b115 s115_7 (wheelSubrow_join r 1786 2169 2661 b115 s115_7 (wheelSubrow_join r 1786 1897 2169 b115 s115_7 s115_7L12 (wheelSubrow_join r 1897 2029 2169 b115 s115_7 s115_7L13 s115_7L14)) (wheelSubrow_join r 2169 2318 2661 b115 s115_7 s115_7L15 (wheelSubrow_join r 2318 2485 2661 b115 s115_7 s115_7L16 s115_7L17))) (wheelSubrow_join r 2661 3295 4000 b115 s115_7 (wheelSubrow_join r 2661 2854 3295 b115 s115_7 s115_7L18 (wheelSubrow_join r 2854 3067 3295 b115 s115_7 s115_7L19 s115_7L20)) (wheelSubrow_join r 3295 3537 4000 b115 s115_7 s115_7L21 (wheelSubrow_join r 3537 3799 4000 b115 s115_7 s115_7L22 s115_7L23)))))
private theorem s115_7Paid : PrimeHeightJob r b115 s115_7 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_7Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_7 4000 (7953/500000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_8L0 : PrimeHeightJob (wheelSubrow r 950 1219) b115 s115_8 :=
   wheelSquare_price _ _ _ 1219 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1219 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_8L1 : PrimeHeightJob (wheelSubrow r 1219 1246) b115 s115_8 :=
   wheelSquare_price _ _ _ 1246 (2*(LegendreP2.Interval.expPoint 32 (1219*(1/2-r.tau*s115_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1219 1246 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_8L2 : PrimeHeightJob (wheelSubrow r 1246 1260) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1260 (2*(LegendreP2.Interval.expPoint 32 (1246*(1/2-r.tau*s115_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1246 1260 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L3 : PrimeHeightJob (wheelSubrow r 1260 1288) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1288 (2*(LegendreP2.Interval.expPoint 32 (1260*(1/2-r.tau*s115_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1260 1288 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L4 : PrimeHeightJob (wheelSubrow r 1288 1330) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1330 (2*(LegendreP2.Interval.expPoint 32 (1288*(1/2-r.tau*s115_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1288 1330 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L5 : PrimeHeightJob (wheelSubrow r 1330 1366) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1366 (2*(LegendreP2.Interval.expPoint 32 (1330*(1/2-r.tau*s115_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1330 1366 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L6 : PrimeHeightJob (wheelSubrow r 1366 1419) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1419 (2*(LegendreP2.Interval.expPoint 32 (1366*(1/2-r.tau*s115_8.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1366 1419 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L7 : PrimeHeightJob (wheelSubrow r 1419 1467) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1467 (2*(LegendreP2.Interval.expPoint 32 (1419*(1/2-r.tau*s115_8.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1419 1467 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L8 : PrimeHeightJob (wheelSubrow r 1467 1525) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1525 (2*(LegendreP2.Interval.expPoint 32 (1467*(1/2-r.tau*s115_8.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1467 1525 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L9 : PrimeHeightJob (wheelSubrow r 1525 1616) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1616 (2*(LegendreP2.Interval.expPoint 32 (1525*(1/2-r.tau*s115_8.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1525 1616 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L10 : PrimeHeightJob (wheelSubrow r 1616 1713) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1713 (2*(LegendreP2.Interval.expPoint 32 (1616*(1/2-r.tau*s115_8.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1616 1713 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L11 : PrimeHeightJob (wheelSubrow r 1713 1813) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1813 (2*(LegendreP2.Interval.expPoint 32 (1713*(1/2-r.tau*s115_8.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1713 1813 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L12 : PrimeHeightJob (wheelSubrow r 1813 1930) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 1930 (2*(LegendreP2.Interval.expPoint 32 (1813*(1/2-r.tau*s115_8.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1813 1930 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L13 : PrimeHeightJob (wheelSubrow r 1930 2064) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 2064 (2*(LegendreP2.Interval.expPoint 32 (1930*(1/2-r.tau*s115_8.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1930 2064 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L14 : PrimeHeightJob (wheelSubrow r 2064 2211) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 2211 (2*(LegendreP2.Interval.expPoint 32 (2064*(1/2-r.tau*s115_8.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2064 2211 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L15 : PrimeHeightJob (wheelSubrow r 2211 2366) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 2366 (2*(LegendreP2.Interval.expPoint 32 (2211*(1/2-r.tau*s115_8.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2211 2366 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L16 : PrimeHeightJob (wheelSubrow r 2366 2529) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 2529 (2*(LegendreP2.Interval.expPoint 32 (2366*(1/2-r.tau*s115_8.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2366 2529 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L17 : PrimeHeightJob (wheelSubrow r 2529 2708) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 2708 (2*(LegendreP2.Interval.expPoint 32 (2529*(1/2-r.tau*s115_8.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2529 2708 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L18 : PrimeHeightJob (wheelSubrow r 2708 2910) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 2910 (2*(LegendreP2.Interval.expPoint 32 (2708*(1/2-r.tau*s115_8.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2708 2910 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L19 : PrimeHeightJob (wheelSubrow r 2910 3121) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 3121 (2*(LegendreP2.Interval.expPoint 32 (2910*(1/2-r.tau*s115_8.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2910 3121 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L20 : PrimeHeightJob (wheelSubrow r 3121 3355) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 3355 (2*(LegendreP2.Interval.expPoint 32 (3121*(1/2-r.tau*s115_8.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3121 3355 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L21 : PrimeHeightJob (wheelSubrow r 3355 3607) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 3607 (2*(LegendreP2.Interval.expPoint 32 (3355*(1/2-r.tau*s115_8.hi))).lo) 41 (Parity.pointCoef 41) (Parity.dyadicMoment 41 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3355 3607 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L22 : PrimeHeightJob (wheelSubrow r 3607 3877) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 3877 (2*(LegendreP2.Interval.expPoint 32 (3607*(1/2-r.tau*s115_8.hi))).lo) 44 (Parity.pointCoef 44) (Parity.dyadicMoment 44 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3607 3877 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8L23 : PrimeHeightJob (wheelSubrow r 3877 4000) b115 s115_8 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3877*(1/2-r.tau*s115_8.hi))).lo) 47 (Parity.pointCoef 47) (Parity.dyadicMoment 47 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3877 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_8Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_8 :=
  (wheelSubrow_join r 950 1813 4000 b115 s115_8 (wheelSubrow_join r 950 1366 1813 b115 s115_8 (wheelSubrow_join r 950 1260 1366 b115 s115_8 (wheelSubrow_join r 950 1219 1260 b115 s115_8 s115_8L0 (wheelSubrow_join r 1219 1246 1260 b115 s115_8 s115_8L1 s115_8L2)) (wheelSubrow_join r 1260 1288 1366 b115 s115_8 s115_8L3 (wheelSubrow_join r 1288 1330 1366 b115 s115_8 s115_8L4 s115_8L5))) (wheelSubrow_join r 1366 1525 1813 b115 s115_8 (wheelSubrow_join r 1366 1419 1525 b115 s115_8 s115_8L6 (wheelSubrow_join r 1419 1467 1525 b115 s115_8 s115_8L7 s115_8L8)) (wheelSubrow_join r 1525 1616 1813 b115 s115_8 s115_8L9 (wheelSubrow_join r 1616 1713 1813 b115 s115_8 s115_8L10 s115_8L11)))) (wheelSubrow_join r 1813 2708 4000 b115 s115_8 (wheelSubrow_join r 1813 2211 2708 b115 s115_8 (wheelSubrow_join r 1813 1930 2211 b115 s115_8 s115_8L12 (wheelSubrow_join r 1930 2064 2211 b115 s115_8 s115_8L13 s115_8L14)) (wheelSubrow_join r 2211 2366 2708 b115 s115_8 s115_8L15 (wheelSubrow_join r 2366 2529 2708 b115 s115_8 s115_8L16 s115_8L17))) (wheelSubrow_join r 2708 3355 4000 b115 s115_8 (wheelSubrow_join r 2708 2910 3355 b115 s115_8 s115_8L18 (wheelSubrow_join r 2910 3121 3355 b115 s115_8 s115_8L19 s115_8L20)) (wheelSubrow_join r 3355 3607 4000 b115 s115_8 s115_8L21 (wheelSubrow_join r 3607 3877 4000 b115 s115_8 s115_8L22 s115_8L23)))))
private theorem s115_8Paid : PrimeHeightJob r b115 s115_8 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_8Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_8 4000 (15697/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_9L0 : PrimeHeightJob (wheelSubrow r 950 1229) b115 s115_9 :=
   wheelSquare_price _ _ _ 1229 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1229 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_9L1 : PrimeHeightJob (wheelSubrow r 1229 1262) b115 s115_9 :=
   wheelSquare_price _ _ _ 1262 (2*(LegendreP2.Interval.expPoint 32 (1229*(1/2-r.tau*s115_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1229 1262 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_9L2 : PrimeHeightJob (wheelSubrow r 1262 1276) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1276 (2*(LegendreP2.Interval.expPoint 32 (1262*(1/2-r.tau*s115_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1262 1276 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L3 : PrimeHeightJob (wheelSubrow r 1276 1304) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1304 (2*(LegendreP2.Interval.expPoint 32 (1276*(1/2-r.tau*s115_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1276 1304 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L4 : PrimeHeightJob (wheelSubrow r 1304 1346) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1346 (2*(LegendreP2.Interval.expPoint 32 (1304*(1/2-r.tau*s115_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1304 1346 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L5 : PrimeHeightJob (wheelSubrow r 1346 1383) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1383 (2*(LegendreP2.Interval.expPoint 32 (1346*(1/2-r.tau*s115_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1346 1383 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L6 : PrimeHeightJob (wheelSubrow r 1383 1437) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1437 (2*(LegendreP2.Interval.expPoint 32 (1383*(1/2-r.tau*s115_9.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1383 1437 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L7 : PrimeHeightJob (wheelSubrow r 1437 1486) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1486 (2*(LegendreP2.Interval.expPoint 32 (1437*(1/2-r.tau*s115_9.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1437 1486 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L8 : PrimeHeightJob (wheelSubrow r 1486 1545) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1545 (2*(LegendreP2.Interval.expPoint 32 (1486*(1/2-r.tau*s115_9.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1486 1545 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L9 : PrimeHeightJob (wheelSubrow r 1545 1637) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1637 (2*(LegendreP2.Interval.expPoint 32 (1545*(1/2-r.tau*s115_9.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1545 1637 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L10 : PrimeHeightJob (wheelSubrow r 1637 1735) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1735 (2*(LegendreP2.Interval.expPoint 32 (1637*(1/2-r.tau*s115_9.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1637 1735 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L11 : PrimeHeightJob (wheelSubrow r 1735 1836) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1836 (2*(LegendreP2.Interval.expPoint 32 (1735*(1/2-r.tau*s115_9.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1735 1836 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L12 : PrimeHeightJob (wheelSubrow r 1836 1954) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 1954 (2*(LegendreP2.Interval.expPoint 32 (1836*(1/2-r.tau*s115_9.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1836 1954 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L13 : PrimeHeightJob (wheelSubrow r 1954 2090) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 2090 (2*(LegendreP2.Interval.expPoint 32 (1954*(1/2-r.tau*s115_9.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1954 2090 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L14 : PrimeHeightJob (wheelSubrow r 2090 2239) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 2239 (2*(LegendreP2.Interval.expPoint 32 (2090*(1/2-r.tau*s115_9.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2090 2239 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L15 : PrimeHeightJob (wheelSubrow r 2239 2395) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 2395 (2*(LegendreP2.Interval.expPoint 32 (2239*(1/2-r.tau*s115_9.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2239 2395 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L16 : PrimeHeightJob (wheelSubrow r 2395 2560) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 2560 (2*(LegendreP2.Interval.expPoint 32 (2395*(1/2-r.tau*s115_9.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2395 2560 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L17 : PrimeHeightJob (wheelSubrow r 2560 2739) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 2739 (2*(LegendreP2.Interval.expPoint 32 (2560*(1/2-r.tau*s115_9.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2560 2739 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L18 : PrimeHeightJob (wheelSubrow r 2739 2942) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 2942 (2*(LegendreP2.Interval.expPoint 32 (2739*(1/2-r.tau*s115_9.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2739 2942 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L19 : PrimeHeightJob (wheelSubrow r 2942 3158) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 3158 (2*(LegendreP2.Interval.expPoint 32 (2942*(1/2-r.tau*s115_9.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2942 3158 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L20 : PrimeHeightJob (wheelSubrow r 3158 3395) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 3395 (2*(LegendreP2.Interval.expPoint 32 (3158*(1/2-r.tau*s115_9.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3158 3395 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L21 : PrimeHeightJob (wheelSubrow r 3395 3649) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 3649 (2*(LegendreP2.Interval.expPoint 32 (3395*(1/2-r.tau*s115_9.hi))).lo) 41 (Parity.pointCoef 41) (Parity.dyadicMoment 41 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3395 3649 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L22 : PrimeHeightJob (wheelSubrow r 3649 3922) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 3922 (2*(LegendreP2.Interval.expPoint 32 (3649*(1/2-r.tau*s115_9.hi))).lo) 44 (Parity.pointCoef 44) (Parity.dyadicMoment 44 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3649 3922 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9L23 : PrimeHeightJob (wheelSubrow r 3922 4000) b115 s115_9 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3922*(1/2-r.tau*s115_9.hi))).lo) 47 (Parity.pointCoef 47) (Parity.dyadicMoment 47 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3922 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_9Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_9 :=
  (wheelSubrow_join r 950 1836 4000 b115 s115_9 (wheelSubrow_join r 950 1383 1836 b115 s115_9 (wheelSubrow_join r 950 1276 1383 b115 s115_9 (wheelSubrow_join r 950 1229 1276 b115 s115_9 s115_9L0 (wheelSubrow_join r 1229 1262 1276 b115 s115_9 s115_9L1 s115_9L2)) (wheelSubrow_join r 1276 1304 1383 b115 s115_9 s115_9L3 (wheelSubrow_join r 1304 1346 1383 b115 s115_9 s115_9L4 s115_9L5))) (wheelSubrow_join r 1383 1545 1836 b115 s115_9 (wheelSubrow_join r 1383 1437 1545 b115 s115_9 s115_9L6 (wheelSubrow_join r 1437 1486 1545 b115 s115_9 s115_9L7 s115_9L8)) (wheelSubrow_join r 1545 1637 1836 b115 s115_9 s115_9L9 (wheelSubrow_join r 1637 1735 1836 b115 s115_9 s115_9L10 s115_9L11)))) (wheelSubrow_join r 1836 2739 4000 b115 s115_9 (wheelSubrow_join r 1836 2239 2739 b115 s115_9 (wheelSubrow_join r 1836 1954 2239 b115 s115_9 s115_9L12 (wheelSubrow_join r 1954 2090 2239 b115 s115_9 s115_9L13 s115_9L14)) (wheelSubrow_join r 2239 2395 2739 b115 s115_9 s115_9L15 (wheelSubrow_join r 2395 2560 2739 b115 s115_9 s115_9L16 s115_9L17))) (wheelSubrow_join r 2739 3395 4000 b115 s115_9 (wheelSubrow_join r 2739 2942 3395 b115 s115_9 s115_9L18 (wheelSubrow_join r 2942 3158 3395 b115 s115_9 s115_9L19 s115_9L20)) (wheelSubrow_join r 3395 3649 4000 b115 s115_9 s115_9L21 (wheelSubrow_join r 3649 3922 4000 b115 s115_9 s115_9L22 s115_9L23)))))
private theorem s115_9Paid : PrimeHeightJob r b115 s115_9 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_9Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_9 4000 (15489/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_10L0 : PrimeHeightJob (wheelSubrow r 950 1237) b115 s115_10 :=
   wheelSquare_price _ _ _ 1237 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1237 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_10L1 : PrimeHeightJob (wheelSubrow r 1237 1278) b115 s115_10 :=
   wheelSquare_price _ _ _ 1278 (2*(LegendreP2.Interval.expPoint 32 (1237*(1/2-r.tau*s115_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1237 1278 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_10L2 : PrimeHeightJob (wheelSubrow r 1278 1291) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1291 (2*(LegendreP2.Interval.expPoint 32 (1278*(1/2-r.tau*s115_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1278 1291 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L3 : PrimeHeightJob (wheelSubrow r 1291 1317) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1317 (2*(LegendreP2.Interval.expPoint 32 (1291*(1/2-r.tau*s115_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1291 1317 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L4 : PrimeHeightJob (wheelSubrow r 1317 1358) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1358 (2*(LegendreP2.Interval.expPoint 32 (1317*(1/2-r.tau*s115_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1317 1358 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L5 : PrimeHeightJob (wheelSubrow r 1358 1397) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1397 (2*(LegendreP2.Interval.expPoint 32 (1358*(1/2-r.tau*s115_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1358 1397 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L6 : PrimeHeightJob (wheelSubrow r 1397 1450) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1450 (2*(LegendreP2.Interval.expPoint 32 (1397*(1/2-r.tau*s115_10.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1397 1450 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L7 : PrimeHeightJob (wheelSubrow r 1450 1494) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1494 (2*(LegendreP2.Interval.expPoint 32 (1450*(1/2-r.tau*s115_10.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1450 1494 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L8 : PrimeHeightJob (wheelSubrow r 1494 1554) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1554 (2*(LegendreP2.Interval.expPoint 32 (1494*(1/2-r.tau*s115_10.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1494 1554 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L9 : PrimeHeightJob (wheelSubrow r 1554 1645) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1645 (2*(LegendreP2.Interval.expPoint 32 (1554*(1/2-r.tau*s115_10.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1554 1645 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L10 : PrimeHeightJob (wheelSubrow r 1645 1743) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1743 (2*(LegendreP2.Interval.expPoint 32 (1645*(1/2-r.tau*s115_10.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1645 1743 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L11 : PrimeHeightJob (wheelSubrow r 1743 1849) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1849 (2*(LegendreP2.Interval.expPoint 32 (1743*(1/2-r.tau*s115_10.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1743 1849 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L12 : PrimeHeightJob (wheelSubrow r 1849 1965) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 1965 (2*(LegendreP2.Interval.expPoint 32 (1849*(1/2-r.tau*s115_10.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1849 1965 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L13 : PrimeHeightJob (wheelSubrow r 1965 2100) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 2100 (2*(LegendreP2.Interval.expPoint 32 (1965*(1/2-r.tau*s115_10.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1965 2100 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L14 : PrimeHeightJob (wheelSubrow r 2100 2238) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 2238 (2*(LegendreP2.Interval.expPoint 32 (2100*(1/2-r.tau*s115_10.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2100 2238 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L15 : PrimeHeightJob (wheelSubrow r 2238 2397) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 2397 (2*(LegendreP2.Interval.expPoint 32 (2238*(1/2-r.tau*s115_10.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2238 2397 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L16 : PrimeHeightJob (wheelSubrow r 2397 2572) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 2572 (2*(LegendreP2.Interval.expPoint 32 (2397*(1/2-r.tau*s115_10.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2397 2572 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L17 : PrimeHeightJob (wheelSubrow r 2572 2758) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 2758 (2*(LegendreP2.Interval.expPoint 32 (2572*(1/2-r.tau*s115_10.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2572 2758 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L18 : PrimeHeightJob (wheelSubrow r 2758 2952) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 2952 (2*(LegendreP2.Interval.expPoint 32 (2758*(1/2-r.tau*s115_10.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2758 2952 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L19 : PrimeHeightJob (wheelSubrow r 2952 3172) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 3172 (2*(LegendreP2.Interval.expPoint 32 (2952*(1/2-r.tau*s115_10.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2952 3172 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L20 : PrimeHeightJob (wheelSubrow r 3172 3400) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 3400 (2*(LegendreP2.Interval.expPoint 32 (3172*(1/2-r.tau*s115_10.hi))).lo) 38 (Parity.pointCoef 38) (Parity.dyadicMoment 38 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3172 3400 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L21 : PrimeHeightJob (wheelSubrow r 3400 3644) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 3644 (2*(LegendreP2.Interval.expPoint 32 (3400*(1/2-r.tau*s115_10.hi))).lo) 40 (Parity.pointCoef 40) (Parity.dyadicMoment 40 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3400 3644 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L22 : PrimeHeightJob (wheelSubrow r 3644 3907) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 3907 (2*(LegendreP2.Interval.expPoint 32 (3644*(1/2-r.tau*s115_10.hi))).lo) 43 (Parity.pointCoef 43) (Parity.dyadicMoment 43 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3644 3907 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10L23 : PrimeHeightJob (wheelSubrow r 3907 4000) b115 s115_10 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3907*(1/2-r.tau*s115_10.hi))).lo) 47 (Parity.pointCoef 47) (Parity.dyadicMoment 47 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3907 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_10Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_10 :=
  (wheelSubrow_join r 950 1849 4000 b115 s115_10 (wheelSubrow_join r 950 1397 1849 b115 s115_10 (wheelSubrow_join r 950 1291 1397 b115 s115_10 (wheelSubrow_join r 950 1237 1291 b115 s115_10 s115_10L0 (wheelSubrow_join r 1237 1278 1291 b115 s115_10 s115_10L1 s115_10L2)) (wheelSubrow_join r 1291 1317 1397 b115 s115_10 s115_10L3 (wheelSubrow_join r 1317 1358 1397 b115 s115_10 s115_10L4 s115_10L5))) (wheelSubrow_join r 1397 1554 1849 b115 s115_10 (wheelSubrow_join r 1397 1450 1554 b115 s115_10 s115_10L6 (wheelSubrow_join r 1450 1494 1554 b115 s115_10 s115_10L7 s115_10L8)) (wheelSubrow_join r 1554 1645 1849 b115 s115_10 s115_10L9 (wheelSubrow_join r 1645 1743 1849 b115 s115_10 s115_10L10 s115_10L11)))) (wheelSubrow_join r 1849 2758 4000 b115 s115_10 (wheelSubrow_join r 1849 2238 2758 b115 s115_10 (wheelSubrow_join r 1849 1965 2238 b115 s115_10 s115_10L12 (wheelSubrow_join r 1965 2100 2238 b115 s115_10 s115_10L13 s115_10L14)) (wheelSubrow_join r 2238 2397 2758 b115 s115_10 s115_10L15 (wheelSubrow_join r 2397 2572 2758 b115 s115_10 s115_10L16 s115_10L17))) (wheelSubrow_join r 2758 3400 4000 b115 s115_10 (wheelSubrow_join r 2758 2952 3400 b115 s115_10 s115_10L18 (wheelSubrow_join r 2952 3172 3400 b115 s115_10 s115_10L19 s115_10L20)) (wheelSubrow_join r 3400 3644 4000 b115 s115_10 s115_10L21 (wheelSubrow_join r 3644 3907 4000 b115 s115_10 s115_10L22 s115_10L23)))))
private theorem s115_10Paid : PrimeHeightJob r b115 s115_10 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_10Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_10 4000 (15281/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_11L0 : PrimeHeightJob (wheelSubrow r 950 1242) b115 s115_11 :=
   wheelSquare_price _ _ _ 1242 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1242 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_11L1 : PrimeHeightJob (wheelSubrow r 1242 1294) b115 s115_11 :=
   wheelSquare_price _ _ _ 1294 (2*(LegendreP2.Interval.expPoint 32 (1242*(1/2-r.tau*s115_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1242 1294 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_11L2 : PrimeHeightJob (wheelSubrow r 1294 1305) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1305 (2*(LegendreP2.Interval.expPoint 32 (1294*(1/2-r.tau*s115_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1294 1305 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L3 : PrimeHeightJob (wheelSubrow r 1305 1328) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1328 (2*(LegendreP2.Interval.expPoint 32 (1305*(1/2-r.tau*s115_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1305 1328 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L4 : PrimeHeightJob (wheelSubrow r 1328 1366) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1366 (2*(LegendreP2.Interval.expPoint 32 (1328*(1/2-r.tau*s115_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1328 1366 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L5 : PrimeHeightJob (wheelSubrow r 1366 1407) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1407 (2*(LegendreP2.Interval.expPoint 32 (1366*(1/2-r.tau*s115_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1366 1407 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L6 : PrimeHeightJob (wheelSubrow r 1407 1457) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1457 (2*(LegendreP2.Interval.expPoint 32 (1407*(1/2-r.tau*s115_11.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1407 1457 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L7 : PrimeHeightJob (wheelSubrow r 1457 1505) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1505 (2*(LegendreP2.Interval.expPoint 32 (1457*(1/2-r.tau*s115_11.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1457 1505 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L8 : PrimeHeightJob (wheelSubrow r 1505 1565) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1565 (2*(LegendreP2.Interval.expPoint 32 (1505*(1/2-r.tau*s115_11.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1505 1565 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L9 : PrimeHeightJob (wheelSubrow r 1565 1652) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1652 (2*(LegendreP2.Interval.expPoint 32 (1565*(1/2-r.tau*s115_11.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1565 1652 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L10 : PrimeHeightJob (wheelSubrow r 1652 1746) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1746 (2*(LegendreP2.Interval.expPoint 32 (1652*(1/2-r.tau*s115_11.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1652 1746 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L11 : PrimeHeightJob (wheelSubrow r 1746 1851) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1851 (2*(LegendreP2.Interval.expPoint 32 (1746*(1/2-r.tau*s115_11.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1746 1851 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L12 : PrimeHeightJob (wheelSubrow r 1851 1974) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 1974 (2*(LegendreP2.Interval.expPoint 32 (1851*(1/2-r.tau*s115_11.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1851 1974 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L13 : PrimeHeightJob (wheelSubrow r 1974 2102) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 2102 (2*(LegendreP2.Interval.expPoint 32 (1974*(1/2-r.tau*s115_11.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1974 2102 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L14 : PrimeHeightJob (wheelSubrow r 2102 2250) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 2250 (2*(LegendreP2.Interval.expPoint 32 (2102*(1/2-r.tau*s115_11.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2102 2250 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L15 : PrimeHeightJob (wheelSubrow r 2250 2411) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 2411 (2*(LegendreP2.Interval.expPoint 32 (2250*(1/2-r.tau*s115_11.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2250 2411 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L16 : PrimeHeightJob (wheelSubrow r 2411 2587) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 2587 (2*(LegendreP2.Interval.expPoint 32 (2411*(1/2-r.tau*s115_11.hi))).lo) 28 (Parity.pointCoef 28) (Parity.dyadicMoment 28 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2411 2587 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L17 : PrimeHeightJob (wheelSubrow r 2587 2777) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 2777 (2*(LegendreP2.Interval.expPoint 32 (2587*(1/2-r.tau*s115_11.hi))).lo) 30 (Parity.pointCoef 30) (Parity.dyadicMoment 30 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2587 2777 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L18 : PrimeHeightJob (wheelSubrow r 2777 2974) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 2974 (2*(LegendreP2.Interval.expPoint 32 (2777*(1/2-r.tau*s115_11.hi))).lo) 32 (Parity.pointCoef 32) (Parity.dyadicMoment 32 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2777 2974 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L19 : PrimeHeightJob (wheelSubrow r 2974 3189) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 3189 (2*(LegendreP2.Interval.expPoint 32 (2974*(1/2-r.tau*s115_11.hi))).lo) 35 (Parity.pointCoef 35) (Parity.dyadicMoment 35 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2974 3189 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L20 : PrimeHeightJob (wheelSubrow r 3189 3418) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 3418 (2*(LegendreP2.Interval.expPoint 32 (3189*(1/2-r.tau*s115_11.hi))).lo) 37 (Parity.pointCoef 37) (Parity.dyadicMoment 37 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3189 3418 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L21 : PrimeHeightJob (wheelSubrow r 3418 3669) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 3669 (2*(LegendreP2.Interval.expPoint 32 (3418*(1/2-r.tau*s115_11.hi))).lo) 40 (Parity.pointCoef 40) (Parity.dyadicMoment 40 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3418 3669 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L22 : PrimeHeightJob (wheelSubrow r 3669 3938) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 3938 (2*(LegendreP2.Interval.expPoint 32 (3669*(1/2-r.tau*s115_11.hi))).lo) 43 (Parity.pointCoef 43) (Parity.dyadicMoment 43 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3669 3938 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11L23 : PrimeHeightJob (wheelSubrow r 3938 4000) b115 s115_11 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3938*(1/2-r.tau*s115_11.hi))).lo) 46 (Parity.pointCoef 46) (Parity.dyadicMoment 46 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3938 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_11Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_11 :=
  (wheelSubrow_join r 950 1851 4000 b115 s115_11 (wheelSubrow_join r 950 1407 1851 b115 s115_11 (wheelSubrow_join r 950 1305 1407 b115 s115_11 (wheelSubrow_join r 950 1242 1305 b115 s115_11 s115_11L0 (wheelSubrow_join r 1242 1294 1305 b115 s115_11 s115_11L1 s115_11L2)) (wheelSubrow_join r 1305 1328 1407 b115 s115_11 s115_11L3 (wheelSubrow_join r 1328 1366 1407 b115 s115_11 s115_11L4 s115_11L5))) (wheelSubrow_join r 1407 1565 1851 b115 s115_11 (wheelSubrow_join r 1407 1457 1565 b115 s115_11 s115_11L6 (wheelSubrow_join r 1457 1505 1565 b115 s115_11 s115_11L7 s115_11L8)) (wheelSubrow_join r 1565 1652 1851 b115 s115_11 s115_11L9 (wheelSubrow_join r 1652 1746 1851 b115 s115_11 s115_11L10 s115_11L11)))) (wheelSubrow_join r 1851 2777 4000 b115 s115_11 (wheelSubrow_join r 1851 2250 2777 b115 s115_11 (wheelSubrow_join r 1851 1974 2250 b115 s115_11 s115_11L12 (wheelSubrow_join r 1974 2102 2250 b115 s115_11 s115_11L13 s115_11L14)) (wheelSubrow_join r 2250 2411 2777 b115 s115_11 s115_11L15 (wheelSubrow_join r 2411 2587 2777 b115 s115_11 s115_11L16 s115_11L17))) (wheelSubrow_join r 2777 3418 4000 b115 s115_11 (wheelSubrow_join r 2777 2974 3418 b115 s115_11 s115_11L18 (wheelSubrow_join r 2974 3189 3418 b115 s115_11 s115_11L19 s115_11L20)) (wheelSubrow_join r 3418 3669 4000 b115 s115_11 s115_11L21 (wheelSubrow_join r 3669 3938 4000 b115 s115_11 s115_11L22 s115_11L23)))))
private theorem s115_11Paid : PrimeHeightJob r b115 s115_11 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_11Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_11 4000 (471/31250:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_12L0 : PrimeHeightJob (wheelSubrow r 950 1247) b115 s115_12 :=
   wheelSquare_price _ _ _ 1247 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1247 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_12L1 : PrimeHeightJob (wheelSubrow r 1247 1311) b115 s115_12 :=
   wheelSquare_price _ _ _ 1311 (2*(LegendreP2.Interval.expPoint 32 (1247*(1/2-r.tau*s115_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1247 1311 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_12L2 : PrimeHeightJob (wheelSubrow r 1311 1321) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1321 (2*(LegendreP2.Interval.expPoint 32 (1311*(1/2-r.tau*s115_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1311 1321 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L3 : PrimeHeightJob (wheelSubrow r 1321 1342) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1342 (2*(LegendreP2.Interval.expPoint 32 (1321*(1/2-r.tau*s115_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1321 1342 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L4 : PrimeHeightJob (wheelSubrow r 1342 1378) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1378 (2*(LegendreP2.Interval.expPoint 32 (1342*(1/2-r.tau*s115_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1342 1378 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L5 : PrimeHeightJob (wheelSubrow r 1378 1420) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1420 (2*(LegendreP2.Interval.expPoint 32 (1378*(1/2-r.tau*s115_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1378 1420 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L6 : PrimeHeightJob (wheelSubrow r 1420 1468) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1468 (2*(LegendreP2.Interval.expPoint 32 (1420*(1/2-r.tau*s115_12.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1420 1468 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L7 : PrimeHeightJob (wheelSubrow r 1468 1519) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1519 (2*(LegendreP2.Interval.expPoint 32 (1468*(1/2-r.tau*s115_12.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1468 1519 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L8 : PrimeHeightJob (wheelSubrow r 1519 1578) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1578 (2*(LegendreP2.Interval.expPoint 32 (1519*(1/2-r.tau*s115_12.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1519 1578 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L9 : PrimeHeightJob (wheelSubrow r 1578 1661) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1661 (2*(LegendreP2.Interval.expPoint 32 (1578*(1/2-r.tau*s115_12.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1578 1661 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L10 : PrimeHeightJob (wheelSubrow r 1661 1749) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1749 (2*(LegendreP2.Interval.expPoint 32 (1661*(1/2-r.tau*s115_12.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1661 1749 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L11 : PrimeHeightJob (wheelSubrow r 1749 1848) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1848 (2*(LegendreP2.Interval.expPoint 32 (1749*(1/2-r.tau*s115_12.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1749 1848 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L12 : PrimeHeightJob (wheelSubrow r 1848 1971) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 1971 (2*(LegendreP2.Interval.expPoint 32 (1848*(1/2-r.tau*s115_12.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1848 1971 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L13 : PrimeHeightJob (wheelSubrow r 1971 2099) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 2099 (2*(LegendreP2.Interval.expPoint 32 (1971*(1/2-r.tau*s115_12.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1971 2099 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L14 : PrimeHeightJob (wheelSubrow r 2099 2247) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 2247 (2*(LegendreP2.Interval.expPoint 32 (2099*(1/2-r.tau*s115_12.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2099 2247 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L15 : PrimeHeightJob (wheelSubrow r 2247 2397) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 2397 (2*(LegendreP2.Interval.expPoint 32 (2247*(1/2-r.tau*s115_12.hi))).lo) 26 (Parity.pointCoef 26) (Parity.dyadicMoment 26 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2247 2397 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L16 : PrimeHeightJob (wheelSubrow r 2397 2563) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 2563 (2*(LegendreP2.Interval.expPoint 32 (2397*(1/2-r.tau*s115_12.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2397 2563 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L17 : PrimeHeightJob (wheelSubrow r 2563 2742) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 2742 (2*(LegendreP2.Interval.expPoint 32 (2563*(1/2-r.tau*s115_12.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2563 2742 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L18 : PrimeHeightJob (wheelSubrow r 2742 2930) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 2930 (2*(LegendreP2.Interval.expPoint 32 (2742*(1/2-r.tau*s115_12.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2742 2930 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L19 : PrimeHeightJob (wheelSubrow r 2930 3141) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 3141 (2*(LegendreP2.Interval.expPoint 32 (2930*(1/2-r.tau*s115_12.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2930 3141 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L20 : PrimeHeightJob (wheelSubrow r 3141 3368) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 3368 (2*(LegendreP2.Interval.expPoint 32 (3141*(1/2-r.tau*s115_12.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3141 3368 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L21 : PrimeHeightJob (wheelSubrow r 3368 3615) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 3615 (2*(LegendreP2.Interval.expPoint 32 (3368*(1/2-r.tau*s115_12.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3368 3615 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L22 : PrimeHeightJob (wheelSubrow r 3615 3879) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 3879 (2*(LegendreP2.Interval.expPoint 32 (3615*(1/2-r.tau*s115_12.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3615 3879 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12L23 : PrimeHeightJob (wheelSubrow r 3879 4000) b115 s115_12 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3879*(1/2-r.tau*s115_12.hi))).lo) 45 (Parity.pointCoef 45) (Parity.dyadicMoment 45 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3879 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_12Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_12 :=
  (wheelSubrow_join r 950 1848 4000 b115 s115_12 (wheelSubrow_join r 950 1420 1848 b115 s115_12 (wheelSubrow_join r 950 1321 1420 b115 s115_12 (wheelSubrow_join r 950 1247 1321 b115 s115_12 s115_12L0 (wheelSubrow_join r 1247 1311 1321 b115 s115_12 s115_12L1 s115_12L2)) (wheelSubrow_join r 1321 1342 1420 b115 s115_12 s115_12L3 (wheelSubrow_join r 1342 1378 1420 b115 s115_12 s115_12L4 s115_12L5))) (wheelSubrow_join r 1420 1578 1848 b115 s115_12 (wheelSubrow_join r 1420 1468 1578 b115 s115_12 s115_12L6 (wheelSubrow_join r 1468 1519 1578 b115 s115_12 s115_12L7 s115_12L8)) (wheelSubrow_join r 1578 1661 1848 b115 s115_12 s115_12L9 (wheelSubrow_join r 1661 1749 1848 b115 s115_12 s115_12L10 s115_12L11)))) (wheelSubrow_join r 1848 2742 4000 b115 s115_12 (wheelSubrow_join r 1848 2247 2742 b115 s115_12 (wheelSubrow_join r 1848 1971 2247 b115 s115_12 s115_12L12 (wheelSubrow_join r 1971 2099 2247 b115 s115_12 s115_12L13 s115_12L14)) (wheelSubrow_join r 2247 2397 2742 b115 s115_12 s115_12L15 (wheelSubrow_join r 2397 2563 2742 b115 s115_12 s115_12L16 s115_12L17))) (wheelSubrow_join r 2742 3368 4000 b115 s115_12 (wheelSubrow_join r 2742 2930 3368 b115 s115_12 s115_12L18 (wheelSubrow_join r 2930 3141 3368 b115 s115_12 s115_12L19 s115_12L20)) (wheelSubrow_join r 3368 3615 4000 b115 s115_12 s115_12L21 (wheelSubrow_join r 3615 3879 4000 b115 s115_12 s115_12L22 s115_12L23)))))
private theorem s115_12Paid : PrimeHeightJob r b115 s115_12 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_12Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_12 4000 (929/62500:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_13L0 : PrimeHeightJob (wheelSubrow r 950 1252) b115 s115_13 :=
   wheelSquare_price _ _ _ 1252 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1252 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s115_13L1 : PrimeHeightJob (wheelSubrow r 1252 1331) b115 s115_13 :=
   wheelSquare_price _ _ _ 1331 (2*(LegendreP2.Interval.expPoint 32 (1252*(1/2-r.tau*s115_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1252 1331 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_13L2 : PrimeHeightJob (wheelSubrow r 1331 1346) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1346 (2*(LegendreP2.Interval.expPoint 32 (1331*(1/2-r.tau*s115_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1331 1346 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L3 : PrimeHeightJob (wheelSubrow r 1346 1376) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1376 (2*(LegendreP2.Interval.expPoint 32 (1346*(1/2-r.tau*s115_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1346 1376 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L4 : PrimeHeightJob (wheelSubrow r 1376 1421) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1421 (2*(LegendreP2.Interval.expPoint 32 (1376*(1/2-r.tau*s115_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1376 1421 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L5 : PrimeHeightJob (wheelSubrow r 1421 1460) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1460 (2*(LegendreP2.Interval.expPoint 32 (1421*(1/2-r.tau*s115_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1421 1460 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L6 : PrimeHeightJob (wheelSubrow r 1460 1517) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1517 (2*(LegendreP2.Interval.expPoint 32 (1460*(1/2-r.tau*s115_13.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1460 1517 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L7 : PrimeHeightJob (wheelSubrow r 1517 1570) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1570 (2*(LegendreP2.Interval.expPoint 32 (1517*(1/2-r.tau*s115_13.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1517 1570 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L8 : PrimeHeightJob (wheelSubrow r 1570 1632) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1632 (2*(LegendreP2.Interval.expPoint 32 (1570*(1/2-r.tau*s115_13.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1570 1632 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L9 : PrimeHeightJob (wheelSubrow r 1632 1730) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1730 (2*(LegendreP2.Interval.expPoint 32 (1632*(1/2-r.tau*s115_13.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1632 1730 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L10 : PrimeHeightJob (wheelSubrow r 1730 1834) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1834 (2*(LegendreP2.Interval.expPoint 32 (1730*(1/2-r.tau*s115_13.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1730 1834 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L11 : PrimeHeightJob (wheelSubrow r 1834 1940) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 1940 (2*(LegendreP2.Interval.expPoint 32 (1834*(1/2-r.tau*s115_13.hi))).lo) 20 (Parity.pointCoef 20) (Parity.dyadicMoment 20 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1834 1940 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L12 : PrimeHeightJob (wheelSubrow r 1940 2067) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 2067 (2*(LegendreP2.Interval.expPoint 32 (1940*(1/2-r.tau*s115_13.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1940 2067 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L13 : PrimeHeightJob (wheelSubrow r 2067 2210) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 2210 (2*(LegendreP2.Interval.expPoint 32 (2067*(1/2-r.tau*s115_13.hi))).lo) 23 (Parity.pointCoef 23) (Parity.dyadicMoment 23 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2067 2210 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L14 : PrimeHeightJob (wheelSubrow r 2210 2370) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 2370 (2*(LegendreP2.Interval.expPoint 32 (2210*(1/2-r.tau*s115_13.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2210 2370 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L15 : PrimeHeightJob (wheelSubrow r 2370 2541) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 2541 (2*(LegendreP2.Interval.expPoint 32 (2370*(1/2-r.tau*s115_13.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2370 2541 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L16 : PrimeHeightJob (wheelSubrow r 2541 2725) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 2725 (2*(LegendreP2.Interval.expPoint 32 (2541*(1/2-r.tau*s115_13.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2541 2725 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L17 : PrimeHeightJob (wheelSubrow r 2725 2929) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 2929 (2*(LegendreP2.Interval.expPoint 32 (2725*(1/2-r.tau*s115_13.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2725 2929 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L18 : PrimeHeightJob (wheelSubrow r 2929 3146) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 3146 (2*(LegendreP2.Interval.expPoint 32 (2929*(1/2-r.tau*s115_13.hi))).lo) 33 (Parity.pointCoef 33) (Parity.dyadicMoment 33 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2929 3146 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L19 : PrimeHeightJob (wheelSubrow r 3146 3381) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 3381 (2*(LegendreP2.Interval.expPoint 32 (3146*(1/2-r.tau*s115_13.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3146 3381 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L20 : PrimeHeightJob (wheelSubrow r 3381 3622) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 3622 (2*(LegendreP2.Interval.expPoint 32 (3381*(1/2-r.tau*s115_13.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3381 3622 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L21 : PrimeHeightJob (wheelSubrow r 3622 3886) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 3886 (2*(LegendreP2.Interval.expPoint 32 (3622*(1/2-r.tau*s115_13.hi))).lo) 41 (Parity.pointCoef 41) (Parity.dyadicMoment 41 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3622 3886 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13L22 : PrimeHeightJob (wheelSubrow r 3886 4000) b115 s115_13 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3886*(1/2-r.tau*s115_13.hi))).lo) 44 (Parity.pointCoef 44) (Parity.dyadicMoment 44 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3886 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_13Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_13 :=
  (wheelSubrow_join r 950 1834 4000 b115 s115_13 (wheelSubrow_join r 950 1421 1834 b115 s115_13 (wheelSubrow_join r 950 1331 1421 b115 s115_13 (wheelSubrow_join r 950 1252 1331 b115 s115_13 s115_13L0 s115_13L1) (wheelSubrow_join r 1331 1346 1421 b115 s115_13 s115_13L2 (wheelSubrow_join r 1346 1376 1421 b115 s115_13 s115_13L3 s115_13L4))) (wheelSubrow_join r 1421 1570 1834 b115 s115_13 (wheelSubrow_join r 1421 1460 1570 b115 s115_13 s115_13L5 (wheelSubrow_join r 1460 1517 1570 b115 s115_13 s115_13L6 s115_13L7)) (wheelSubrow_join r 1570 1632 1834 b115 s115_13 s115_13L8 (wheelSubrow_join r 1632 1730 1834 b115 s115_13 s115_13L9 s115_13L10)))) (wheelSubrow_join r 1834 2725 4000 b115 s115_13 (wheelSubrow_join r 1834 2210 2725 b115 s115_13 (wheelSubrow_join r 1834 1940 2210 b115 s115_13 s115_13L11 (wheelSubrow_join r 1940 2067 2210 b115 s115_13 s115_13L12 s115_13L13)) (wheelSubrow_join r 2210 2370 2725 b115 s115_13 s115_13L14 (wheelSubrow_join r 2370 2541 2725 b115 s115_13 s115_13L15 s115_13L16))) (wheelSubrow_join r 2725 3381 4000 b115 s115_13 (wheelSubrow_join r 2725 2929 3381 b115 s115_13 s115_13L17 (wheelSubrow_join r 2929 3146 3381 b115 s115_13 s115_13L18 s115_13L19)) (wheelSubrow_join r 3381 3622 4000 b115 s115_13 s115_13L20 (wheelSubrow_join r 3622 3886 4000 b115 s115_13 s115_13L21 s115_13L22)))))
private theorem s115_13Paid : PrimeHeightJob r b115 s115_13 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_13Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_13 4000 (229/15625:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
private theorem s115_14L0 : PrimeHeightJob (wheelSubrow r 950 1256) b115 s115_14 :=
   wheelSquare_price _ _ _ 1256 (2*(LegendreP2.Interval.expPoint 32 (950*(1/2-r.tau*s115_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 950 1256 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s115_14L1 : PrimeHeightJob (wheelSubrow r 1256 1350) b115 s115_14 :=
   wheelSquare_price _ _ _ 1350 (2*(LegendreP2.Interval.expPoint 32 (1256*(1/2-r.tau*s115_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r 1256 1350 admissible degree (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s115_14L2 : PrimeHeightJob (wheelSubrow r 1350 1366) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1366 (2*(LegendreP2.Interval.expPoint 32 (1350*(1/2-r.tau*s115_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1350 1366 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L3 : PrimeHeightJob (wheelSubrow r 1366 1398) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1398 (2*(LegendreP2.Interval.expPoint 32 (1366*(1/2-r.tau*s115_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1366 1398 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L4 : PrimeHeightJob (wheelSubrow r 1398 1444) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1444 (2*(LegendreP2.Interval.expPoint 32 (1398*(1/2-r.tau*s115_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1398 1444 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L5 : PrimeHeightJob (wheelSubrow r 1444 1486) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1486 (2*(LegendreP2.Interval.expPoint 32 (1444*(1/2-r.tau*s115_14.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1444 1486 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L6 : PrimeHeightJob (wheelSubrow r 1486 1545) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1545 (2*(LegendreP2.Interval.expPoint 32 (1486*(1/2-r.tau*s115_14.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1486 1545 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L7 : PrimeHeightJob (wheelSubrow r 1545 1603) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1603 (2*(LegendreP2.Interval.expPoint 32 (1545*(1/2-r.tau*s115_14.hi))).lo) 17 (Parity.pointCoef 17) (Parity.dyadicMoment 17 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1545 1603 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L8 : PrimeHeightJob (wheelSubrow r 1603 1674) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1674 (2*(LegendreP2.Interval.expPoint 32 (1603*(1/2-r.tau*s115_14.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1603 1674 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L9 : PrimeHeightJob (wheelSubrow r 1674 1772) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1772 (2*(LegendreP2.Interval.expPoint 32 (1674*(1/2-r.tau*s115_14.hi))).lo) 18 (Parity.pointCoef 18) (Parity.dyadicMoment 18 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1674 1772 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L10 : PrimeHeightJob (wheelSubrow r 1772 1873) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1873 (2*(LegendreP2.Interval.expPoint 32 (1772*(1/2-r.tau*s115_14.hi))).lo) 19 (Parity.pointCoef 19) (Parity.dyadicMoment 19 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1772 1873 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L11 : PrimeHeightJob (wheelSubrow r 1873 1989) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 1989 (2*(LegendreP2.Interval.expPoint 32 (1873*(1/2-r.tau*s115_14.hi))).lo) 21 (Parity.pointCoef 21) (Parity.dyadicMoment 21 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1873 1989 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L12 : PrimeHeightJob (wheelSubrow r 1989 2128) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 2128 (2*(LegendreP2.Interval.expPoint 32 (1989*(1/2-r.tau*s115_14.hi))).lo) 22 (Parity.pointCoef 22) (Parity.dyadicMoment 22 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 1989 2128 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L13 : PrimeHeightJob (wheelSubrow r 2128 2267) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 2267 (2*(LegendreP2.Interval.expPoint 32 (2128*(1/2-r.tau*s115_14.hi))).lo) 24 (Parity.pointCoef 24) (Parity.dyadicMoment 24 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2128 2267 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L14 : PrimeHeightJob (wheelSubrow r 2267 2432) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 2432 (2*(LegendreP2.Interval.expPoint 32 (2267*(1/2-r.tau*s115_14.hi))).lo) 25 (Parity.pointCoef 25) (Parity.dyadicMoment 25 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2267 2432 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L15 : PrimeHeightJob (wheelSubrow r 2432 2614) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 2614 (2*(LegendreP2.Interval.expPoint 32 (2432*(1/2-r.tau*s115_14.hi))).lo) 27 (Parity.pointCoef 27) (Parity.dyadicMoment 27 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2432 2614 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L16 : PrimeHeightJob (wheelSubrow r 2614 2808) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 2808 (2*(LegendreP2.Interval.expPoint 32 (2614*(1/2-r.tau*s115_14.hi))).lo) 29 (Parity.pointCoef 29) (Parity.dyadicMoment 29 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2614 2808 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L17 : PrimeHeightJob (wheelSubrow r 2808 3011) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 3011 (2*(LegendreP2.Interval.expPoint 32 (2808*(1/2-r.tau*s115_14.hi))).lo) 31 (Parity.pointCoef 31) (Parity.dyadicMoment 31 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 2808 3011 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L18 : PrimeHeightJob (wheelSubrow r 3011 3234) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 3234 (2*(LegendreP2.Interval.expPoint 32 (3011*(1/2-r.tau*s115_14.hi))).lo) 34 (Parity.pointCoef 34) (Parity.dyadicMoment 34 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3011 3234 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L19 : PrimeHeightJob (wheelSubrow r 3234 3472) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 3472 (2*(LegendreP2.Interval.expPoint 32 (3234*(1/2-r.tau*s115_14.hi))).lo) 36 (Parity.pointCoef 36) (Parity.dyadicMoment 36 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3234 3472 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L20 : PrimeHeightJob (wheelSubrow r 3472 3734) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 3734 (2*(LegendreP2.Interval.expPoint 32 (3472*(1/2-r.tau*s115_14.hi))).lo) 39 (Parity.pointCoef 39) (Parity.dyadicMoment 39 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3472 3734 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14L21 : PrimeHeightJob (wheelSubrow r 3734 4000) b115 s115_14 :=
   Parity.checkedMomentPrice _ _ _ 4000 (2*(LegendreP2.Interval.expPoint 32 (3734*(1/2-r.tau*s115_14.hi))).lo) 42 (Parity.pointCoef 42) (Parity.dyadicMoment 42 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r 3734 4000 admissible degree (by decide +kernel)) (by decide +kernel)
private theorem s115_14Head : PrimeHeightJob (wheelSubrow r 950 4000) b115 s115_14 :=
  (wheelSubrow_join r 950 1873 4000 b115 s115_14 (wheelSubrow_join r 950 1444 1873 b115 s115_14 (wheelSubrow_join r 950 1350 1444 b115 s115_14 (wheelSubrow_join r 950 1256 1350 b115 s115_14 s115_14L0 s115_14L1) (wheelSubrow_join r 1350 1366 1444 b115 s115_14 s115_14L2 (wheelSubrow_join r 1366 1398 1444 b115 s115_14 s115_14L3 s115_14L4))) (wheelSubrow_join r 1444 1603 1873 b115 s115_14 (wheelSubrow_join r 1444 1486 1603 b115 s115_14 s115_14L5 (wheelSubrow_join r 1486 1545 1603 b115 s115_14 s115_14L6 s115_14L7)) (wheelSubrow_join r 1603 1674 1873 b115 s115_14 s115_14L8 (wheelSubrow_join r 1674 1772 1873 b115 s115_14 s115_14L9 s115_14L10)))) (wheelSubrow_join r 1873 2614 4000 b115 s115_14 (wheelSubrow_join r 1873 2128 2614 b115 s115_14 (wheelSubrow_join r 1873 1989 2128 b115 s115_14 s115_14L11 s115_14L12) (wheelSubrow_join r 2128 2267 2614 b115 s115_14 s115_14L13 (wheelSubrow_join r 2267 2432 2614 b115 s115_14 s115_14L14 s115_14L15))) (wheelSubrow_join r 2614 3234 4000 b115 s115_14 (wheelSubrow_join r 2614 2808 3234 b115 s115_14 s115_14L16 (wheelSubrow_join r 2808 3011 3234 b115 s115_14 s115_14L17 s115_14L18)) (wheelSubrow_join r 3234 3472 4000 b115 s115_14 s115_14L19 (wheelSubrow_join r 3472 3734 4000 b115 s115_14 s115_14L20 s115_14L21)))))
private theorem s115_14Paid : PrimeHeightJob r b115 s115_14 := by
  intro n hn hc q hq hlo
  by_cases lo : logX n ≤ 4000
  · exact s115_14Head n hn ⟨hc.1,by simpa [wheelSubrow] using lo⟩ q hq hlo
  · have pay := Parity.farCharge s115_14 4000 (14447/1000000:ℚ) (by decide +kernel) n q hn hc (lt_of_not_ge lo).le hq hlo
    change _ ≤ _ + 0
    simpa only [add_zero] using pay
theorem complete115 : (∀ s∈b115.block.steps, PrimeHeightJob r b115 s) ∧ OscillationJob r b115 := by
  constructor
  · intro s hs
    change s∈[s115_0,s115_1,s115_2,s115_3,s115_4,s115_5,s115_6,s115_7,s115_8,s115_9,s115_10,s115_11,s115_12,s115_13,s115_14] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s115_0Paid
    · exact s115_1Paid
    · exact s115_2Paid
    · exact s115_3Paid
    · exact s115_4Paid
    · exact s115_5Paid
    · exact s115_6Paid
    · exact s115_7Paid
    · exact s115_8Paid
    · exact s115_9Paid
    · exact s115_10Paid
    · exact s115_11Paid
    · exact s115_12Paid
    · exact s115_13Paid
    · exact s115_14Paid
  · intro n hn hc
    exact pointwiseOsc r n b115.block (G21.band_geometry r n hn hc admissible degree).2.2.le (by decide +kernel)
#print axioms complete115
end OddRay
end
end K1Next
