import ParityPrice
import Odd565Data
import LegendreP2.Proofs.H28.WheelBase468
import LegendreP2.Proofs.H28.WheelPeriod210_00
import LegendreP2.Proofs.H28.WheelPeriod30030_01
import LegendreP2.Proofs.H28.WheelSquare210B74
import LegendreP2.Proofs.H28.WheelSquare210B84
import LegendreP2.Proofs.H28.WheelSquare210B95
import LegendreP2.Proofs.H28.WheelSquare30030B1664
import LegendreP2.Proofs.H28.WheelSquare30030B1872
namespace K1Next
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
open K1Tail G25
namespace Odd565

private theorem s178_0L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_0 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_0L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_0Paid : PrimeHeightJob r565 b178 s178_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_0 s178_0L0 s178_0L1)
private theorem s178_1L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_1 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_1L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_1Paid : PrimeHeightJob r565 b178 s178_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_1 s178_1L0 s178_1L1)
private theorem s178_2L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_2 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_2L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_2Paid : PrimeHeightJob r565 b178 s178_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_2 s178_2L0 s178_2L1)
private theorem s178_3L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_3 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_3L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_3Paid : PrimeHeightJob r565 b178 s178_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_3 s178_3L0 s178_3L1)
private theorem s178_4L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_4 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_4L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_4Paid : PrimeHeightJob r565 b178 s178_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_4 s178_4L0 s178_4L1)
private theorem s178_5L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_5 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_5L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_5Paid : PrimeHeightJob r565 b178 s178_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_5 s178_5L0 s178_5L1)
private theorem s178_6L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_6 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_6L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_6Paid : PrimeHeightJob r565 b178 s178_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_6 s178_6L0 s178_6L1)
private theorem s178_7L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_7 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_7L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_7Paid : PrimeHeightJob r565 b178 s178_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_7 s178_7L0 s178_7L1)
private theorem s178_8L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_8 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_8L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_8Paid : PrimeHeightJob r565 b178 s178_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_8 s178_8L0 s178_8L1)
private theorem s178_9L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_9 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_9L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_9Paid : PrimeHeightJob r565 b178 s178_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_9 s178_9L0 s178_9L1)
private theorem s178_10L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_10 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_10L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_10Paid : PrimeHeightJob r565 b178 s178_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_10 s178_10L0 s178_10L1)
private theorem s178_11L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_11 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_11L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_11Paid : PrimeHeightJob r565 b178 s178_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_11 s178_11L0 s178_11L1)
private theorem s178_12L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_12 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_12L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_12Paid : PrimeHeightJob r565 b178 s178_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_12 s178_12L0 s178_12L1)
private theorem s178_13L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_13 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_13L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_13Paid : PrimeHeightJob r565 b178 s178_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_13 s178_13L0 s178_13L1)
private theorem s178_14L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_14 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_14L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_14Paid : PrimeHeightJob r565 b178 s178_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_14 s178_14L0 s178_14L1)
private theorem s178_15L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_15 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_15L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_15Paid : PrimeHeightJob r565 b178 s178_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_15 s178_15L0 s178_15L1)
private theorem s178_16L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_16 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_16L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_16Paid : PrimeHeightJob r565 b178 s178_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_16 s178_16L0 s178_16L1)
private theorem s178_17L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_17 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_17L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_17Paid : PrimeHeightJob r565 b178 s178_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_17 s178_17L0 s178_17L1)
private theorem s178_18L0 : PrimeHeightJob (wheelSubrow r565 565 624) b178 s178_18 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_18L1 : PrimeHeightJob (wheelSubrow r565 624 625) b178 s178_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s178_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_18Paid : PrimeHeightJob r565 b178 s178_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 624 625 b178 s178_18 s178_18L0 s178_18L1)
private theorem s178_19L0 : PrimeHeightJob (wheelSubrow r565 565 623) b178 s178_19 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_19L1 : PrimeHeightJob (wheelSubrow r565 623 625) b178 s178_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s178_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_19Paid : PrimeHeightJob r565 b178 s178_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b178 s178_19 s178_19L0 s178_19L1)
private theorem s178_20L0 : PrimeHeightJob (wheelSubrow r565 565 623) b178 s178_20 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_20L1 : PrimeHeightJob (wheelSubrow r565 623 625) b178 s178_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s178_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_20Paid : PrimeHeightJob r565 b178 s178_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b178 s178_20 s178_20L0 s178_20L1)
private theorem s178_21L0 : PrimeHeightJob (wheelSubrow r565 565 623) b178 s178_21 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_21L1 : PrimeHeightJob (wheelSubrow r565 623 625) b178 s178_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s178_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_21Paid : PrimeHeightJob r565 b178 s178_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b178 s178_21 s178_21L0 s178_21L1)
private theorem s178_22L0 : PrimeHeightJob (wheelSubrow r565 565 623) b178 s178_22 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_22L1 : PrimeHeightJob (wheelSubrow r565 623 625) b178 s178_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s178_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_22Paid : PrimeHeightJob r565 b178 s178_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b178 s178_22 s178_22L0 s178_22L1)
private theorem s178_23L0 : PrimeHeightJob (wheelSubrow r565 565 623) b178 s178_23 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s178_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_23L1 : PrimeHeightJob (wheelSubrow r565 623 625) b178 s178_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s178_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s178_23Paid : PrimeHeightJob r565 b178 s178_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b178 s178_23 s178_23L0 s178_23L1)
theorem complete178 : (∀ e∈b178.block.steps, PrimeHeightJob r565 b178 e) ∧ OscillationJob r565 b178 := by
  constructor
  · intro e he
    change e∈[s178_0,s178_1,s178_2,s178_3,s178_4,s178_5,s178_6,s178_7,s178_8,s178_9,s178_10,s178_11,s178_12,s178_13,s178_14,s178_15,s178_16,s178_17,s178_18,s178_19,s178_20,s178_21,s178_22,s178_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s178_0Paid
    · exact s178_1Paid
    · exact s178_2Paid
    · exact s178_3Paid
    · exact s178_4Paid
    · exact s178_5Paid
    · exact s178_6Paid
    · exact s178_7Paid
    · exact s178_8Paid
    · exact s178_9Paid
    · exact s178_10Paid
    · exact s178_11Paid
    · exact s178_12Paid
    · exact s178_13Paid
    · exact s178_14Paid
    · exact s178_15Paid
    · exact s178_16Paid
    · exact s178_17Paid
    · exact s178_18Paid
    · exact s178_19Paid
    · exact s178_20Paid
    · exact s178_21Paid
    · exact s178_22Paid
    · exact s178_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b178.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete178
private theorem s179_0L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_0 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_0L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_0Paid : PrimeHeightJob r565 b179 s179_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_0 s179_0L0 s179_0L1)
private theorem s179_1L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_1 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_1L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_1Paid : PrimeHeightJob r565 b179 s179_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_1 s179_1L0 s179_1L1)
private theorem s179_2L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_2 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_2L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_2Paid : PrimeHeightJob r565 b179 s179_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_2 s179_2L0 s179_2L1)
private theorem s179_3L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_3 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_3L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_3Paid : PrimeHeightJob r565 b179 s179_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_3 s179_3L0 s179_3L1)
private theorem s179_4L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_4 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_4L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_4Paid : PrimeHeightJob r565 b179 s179_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_4 s179_4L0 s179_4L1)
private theorem s179_5L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_5 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_5L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_5Paid : PrimeHeightJob r565 b179 s179_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_5 s179_5L0 s179_5L1)
private theorem s179_6L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_6 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_6L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_6Paid : PrimeHeightJob r565 b179 s179_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_6 s179_6L0 s179_6L1)
private theorem s179_7L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_7 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_7L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_7Paid : PrimeHeightJob r565 b179 s179_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_7 s179_7L0 s179_7L1)
private theorem s179_8L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_8 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_8L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_8Paid : PrimeHeightJob r565 b179 s179_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_8 s179_8L0 s179_8L1)
private theorem s179_9L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_9 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_9L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_9Paid : PrimeHeightJob r565 b179 s179_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_9 s179_9L0 s179_9L1)
private theorem s179_10L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_10 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_10L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_10Paid : PrimeHeightJob r565 b179 s179_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_10 s179_10L0 s179_10L1)
private theorem s179_11L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_11 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_11L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_11Paid : PrimeHeightJob r565 b179 s179_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_11 s179_11L0 s179_11L1)
private theorem s179_12L0 : PrimeHeightJob (wheelSubrow r565 565 623) b179 s179_12 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_12L1 : PrimeHeightJob (wheelSubrow r565 623 625) b179 s179_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s179_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_12Paid : PrimeHeightJob r565 b179 s179_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b179 s179_12 s179_12L0 s179_12L1)
private theorem s179_13L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_13 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_13L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_13Paid : PrimeHeightJob r565 b179 s179_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_13 s179_13L0 s179_13L1)
private theorem s179_14L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_14 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_14L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_14Paid : PrimeHeightJob r565 b179 s179_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_14 s179_14L0 s179_14L1)
private theorem s179_15L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_15 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_15L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_15Paid : PrimeHeightJob r565 b179 s179_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_15 s179_15L0 s179_15L1)
private theorem s179_16L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_16 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_16L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_16Paid : PrimeHeightJob r565 b179 s179_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_16 s179_16L0 s179_16L1)
private theorem s179_17L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_17 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_17L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_17Paid : PrimeHeightJob r565 b179 s179_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_17 s179_17L0 s179_17L1)
private theorem s179_18L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_18 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_18L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_18Paid : PrimeHeightJob r565 b179 s179_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_18 s179_18L0 s179_18L1)
private theorem s179_19L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_19 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_19L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_19Paid : PrimeHeightJob r565 b179 s179_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_19 s179_19L0 s179_19L1)
private theorem s179_20L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_20 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_20L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_20Paid : PrimeHeightJob r565 b179 s179_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_20 s179_20L0 s179_20L1)
private theorem s179_21L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_21 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_21L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_21Paid : PrimeHeightJob r565 b179 s179_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_21 s179_21L0 s179_21L1)
private theorem s179_22L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_22 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_22L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_22Paid : PrimeHeightJob r565 b179 s179_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_22 s179_22L0 s179_22L1)
private theorem s179_23L0 : PrimeHeightJob (wheelSubrow r565 565 622) b179 s179_23 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_23L1 : PrimeHeightJob (wheelSubrow r565 622 625) b179 s179_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s179_23Paid : PrimeHeightJob r565 b179 s179_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b179 s179_23 s179_23L0 s179_23L1)
theorem complete179 : (∀ e∈b179.block.steps, PrimeHeightJob r565 b179 e) ∧ OscillationJob r565 b179 := by
  constructor
  · intro e he
    change e∈[s179_0,s179_1,s179_2,s179_3,s179_4,s179_5,s179_6,s179_7,s179_8,s179_9,s179_10,s179_11,s179_12,s179_13,s179_14,s179_15,s179_16,s179_17,s179_18,s179_19,s179_20,s179_21,s179_22,s179_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s179_0Paid
    · exact s179_1Paid
    · exact s179_2Paid
    · exact s179_3Paid
    · exact s179_4Paid
    · exact s179_5Paid
    · exact s179_6Paid
    · exact s179_7Paid
    · exact s179_8Paid
    · exact s179_9Paid
    · exact s179_10Paid
    · exact s179_11Paid
    · exact s179_12Paid
    · exact s179_13Paid
    · exact s179_14Paid
    · exact s179_15Paid
    · exact s179_16Paid
    · exact s179_17Paid
    · exact s179_18Paid
    · exact s179_19Paid
    · exact s179_20Paid
    · exact s179_21Paid
    · exact s179_22Paid
    · exact s179_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b179.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete179
private theorem s180_0L0 : PrimeHeightJob (wheelSubrow r565 565 622) b180 s180_0 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_0L1 : PrimeHeightJob (wheelSubrow r565 622 625) b180 s180_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s180_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_0Paid : PrimeHeightJob r565 b180 s180_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b180 s180_0 s180_0L0 s180_0L1)
private theorem s180_1L0 : PrimeHeightJob (wheelSubrow r565 565 622) b180 s180_1 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_1L1 : PrimeHeightJob (wheelSubrow r565 622 625) b180 s180_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s180_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_1Paid : PrimeHeightJob r565 b180 s180_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b180 s180_1 s180_1L0 s180_1L1)
private theorem s180_2L0 : PrimeHeightJob (wheelSubrow r565 565 622) b180 s180_2 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_2L1 : PrimeHeightJob (wheelSubrow r565 622 625) b180 s180_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s180_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_2Paid : PrimeHeightJob r565 b180 s180_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b180 s180_2 s180_2L0 s180_2L1)
private theorem s180_3L0 : PrimeHeightJob (wheelSubrow r565 565 622) b180 s180_3 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_3L1 : PrimeHeightJob (wheelSubrow r565 622 625) b180 s180_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s180_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_3Paid : PrimeHeightJob r565 b180 s180_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b180 s180_3 s180_3L0 s180_3L1)
private theorem s180_4L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_4 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_4L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_4Paid : PrimeHeightJob r565 b180 s180_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_4 s180_4L0 s180_4L1)
private theorem s180_5L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_5 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_5L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_5Paid : PrimeHeightJob r565 b180 s180_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_5 s180_5L0 s180_5L1)
private theorem s180_6L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_6 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_6L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_6Paid : PrimeHeightJob r565 b180 s180_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_6 s180_6L0 s180_6L1)
private theorem s180_7L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_7 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_7L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_7Paid : PrimeHeightJob r565 b180 s180_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_7 s180_7L0 s180_7L1)
private theorem s180_8L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_8 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_8L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_8Paid : PrimeHeightJob r565 b180 s180_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_8 s180_8L0 s180_8L1)
private theorem s180_9L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_9 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_9L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_9Paid : PrimeHeightJob r565 b180 s180_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_9 s180_9L0 s180_9L1)
private theorem s180_10L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_10 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_10L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_10Paid : PrimeHeightJob r565 b180 s180_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_10 s180_10L0 s180_10L1)
private theorem s180_11L0 : PrimeHeightJob (wheelSubrow r565 565 621) b180 s180_11 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_11L1 : PrimeHeightJob (wheelSubrow r565 621 625) b180 s180_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s180_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_11Paid : PrimeHeightJob r565 b180 s180_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b180 s180_11 s180_11L0 s180_11L1)
private theorem s180_12L0 : PrimeHeightJob (wheelSubrow r565 565 620) b180 s180_12 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_12L1 : PrimeHeightJob (wheelSubrow r565 620 625) b180 s180_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s180_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_12Paid : PrimeHeightJob r565 b180 s180_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b180 s180_12 s180_12L0 s180_12L1)
private theorem s180_13L0 : PrimeHeightJob (wheelSubrow r565 565 620) b180 s180_13 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_13L1 : PrimeHeightJob (wheelSubrow r565 620 625) b180 s180_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s180_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_13Paid : PrimeHeightJob r565 b180 s180_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b180 s180_13 s180_13L0 s180_13L1)
private theorem s180_14L0 : PrimeHeightJob (wheelSubrow r565 565 620) b180 s180_14 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_14L1 : PrimeHeightJob (wheelSubrow r565 620 625) b180 s180_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s180_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_14Paid : PrimeHeightJob r565 b180 s180_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b180 s180_14 s180_14L0 s180_14L1)
private theorem s180_15L0 : PrimeHeightJob (wheelSubrow r565 565 620) b180 s180_15 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_15L1 : PrimeHeightJob (wheelSubrow r565 620 625) b180 s180_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s180_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_15Paid : PrimeHeightJob r565 b180 s180_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b180 s180_15 s180_15L0 s180_15L1)
private theorem s180_16L0 : PrimeHeightJob (wheelSubrow r565 565 620) b180 s180_16 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_16L1 : PrimeHeightJob (wheelSubrow r565 620 625) b180 s180_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s180_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_16Paid : PrimeHeightJob r565 b180 s180_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b180 s180_16 s180_16L0 s180_16L1)
private theorem s180_17L0 : PrimeHeightJob (wheelSubrow r565 565 620) b180 s180_17 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_17L1 : PrimeHeightJob (wheelSubrow r565 620 625) b180 s180_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s180_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_17Paid : PrimeHeightJob r565 b180 s180_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b180 s180_17 s180_17L0 s180_17L1)
private theorem s180_18L0 : PrimeHeightJob (wheelSubrow r565 565 620) b180 s180_18 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_18L1 : PrimeHeightJob (wheelSubrow r565 620 625) b180 s180_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s180_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_18Paid : PrimeHeightJob r565 b180 s180_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b180 s180_18 s180_18L0 s180_18L1)
private theorem s180_19L0 : PrimeHeightJob (wheelSubrow r565 565 619) b180 s180_19 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_19L1 : PrimeHeightJob (wheelSubrow r565 619 625) b180 s180_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s180_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_19Paid : PrimeHeightJob r565 b180 s180_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b180 s180_19 s180_19L0 s180_19L1)
private theorem s180_20L0 : PrimeHeightJob (wheelSubrow r565 565 619) b180 s180_20 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_20L1 : PrimeHeightJob (wheelSubrow r565 619 625) b180 s180_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s180_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_20Paid : PrimeHeightJob r565 b180 s180_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b180 s180_20 s180_20L0 s180_20L1)
private theorem s180_21L0 : PrimeHeightJob (wheelSubrow r565 565 619) b180 s180_21 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_21L1 : PrimeHeightJob (wheelSubrow r565 619 625) b180 s180_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s180_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_21Paid : PrimeHeightJob r565 b180 s180_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b180 s180_21 s180_21L0 s180_21L1)
private theorem s180_22L0 : PrimeHeightJob (wheelSubrow r565 565 619) b180 s180_22 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_22L1 : PrimeHeightJob (wheelSubrow r565 619 625) b180 s180_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s180_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_22Paid : PrimeHeightJob r565 b180 s180_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b180 s180_22 s180_22L0 s180_22L1)
private theorem s180_23L0 : PrimeHeightJob (wheelSubrow r565 565 619) b180 s180_23 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s180_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_23L1 : PrimeHeightJob (wheelSubrow r565 619 625) b180 s180_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s180_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s180_23Paid : PrimeHeightJob r565 b180 s180_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b180 s180_23 s180_23L0 s180_23L1)
theorem complete180 : (∀ e∈b180.block.steps, PrimeHeightJob r565 b180 e) ∧ OscillationJob r565 b180 := by
  constructor
  · intro e he
    change e∈[s180_0,s180_1,s180_2,s180_3,s180_4,s180_5,s180_6,s180_7,s180_8,s180_9,s180_10,s180_11,s180_12,s180_13,s180_14,s180_15,s180_16,s180_17,s180_18,s180_19,s180_20,s180_21,s180_22,s180_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s180_0Paid
    · exact s180_1Paid
    · exact s180_2Paid
    · exact s180_3Paid
    · exact s180_4Paid
    · exact s180_5Paid
    · exact s180_6Paid
    · exact s180_7Paid
    · exact s180_8Paid
    · exact s180_9Paid
    · exact s180_10Paid
    · exact s180_11Paid
    · exact s180_12Paid
    · exact s180_13Paid
    · exact s180_14Paid
    · exact s180_15Paid
    · exact s180_16Paid
    · exact s180_17Paid
    · exact s180_18Paid
    · exact s180_19Paid
    · exact s180_20Paid
    · exact s180_21Paid
    · exact s180_22Paid
    · exact s180_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b180.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete180
private theorem s181_0L0 : PrimeHeightJob (wheelSubrow r565 565 619) b181 s181_0 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_0L1 : PrimeHeightJob (wheelSubrow r565 619 625) b181 s181_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s181_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_0Paid : PrimeHeightJob r565 b181 s181_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b181 s181_0 s181_0L0 s181_0L1)
private theorem s181_1L0 : PrimeHeightJob (wheelSubrow r565 565 619) b181 s181_1 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_1L1 : PrimeHeightJob (wheelSubrow r565 619 625) b181 s181_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s181_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_1Paid : PrimeHeightJob r565 b181 s181_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b181 s181_1 s181_1L0 s181_1L1)
private theorem s181_2L0 : PrimeHeightJob (wheelSubrow r565 565 619) b181 s181_2 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_2L1 : PrimeHeightJob (wheelSubrow r565 619 625) b181 s181_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s181_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_2Paid : PrimeHeightJob r565 b181 s181_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b181 s181_2 s181_2L0 s181_2L1)
private theorem s181_3L0 : PrimeHeightJob (wheelSubrow r565 565 619) b181 s181_3 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_3L1 : PrimeHeightJob (wheelSubrow r565 619 625) b181 s181_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s181_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_3Paid : PrimeHeightJob r565 b181 s181_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b181 s181_3 s181_3L0 s181_3L1)
private theorem s181_4L0 : PrimeHeightJob (wheelSubrow r565 565 618) b181 s181_4 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_4L1 : PrimeHeightJob (wheelSubrow r565 618 625) b181 s181_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s181_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_4Paid : PrimeHeightJob r565 b181 s181_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b181 s181_4 s181_4L0 s181_4L1)
private theorem s181_5L0 : PrimeHeightJob (wheelSubrow r565 565 618) b181 s181_5 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_5L1 : PrimeHeightJob (wheelSubrow r565 618 625) b181 s181_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s181_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_5Paid : PrimeHeightJob r565 b181 s181_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b181 s181_5 s181_5L0 s181_5L1)
private theorem s181_6L0 : PrimeHeightJob (wheelSubrow r565 565 618) b181 s181_6 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_6L1 : PrimeHeightJob (wheelSubrow r565 618 625) b181 s181_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s181_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_6Paid : PrimeHeightJob r565 b181 s181_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b181 s181_6 s181_6L0 s181_6L1)
private theorem s181_7L0 : PrimeHeightJob (wheelSubrow r565 565 618) b181 s181_7 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_7L1 : PrimeHeightJob (wheelSubrow r565 618 625) b181 s181_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s181_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_7Paid : PrimeHeightJob r565 b181 s181_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b181 s181_7 s181_7L0 s181_7L1)
private theorem s181_8L0 : PrimeHeightJob (wheelSubrow r565 565 618) b181 s181_8 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_8L1 : PrimeHeightJob (wheelSubrow r565 618 625) b181 s181_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s181_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_8Paid : PrimeHeightJob r565 b181 s181_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b181 s181_8 s181_8L0 s181_8L1)
private theorem s181_9L0 : PrimeHeightJob (wheelSubrow r565 565 617) b181 s181_9 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_9L1 : PrimeHeightJob (wheelSubrow r565 617 625) b181 s181_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s181_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_9Paid : PrimeHeightJob r565 b181 s181_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b181 s181_9 s181_9L0 s181_9L1)
private theorem s181_10L0 : PrimeHeightJob (wheelSubrow r565 565 617) b181 s181_10 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_10L1 : PrimeHeightJob (wheelSubrow r565 617 625) b181 s181_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s181_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_10Paid : PrimeHeightJob r565 b181 s181_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b181 s181_10 s181_10L0 s181_10L1)
private theorem s181_11L0 : PrimeHeightJob (wheelSubrow r565 565 617) b181 s181_11 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_11L1 : PrimeHeightJob (wheelSubrow r565 617 625) b181 s181_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s181_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_11Paid : PrimeHeightJob r565 b181 s181_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b181 s181_11 s181_11L0 s181_11L1)
private theorem s181_12L0 : PrimeHeightJob (wheelSubrow r565 565 617) b181 s181_12 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_12L1 : PrimeHeightJob (wheelSubrow r565 617 625) b181 s181_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s181_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_12Paid : PrimeHeightJob r565 b181 s181_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b181 s181_12 s181_12L0 s181_12L1)
private theorem s181_13L0 : PrimeHeightJob (wheelSubrow r565 565 616) b181 s181_13 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_13L1 : PrimeHeightJob (wheelSubrow r565 616 625) b181 s181_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s181_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_13Paid : PrimeHeightJob r565 b181 s181_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b181 s181_13 s181_13L0 s181_13L1)
private theorem s181_14L0 : PrimeHeightJob (wheelSubrow r565 565 616) b181 s181_14 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_14L1 : PrimeHeightJob (wheelSubrow r565 616 624) b181 s181_14 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s181_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_14L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_14Paid : PrimeHeightJob r565 b181 s181_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b181 s181_14 s181_14L0 (wheelSubrow_join r565 616 624 625 b181 s181_14 s181_14L1 s181_14L2))
private theorem s181_15L0 : PrimeHeightJob (wheelSubrow r565 565 616) b181 s181_15 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_15L1 : PrimeHeightJob (wheelSubrow r565 616 624) b181 s181_15 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s181_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_15L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_15Paid : PrimeHeightJob r565 b181 s181_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b181 s181_15 s181_15L0 (wheelSubrow_join r565 616 624 625 b181 s181_15 s181_15L1 s181_15L2))
private theorem s181_16L0 : PrimeHeightJob (wheelSubrow r565 565 616) b181 s181_16 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_16L1 : PrimeHeightJob (wheelSubrow r565 616 624) b181 s181_16 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s181_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_16L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_16Paid : PrimeHeightJob r565 b181 s181_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b181 s181_16 s181_16L0 (wheelSubrow_join r565 616 624 625 b181 s181_16 s181_16L1 s181_16L2))
private theorem s181_17L0 : PrimeHeightJob (wheelSubrow r565 565 615) b181 s181_17 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_17L1 : PrimeHeightJob (wheelSubrow r565 615 624) b181 s181_17 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s181_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_17L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_17Paid : PrimeHeightJob r565 b181 s181_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b181 s181_17 s181_17L0 (wheelSubrow_join r565 615 624 625 b181 s181_17 s181_17L1 s181_17L2))
private theorem s181_18L0 : PrimeHeightJob (wheelSubrow r565 565 615) b181 s181_18 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_18L1 : PrimeHeightJob (wheelSubrow r565 615 624) b181 s181_18 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s181_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_18L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_18Paid : PrimeHeightJob r565 b181 s181_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b181 s181_18 s181_18L0 (wheelSubrow_join r565 615 624 625 b181 s181_18 s181_18L1 s181_18L2))
private theorem s181_19L0 : PrimeHeightJob (wheelSubrow r565 565 615) b181 s181_19 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_19L1 : PrimeHeightJob (wheelSubrow r565 615 624) b181 s181_19 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s181_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_19L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_19Paid : PrimeHeightJob r565 b181 s181_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b181 s181_19 s181_19L0 (wheelSubrow_join r565 615 624 625 b181 s181_19 s181_19L1 s181_19L2))
private theorem s181_20L0 : PrimeHeightJob (wheelSubrow r565 565 614) b181 s181_20 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_20L1 : PrimeHeightJob (wheelSubrow r565 614 624) b181 s181_20 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s181_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_20L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_20Paid : PrimeHeightJob r565 b181 s181_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b181 s181_20 s181_20L0 (wheelSubrow_join r565 614 624 625 b181 s181_20 s181_20L1 s181_20L2))
private theorem s181_21L0 : PrimeHeightJob (wheelSubrow r565 565 614) b181 s181_21 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_21L1 : PrimeHeightJob (wheelSubrow r565 614 624) b181 s181_21 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s181_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_21L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_21Paid : PrimeHeightJob r565 b181 s181_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b181 s181_21 s181_21L0 (wheelSubrow_join r565 614 624 625 b181 s181_21 s181_21L1 s181_21L2))
private theorem s181_22L0 : PrimeHeightJob (wheelSubrow r565 565 614) b181 s181_22 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_22L1 : PrimeHeightJob (wheelSubrow r565 614 624) b181 s181_22 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s181_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_22L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_22Paid : PrimeHeightJob r565 b181 s181_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b181 s181_22 s181_22L0 (wheelSubrow_join r565 614 624 625 b181 s181_22 s181_22L1 s181_22L2))
private theorem s181_23L0 : PrimeHeightJob (wheelSubrow r565 565 613) b181 s181_23 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_23L1 : PrimeHeightJob (wheelSubrow r565 613 624) b181 s181_23 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s181_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_23L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_23Paid : PrimeHeightJob r565 b181 s181_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b181 s181_23 s181_23L0 (wheelSubrow_join r565 613 624 625 b181 s181_23 s181_23L1 s181_23L2))
private theorem s181_24L0 : PrimeHeightJob (wheelSubrow r565 565 613) b181 s181_24 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_24L1 : PrimeHeightJob (wheelSubrow r565 613 624) b181 s181_24 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s181_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_24L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_24 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_24Paid : PrimeHeightJob r565 b181 s181_24 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b181 s181_24 s181_24L0 (wheelSubrow_join r565 613 624 625 b181 s181_24 s181_24L1 s181_24L2))
private theorem s181_25L0 : PrimeHeightJob (wheelSubrow r565 565 613) b181 s181_25 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_25L1 : PrimeHeightJob (wheelSubrow r565 613 624) b181 s181_25 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s181_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_25L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_25 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_25Paid : PrimeHeightJob r565 b181 s181_25 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b181 s181_25 s181_25L0 (wheelSubrow_join r565 613 624 625 b181 s181_25 s181_25L1 s181_25L2))
private theorem s181_26L0 : PrimeHeightJob (wheelSubrow r565 565 613) b181 s181_26 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_26L1 : PrimeHeightJob (wheelSubrow r565 613 624) b181 s181_26 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s181_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_26L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_26 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_26Paid : PrimeHeightJob r565 b181 s181_26 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b181 s181_26 s181_26L0 (wheelSubrow_join r565 613 624 625 b181 s181_26 s181_26L1 s181_26L2))
private theorem s181_27L0 : PrimeHeightJob (wheelSubrow r565 565 613) b181 s181_27 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s181_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_27L1 : PrimeHeightJob (wheelSubrow r565 613 624) b181 s181_27 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s181_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_27L2 : PrimeHeightJob (wheelSubrow r565 624 625) b181 s181_27 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s181_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s181_27Paid : PrimeHeightJob r565 b181 s181_27 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b181 s181_27 s181_27L0 (wheelSubrow_join r565 613 624 625 b181 s181_27 s181_27L1 s181_27L2))
theorem complete181 : (∀ e∈b181.block.steps, PrimeHeightJob r565 b181 e) ∧ OscillationJob r565 b181 := by
  constructor
  · intro e he
    change e∈[s181_0,s181_1,s181_2,s181_3,s181_4,s181_5,s181_6,s181_7,s181_8,s181_9,s181_10,s181_11,s181_12,s181_13,s181_14,s181_15,s181_16,s181_17,s181_18,s181_19,s181_20,s181_21,s181_22,s181_23,s181_24,s181_25,s181_26,s181_27] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s181_0Paid
    · exact s181_1Paid
    · exact s181_2Paid
    · exact s181_3Paid
    · exact s181_4Paid
    · exact s181_5Paid
    · exact s181_6Paid
    · exact s181_7Paid
    · exact s181_8Paid
    · exact s181_9Paid
    · exact s181_10Paid
    · exact s181_11Paid
    · exact s181_12Paid
    · exact s181_13Paid
    · exact s181_14Paid
    · exact s181_15Paid
    · exact s181_16Paid
    · exact s181_17Paid
    · exact s181_18Paid
    · exact s181_19Paid
    · exact s181_20Paid
    · exact s181_21Paid
    · exact s181_22Paid
    · exact s181_23Paid
    · exact s181_24Paid
    · exact s181_25Paid
    · exact s181_26Paid
    · exact s181_27Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b181.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete181
private theorem s182_0L0 : PrimeHeightJob (wheelSubrow r565 565 613) b182 s182_0 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_0L1 : PrimeHeightJob (wheelSubrow r565 613 624) b182 s182_0 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s182_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_0L2 : PrimeHeightJob (wheelSubrow r565 624 625) b182 s182_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s182_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_0Paid : PrimeHeightJob r565 b182 s182_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b182 s182_0 s182_0L0 (wheelSubrow_join r565 613 624 625 b182 s182_0 s182_0L1 s182_0L2))
private theorem s182_1L0 : PrimeHeightJob (wheelSubrow r565 565 613) b182 s182_1 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_1L1 : PrimeHeightJob (wheelSubrow r565 613 624) b182 s182_1 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s182_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_1L2 : PrimeHeightJob (wheelSubrow r565 624 625) b182 s182_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s182_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_1Paid : PrimeHeightJob r565 b182 s182_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b182 s182_1 s182_1L0 (wheelSubrow_join r565 613 624 625 b182 s182_1 s182_1L1 s182_1L2))
private theorem s182_2L0 : PrimeHeightJob (wheelSubrow r565 565 612) b182 s182_2 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_2L1 : PrimeHeightJob (wheelSubrow r565 612 624) b182 s182_2 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s182_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_2L2 : PrimeHeightJob (wheelSubrow r565 624 625) b182 s182_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s182_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_2Paid : PrimeHeightJob r565 b182 s182_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b182 s182_2 s182_2L0 (wheelSubrow_join r565 612 624 625 b182 s182_2 s182_2L1 s182_2L2))
private theorem s182_3L0 : PrimeHeightJob (wheelSubrow r565 565 612) b182 s182_3 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_3L1 : PrimeHeightJob (wheelSubrow r565 612 624) b182 s182_3 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s182_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_3L2 : PrimeHeightJob (wheelSubrow r565 624 625) b182 s182_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s182_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_3Paid : PrimeHeightJob r565 b182 s182_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b182 s182_3 s182_3L0 (wheelSubrow_join r565 612 624 625 b182 s182_3 s182_3L1 s182_3L2))
private theorem s182_4L0 : PrimeHeightJob (wheelSubrow r565 565 612) b182 s182_4 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_4L1 : PrimeHeightJob (wheelSubrow r565 612 624) b182 s182_4 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s182_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_4L2 : PrimeHeightJob (wheelSubrow r565 624 625) b182 s182_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s182_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_4Paid : PrimeHeightJob r565 b182 s182_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b182 s182_4 s182_4L0 (wheelSubrow_join r565 612 624 625 b182 s182_4 s182_4L1 s182_4L2))
private theorem s182_5L0 : PrimeHeightJob (wheelSubrow r565 565 611) b182 s182_5 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_5L1 : PrimeHeightJob (wheelSubrow r565 611 624) b182 s182_5 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s182_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_5L2 : PrimeHeightJob (wheelSubrow r565 624 625) b182 s182_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s182_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_5Paid : PrimeHeightJob r565 b182 s182_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b182 s182_5 s182_5L0 (wheelSubrow_join r565 611 624 625 b182 s182_5 s182_5L1 s182_5L2))
private theorem s182_6L0 : PrimeHeightJob (wheelSubrow r565 565 611) b182 s182_6 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_6L1 : PrimeHeightJob (wheelSubrow r565 611 624) b182 s182_6 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s182_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_6L2 : PrimeHeightJob (wheelSubrow r565 624 625) b182 s182_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s182_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_6Paid : PrimeHeightJob r565 b182 s182_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b182 s182_6 s182_6L0 (wheelSubrow_join r565 611 624 625 b182 s182_6 s182_6L1 s182_6L2))
private theorem s182_7L0 : PrimeHeightJob (wheelSubrow r565 565 610) b182 s182_7 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_7L1 : PrimeHeightJob (wheelSubrow r565 610 623) b182 s182_7 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s182_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_7L2 : PrimeHeightJob (wheelSubrow r565 623 625) b182 s182_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s182_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_7Paid : PrimeHeightJob r565 b182 s182_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b182 s182_7 s182_7L0 (wheelSubrow_join r565 610 623 625 b182 s182_7 s182_7L1 s182_7L2))
private theorem s182_8L0 : PrimeHeightJob (wheelSubrow r565 565 610) b182 s182_8 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_8L1 : PrimeHeightJob (wheelSubrow r565 610 623) b182 s182_8 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s182_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_8L2 : PrimeHeightJob (wheelSubrow r565 623 625) b182 s182_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s182_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_8Paid : PrimeHeightJob r565 b182 s182_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b182 s182_8 s182_8L0 (wheelSubrow_join r565 610 623 625 b182 s182_8 s182_8L1 s182_8L2))
private theorem s182_9L0 : PrimeHeightJob (wheelSubrow r565 565 609) b182 s182_9 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_9L1 : PrimeHeightJob (wheelSubrow r565 609 623) b182 s182_9 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s182_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_9L2 : PrimeHeightJob (wheelSubrow r565 623 625) b182 s182_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s182_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_9Paid : PrimeHeightJob r565 b182 s182_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b182 s182_9 s182_9L0 (wheelSubrow_join r565 609 623 625 b182 s182_9 s182_9L1 s182_9L2))
private theorem s182_10L0 : PrimeHeightJob (wheelSubrow r565 565 609) b182 s182_10 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_10L1 : PrimeHeightJob (wheelSubrow r565 609 623) b182 s182_10 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s182_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_10L2 : PrimeHeightJob (wheelSubrow r565 623 625) b182 s182_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s182_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_10Paid : PrimeHeightJob r565 b182 s182_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b182 s182_10 s182_10L0 (wheelSubrow_join r565 609 623 625 b182 s182_10 s182_10L1 s182_10L2))
private theorem s182_11L0 : PrimeHeightJob (wheelSubrow r565 565 608) b182 s182_11 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_11L1 : PrimeHeightJob (wheelSubrow r565 608 623) b182 s182_11 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s182_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_11L2 : PrimeHeightJob (wheelSubrow r565 623 625) b182 s182_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s182_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_11Paid : PrimeHeightJob r565 b182 s182_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 608 625 b182 s182_11 s182_11L0 (wheelSubrow_join r565 608 623 625 b182 s182_11 s182_11L1 s182_11L2))
private theorem s182_12L0 : PrimeHeightJob (wheelSubrow r565 565 608) b182 s182_12 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_12L1 : PrimeHeightJob (wheelSubrow r565 608 623) b182 s182_12 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s182_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_12L2 : PrimeHeightJob (wheelSubrow r565 623 625) b182 s182_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s182_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_12Paid : PrimeHeightJob r565 b182 s182_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 608 625 b182 s182_12 s182_12L0 (wheelSubrow_join r565 608 623 625 b182 s182_12 s182_12L1 s182_12L2))
private theorem s182_13L0 : PrimeHeightJob (wheelSubrow r565 565 607) b182 s182_13 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_13L1 : PrimeHeightJob (wheelSubrow r565 607 622) b182 s182_13 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s182_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_13L2 : PrimeHeightJob (wheelSubrow r565 622 625) b182 s182_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s182_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_13Paid : PrimeHeightJob r565 b182 s182_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b182 s182_13 s182_13L0 (wheelSubrow_join r565 607 622 625 b182 s182_13 s182_13L1 s182_13L2))
private theorem s182_14L0 : PrimeHeightJob (wheelSubrow r565 565 607) b182 s182_14 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_14L1 : PrimeHeightJob (wheelSubrow r565 607 622) b182 s182_14 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s182_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_14L2 : PrimeHeightJob (wheelSubrow r565 622 625) b182 s182_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s182_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_14Paid : PrimeHeightJob r565 b182 s182_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b182 s182_14 s182_14L0 (wheelSubrow_join r565 607 622 625 b182 s182_14 s182_14L1 s182_14L2))
private theorem s182_15L0 : PrimeHeightJob (wheelSubrow r565 565 606) b182 s182_15 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_15L1 : PrimeHeightJob (wheelSubrow r565 606 622) b182 s182_15 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s182_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_15L2 : PrimeHeightJob (wheelSubrow r565 622 625) b182 s182_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s182_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_15Paid : PrimeHeightJob r565 b182 s182_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b182 s182_15 s182_15L0 (wheelSubrow_join r565 606 622 625 b182 s182_15 s182_15L1 s182_15L2))
private theorem s182_16L0 : PrimeHeightJob (wheelSubrow r565 565 606) b182 s182_16 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_16L1 : PrimeHeightJob (wheelSubrow r565 606 622) b182 s182_16 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s182_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_16L2 : PrimeHeightJob (wheelSubrow r565 622 625) b182 s182_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s182_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_16Paid : PrimeHeightJob r565 b182 s182_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b182 s182_16 s182_16L0 (wheelSubrow_join r565 606 622 625 b182 s182_16 s182_16L1 s182_16L2))
private theorem s182_17L0 : PrimeHeightJob (wheelSubrow r565 565 605) b182 s182_17 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_17L1 : PrimeHeightJob (wheelSubrow r565 605 622) b182 s182_17 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s182_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_17L2 : PrimeHeightJob (wheelSubrow r565 622 625) b182 s182_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s182_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_17Paid : PrimeHeightJob r565 b182 s182_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b182 s182_17 s182_17L0 (wheelSubrow_join r565 605 622 625 b182 s182_17 s182_17L1 s182_17L2))
private theorem s182_18L0 : PrimeHeightJob (wheelSubrow r565 565 605) b182 s182_18 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_18L1 : PrimeHeightJob (wheelSubrow r565 605 622) b182 s182_18 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s182_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_18L2 : PrimeHeightJob (wheelSubrow r565 622 625) b182 s182_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s182_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_18Paid : PrimeHeightJob r565 b182 s182_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b182 s182_18 s182_18L0 (wheelSubrow_join r565 605 622 625 b182 s182_18 s182_18L1 s182_18L2))
private theorem s182_19L0 : PrimeHeightJob (wheelSubrow r565 565 604) b182 s182_19 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_19L1 : PrimeHeightJob (wheelSubrow r565 604 621) b182 s182_19 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s182_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_19L2 : PrimeHeightJob (wheelSubrow r565 621 625) b182 s182_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s182_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_19Paid : PrimeHeightJob r565 b182 s182_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 604 625 b182 s182_19 s182_19L0 (wheelSubrow_join r565 604 621 625 b182 s182_19 s182_19L1 s182_19L2))
private theorem s182_20L0 : PrimeHeightJob (wheelSubrow r565 565 604) b182 s182_20 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_20L1 : PrimeHeightJob (wheelSubrow r565 604 621) b182 s182_20 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s182_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_20L2 : PrimeHeightJob (wheelSubrow r565 621 625) b182 s182_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s182_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_20Paid : PrimeHeightJob r565 b182 s182_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 604 625 b182 s182_20 s182_20L0 (wheelSubrow_join r565 604 621 625 b182 s182_20 s182_20L1 s182_20L2))
private theorem s182_21L0 : PrimeHeightJob (wheelSubrow r565 565 604) b182 s182_21 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_21L1 : PrimeHeightJob (wheelSubrow r565 604 621) b182 s182_21 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s182_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_21L2 : PrimeHeightJob (wheelSubrow r565 621 625) b182 s182_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s182_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_21Paid : PrimeHeightJob r565 b182 s182_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 604 625 b182 s182_21 s182_21L0 (wheelSubrow_join r565 604 621 625 b182 s182_21 s182_21L1 s182_21L2))
private theorem s182_22L0 : PrimeHeightJob (wheelSubrow r565 565 603) b182 s182_22 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_22L1 : PrimeHeightJob (wheelSubrow r565 603 621) b182 s182_22 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s182_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_22L2 : PrimeHeightJob (wheelSubrow r565 621 625) b182 s182_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s182_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_22Paid : PrimeHeightJob r565 b182 s182_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 603 625 b182 s182_22 s182_22L0 (wheelSubrow_join r565 603 621 625 b182 s182_22 s182_22L1 s182_22L2))
private theorem s182_23L0 : PrimeHeightJob (wheelSubrow r565 565 603) b182 s182_23 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s182_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_23L1 : PrimeHeightJob (wheelSubrow r565 603 621) b182 s182_23 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s182_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_23L2 : PrimeHeightJob (wheelSubrow r565 621 625) b182 s182_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s182_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s182_23Paid : PrimeHeightJob r565 b182 s182_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 603 625 b182 s182_23 s182_23L0 (wheelSubrow_join r565 603 621 625 b182 s182_23 s182_23L1 s182_23L2))
theorem complete182 : (∀ e∈b182.block.steps, PrimeHeightJob r565 b182 e) ∧ OscillationJob r565 b182 := by
  constructor
  · intro e he
    change e∈[s182_0,s182_1,s182_2,s182_3,s182_4,s182_5,s182_6,s182_7,s182_8,s182_9,s182_10,s182_11,s182_12,s182_13,s182_14,s182_15,s182_16,s182_17,s182_18,s182_19,s182_20,s182_21,s182_22,s182_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s182_0Paid
    · exact s182_1Paid
    · exact s182_2Paid
    · exact s182_3Paid
    · exact s182_4Paid
    · exact s182_5Paid
    · exact s182_6Paid
    · exact s182_7Paid
    · exact s182_8Paid
    · exact s182_9Paid
    · exact s182_10Paid
    · exact s182_11Paid
    · exact s182_12Paid
    · exact s182_13Paid
    · exact s182_14Paid
    · exact s182_15Paid
    · exact s182_16Paid
    · exact s182_17Paid
    · exact s182_18Paid
    · exact s182_19Paid
    · exact s182_20Paid
    · exact s182_21Paid
    · exact s182_22Paid
    · exact s182_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b182.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete182
private theorem s183_0L0 : PrimeHeightJob (wheelSubrow r565 565 603) b183 s183_0 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_0L1 : PrimeHeightJob (wheelSubrow r565 603 621) b183 s183_0 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s183_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_0L2 : PrimeHeightJob (wheelSubrow r565 621 625) b183 s183_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s183_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_0Paid : PrimeHeightJob r565 b183 s183_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 603 625 b183 s183_0 s183_0L0 (wheelSubrow_join r565 603 621 625 b183 s183_0 s183_0L1 s183_0L2))
private theorem s183_1L0 : PrimeHeightJob (wheelSubrow r565 565 602) b183 s183_1 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_1L1 : PrimeHeightJob (wheelSubrow r565 602 620) b183 s183_1 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s183_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_1L2 : PrimeHeightJob (wheelSubrow r565 620 624) b183 s183_1 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s183_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_1L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_1Paid : PrimeHeightJob r565 b183 s183_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b183 s183_1 (wheelSubrow_join r565 565 602 620 b183 s183_1 s183_1L0 s183_1L1) (wheelSubrow_join r565 620 624 625 b183 s183_1 s183_1L2 s183_1L3))
private theorem s183_2L0 : PrimeHeightJob (wheelSubrow r565 565 602) b183 s183_2 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_2L1 : PrimeHeightJob (wheelSubrow r565 602 620) b183 s183_2 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s183_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_2L2 : PrimeHeightJob (wheelSubrow r565 620 624) b183 s183_2 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s183_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_2L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_2Paid : PrimeHeightJob r565 b183 s183_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b183 s183_2 (wheelSubrow_join r565 565 602 620 b183 s183_2 s183_2L0 s183_2L1) (wheelSubrow_join r565 620 624 625 b183 s183_2 s183_2L2 s183_2L3))
private theorem s183_3L0 : PrimeHeightJob (wheelSubrow r565 565 602) b183 s183_3 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_3L1 : PrimeHeightJob (wheelSubrow r565 602 620) b183 s183_3 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s183_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_3L2 : PrimeHeightJob (wheelSubrow r565 620 624) b183 s183_3 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s183_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_3L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_3Paid : PrimeHeightJob r565 b183 s183_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b183 s183_3 (wheelSubrow_join r565 565 602 620 b183 s183_3 s183_3L0 s183_3L1) (wheelSubrow_join r565 620 624 625 b183 s183_3 s183_3L2 s183_3L3))
private theorem s183_4L0 : PrimeHeightJob (wheelSubrow r565 565 601) b183 s183_4 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_4L1 : PrimeHeightJob (wheelSubrow r565 601 620) b183 s183_4 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s183_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_4L2 : PrimeHeightJob (wheelSubrow r565 620 624) b183 s183_4 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s183_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_4L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_4Paid : PrimeHeightJob r565 b183 s183_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b183 s183_4 (wheelSubrow_join r565 565 601 620 b183 s183_4 s183_4L0 s183_4L1) (wheelSubrow_join r565 620 624 625 b183 s183_4 s183_4L2 s183_4L3))
private theorem s183_5L0 : PrimeHeightJob (wheelSubrow r565 565 600) b183 s183_5 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_5L1 : PrimeHeightJob (wheelSubrow r565 600 619) b183 s183_5 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s183_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_5L2 : PrimeHeightJob (wheelSubrow r565 619 624) b183 s183_5 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s183_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_5L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_5Paid : PrimeHeightJob r565 b183 s183_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b183 s183_5 (wheelSubrow_join r565 565 600 619 b183 s183_5 s183_5L0 s183_5L1) (wheelSubrow_join r565 619 624 625 b183 s183_5 s183_5L2 s183_5L3))
private theorem s183_6L0 : PrimeHeightJob (wheelSubrow r565 565 599) b183 s183_6 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_6L1 : PrimeHeightJob (wheelSubrow r565 599 619) b183 s183_6 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s183_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_6L2 : PrimeHeightJob (wheelSubrow r565 619 624) b183 s183_6 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s183_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_6L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_6Paid : PrimeHeightJob r565 b183 s183_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b183 s183_6 (wheelSubrow_join r565 565 599 619 b183 s183_6 s183_6L0 s183_6L1) (wheelSubrow_join r565 619 624 625 b183 s183_6 s183_6L2 s183_6L3))
private theorem s183_7L0 : PrimeHeightJob (wheelSubrow r565 565 599) b183 s183_7 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_7L1 : PrimeHeightJob (wheelSubrow r565 599 618) b183 s183_7 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s183_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_7L2 : PrimeHeightJob (wheelSubrow r565 618 624) b183 s183_7 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s183_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_7L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_7Paid : PrimeHeightJob r565 b183 s183_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b183 s183_7 (wheelSubrow_join r565 565 599 618 b183 s183_7 s183_7L0 s183_7L1) (wheelSubrow_join r565 618 624 625 b183 s183_7 s183_7L2 s183_7L3))
private theorem s183_8L0 : PrimeHeightJob (wheelSubrow r565 565 598) b183 s183_8 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_8L1 : PrimeHeightJob (wheelSubrow r565 598 618) b183 s183_8 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s183_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_8L2 : PrimeHeightJob (wheelSubrow r565 618 624) b183 s183_8 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s183_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_8L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_8Paid : PrimeHeightJob r565 b183 s183_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b183 s183_8 (wheelSubrow_join r565 565 598 618 b183 s183_8 s183_8L0 s183_8L1) (wheelSubrow_join r565 618 624 625 b183 s183_8 s183_8L2 s183_8L3))
private theorem s183_9L0 : PrimeHeightJob (wheelSubrow r565 565 597) b183 s183_9 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_9L1 : PrimeHeightJob (wheelSubrow r565 597 617) b183 s183_9 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s183_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_9L2 : PrimeHeightJob (wheelSubrow r565 617 624) b183 s183_9 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s183_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_9L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_9Paid : PrimeHeightJob r565 b183 s183_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b183 s183_9 (wheelSubrow_join r565 565 597 617 b183 s183_9 s183_9L0 s183_9L1) (wheelSubrow_join r565 617 624 625 b183 s183_9 s183_9L2 s183_9L3))
private theorem s183_10L0 : PrimeHeightJob (wheelSubrow r565 565 596) b183 s183_10 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_10L1 : PrimeHeightJob (wheelSubrow r565 596 617) b183 s183_10 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s183_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_10L2 : PrimeHeightJob (wheelSubrow r565 617 624) b183 s183_10 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s183_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_10L3 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_10Paid : PrimeHeightJob r565 b183 s183_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b183 s183_10 (wheelSubrow_join r565 565 596 617 b183 s183_10 s183_10L0 s183_10L1) (wheelSubrow_join r565 617 624 625 b183 s183_10 s183_10L2 s183_10L3))
private theorem s183_11L0 : PrimeHeightJob (wheelSubrow r565 565 596) b183 s183_11 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_11L1 : PrimeHeightJob (wheelSubrow r565 596 616) b183 s183_11 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s183_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_11L2 : PrimeHeightJob (wheelSubrow r565 616 623) b183 s183_11 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s183_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_11L3 : PrimeHeightJob (wheelSubrow r565 623 625) b183 s183_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s183_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_11Paid : PrimeHeightJob r565 b183 s183_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b183 s183_11 (wheelSubrow_join r565 565 596 616 b183 s183_11 s183_11L0 s183_11L1) (wheelSubrow_join r565 616 623 625 b183 s183_11 s183_11L2 s183_11L3))
private theorem s183_12L0 : PrimeHeightJob (wheelSubrow r565 565 595) b183 s183_12 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_12L1 : PrimeHeightJob (wheelSubrow r565 595 616) b183 s183_12 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s183_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_12L2 : PrimeHeightJob (wheelSubrow r565 616 623) b183 s183_12 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s183_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_12L3 : PrimeHeightJob (wheelSubrow r565 623 625) b183 s183_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s183_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_12Paid : PrimeHeightJob r565 b183 s183_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b183 s183_12 (wheelSubrow_join r565 565 595 616 b183 s183_12 s183_12L0 s183_12L1) (wheelSubrow_join r565 616 623 625 b183 s183_12 s183_12L2 s183_12L3))
private theorem s183_13L0 : PrimeHeightJob (wheelSubrow r565 565 594) b183 s183_13 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_13L1 : PrimeHeightJob (wheelSubrow r565 594 615) b183 s183_13 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s183_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_13L2 : PrimeHeightJob (wheelSubrow r565 615 623) b183 s183_13 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s183_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_13L3 : PrimeHeightJob (wheelSubrow r565 623 625) b183 s183_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s183_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_13Paid : PrimeHeightJob r565 b183 s183_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b183 s183_13 (wheelSubrow_join r565 565 594 615 b183 s183_13 s183_13L0 s183_13L1) (wheelSubrow_join r565 615 623 625 b183 s183_13 s183_13L2 s183_13L3))
private theorem s183_14L0 : PrimeHeightJob (wheelSubrow r565 565 594) b183 s183_14 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_14L1 : PrimeHeightJob (wheelSubrow r565 594 615) b183 s183_14 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s183_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_14L2 : PrimeHeightJob (wheelSubrow r565 615 623) b183 s183_14 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s183_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_14L3 : PrimeHeightJob (wheelSubrow r565 623 625) b183 s183_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s183_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_14Paid : PrimeHeightJob r565 b183 s183_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b183 s183_14 (wheelSubrow_join r565 565 594 615 b183 s183_14 s183_14L0 s183_14L1) (wheelSubrow_join r565 615 623 625 b183 s183_14 s183_14L2 s183_14L3))
private theorem s183_15L0 : PrimeHeightJob (wheelSubrow r565 565 593) b183 s183_15 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_15L1 : PrimeHeightJob (wheelSubrow r565 593 614) b183 s183_15 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s183_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_15L2 : PrimeHeightJob (wheelSubrow r565 614 622) b183 s183_15 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s183_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_15L3 : PrimeHeightJob (wheelSubrow r565 622 625) b183 s183_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s183_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_15Paid : PrimeHeightJob r565 b183 s183_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b183 s183_15 (wheelSubrow_join r565 565 593 614 b183 s183_15 s183_15L0 s183_15L1) (wheelSubrow_join r565 614 622 625 b183 s183_15 s183_15L2 s183_15L3))
private theorem s183_16L0 : PrimeHeightJob (wheelSubrow r565 565 592) b183 s183_16 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_16L1 : PrimeHeightJob (wheelSubrow r565 592 613) b183 s183_16 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s183_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_16L2 : PrimeHeightJob (wheelSubrow r565 613 622) b183 s183_16 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s183_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_16L3 : PrimeHeightJob (wheelSubrow r565 622 625) b183 s183_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s183_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_16Paid : PrimeHeightJob r565 b183 s183_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b183 s183_16 (wheelSubrow_join r565 565 592 613 b183 s183_16 s183_16L0 s183_16L1) (wheelSubrow_join r565 613 622 625 b183 s183_16 s183_16L2 s183_16L3))
private theorem s183_17L0 : PrimeHeightJob (wheelSubrow r565 565 591) b183 s183_17 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_17L1 : PrimeHeightJob (wheelSubrow r565 591 612) b183 s183_17 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s183_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_17L2 : PrimeHeightJob (wheelSubrow r565 612 622) b183 s183_17 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s183_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_17L3 : PrimeHeightJob (wheelSubrow r565 622 625) b183 s183_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s183_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_17Paid : PrimeHeightJob r565 b183 s183_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b183 s183_17 (wheelSubrow_join r565 565 591 612 b183 s183_17 s183_17L0 s183_17L1) (wheelSubrow_join r565 612 622 625 b183 s183_17 s183_17L2 s183_17L3))
private theorem s183_18L0 : PrimeHeightJob (wheelSubrow r565 565 591) b183 s183_18 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_18L1 : PrimeHeightJob (wheelSubrow r565 591 611) b183 s183_18 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s183_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_18L2 : PrimeHeightJob (wheelSubrow r565 611 621) b183 s183_18 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s183_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_18L3 : PrimeHeightJob (wheelSubrow r565 621 624) b183 s183_18 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s183_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_18L4 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_18Paid : PrimeHeightJob r565 b183 s183_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b183 s183_18 (wheelSubrow_join r565 565 591 611 b183 s183_18 s183_18L0 s183_18L1) (wheelSubrow_join r565 611 621 625 b183 s183_18 s183_18L2 (wheelSubrow_join r565 621 624 625 b183 s183_18 s183_18L3 s183_18L4)))
private theorem s183_19L0 : PrimeHeightJob (wheelSubrow r565 565 590) b183 s183_19 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_19L1 : PrimeHeightJob (wheelSubrow r565 590 610) b183 s183_19 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s183_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_19L2 : PrimeHeightJob (wheelSubrow r565 610 621) b183 s183_19 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s183_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_19L3 : PrimeHeightJob (wheelSubrow r565 621 624) b183 s183_19 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s183_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_19L4 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_19Paid : PrimeHeightJob r565 b183 s183_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b183 s183_19 (wheelSubrow_join r565 565 590 610 b183 s183_19 s183_19L0 s183_19L1) (wheelSubrow_join r565 610 621 625 b183 s183_19 s183_19L2 (wheelSubrow_join r565 621 624 625 b183 s183_19 s183_19L3 s183_19L4)))
private theorem s183_20L0 : PrimeHeightJob (wheelSubrow r565 565 589) b183 s183_20 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_20L1 : PrimeHeightJob (wheelSubrow r565 589 609) b183 s183_20 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s183_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_20L2 : PrimeHeightJob (wheelSubrow r565 609 620) b183 s183_20 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s183_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_20L3 : PrimeHeightJob (wheelSubrow r565 620 624) b183 s183_20 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s183_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_20L4 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_20Paid : PrimeHeightJob r565 b183 s183_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b183 s183_20 (wheelSubrow_join r565 565 589 609 b183 s183_20 s183_20L0 s183_20L1) (wheelSubrow_join r565 609 620 625 b183 s183_20 s183_20L2 (wheelSubrow_join r565 620 624 625 b183 s183_20 s183_20L3 s183_20L4)))
private theorem s183_21L0 : PrimeHeightJob (wheelSubrow r565 565 589) b183 s183_21 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_21L1 : PrimeHeightJob (wheelSubrow r565 589 609) b183 s183_21 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s183_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_21L2 : PrimeHeightJob (wheelSubrow r565 609 620) b183 s183_21 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s183_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_21L3 : PrimeHeightJob (wheelSubrow r565 620 624) b183 s183_21 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s183_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_21L4 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_21Paid : PrimeHeightJob r565 b183 s183_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b183 s183_21 (wheelSubrow_join r565 565 589 609 b183 s183_21 s183_21L0 s183_21L1) (wheelSubrow_join r565 609 620 625 b183 s183_21 s183_21L2 (wheelSubrow_join r565 620 624 625 b183 s183_21 s183_21L3 s183_21L4)))
private theorem s183_22L0 : PrimeHeightJob (wheelSubrow r565 565 588) b183 s183_22 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_22L1 : PrimeHeightJob (wheelSubrow r565 588 608) b183 s183_22 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s183_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_22L2 : PrimeHeightJob (wheelSubrow r565 608 619) b183 s183_22 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s183_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_22L3 : PrimeHeightJob (wheelSubrow r565 619 624) b183 s183_22 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s183_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_22L4 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_22Paid : PrimeHeightJob r565 b183 s183_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 608 625 b183 s183_22 (wheelSubrow_join r565 565 588 608 b183 s183_22 s183_22L0 s183_22L1) (wheelSubrow_join r565 608 619 625 b183 s183_22 s183_22L2 (wheelSubrow_join r565 619 624 625 b183 s183_22 s183_22L3 s183_22L4)))
private theorem s183_23L0 : PrimeHeightJob (wheelSubrow r565 565 587) b183 s183_23 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s183_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s183_23L1 : PrimeHeightJob (wheelSubrow r565 587 607) b183 s183_23 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s183_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_23L2 : PrimeHeightJob (wheelSubrow r565 607 619) b183 s183_23 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s183_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_23L3 : PrimeHeightJob (wheelSubrow r565 619 624) b183 s183_23 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s183_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_23L4 : PrimeHeightJob (wheelSubrow r565 624 625) b183 s183_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s183_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s183_23Paid : PrimeHeightJob r565 b183 s183_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b183 s183_23 (wheelSubrow_join r565 565 587 607 b183 s183_23 s183_23L0 s183_23L1) (wheelSubrow_join r565 607 619 625 b183 s183_23 s183_23L2 (wheelSubrow_join r565 619 624 625 b183 s183_23 s183_23L3 s183_23L4)))
theorem complete183 : (∀ e∈b183.block.steps, PrimeHeightJob r565 b183 e) ∧ OscillationJob r565 b183 := by
  constructor
  · intro e he
    change e∈[s183_0,s183_1,s183_2,s183_3,s183_4,s183_5,s183_6,s183_7,s183_8,s183_9,s183_10,s183_11,s183_12,s183_13,s183_14,s183_15,s183_16,s183_17,s183_18,s183_19,s183_20,s183_21,s183_22,s183_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s183_0Paid
    · exact s183_1Paid
    · exact s183_2Paid
    · exact s183_3Paid
    · exact s183_4Paid
    · exact s183_5Paid
    · exact s183_6Paid
    · exact s183_7Paid
    · exact s183_8Paid
    · exact s183_9Paid
    · exact s183_10Paid
    · exact s183_11Paid
    · exact s183_12Paid
    · exact s183_13Paid
    · exact s183_14Paid
    · exact s183_15Paid
    · exact s183_16Paid
    · exact s183_17Paid
    · exact s183_18Paid
    · exact s183_19Paid
    · exact s183_20Paid
    · exact s183_21Paid
    · exact s183_22Paid
    · exact s183_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b183.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete183
end Odd565
end
end K1Next
