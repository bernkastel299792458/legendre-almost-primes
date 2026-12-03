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

private theorem s190_0L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_0 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_0L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_0Paid : PrimeHeightJob r565 b190 s190_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_0 s190_0L0 s190_0L1)
private theorem s190_1L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_1 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_1L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_1Paid : PrimeHeightJob r565 b190 s190_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_1 s190_1L0 s190_1L1)
private theorem s190_2L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_2 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_2L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_2Paid : PrimeHeightJob r565 b190 s190_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_2 s190_2L0 s190_2L1)
private theorem s190_3L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_3 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_3L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_3Paid : PrimeHeightJob r565 b190 s190_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_3 s190_3L0 s190_3L1)
private theorem s190_4L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_4 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_4L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_4Paid : PrimeHeightJob r565 b190 s190_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_4 s190_4L0 s190_4L1)
private theorem s190_5L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_5 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_5L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_5Paid : PrimeHeightJob r565 b190 s190_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_5 s190_5L0 s190_5L1)
private theorem s190_6L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_6 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_6L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_6Paid : PrimeHeightJob r565 b190 s190_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_6 s190_6L0 s190_6L1)
private theorem s190_7L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_7 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_7L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_7Paid : PrimeHeightJob r565 b190 s190_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_7 s190_7L0 s190_7L1)
private theorem s190_8L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_8 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_8L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_8Paid : PrimeHeightJob r565 b190 s190_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_8 s190_8L0 s190_8L1)
private theorem s190_9L0 : PrimeHeightJob (wheelSubrow r565 565 620) b190 s190_9 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_9L1 : PrimeHeightJob (wheelSubrow r565 620 625) b190 s190_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s190_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_9Paid : PrimeHeightJob r565 b190 s190_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b190 s190_9 s190_9L0 s190_9L1)
private theorem s190_10L0 : PrimeHeightJob (wheelSubrow r565 565 619) b190 s190_10 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_10L1 : PrimeHeightJob (wheelSubrow r565 619 625) b190 s190_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s190_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_10Paid : PrimeHeightJob r565 b190 s190_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b190 s190_10 s190_10L0 s190_10L1)
private theorem s190_11L0 : PrimeHeightJob (wheelSubrow r565 565 619) b190 s190_11 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_11L1 : PrimeHeightJob (wheelSubrow r565 619 625) b190 s190_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s190_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_11Paid : PrimeHeightJob r565 b190 s190_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b190 s190_11 s190_11L0 s190_11L1)
private theorem s190_12L0 : PrimeHeightJob (wheelSubrow r565 565 619) b190 s190_12 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_12L1 : PrimeHeightJob (wheelSubrow r565 619 625) b190 s190_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s190_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_12Paid : PrimeHeightJob r565 b190 s190_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b190 s190_12 s190_12L0 s190_12L1)
private theorem s190_13L0 : PrimeHeightJob (wheelSubrow r565 565 619) b190 s190_13 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_13L1 : PrimeHeightJob (wheelSubrow r565 619 625) b190 s190_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s190_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_13Paid : PrimeHeightJob r565 b190 s190_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b190 s190_13 s190_13L0 s190_13L1)
private theorem s190_14L0 : PrimeHeightJob (wheelSubrow r565 565 619) b190 s190_14 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_14L1 : PrimeHeightJob (wheelSubrow r565 619 625) b190 s190_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s190_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_14Paid : PrimeHeightJob r565 b190 s190_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b190 s190_14 s190_14L0 s190_14L1)
private theorem s190_15L0 : PrimeHeightJob (wheelSubrow r565 565 619) b190 s190_15 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_15L1 : PrimeHeightJob (wheelSubrow r565 619 625) b190 s190_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s190_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_15Paid : PrimeHeightJob r565 b190 s190_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b190 s190_15 s190_15L0 s190_15L1)
private theorem s190_16L0 : PrimeHeightJob (wheelSubrow r565 565 618) b190 s190_16 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_16L1 : PrimeHeightJob (wheelSubrow r565 618 625) b190 s190_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s190_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_16Paid : PrimeHeightJob r565 b190 s190_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b190 s190_16 s190_16L0 s190_16L1)
private theorem s190_17L0 : PrimeHeightJob (wheelSubrow r565 565 618) b190 s190_17 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_17L1 : PrimeHeightJob (wheelSubrow r565 618 625) b190 s190_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s190_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_17Paid : PrimeHeightJob r565 b190 s190_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b190 s190_17 s190_17L0 s190_17L1)
private theorem s190_18L0 : PrimeHeightJob (wheelSubrow r565 565 618) b190 s190_18 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_18L1 : PrimeHeightJob (wheelSubrow r565 618 625) b190 s190_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s190_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_18Paid : PrimeHeightJob r565 b190 s190_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b190 s190_18 s190_18L0 s190_18L1)
private theorem s190_19L0 : PrimeHeightJob (wheelSubrow r565 565 618) b190 s190_19 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_19L1 : PrimeHeightJob (wheelSubrow r565 618 625) b190 s190_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s190_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_19Paid : PrimeHeightJob r565 b190 s190_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b190 s190_19 s190_19L0 s190_19L1)
private theorem s190_20L0 : PrimeHeightJob (wheelSubrow r565 565 618) b190 s190_20 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_20L1 : PrimeHeightJob (wheelSubrow r565 618 625) b190 s190_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s190_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_20Paid : PrimeHeightJob r565 b190 s190_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b190 s190_20 s190_20L0 s190_20L1)
private theorem s190_21L0 : PrimeHeightJob (wheelSubrow r565 565 617) b190 s190_21 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_21L1 : PrimeHeightJob (wheelSubrow r565 617 624) b190 s190_21 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s190_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_21L2 : PrimeHeightJob (wheelSubrow r565 624 625) b190 s190_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s190_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_21Paid : PrimeHeightJob r565 b190 s190_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b190 s190_21 s190_21L0 (wheelSubrow_join r565 617 624 625 b190 s190_21 s190_21L1 s190_21L2))
private theorem s190_22L0 : PrimeHeightJob (wheelSubrow r565 565 617) b190 s190_22 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_22L1 : PrimeHeightJob (wheelSubrow r565 617 624) b190 s190_22 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s190_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_22L2 : PrimeHeightJob (wheelSubrow r565 624 625) b190 s190_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s190_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_22Paid : PrimeHeightJob r565 b190 s190_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b190 s190_22 s190_22L0 (wheelSubrow_join r565 617 624 625 b190 s190_22 s190_22L1 s190_22L2))
private theorem s190_23L0 : PrimeHeightJob (wheelSubrow r565 565 617) b190 s190_23 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_23L1 : PrimeHeightJob (wheelSubrow r565 617 624) b190 s190_23 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s190_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_23L2 : PrimeHeightJob (wheelSubrow r565 624 625) b190 s190_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s190_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_23Paid : PrimeHeightJob r565 b190 s190_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b190 s190_23 s190_23L0 (wheelSubrow_join r565 617 624 625 b190 s190_23 s190_23L1 s190_23L2))
private theorem s190_24L0 : PrimeHeightJob (wheelSubrow r565 565 617) b190 s190_24 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_24L1 : PrimeHeightJob (wheelSubrow r565 617 624) b190 s190_24 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s190_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_24L2 : PrimeHeightJob (wheelSubrow r565 624 625) b190 s190_24 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s190_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_24Paid : PrimeHeightJob r565 b190 s190_24 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b190 s190_24 s190_24L0 (wheelSubrow_join r565 617 624 625 b190 s190_24 s190_24L1 s190_24L2))
private theorem s190_25L0 : PrimeHeightJob (wheelSubrow r565 565 617) b190 s190_25 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_25L1 : PrimeHeightJob (wheelSubrow r565 617 624) b190 s190_25 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s190_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_25L2 : PrimeHeightJob (wheelSubrow r565 624 625) b190 s190_25 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s190_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_25Paid : PrimeHeightJob r565 b190 s190_25 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b190 s190_25 s190_25L0 (wheelSubrow_join r565 617 624 625 b190 s190_25 s190_25L1 s190_25L2))
private theorem s190_26L0 : PrimeHeightJob (wheelSubrow r565 565 617) b190 s190_26 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_26L1 : PrimeHeightJob (wheelSubrow r565 617 624) b190 s190_26 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s190_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_26L2 : PrimeHeightJob (wheelSubrow r565 624 625) b190 s190_26 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s190_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_26Paid : PrimeHeightJob r565 b190 s190_26 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b190 s190_26 s190_26L0 (wheelSubrow_join r565 617 624 625 b190 s190_26 s190_26L1 s190_26L2))
private theorem s190_27L0 : PrimeHeightJob (wheelSubrow r565 565 617) b190 s190_27 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s190_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_27L1 : PrimeHeightJob (wheelSubrow r565 617 624) b190 s190_27 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s190_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_27L2 : PrimeHeightJob (wheelSubrow r565 624 625) b190 s190_27 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s190_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s190_27Paid : PrimeHeightJob r565 b190 s190_27 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b190 s190_27 s190_27L0 (wheelSubrow_join r565 617 624 625 b190 s190_27 s190_27L1 s190_27L2))
theorem complete190 : (∀ e∈b190.block.steps, PrimeHeightJob r565 b190 e) ∧ OscillationJob r565 b190 := by
  constructor
  · intro e he
    change e∈[s190_0,s190_1,s190_2,s190_3,s190_4,s190_5,s190_6,s190_7,s190_8,s190_9,s190_10,s190_11,s190_12,s190_13,s190_14,s190_15,s190_16,s190_17,s190_18,s190_19,s190_20,s190_21,s190_22,s190_23,s190_24,s190_25,s190_26,s190_27] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s190_0Paid
    · exact s190_1Paid
    · exact s190_2Paid
    · exact s190_3Paid
    · exact s190_4Paid
    · exact s190_5Paid
    · exact s190_6Paid
    · exact s190_7Paid
    · exact s190_8Paid
    · exact s190_9Paid
    · exact s190_10Paid
    · exact s190_11Paid
    · exact s190_12Paid
    · exact s190_13Paid
    · exact s190_14Paid
    · exact s190_15Paid
    · exact s190_16Paid
    · exact s190_17Paid
    · exact s190_18Paid
    · exact s190_19Paid
    · exact s190_20Paid
    · exact s190_21Paid
    · exact s190_22Paid
    · exact s190_23Paid
    · exact s190_24Paid
    · exact s190_25Paid
    · exact s190_26Paid
    · exact s190_27Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b190.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete190
private theorem s191_0L0 : PrimeHeightJob (wheelSubrow r565 565 616) b191 s191_0 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_0L1 : PrimeHeightJob (wheelSubrow r565 616 624) b191 s191_0 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s191_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_0L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_0Paid : PrimeHeightJob r565 b191 s191_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b191 s191_0 s191_0L0 (wheelSubrow_join r565 616 624 625 b191 s191_0 s191_0L1 s191_0L2))
private theorem s191_1L0 : PrimeHeightJob (wheelSubrow r565 565 616) b191 s191_1 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_1L1 : PrimeHeightJob (wheelSubrow r565 616 624) b191 s191_1 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s191_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_1L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_1Paid : PrimeHeightJob r565 b191 s191_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b191 s191_1 s191_1L0 (wheelSubrow_join r565 616 624 625 b191 s191_1 s191_1L1 s191_1L2))
private theorem s191_2L0 : PrimeHeightJob (wheelSubrow r565 565 616) b191 s191_2 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_2L1 : PrimeHeightJob (wheelSubrow r565 616 624) b191 s191_2 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s191_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_2L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_2Paid : PrimeHeightJob r565 b191 s191_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b191 s191_2 s191_2L0 (wheelSubrow_join r565 616 624 625 b191 s191_2 s191_2L1 s191_2L2))
private theorem s191_3L0 : PrimeHeightJob (wheelSubrow r565 565 616) b191 s191_3 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_3L1 : PrimeHeightJob (wheelSubrow r565 616 624) b191 s191_3 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s191_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_3L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_3Paid : PrimeHeightJob r565 b191 s191_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b191 s191_3 s191_3L0 (wheelSubrow_join r565 616 624 625 b191 s191_3 s191_3L1 s191_3L2))
private theorem s191_4L0 : PrimeHeightJob (wheelSubrow r565 565 616) b191 s191_4 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_4L1 : PrimeHeightJob (wheelSubrow r565 616 624) b191 s191_4 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s191_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_4L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_4Paid : PrimeHeightJob r565 b191 s191_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b191 s191_4 s191_4L0 (wheelSubrow_join r565 616 624 625 b191 s191_4 s191_4L1 s191_4L2))
private theorem s191_5L0 : PrimeHeightJob (wheelSubrow r565 565 615) b191 s191_5 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_5L1 : PrimeHeightJob (wheelSubrow r565 615 624) b191 s191_5 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s191_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_5L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_5Paid : PrimeHeightJob r565 b191 s191_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b191 s191_5 s191_5L0 (wheelSubrow_join r565 615 624 625 b191 s191_5 s191_5L1 s191_5L2))
private theorem s191_6L0 : PrimeHeightJob (wheelSubrow r565 565 615) b191 s191_6 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_6L1 : PrimeHeightJob (wheelSubrow r565 615 624) b191 s191_6 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s191_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_6L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_6Paid : PrimeHeightJob r565 b191 s191_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b191 s191_6 s191_6L0 (wheelSubrow_join r565 615 624 625 b191 s191_6 s191_6L1 s191_6L2))
private theorem s191_7L0 : PrimeHeightJob (wheelSubrow r565 565 615) b191 s191_7 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_7L1 : PrimeHeightJob (wheelSubrow r565 615 624) b191 s191_7 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s191_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_7L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_7Paid : PrimeHeightJob r565 b191 s191_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b191 s191_7 s191_7L0 (wheelSubrow_join r565 615 624 625 b191 s191_7 s191_7L1 s191_7L2))
private theorem s191_8L0 : PrimeHeightJob (wheelSubrow r565 565 614) b191 s191_8 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_8L1 : PrimeHeightJob (wheelSubrow r565 614 624) b191 s191_8 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s191_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_8L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_8Paid : PrimeHeightJob r565 b191 s191_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b191 s191_8 s191_8L0 (wheelSubrow_join r565 614 624 625 b191 s191_8 s191_8L1 s191_8L2))
private theorem s191_9L0 : PrimeHeightJob (wheelSubrow r565 565 614) b191 s191_9 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_9L1 : PrimeHeightJob (wheelSubrow r565 614 624) b191 s191_9 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s191_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_9L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_9Paid : PrimeHeightJob r565 b191 s191_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b191 s191_9 s191_9L0 (wheelSubrow_join r565 614 624 625 b191 s191_9 s191_9L1 s191_9L2))
private theorem s191_10L0 : PrimeHeightJob (wheelSubrow r565 565 614) b191 s191_10 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_10L1 : PrimeHeightJob (wheelSubrow r565 614 624) b191 s191_10 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s191_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_10L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_10Paid : PrimeHeightJob r565 b191 s191_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b191 s191_10 s191_10L0 (wheelSubrow_join r565 614 624 625 b191 s191_10 s191_10L1 s191_10L2))
private theorem s191_11L0 : PrimeHeightJob (wheelSubrow r565 565 613) b191 s191_11 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_11L1 : PrimeHeightJob (wheelSubrow r565 613 624) b191 s191_11 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s191_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_11L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_11Paid : PrimeHeightJob r565 b191 s191_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b191 s191_11 s191_11L0 (wheelSubrow_join r565 613 624 625 b191 s191_11 s191_11L1 s191_11L2))
private theorem s191_12L0 : PrimeHeightJob (wheelSubrow r565 565 613) b191 s191_12 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_12L1 : PrimeHeightJob (wheelSubrow r565 613 624) b191 s191_12 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s191_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_12L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_12Paid : PrimeHeightJob r565 b191 s191_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b191 s191_12 s191_12L0 (wheelSubrow_join r565 613 624 625 b191 s191_12 s191_12L1 s191_12L2))
private theorem s191_13L0 : PrimeHeightJob (wheelSubrow r565 565 613) b191 s191_13 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_13L1 : PrimeHeightJob (wheelSubrow r565 613 624) b191 s191_13 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s191_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_13L2 : PrimeHeightJob (wheelSubrow r565 624 625) b191 s191_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s191_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_13Paid : PrimeHeightJob r565 b191 s191_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b191 s191_13 s191_13L0 (wheelSubrow_join r565 613 624 625 b191 s191_13 s191_13L1 s191_13L2))
private theorem s191_14L0 : PrimeHeightJob (wheelSubrow r565 565 612) b191 s191_14 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_14L1 : PrimeHeightJob (wheelSubrow r565 612 623) b191 s191_14 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s191_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_14L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_14Paid : PrimeHeightJob r565 b191 s191_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b191 s191_14 s191_14L0 (wheelSubrow_join r565 612 623 625 b191 s191_14 s191_14L1 s191_14L2))
private theorem s191_15L0 : PrimeHeightJob (wheelSubrow r565 565 612) b191 s191_15 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_15L1 : PrimeHeightJob (wheelSubrow r565 612 623) b191 s191_15 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s191_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_15L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_15Paid : PrimeHeightJob r565 b191 s191_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b191 s191_15 s191_15L0 (wheelSubrow_join r565 612 623 625 b191 s191_15 s191_15L1 s191_15L2))
private theorem s191_16L0 : PrimeHeightJob (wheelSubrow r565 565 612) b191 s191_16 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_16L1 : PrimeHeightJob (wheelSubrow r565 612 623) b191 s191_16 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s191_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_16L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_16Paid : PrimeHeightJob r565 b191 s191_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b191 s191_16 s191_16L0 (wheelSubrow_join r565 612 623 625 b191 s191_16 s191_16L1 s191_16L2))
private theorem s191_17L0 : PrimeHeightJob (wheelSubrow r565 565 611) b191 s191_17 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_17L1 : PrimeHeightJob (wheelSubrow r565 611 623) b191 s191_17 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s191_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_17L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_17Paid : PrimeHeightJob r565 b191 s191_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b191 s191_17 s191_17L0 (wheelSubrow_join r565 611 623 625 b191 s191_17 s191_17L1 s191_17L2))
private theorem s191_18L0 : PrimeHeightJob (wheelSubrow r565 565 611) b191 s191_18 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_18L1 : PrimeHeightJob (wheelSubrow r565 611 623) b191 s191_18 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s191_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_18L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_18Paid : PrimeHeightJob r565 b191 s191_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b191 s191_18 s191_18L0 (wheelSubrow_join r565 611 623 625 b191 s191_18 s191_18L1 s191_18L2))
private theorem s191_19L0 : PrimeHeightJob (wheelSubrow r565 565 611) b191 s191_19 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_19L1 : PrimeHeightJob (wheelSubrow r565 611 623) b191 s191_19 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s191_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_19L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_19Paid : PrimeHeightJob r565 b191 s191_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b191 s191_19 s191_19L0 (wheelSubrow_join r565 611 623 625 b191 s191_19 s191_19L1 s191_19L2))
private theorem s191_20L0 : PrimeHeightJob (wheelSubrow r565 565 610) b191 s191_20 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_20L1 : PrimeHeightJob (wheelSubrow r565 610 623) b191 s191_20 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s191_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_20L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_20Paid : PrimeHeightJob r565 b191 s191_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b191 s191_20 s191_20L0 (wheelSubrow_join r565 610 623 625 b191 s191_20 s191_20L1 s191_20L2))
private theorem s191_21L0 : PrimeHeightJob (wheelSubrow r565 565 610) b191 s191_21 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_21L1 : PrimeHeightJob (wheelSubrow r565 610 623) b191 s191_21 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s191_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_21L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_21Paid : PrimeHeightJob r565 b191 s191_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b191 s191_21 s191_21L0 (wheelSubrow_join r565 610 623 625 b191 s191_21 s191_21L1 s191_21L2))
private theorem s191_22L0 : PrimeHeightJob (wheelSubrow r565 565 610) b191 s191_22 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_22L1 : PrimeHeightJob (wheelSubrow r565 610 623) b191 s191_22 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s191_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_22L2 : PrimeHeightJob (wheelSubrow r565 623 625) b191 s191_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s191_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_22Paid : PrimeHeightJob r565 b191 s191_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b191 s191_22 s191_22L0 (wheelSubrow_join r565 610 623 625 b191 s191_22 s191_22L1 s191_22L2))
private theorem s191_23L0 : PrimeHeightJob (wheelSubrow r565 565 609) b191 s191_23 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s191_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_23L1 : PrimeHeightJob (wheelSubrow r565 609 622) b191 s191_23 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s191_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_23L2 : PrimeHeightJob (wheelSubrow r565 622 625) b191 s191_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s191_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s191_23Paid : PrimeHeightJob r565 b191 s191_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b191 s191_23 s191_23L0 (wheelSubrow_join r565 609 622 625 b191 s191_23 s191_23L1 s191_23L2))
theorem complete191 : (∀ e∈b191.block.steps, PrimeHeightJob r565 b191 e) ∧ OscillationJob r565 b191 := by
  constructor
  · intro e he
    change e∈[s191_0,s191_1,s191_2,s191_3,s191_4,s191_5,s191_6,s191_7,s191_8,s191_9,s191_10,s191_11,s191_12,s191_13,s191_14,s191_15,s191_16,s191_17,s191_18,s191_19,s191_20,s191_21,s191_22,s191_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s191_0Paid
    · exact s191_1Paid
    · exact s191_2Paid
    · exact s191_3Paid
    · exact s191_4Paid
    · exact s191_5Paid
    · exact s191_6Paid
    · exact s191_7Paid
    · exact s191_8Paid
    · exact s191_9Paid
    · exact s191_10Paid
    · exact s191_11Paid
    · exact s191_12Paid
    · exact s191_13Paid
    · exact s191_14Paid
    · exact s191_15Paid
    · exact s191_16Paid
    · exact s191_17Paid
    · exact s191_18Paid
    · exact s191_19Paid
    · exact s191_20Paid
    · exact s191_21Paid
    · exact s191_22Paid
    · exact s191_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b191.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete191
private theorem s192_0L0 : PrimeHeightJob (wheelSubrow r565 565 609) b192 s192_0 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_0L1 : PrimeHeightJob (wheelSubrow r565 609 622) b192 s192_0 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s192_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_0L2 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_0Paid : PrimeHeightJob r565 b192 s192_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b192 s192_0 s192_0L0 (wheelSubrow_join r565 609 622 625 b192 s192_0 s192_0L1 s192_0L2))
private theorem s192_1L0 : PrimeHeightJob (wheelSubrow r565 565 609) b192 s192_1 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_1L1 : PrimeHeightJob (wheelSubrow r565 609 622) b192 s192_1 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s192_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_1L2 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_1Paid : PrimeHeightJob r565 b192 s192_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b192 s192_1 s192_1L0 (wheelSubrow_join r565 609 622 625 b192 s192_1 s192_1L1 s192_1L2))
private theorem s192_2L0 : PrimeHeightJob (wheelSubrow r565 565 609) b192 s192_2 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_2L1 : PrimeHeightJob (wheelSubrow r565 609 622) b192 s192_2 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s192_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_2L2 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_2Paid : PrimeHeightJob r565 b192 s192_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b192 s192_2 s192_2L0 (wheelSubrow_join r565 609 622 625 b192 s192_2 s192_2L1 s192_2L2))
private theorem s192_3L0 : PrimeHeightJob (wheelSubrow r565 565 609) b192 s192_3 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_3L1 : PrimeHeightJob (wheelSubrow r565 609 622) b192 s192_3 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s192_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_3L2 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_3Paid : PrimeHeightJob r565 b192 s192_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b192 s192_3 s192_3L0 (wheelSubrow_join r565 609 622 625 b192 s192_3 s192_3L1 s192_3L2))
private theorem s192_4L0 : PrimeHeightJob (wheelSubrow r565 565 608) b192 s192_4 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_4L1 : PrimeHeightJob (wheelSubrow r565 608 622) b192 s192_4 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s192_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_4L2 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_4Paid : PrimeHeightJob r565 b192 s192_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 608 625 b192 s192_4 s192_4L0 (wheelSubrow_join r565 608 622 625 b192 s192_4 s192_4L1 s192_4L2))
private theorem s192_5L0 : PrimeHeightJob (wheelSubrow r565 565 608) b192 s192_5 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_5L1 : PrimeHeightJob (wheelSubrow r565 608 622) b192 s192_5 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s192_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_5L2 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_5Paid : PrimeHeightJob r565 b192 s192_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 608 625 b192 s192_5 s192_5L0 (wheelSubrow_join r565 608 622 625 b192 s192_5 s192_5L1 s192_5L2))
private theorem s192_6L0 : PrimeHeightJob (wheelSubrow r565 565 607) b192 s192_6 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_6L1 : PrimeHeightJob (wheelSubrow r565 607 622) b192 s192_6 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s192_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_6L2 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_6Paid : PrimeHeightJob r565 b192 s192_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b192 s192_6 s192_6L0 (wheelSubrow_join r565 607 622 625 b192 s192_6 s192_6L1 s192_6L2))
private theorem s192_7L0 : PrimeHeightJob (wheelSubrow r565 565 607) b192 s192_7 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_7L1 : PrimeHeightJob (wheelSubrow r565 607 621) b192 s192_7 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s192_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_7L2 : PrimeHeightJob (wheelSubrow r565 621 625) b192 s192_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s192_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_7Paid : PrimeHeightJob r565 b192 s192_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b192 s192_7 s192_7L0 (wheelSubrow_join r565 607 621 625 b192 s192_7 s192_7L1 s192_7L2))
private theorem s192_8L0 : PrimeHeightJob (wheelSubrow r565 565 606) b192 s192_8 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_8L1 : PrimeHeightJob (wheelSubrow r565 606 621) b192 s192_8 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s192_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_8L2 : PrimeHeightJob (wheelSubrow r565 621 625) b192 s192_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s192_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_8Paid : PrimeHeightJob r565 b192 s192_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b192 s192_8 s192_8L0 (wheelSubrow_join r565 606 621 625 b192 s192_8 s192_8L1 s192_8L2))
private theorem s192_9L0 : PrimeHeightJob (wheelSubrow r565 565 606) b192 s192_9 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_9L1 : PrimeHeightJob (wheelSubrow r565 606 621) b192 s192_9 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s192_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_9L2 : PrimeHeightJob (wheelSubrow r565 621 625) b192 s192_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s192_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_9Paid : PrimeHeightJob r565 b192 s192_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b192 s192_9 s192_9L0 (wheelSubrow_join r565 606 621 625 b192 s192_9 s192_9L1 s192_9L2))
private theorem s192_10L0 : PrimeHeightJob (wheelSubrow r565 565 605) b192 s192_10 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_10L1 : PrimeHeightJob (wheelSubrow r565 605 621) b192 s192_10 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s192_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_10L2 : PrimeHeightJob (wheelSubrow r565 621 625) b192 s192_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s192_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_10Paid : PrimeHeightJob r565 b192 s192_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b192 s192_10 s192_10L0 (wheelSubrow_join r565 605 621 625 b192 s192_10 s192_10L1 s192_10L2))
private theorem s192_11L0 : PrimeHeightJob (wheelSubrow r565 565 605) b192 s192_11 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_11L1 : PrimeHeightJob (wheelSubrow r565 605 620) b192 s192_11 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s192_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_11L2 : PrimeHeightJob (wheelSubrow r565 620 624) b192 s192_11 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s192_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_11L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_11Paid : PrimeHeightJob r565 b192 s192_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b192 s192_11 (wheelSubrow_join r565 565 605 620 b192 s192_11 s192_11L0 s192_11L1) (wheelSubrow_join r565 620 624 625 b192 s192_11 s192_11L2 s192_11L3))
private theorem s192_12L0 : PrimeHeightJob (wheelSubrow r565 565 604) b192 s192_12 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_12L1 : PrimeHeightJob (wheelSubrow r565 604 620) b192 s192_12 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s192_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_12L2 : PrimeHeightJob (wheelSubrow r565 620 624) b192 s192_12 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s192_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_12L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_12Paid : PrimeHeightJob r565 b192 s192_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b192 s192_12 (wheelSubrow_join r565 565 604 620 b192 s192_12 s192_12L0 s192_12L1) (wheelSubrow_join r565 620 624 625 b192 s192_12 s192_12L2 s192_12L3))
private theorem s192_13L0 : PrimeHeightJob (wheelSubrow r565 565 604) b192 s192_13 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_13L1 : PrimeHeightJob (wheelSubrow r565 604 620) b192 s192_13 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s192_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_13L2 : PrimeHeightJob (wheelSubrow r565 620 624) b192 s192_13 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s192_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_13L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_13Paid : PrimeHeightJob r565 b192 s192_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b192 s192_13 (wheelSubrow_join r565 565 604 620 b192 s192_13 s192_13L0 s192_13L1) (wheelSubrow_join r565 620 624 625 b192 s192_13 s192_13L2 s192_13L3))
private theorem s192_14L0 : PrimeHeightJob (wheelSubrow r565 565 603) b192 s192_14 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_14L1 : PrimeHeightJob (wheelSubrow r565 603 619) b192 s192_14 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s192_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_14L2 : PrimeHeightJob (wheelSubrow r565 619 624) b192 s192_14 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s192_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_14L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_14Paid : PrimeHeightJob r565 b192 s192_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b192 s192_14 (wheelSubrow_join r565 565 603 619 b192 s192_14 s192_14L0 s192_14L1) (wheelSubrow_join r565 619 624 625 b192 s192_14 s192_14L2 s192_14L3))
private theorem s192_15L0 : PrimeHeightJob (wheelSubrow r565 565 602) b192 s192_15 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_15L1 : PrimeHeightJob (wheelSubrow r565 602 619) b192 s192_15 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s192_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_15L2 : PrimeHeightJob (wheelSubrow r565 619 624) b192 s192_15 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s192_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_15L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_15Paid : PrimeHeightJob r565 b192 s192_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b192 s192_15 (wheelSubrow_join r565 565 602 619 b192 s192_15 s192_15L0 s192_15L1) (wheelSubrow_join r565 619 624 625 b192 s192_15 s192_15L2 s192_15L3))
private theorem s192_16L0 : PrimeHeightJob (wheelSubrow r565 565 602) b192 s192_16 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_16L1 : PrimeHeightJob (wheelSubrow r565 602 619) b192 s192_16 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s192_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_16L2 : PrimeHeightJob (wheelSubrow r565 619 624) b192 s192_16 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s192_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_16L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_16Paid : PrimeHeightJob r565 b192 s192_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b192 s192_16 (wheelSubrow_join r565 565 602 619 b192 s192_16 s192_16L0 s192_16L1) (wheelSubrow_join r565 619 624 625 b192 s192_16 s192_16L2 s192_16L3))
private theorem s192_17L0 : PrimeHeightJob (wheelSubrow r565 565 601) b192 s192_17 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_17L1 : PrimeHeightJob (wheelSubrow r565 601 618) b192 s192_17 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s192_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_17L2 : PrimeHeightJob (wheelSubrow r565 618 624) b192 s192_17 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s192_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_17L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_17Paid : PrimeHeightJob r565 b192 s192_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b192 s192_17 (wheelSubrow_join r565 565 601 618 b192 s192_17 s192_17L0 s192_17L1) (wheelSubrow_join r565 618 624 625 b192 s192_17 s192_17L2 s192_17L3))
private theorem s192_18L0 : PrimeHeightJob (wheelSubrow r565 565 600) b192 s192_18 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_18L1 : PrimeHeightJob (wheelSubrow r565 600 618) b192 s192_18 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s192_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_18L2 : PrimeHeightJob (wheelSubrow r565 618 624) b192 s192_18 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s192_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_18L3 : PrimeHeightJob (wheelSubrow r565 624 625) b192 s192_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s192_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_18Paid : PrimeHeightJob r565 b192 s192_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b192 s192_18 (wheelSubrow_join r565 565 600 618 b192 s192_18 s192_18L0 s192_18L1) (wheelSubrow_join r565 618 624 625 b192 s192_18 s192_18L2 s192_18L3))
private theorem s192_19L0 : PrimeHeightJob (wheelSubrow r565 565 600) b192 s192_19 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_19L1 : PrimeHeightJob (wheelSubrow r565 600 617) b192 s192_19 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s192_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_19L2 : PrimeHeightJob (wheelSubrow r565 617 623) b192 s192_19 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s192_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_19L3 : PrimeHeightJob (wheelSubrow r565 623 625) b192 s192_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s192_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_19Paid : PrimeHeightJob r565 b192 s192_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b192 s192_19 (wheelSubrow_join r565 565 600 617 b192 s192_19 s192_19L0 s192_19L1) (wheelSubrow_join r565 617 623 625 b192 s192_19 s192_19L2 s192_19L3))
private theorem s192_20L0 : PrimeHeightJob (wheelSubrow r565 565 599) b192 s192_20 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_20L1 : PrimeHeightJob (wheelSubrow r565 599 617) b192 s192_20 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s192_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_20L2 : PrimeHeightJob (wheelSubrow r565 617 623) b192 s192_20 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s192_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_20L3 : PrimeHeightJob (wheelSubrow r565 623 625) b192 s192_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s192_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_20Paid : PrimeHeightJob r565 b192 s192_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b192 s192_20 (wheelSubrow_join r565 565 599 617 b192 s192_20 s192_20L0 s192_20L1) (wheelSubrow_join r565 617 623 625 b192 s192_20 s192_20L2 s192_20L3))
private theorem s192_21L0 : PrimeHeightJob (wheelSubrow r565 565 598) b192 s192_21 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_21L1 : PrimeHeightJob (wheelSubrow r565 598 616) b192 s192_21 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s192_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_21L2 : PrimeHeightJob (wheelSubrow r565 616 623) b192 s192_21 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s192_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_21L3 : PrimeHeightJob (wheelSubrow r565 623 625) b192 s192_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s192_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_21Paid : PrimeHeightJob r565 b192 s192_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b192 s192_21 (wheelSubrow_join r565 565 598 616 b192 s192_21 s192_21L0 s192_21L1) (wheelSubrow_join r565 616 623 625 b192 s192_21 s192_21L2 s192_21L3))
private theorem s192_22L0 : PrimeHeightJob (wheelSubrow r565 565 598) b192 s192_22 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_22L1 : PrimeHeightJob (wheelSubrow r565 598 616) b192 s192_22 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s192_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_22L2 : PrimeHeightJob (wheelSubrow r565 616 623) b192 s192_22 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s192_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_22L3 : PrimeHeightJob (wheelSubrow r565 623 625) b192 s192_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s192_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_22Paid : PrimeHeightJob r565 b192 s192_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b192 s192_22 (wheelSubrow_join r565 565 598 616 b192 s192_22 s192_22L0 s192_22L1) (wheelSubrow_join r565 616 623 625 b192 s192_22 s192_22L2 s192_22L3))
private theorem s192_23L0 : PrimeHeightJob (wheelSubrow r565 565 597) b192 s192_23 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s192_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_23L1 : PrimeHeightJob (wheelSubrow r565 597 615) b192 s192_23 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s192_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_23L2 : PrimeHeightJob (wheelSubrow r565 615 622) b192 s192_23 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s192_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_23L3 : PrimeHeightJob (wheelSubrow r565 622 625) b192 s192_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s192_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s192_23Paid : PrimeHeightJob r565 b192 s192_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b192 s192_23 (wheelSubrow_join r565 565 597 615 b192 s192_23 s192_23L0 s192_23L1) (wheelSubrow_join r565 615 622 625 b192 s192_23 s192_23L2 s192_23L3))
theorem complete192 : (∀ e∈b192.block.steps, PrimeHeightJob r565 b192 e) ∧ OscillationJob r565 b192 := by
  constructor
  · intro e he
    change e∈[s192_0,s192_1,s192_2,s192_3,s192_4,s192_5,s192_6,s192_7,s192_8,s192_9,s192_10,s192_11,s192_12,s192_13,s192_14,s192_15,s192_16,s192_17,s192_18,s192_19,s192_20,s192_21,s192_22,s192_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s192_0Paid
    · exact s192_1Paid
    · exact s192_2Paid
    · exact s192_3Paid
    · exact s192_4Paid
    · exact s192_5Paid
    · exact s192_6Paid
    · exact s192_7Paid
    · exact s192_8Paid
    · exact s192_9Paid
    · exact s192_10Paid
    · exact s192_11Paid
    · exact s192_12Paid
    · exact s192_13Paid
    · exact s192_14Paid
    · exact s192_15Paid
    · exact s192_16Paid
    · exact s192_17Paid
    · exact s192_18Paid
    · exact s192_19Paid
    · exact s192_20Paid
    · exact s192_21Paid
    · exact s192_22Paid
    · exact s192_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b192.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete192
private theorem s193_0L0 : PrimeHeightJob (wheelSubrow r565 565 596) b193 s193_0 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_0L1 : PrimeHeightJob (wheelSubrow r565 596 614) b193 s193_0 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s193_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_0L2 : PrimeHeightJob (wheelSubrow r565 614 622) b193 s193_0 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s193_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_0L3 : PrimeHeightJob (wheelSubrow r565 622 625) b193 s193_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s193_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_0Paid : PrimeHeightJob r565 b193 s193_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b193 s193_0 (wheelSubrow_join r565 565 596 614 b193 s193_0 s193_0L0 s193_0L1) (wheelSubrow_join r565 614 622 625 b193 s193_0 s193_0L2 s193_0L3))
private theorem s193_1L0 : PrimeHeightJob (wheelSubrow r565 565 595) b193 s193_1 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_1L1 : PrimeHeightJob (wheelSubrow r565 595 614) b193 s193_1 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s193_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_1L2 : PrimeHeightJob (wheelSubrow r565 614 622) b193 s193_1 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s193_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_1L3 : PrimeHeightJob (wheelSubrow r565 622 625) b193 s193_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s193_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_1Paid : PrimeHeightJob r565 b193 s193_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b193 s193_1 (wheelSubrow_join r565 565 595 614 b193 s193_1 s193_1L0 s193_1L1) (wheelSubrow_join r565 614 622 625 b193 s193_1 s193_1L2 s193_1L3))
private theorem s193_2L0 : PrimeHeightJob (wheelSubrow r565 565 594) b193 s193_2 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_2L1 : PrimeHeightJob (wheelSubrow r565 594 613) b193 s193_2 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s193_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_2L2 : PrimeHeightJob (wheelSubrow r565 613 621) b193 s193_2 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s193_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_2L3 : PrimeHeightJob (wheelSubrow r565 621 624) b193 s193_2 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s193_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_2L4 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_2Paid : PrimeHeightJob r565 b193 s193_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b193 s193_2 (wheelSubrow_join r565 565 594 613 b193 s193_2 s193_2L0 s193_2L1) (wheelSubrow_join r565 613 621 625 b193 s193_2 s193_2L2 (wheelSubrow_join r565 621 624 625 b193 s193_2 s193_2L3 s193_2L4)))
private theorem s193_3L0 : PrimeHeightJob (wheelSubrow r565 565 594) b193 s193_3 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_3L1 : PrimeHeightJob (wheelSubrow r565 594 612) b193 s193_3 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s193_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_3L2 : PrimeHeightJob (wheelSubrow r565 612 621) b193 s193_3 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s193_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_3L3 : PrimeHeightJob (wheelSubrow r565 621 624) b193 s193_3 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s193_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_3L4 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_3Paid : PrimeHeightJob r565 b193 s193_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b193 s193_3 (wheelSubrow_join r565 565 594 612 b193 s193_3 s193_3L0 s193_3L1) (wheelSubrow_join r565 612 621 625 b193 s193_3 s193_3L2 (wheelSubrow_join r565 621 624 625 b193 s193_3 s193_3L3 s193_3L4)))
private theorem s193_4L0 : PrimeHeightJob (wheelSubrow r565 565 593) b193 s193_4 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_4L1 : PrimeHeightJob (wheelSubrow r565 593 612) b193 s193_4 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s193_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_4L2 : PrimeHeightJob (wheelSubrow r565 612 621) b193 s193_4 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s193_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_4L3 : PrimeHeightJob (wheelSubrow r565 621 624) b193 s193_4 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s193_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_4L4 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_4Paid : PrimeHeightJob r565 b193 s193_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b193 s193_4 (wheelSubrow_join r565 565 593 612 b193 s193_4 s193_4L0 s193_4L1) (wheelSubrow_join r565 612 621 625 b193 s193_4 s193_4L2 (wheelSubrow_join r565 621 624 625 b193 s193_4 s193_4L3 s193_4L4)))
private theorem s193_5L0 : PrimeHeightJob (wheelSubrow r565 565 592) b193 s193_5 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_5L1 : PrimeHeightJob (wheelSubrow r565 592 611) b193 s193_5 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s193_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_5L2 : PrimeHeightJob (wheelSubrow r565 611 620) b193 s193_5 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s193_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_5L3 : PrimeHeightJob (wheelSubrow r565 620 624) b193 s193_5 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s193_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_5L4 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_5Paid : PrimeHeightJob r565 b193 s193_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b193 s193_5 (wheelSubrow_join r565 565 592 611 b193 s193_5 s193_5L0 s193_5L1) (wheelSubrow_join r565 611 620 625 b193 s193_5 s193_5L2 (wheelSubrow_join r565 620 624 625 b193 s193_5 s193_5L3 s193_5L4)))
private theorem s193_6L0 : PrimeHeightJob (wheelSubrow r565 565 591) b193 s193_6 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_6L1 : PrimeHeightJob (wheelSubrow r565 591 610) b193 s193_6 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s193_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_6L2 : PrimeHeightJob (wheelSubrow r565 610 620) b193 s193_6 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s193_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_6L3 : PrimeHeightJob (wheelSubrow r565 620 624) b193 s193_6 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s193_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_6L4 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_6Paid : PrimeHeightJob r565 b193 s193_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b193 s193_6 (wheelSubrow_join r565 565 591 610 b193 s193_6 s193_6L0 s193_6L1) (wheelSubrow_join r565 610 620 625 b193 s193_6 s193_6L2 (wheelSubrow_join r565 620 624 625 b193 s193_6 s193_6L3 s193_6L4)))
private theorem s193_7L0 : PrimeHeightJob (wheelSubrow r565 565 590) b193 s193_7 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_7L1 : PrimeHeightJob (wheelSubrow r565 590 609) b193 s193_7 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s193_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_7L2 : PrimeHeightJob (wheelSubrow r565 609 619) b193 s193_7 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s193_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_7L3 : PrimeHeightJob (wheelSubrow r565 619 623) b193 s193_7 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s193_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_7L4 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_7Paid : PrimeHeightJob r565 b193 s193_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b193 s193_7 (wheelSubrow_join r565 565 590 609 b193 s193_7 s193_7L0 s193_7L1) (wheelSubrow_join r565 609 619 625 b193 s193_7 s193_7L2 (wheelSubrow_join r565 619 623 625 b193 s193_7 s193_7L3 s193_7L4)))
private theorem s193_8L0 : PrimeHeightJob (wheelSubrow r565 565 589) b193 s193_8 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_8L1 : PrimeHeightJob (wheelSubrow r565 589 607) b193 s193_8 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s193_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_8L2 : PrimeHeightJob (wheelSubrow r565 607 618) b193 s193_8 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s193_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_8L3 : PrimeHeightJob (wheelSubrow r565 618 623) b193 s193_8 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s193_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_8L4 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_8Paid : PrimeHeightJob r565 b193 s193_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b193 s193_8 (wheelSubrow_join r565 565 589 607 b193 s193_8 s193_8L0 s193_8L1) (wheelSubrow_join r565 607 618 625 b193 s193_8 s193_8L2 (wheelSubrow_join r565 618 623 625 b193 s193_8 s193_8L3 s193_8L4)))
private theorem s193_9L0 : PrimeHeightJob (wheelSubrow r565 565 588) b193 s193_9 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_9L1 : PrimeHeightJob (wheelSubrow r565 588 606) b193 s193_9 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s193_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_9L2 : PrimeHeightJob (wheelSubrow r565 606 617) b193 s193_9 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s193_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_9L3 : PrimeHeightJob (wheelSubrow r565 617 622) b193 s193_9 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s193_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_9L4 : PrimeHeightJob (wheelSubrow r565 622 625) b193 s193_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s193_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_9Paid : PrimeHeightJob r565 b193 s193_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b193 s193_9 (wheelSubrow_join r565 565 588 606 b193 s193_9 s193_9L0 s193_9L1) (wheelSubrow_join r565 606 617 625 b193 s193_9 s193_9L2 (wheelSubrow_join r565 617 622 625 b193 s193_9 s193_9L3 s193_9L4)))
private theorem s193_10L0 : PrimeHeightJob (wheelSubrow r565 565 588) b193 s193_10 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_10L1 : PrimeHeightJob (wheelSubrow r565 588 606) b193 s193_10 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s193_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_10L2 : PrimeHeightJob (wheelSubrow r565 606 617) b193 s193_10 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s193_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_10L3 : PrimeHeightJob (wheelSubrow r565 617 622) b193 s193_10 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s193_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_10L4 : PrimeHeightJob (wheelSubrow r565 622 625) b193 s193_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s193_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_10Paid : PrimeHeightJob r565 b193 s193_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b193 s193_10 (wheelSubrow_join r565 565 588 606 b193 s193_10 s193_10L0 s193_10L1) (wheelSubrow_join r565 606 617 625 b193 s193_10 s193_10L2 (wheelSubrow_join r565 617 622 625 b193 s193_10 s193_10L3 s193_10L4)))
private theorem s193_11L0 : PrimeHeightJob (wheelSubrow r565 565 587) b193 s193_11 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_11L1 : PrimeHeightJob (wheelSubrow r565 587 605) b193 s193_11 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s193_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_11L2 : PrimeHeightJob (wheelSubrow r565 605 616) b193 s193_11 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s193_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_11L3 : PrimeHeightJob (wheelSubrow r565 616 622) b193 s193_11 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s193_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_11L4 : PrimeHeightJob (wheelSubrow r565 622 624) b193 s193_11 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s193_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_11L5 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_11Paid : PrimeHeightJob r565 b193 s193_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b193 s193_11 (wheelSubrow_join r565 565 587 616 b193 s193_11 s193_11L0 (wheelSubrow_join r565 587 605 616 b193 s193_11 s193_11L1 s193_11L2)) (wheelSubrow_join r565 616 622 625 b193 s193_11 s193_11L3 (wheelSubrow_join r565 622 624 625 b193 s193_11 s193_11L4 s193_11L5)))
private theorem s193_12L0 : PrimeHeightJob (wheelSubrow r565 565 587) b193 s193_12 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_12L1 : PrimeHeightJob (wheelSubrow r565 587 604) b193 s193_12 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s193_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_12L2 : PrimeHeightJob (wheelSubrow r565 604 615) b193 s193_12 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s193_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_12L3 : PrimeHeightJob (wheelSubrow r565 615 621) b193 s193_12 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s193_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_12L4 : PrimeHeightJob (wheelSubrow r565 621 624) b193 s193_12 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s193_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_12L5 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_12Paid : PrimeHeightJob r565 b193 s193_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b193 s193_12 (wheelSubrow_join r565 565 587 615 b193 s193_12 s193_12L0 (wheelSubrow_join r565 587 604 615 b193 s193_12 s193_12L1 s193_12L2)) (wheelSubrow_join r565 615 621 625 b193 s193_12 s193_12L3 (wheelSubrow_join r565 621 624 625 b193 s193_12 s193_12L4 s193_12L5)))
private theorem s193_13L0 : PrimeHeightJob (wheelSubrow r565 565 586) b193 s193_13 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_13L1 : PrimeHeightJob (wheelSubrow r565 586 603) b193 s193_13 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s193_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_13L2 : PrimeHeightJob (wheelSubrow r565 603 614) b193 s193_13 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s193_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_13L3 : PrimeHeightJob (wheelSubrow r565 614 620) b193 s193_13 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s193_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_13L4 : PrimeHeightJob (wheelSubrow r565 620 624) b193 s193_13 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s193_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_13L5 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_13Paid : PrimeHeightJob r565 b193 s193_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b193 s193_13 (wheelSubrow_join r565 565 586 614 b193 s193_13 s193_13L0 (wheelSubrow_join r565 586 603 614 b193 s193_13 s193_13L1 s193_13L2)) (wheelSubrow_join r565 614 620 625 b193 s193_13 s193_13L3 (wheelSubrow_join r565 620 624 625 b193 s193_13 s193_13L4 s193_13L5)))
private theorem s193_14L0 : PrimeHeightJob (wheelSubrow r565 565 585) b193 s193_14 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_14L1 : PrimeHeightJob (wheelSubrow r565 585 601) b193 s193_14 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s193_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_14L2 : PrimeHeightJob (wheelSubrow r565 601 613) b193 s193_14 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s193_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_14L3 : PrimeHeightJob (wheelSubrow r565 613 620) b193 s193_14 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s193_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_14L4 : PrimeHeightJob (wheelSubrow r565 620 623) b193 s193_14 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s193_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_14L5 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_14Paid : PrimeHeightJob r565 b193 s193_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b193 s193_14 (wheelSubrow_join r565 565 585 613 b193 s193_14 s193_14L0 (wheelSubrow_join r565 585 601 613 b193 s193_14 s193_14L1 s193_14L2)) (wheelSubrow_join r565 613 620 625 b193 s193_14 s193_14L3 (wheelSubrow_join r565 620 623 625 b193 s193_14 s193_14L4 s193_14L5)))
private theorem s193_15L0 : PrimeHeightJob (wheelSubrow r565 565 584) b193 s193_15 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_15L1 : PrimeHeightJob (wheelSubrow r565 584 600) b193 s193_15 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s193_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_15L2 : PrimeHeightJob (wheelSubrow r565 600 612) b193 s193_15 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s193_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_15L3 : PrimeHeightJob (wheelSubrow r565 612 619) b193 s193_15 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s193_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_15L4 : PrimeHeightJob (wheelSubrow r565 619 623) b193 s193_15 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s193_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_15L5 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_15Paid : PrimeHeightJob r565 b193 s193_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b193 s193_15 (wheelSubrow_join r565 565 584 612 b193 s193_15 s193_15L0 (wheelSubrow_join r565 584 600 612 b193 s193_15 s193_15L1 s193_15L2)) (wheelSubrow_join r565 612 619 625 b193 s193_15 s193_15L3 (wheelSubrow_join r565 619 623 625 b193 s193_15 s193_15L4 s193_15L5)))
private theorem s193_16L0 : PrimeHeightJob (wheelSubrow r565 565 584) b193 s193_16 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_16L1 : PrimeHeightJob (wheelSubrow r565 584 599) b193 s193_16 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s193_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_16L2 : PrimeHeightJob (wheelSubrow r565 599 611) b193 s193_16 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s193_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_16L3 : PrimeHeightJob (wheelSubrow r565 611 618) b193 s193_16 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s193_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_16L4 : PrimeHeightJob (wheelSubrow r565 618 622) b193 s193_16 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s193_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_16L5 : PrimeHeightJob (wheelSubrow r565 622 624) b193 s193_16 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s193_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_16L6 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_16Paid : PrimeHeightJob r565 b193 s193_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b193 s193_16 (wheelSubrow_join r565 565 584 611 b193 s193_16 s193_16L0 (wheelSubrow_join r565 584 599 611 b193 s193_16 s193_16L1 s193_16L2)) (wheelSubrow_join r565 611 622 625 b193 s193_16 (wheelSubrow_join r565 611 618 622 b193 s193_16 s193_16L3 s193_16L4) (wheelSubrow_join r565 622 624 625 b193 s193_16 s193_16L5 s193_16L6)))
private theorem s193_17L0 : PrimeHeightJob (wheelSubrow r565 565 583) b193 s193_17 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s193_17L1 : PrimeHeightJob (wheelSubrow r565 583 597) b193 s193_17 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s193_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_17L2 : PrimeHeightJob (wheelSubrow r565 597 609) b193 s193_17 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s193_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_17L3 : PrimeHeightJob (wheelSubrow r565 609 617) b193 s193_17 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s193_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_17L4 : PrimeHeightJob (wheelSubrow r565 617 622) b193 s193_17 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s193_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_17L5 : PrimeHeightJob (wheelSubrow r565 622 624) b193 s193_17 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s193_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_17L6 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_17Paid : PrimeHeightJob r565 b193 s193_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b193 s193_17 (wheelSubrow_join r565 565 583 609 b193 s193_17 s193_17L0 (wheelSubrow_join r565 583 597 609 b193 s193_17 s193_17L1 s193_17L2)) (wheelSubrow_join r565 609 622 625 b193 s193_17 (wheelSubrow_join r565 609 617 622 b193 s193_17 s193_17L3 s193_17L4) (wheelSubrow_join r565 622 624 625 b193 s193_17 s193_17L5 s193_17L6)))
private theorem s193_18L0 : PrimeHeightJob (wheelSubrow r565 565 583) b193 s193_18 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s193_18L1 : PrimeHeightJob (wheelSubrow r565 583 597) b193 s193_18 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s193_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_18L2 : PrimeHeightJob (wheelSubrow r565 597 608) b193 s193_18 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s193_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_18L3 : PrimeHeightJob (wheelSubrow r565 608 616) b193 s193_18 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s193_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_18L4 : PrimeHeightJob (wheelSubrow r565 616 621) b193 s193_18 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s193_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_18L5 : PrimeHeightJob (wheelSubrow r565 621 624) b193 s193_18 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s193_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_18L6 : PrimeHeightJob (wheelSubrow r565 624 625) b193 s193_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s193_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_18Paid : PrimeHeightJob r565 b193 s193_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 608 625 b193 s193_18 (wheelSubrow_join r565 565 583 608 b193 s193_18 s193_18L0 (wheelSubrow_join r565 583 597 608 b193 s193_18 s193_18L1 s193_18L2)) (wheelSubrow_join r565 608 621 625 b193 s193_18 (wheelSubrow_join r565 608 616 621 b193 s193_18 s193_18L3 s193_18L4) (wheelSubrow_join r565 621 624 625 b193 s193_18 s193_18L5 s193_18L6)))
private theorem s193_19L0 : PrimeHeightJob (wheelSubrow r565 565 582) b193 s193_19 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s193_19L1 : PrimeHeightJob (wheelSubrow r565 582 596) b193 s193_19 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s193_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_19L2 : PrimeHeightJob (wheelSubrow r565 596 607) b193 s193_19 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s193_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_19L3 : PrimeHeightJob (wheelSubrow r565 607 615) b193 s193_19 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s193_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_19L4 : PrimeHeightJob (wheelSubrow r565 615 620) b193 s193_19 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s193_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_19L5 : PrimeHeightJob (wheelSubrow r565 620 623) b193 s193_19 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s193_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_19L6 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_19Paid : PrimeHeightJob r565 b193 s193_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b193 s193_19 (wheelSubrow_join r565 565 582 607 b193 s193_19 s193_19L0 (wheelSubrow_join r565 582 596 607 b193 s193_19 s193_19L1 s193_19L2)) (wheelSubrow_join r565 607 620 625 b193 s193_19 (wheelSubrow_join r565 607 615 620 b193 s193_19 s193_19L3 s193_19L4) (wheelSubrow_join r565 620 623 625 b193 s193_19 s193_19L5 s193_19L6)))
private theorem s193_20L0 : PrimeHeightJob (wheelSubrow r565 565 582) b193 s193_20 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s193_20L1 : PrimeHeightJob (wheelSubrow r565 582 596) b193 s193_20 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s193_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_20L2 : PrimeHeightJob (wheelSubrow r565 596 607) b193 s193_20 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s193_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_20L3 : PrimeHeightJob (wheelSubrow r565 607 615) b193 s193_20 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s193_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_20L4 : PrimeHeightJob (wheelSubrow r565 615 620) b193 s193_20 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s193_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_20L5 : PrimeHeightJob (wheelSubrow r565 620 623) b193 s193_20 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s193_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_20L6 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_20Paid : PrimeHeightJob r565 b193 s193_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b193 s193_20 (wheelSubrow_join r565 565 582 607 b193 s193_20 s193_20L0 (wheelSubrow_join r565 582 596 607 b193 s193_20 s193_20L1 s193_20L2)) (wheelSubrow_join r565 607 620 625 b193 s193_20 (wheelSubrow_join r565 607 615 620 b193 s193_20 s193_20L3 s193_20L4) (wheelSubrow_join r565 620 623 625 b193 s193_20 s193_20L5 s193_20L6)))
private theorem s193_21L0 : PrimeHeightJob (wheelSubrow r565 565 582) b193 s193_21 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s193_21L1 : PrimeHeightJob (wheelSubrow r565 582 596) b193 s193_21 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s193_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_21L2 : PrimeHeightJob (wheelSubrow r565 596 607) b193 s193_21 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s193_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_21L3 : PrimeHeightJob (wheelSubrow r565 607 615) b193 s193_21 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s193_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_21L4 : PrimeHeightJob (wheelSubrow r565 615 620) b193 s193_21 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s193_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_21L5 : PrimeHeightJob (wheelSubrow r565 620 623) b193 s193_21 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s193_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_21L6 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_21Paid : PrimeHeightJob r565 b193 s193_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b193 s193_21 (wheelSubrow_join r565 565 582 607 b193 s193_21 s193_21L0 (wheelSubrow_join r565 582 596 607 b193 s193_21 s193_21L1 s193_21L2)) (wheelSubrow_join r565 607 620 625 b193 s193_21 (wheelSubrow_join r565 607 615 620 b193 s193_21 s193_21L3 s193_21L4) (wheelSubrow_join r565 620 623 625 b193 s193_21 s193_21L5 s193_21L6)))
private theorem s193_22L0 : PrimeHeightJob (wheelSubrow r565 565 582) b193 s193_22 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s193_22L1 : PrimeHeightJob (wheelSubrow r565 582 595) b193 s193_22 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s193_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_22L2 : PrimeHeightJob (wheelSubrow r565 595 606) b193 s193_22 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s193_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_22L3 : PrimeHeightJob (wheelSubrow r565 606 614) b193 s193_22 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s193_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_22L4 : PrimeHeightJob (wheelSubrow r565 614 619) b193 s193_22 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s193_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_22L5 : PrimeHeightJob (wheelSubrow r565 619 623) b193 s193_22 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s193_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_22L6 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_22Paid : PrimeHeightJob r565 b193 s193_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b193 s193_22 (wheelSubrow_join r565 565 582 606 b193 s193_22 s193_22L0 (wheelSubrow_join r565 582 595 606 b193 s193_22 s193_22L1 s193_22L2)) (wheelSubrow_join r565 606 619 625 b193 s193_22 (wheelSubrow_join r565 606 614 619 b193 s193_22 s193_22L3 s193_22L4) (wheelSubrow_join r565 619 623 625 b193 s193_22 s193_22L5 s193_22L6)))
private theorem s193_23L0 : PrimeHeightJob (wheelSubrow r565 565 582) b193 s193_23 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s193_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s193_23L1 : PrimeHeightJob (wheelSubrow r565 582 595) b193 s193_23 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s193_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s193_23L2 : PrimeHeightJob (wheelSubrow r565 595 605) b193 s193_23 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s193_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_23L3 : PrimeHeightJob (wheelSubrow r565 605 613) b193 s193_23 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s193_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_23L4 : PrimeHeightJob (wheelSubrow r565 613 619) b193 s193_23 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s193_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_23L5 : PrimeHeightJob (wheelSubrow r565 619 623) b193 s193_23 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s193_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_23L6 : PrimeHeightJob (wheelSubrow r565 623 625) b193 s193_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s193_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s193_23Paid : PrimeHeightJob r565 b193 s193_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b193 s193_23 (wheelSubrow_join r565 565 582 605 b193 s193_23 s193_23L0 (wheelSubrow_join r565 582 595 605 b193 s193_23 s193_23L1 s193_23L2)) (wheelSubrow_join r565 605 619 625 b193 s193_23 (wheelSubrow_join r565 605 613 619 b193 s193_23 s193_23L3 s193_23L4) (wheelSubrow_join r565 619 623 625 b193 s193_23 s193_23L5 s193_23L6)))
theorem complete193 : (∀ e∈b193.block.steps, PrimeHeightJob r565 b193 e) ∧ OscillationJob r565 b193 := by
  constructor
  · intro e he
    change e∈[s193_0,s193_1,s193_2,s193_3,s193_4,s193_5,s193_6,s193_7,s193_8,s193_9,s193_10,s193_11,s193_12,s193_13,s193_14,s193_15,s193_16,s193_17,s193_18,s193_19,s193_20,s193_21,s193_22,s193_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s193_0Paid
    · exact s193_1Paid
    · exact s193_2Paid
    · exact s193_3Paid
    · exact s193_4Paid
    · exact s193_5Paid
    · exact s193_6Paid
    · exact s193_7Paid
    · exact s193_8Paid
    · exact s193_9Paid
    · exact s193_10Paid
    · exact s193_11Paid
    · exact s193_12Paid
    · exact s193_13Paid
    · exact s193_14Paid
    · exact s193_15Paid
    · exact s193_16Paid
    · exact s193_17Paid
    · exact s193_18Paid
    · exact s193_19Paid
    · exact s193_20Paid
    · exact s193_21Paid
    · exact s193_22Paid
    · exact s193_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b193.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete193
private theorem s194_0L0 : PrimeHeightJob (wheelSubrow r565 565 582) b194 s194_0 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_0L1 : PrimeHeightJob (wheelSubrow r565 582 595) b194 s194_0 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_0L2 : PrimeHeightJob (wheelSubrow r565 595 605) b194 s194_0 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_0L3 : PrimeHeightJob (wheelSubrow r565 605 613) b194 s194_0 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_0L4 : PrimeHeightJob (wheelSubrow r565 613 619) b194 s194_0 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_0L5 : PrimeHeightJob (wheelSubrow r565 619 623) b194 s194_0 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_0L6 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_0Paid : PrimeHeightJob r565 b194 s194_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b194 s194_0 (wheelSubrow_join r565 565 582 605 b194 s194_0 s194_0L0 (wheelSubrow_join r565 582 595 605 b194 s194_0 s194_0L1 s194_0L2)) (wheelSubrow_join r565 605 619 625 b194 s194_0 (wheelSubrow_join r565 605 613 619 b194 s194_0 s194_0L3 s194_0L4) (wheelSubrow_join r565 619 623 625 b194 s194_0 s194_0L5 s194_0L6)))
private theorem s194_1L0 : PrimeHeightJob (wheelSubrow r565 565 581) b194 s194_1 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_1L1 : PrimeHeightJob (wheelSubrow r565 581 594) b194 s194_1 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_1L2 : PrimeHeightJob (wheelSubrow r565 594 604) b194 s194_1 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_1L3 : PrimeHeightJob (wheelSubrow r565 604 612) b194 s194_1 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_1L4 : PrimeHeightJob (wheelSubrow r565 612 618) b194 s194_1 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_1L5 : PrimeHeightJob (wheelSubrow r565 618 622) b194 s194_1 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_1L6 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_1 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_1L7 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_1Paid : PrimeHeightJob r565 b194 s194_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b194 s194_1 (wheelSubrow_join r565 565 594 612 b194 s194_1 (wheelSubrow_join r565 565 581 594 b194 s194_1 s194_1L0 s194_1L1) (wheelSubrow_join r565 594 604 612 b194 s194_1 s194_1L2 s194_1L3)) (wheelSubrow_join r565 612 622 625 b194 s194_1 (wheelSubrow_join r565 612 618 622 b194 s194_1 s194_1L4 s194_1L5) (wheelSubrow_join r565 622 624 625 b194 s194_1 s194_1L6 s194_1L7)))
private theorem s194_2L0 : PrimeHeightJob (wheelSubrow r565 565 581) b194 s194_2 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_2L1 : PrimeHeightJob (wheelSubrow r565 581 594) b194 s194_2 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_2L2 : PrimeHeightJob (wheelSubrow r565 594 604) b194 s194_2 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_2L3 : PrimeHeightJob (wheelSubrow r565 604 612) b194 s194_2 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_2L4 : PrimeHeightJob (wheelSubrow r565 612 618) b194 s194_2 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_2L5 : PrimeHeightJob (wheelSubrow r565 618 622) b194 s194_2 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_2L6 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_2 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_2L7 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_2Paid : PrimeHeightJob r565 b194 s194_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b194 s194_2 (wheelSubrow_join r565 565 594 612 b194 s194_2 (wheelSubrow_join r565 565 581 594 b194 s194_2 s194_2L0 s194_2L1) (wheelSubrow_join r565 594 604 612 b194 s194_2 s194_2L2 s194_2L3)) (wheelSubrow_join r565 612 622 625 b194 s194_2 (wheelSubrow_join r565 612 618 622 b194 s194_2 s194_2L4 s194_2L5) (wheelSubrow_join r565 622 624 625 b194 s194_2 s194_2L6 s194_2L7)))
private theorem s194_3L0 : PrimeHeightJob (wheelSubrow r565 565 581) b194 s194_3 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_3L1 : PrimeHeightJob (wheelSubrow r565 581 593) b194 s194_3 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_3L2 : PrimeHeightJob (wheelSubrow r565 593 603) b194 s194_3 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_3L3 : PrimeHeightJob (wheelSubrow r565 603 611) b194 s194_3 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_3L4 : PrimeHeightJob (wheelSubrow r565 611 617) b194 s194_3 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_3L5 : PrimeHeightJob (wheelSubrow r565 617 621) b194 s194_3 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_3L6 : PrimeHeightJob (wheelSubrow r565 621 624) b194 s194_3 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_3L7 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_3Paid : PrimeHeightJob r565 b194 s194_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b194 s194_3 (wheelSubrow_join r565 565 593 611 b194 s194_3 (wheelSubrow_join r565 565 581 593 b194 s194_3 s194_3L0 s194_3L1) (wheelSubrow_join r565 593 603 611 b194 s194_3 s194_3L2 s194_3L3)) (wheelSubrow_join r565 611 621 625 b194 s194_3 (wheelSubrow_join r565 611 617 621 b194 s194_3 s194_3L4 s194_3L5) (wheelSubrow_join r565 621 624 625 b194 s194_3 s194_3L6 s194_3L7)))
private theorem s194_4L0 : PrimeHeightJob (wheelSubrow r565 565 580) b194 s194_4 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_4L1 : PrimeHeightJob (wheelSubrow r565 580 592) b194 s194_4 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_4L2 : PrimeHeightJob (wheelSubrow r565 592 602) b194 s194_4 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_4L3 : PrimeHeightJob (wheelSubrow r565 602 610) b194 s194_4 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_4L4 : PrimeHeightJob (wheelSubrow r565 610 616) b194 s194_4 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_4L5 : PrimeHeightJob (wheelSubrow r565 616 620) b194 s194_4 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_4L6 : PrimeHeightJob (wheelSubrow r565 620 623) b194 s194_4 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_4L7 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_4Paid : PrimeHeightJob r565 b194 s194_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b194 s194_4 (wheelSubrow_join r565 565 592 610 b194 s194_4 (wheelSubrow_join r565 565 580 592 b194 s194_4 s194_4L0 s194_4L1) (wheelSubrow_join r565 592 602 610 b194 s194_4 s194_4L2 s194_4L3)) (wheelSubrow_join r565 610 620 625 b194 s194_4 (wheelSubrow_join r565 610 616 620 b194 s194_4 s194_4L4 s194_4L5) (wheelSubrow_join r565 620 623 625 b194 s194_4 s194_4L6 s194_4L7)))
private theorem s194_5L0 : PrimeHeightJob (wheelSubrow r565 565 580) b194 s194_5 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_5L1 : PrimeHeightJob (wheelSubrow r565 580 592) b194 s194_5 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_5L2 : PrimeHeightJob (wheelSubrow r565 592 602) b194 s194_5 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_5L3 : PrimeHeightJob (wheelSubrow r565 602 609) b194 s194_5 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_5L4 : PrimeHeightJob (wheelSubrow r565 609 615) b194 s194_5 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_5L5 : PrimeHeightJob (wheelSubrow r565 615 619) b194 s194_5 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_5L6 : PrimeHeightJob (wheelSubrow r565 619 622) b194 s194_5 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_5L7 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_5 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_5L8 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_5Paid : PrimeHeightJob r565 b194 s194_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b194 s194_5 (wheelSubrow_join r565 565 592 609 b194 s194_5 (wheelSubrow_join r565 565 580 592 b194 s194_5 s194_5L0 s194_5L1) (wheelSubrow_join r565 592 602 609 b194 s194_5 s194_5L2 s194_5L3)) (wheelSubrow_join r565 609 619 625 b194 s194_5 (wheelSubrow_join r565 609 615 619 b194 s194_5 s194_5L4 s194_5L5) (wheelSubrow_join r565 619 622 625 b194 s194_5 s194_5L6 (wheelSubrow_join r565 622 624 625 b194 s194_5 s194_5L7 s194_5L8))))
private theorem s194_6L0 : PrimeHeightJob (wheelSubrow r565 565 579) b194 s194_6 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_6L1 : PrimeHeightJob (wheelSubrow r565 579 591) b194 s194_6 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_6L2 : PrimeHeightJob (wheelSubrow r565 591 600) b194 s194_6 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_6L3 : PrimeHeightJob (wheelSubrow r565 600 607) b194 s194_6 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_6L4 : PrimeHeightJob (wheelSubrow r565 607 613) b194 s194_6 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_6L5 : PrimeHeightJob (wheelSubrow r565 613 618) b194 s194_6 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_6L6 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_6 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_6L7 : PrimeHeightJob (wheelSubrow r565 621 624) b194 s194_6 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_6L8 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_6Paid : PrimeHeightJob r565 b194 s194_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b194 s194_6 (wheelSubrow_join r565 565 591 607 b194 s194_6 (wheelSubrow_join r565 565 579 591 b194 s194_6 s194_6L0 s194_6L1) (wheelSubrow_join r565 591 600 607 b194 s194_6 s194_6L2 s194_6L3)) (wheelSubrow_join r565 607 618 625 b194 s194_6 (wheelSubrow_join r565 607 613 618 b194 s194_6 s194_6L4 s194_6L5) (wheelSubrow_join r565 618 621 625 b194 s194_6 s194_6L6 (wheelSubrow_join r565 621 624 625 b194 s194_6 s194_6L7 s194_6L8))))
private theorem s194_7L0 : PrimeHeightJob (wheelSubrow r565 565 579) b194 s194_7 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_7L1 : PrimeHeightJob (wheelSubrow r565 579 591) b194 s194_7 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_7L2 : PrimeHeightJob (wheelSubrow r565 591 600) b194 s194_7 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_7L3 : PrimeHeightJob (wheelSubrow r565 600 607) b194 s194_7 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_7L4 : PrimeHeightJob (wheelSubrow r565 607 613) b194 s194_7 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_7L5 : PrimeHeightJob (wheelSubrow r565 613 618) b194 s194_7 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_7L6 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_7 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_7L7 : PrimeHeightJob (wheelSubrow r565 621 624) b194 s194_7 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_7L8 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_7Paid : PrimeHeightJob r565 b194 s194_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b194 s194_7 (wheelSubrow_join r565 565 591 607 b194 s194_7 (wheelSubrow_join r565 565 579 591 b194 s194_7 s194_7L0 s194_7L1) (wheelSubrow_join r565 591 600 607 b194 s194_7 s194_7L2 s194_7L3)) (wheelSubrow_join r565 607 618 625 b194 s194_7 (wheelSubrow_join r565 607 613 618 b194 s194_7 s194_7L4 s194_7L5) (wheelSubrow_join r565 618 621 625 b194 s194_7 s194_7L6 (wheelSubrow_join r565 621 624 625 b194 s194_7 s194_7L7 s194_7L8))))
private theorem s194_8L0 : PrimeHeightJob (wheelSubrow r565 565 579) b194 s194_8 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_8L1 : PrimeHeightJob (wheelSubrow r565 579 591) b194 s194_8 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_8L2 : PrimeHeightJob (wheelSubrow r565 591 600) b194 s194_8 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_8L3 : PrimeHeightJob (wheelSubrow r565 600 607) b194 s194_8 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_8L4 : PrimeHeightJob (wheelSubrow r565 607 612) b194 s194_8 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_8L5 : PrimeHeightJob (wheelSubrow r565 612 617) b194 s194_8 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_8L6 : PrimeHeightJob (wheelSubrow r565 617 620) b194 s194_8 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_8L7 : PrimeHeightJob (wheelSubrow r565 620 623) b194 s194_8 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_8L8 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_8Paid : PrimeHeightJob r565 b194 s194_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b194 s194_8 (wheelSubrow_join r565 565 591 607 b194 s194_8 (wheelSubrow_join r565 565 579 591 b194 s194_8 s194_8L0 s194_8L1) (wheelSubrow_join r565 591 600 607 b194 s194_8 s194_8L2 s194_8L3)) (wheelSubrow_join r565 607 617 625 b194 s194_8 (wheelSubrow_join r565 607 612 617 b194 s194_8 s194_8L4 s194_8L5) (wheelSubrow_join r565 617 620 625 b194 s194_8 s194_8L6 (wheelSubrow_join r565 620 623 625 b194 s194_8 s194_8L7 s194_8L8))))
private theorem s194_9L0 : PrimeHeightJob (wheelSubrow r565 565 578) b194 s194_9 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_9L1 : PrimeHeightJob (wheelSubrow r565 578 590) b194 s194_9 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_9L2 : PrimeHeightJob (wheelSubrow r565 590 599) b194 s194_9 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_9L3 : PrimeHeightJob (wheelSubrow r565 599 606) b194 s194_9 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_9L4 : PrimeHeightJob (wheelSubrow r565 606 612) b194 s194_9 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_9L5 : PrimeHeightJob (wheelSubrow r565 612 616) b194 s194_9 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_9L6 : PrimeHeightJob (wheelSubrow r565 616 620) b194 s194_9 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_9L7 : PrimeHeightJob (wheelSubrow r565 620 623) b194 s194_9 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_9L8 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_9Paid : PrimeHeightJob r565 b194 s194_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b194 s194_9 (wheelSubrow_join r565 565 590 606 b194 s194_9 (wheelSubrow_join r565 565 578 590 b194 s194_9 s194_9L0 s194_9L1) (wheelSubrow_join r565 590 599 606 b194 s194_9 s194_9L2 s194_9L3)) (wheelSubrow_join r565 606 616 625 b194 s194_9 (wheelSubrow_join r565 606 612 616 b194 s194_9 s194_9L4 s194_9L5) (wheelSubrow_join r565 616 620 625 b194 s194_9 s194_9L6 (wheelSubrow_join r565 620 623 625 b194 s194_9 s194_9L7 s194_9L8))))
private theorem s194_10L0 : PrimeHeightJob (wheelSubrow r565 565 578) b194 s194_10 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_10L1 : PrimeHeightJob (wheelSubrow r565 578 590) b194 s194_10 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_10L2 : PrimeHeightJob (wheelSubrow r565 590 599) b194 s194_10 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_10L3 : PrimeHeightJob (wheelSubrow r565 599 606) b194 s194_10 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_10L4 : PrimeHeightJob (wheelSubrow r565 606 612) b194 s194_10 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_10L5 : PrimeHeightJob (wheelSubrow r565 612 616) b194 s194_10 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_10L6 : PrimeHeightJob (wheelSubrow r565 616 619) b194 s194_10 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_10L7 : PrimeHeightJob (wheelSubrow r565 619 622) b194 s194_10 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_10L8 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_10 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_10L9 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_10Paid : PrimeHeightJob r565 b194 s194_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b194 s194_10 (wheelSubrow_join r565 565 590 612 b194 s194_10 (wheelSubrow_join r565 565 578 590 b194 s194_10 s194_10L0 s194_10L1) (wheelSubrow_join r565 590 599 612 b194 s194_10 s194_10L2 (wheelSubrow_join r565 599 606 612 b194 s194_10 s194_10L3 s194_10L4))) (wheelSubrow_join r565 612 619 625 b194 s194_10 (wheelSubrow_join r565 612 616 619 b194 s194_10 s194_10L5 s194_10L6) (wheelSubrow_join r565 619 622 625 b194 s194_10 s194_10L7 (wheelSubrow_join r565 622 624 625 b194 s194_10 s194_10L8 s194_10L9))))
private theorem s194_11L0 : PrimeHeightJob (wheelSubrow r565 565 577) b194 s194_11 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_11L1 : PrimeHeightJob (wheelSubrow r565 577 589) b194 s194_11 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_11L2 : PrimeHeightJob (wheelSubrow r565 589 598) b194 s194_11 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_11L3 : PrimeHeightJob (wheelSubrow r565 598 605) b194 s194_11 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_11L4 : PrimeHeightJob (wheelSubrow r565 605 611) b194 s194_11 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_11L5 : PrimeHeightJob (wheelSubrow r565 611 615) b194 s194_11 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_11L6 : PrimeHeightJob (wheelSubrow r565 615 618) b194 s194_11 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_11L7 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_11 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_11L8 : PrimeHeightJob (wheelSubrow r565 621 623) b194 s194_11 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_11L9 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_11Paid : PrimeHeightJob r565 b194 s194_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b194 s194_11 (wheelSubrow_join r565 565 589 611 b194 s194_11 (wheelSubrow_join r565 565 577 589 b194 s194_11 s194_11L0 s194_11L1) (wheelSubrow_join r565 589 598 611 b194 s194_11 s194_11L2 (wheelSubrow_join r565 598 605 611 b194 s194_11 s194_11L3 s194_11L4))) (wheelSubrow_join r565 611 618 625 b194 s194_11 (wheelSubrow_join r565 611 615 618 b194 s194_11 s194_11L5 s194_11L6) (wheelSubrow_join r565 618 621 625 b194 s194_11 s194_11L7 (wheelSubrow_join r565 621 623 625 b194 s194_11 s194_11L8 s194_11L9))))
private theorem s194_12L0 : PrimeHeightJob (wheelSubrow r565 565 577) b194 s194_12 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_12L1 : PrimeHeightJob (wheelSubrow r565 577 588) b194 s194_12 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_12L2 : PrimeHeightJob (wheelSubrow r565 588 598) b194 s194_12 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_12L3 : PrimeHeightJob (wheelSubrow r565 598 605) b194 s194_12 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_12L4 : PrimeHeightJob (wheelSubrow r565 605 611) b194 s194_12 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_12L5 : PrimeHeightJob (wheelSubrow r565 611 616) b194 s194_12 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_12L6 : PrimeHeightJob (wheelSubrow r565 616 619) b194 s194_12 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_12L7 : PrimeHeightJob (wheelSubrow r565 619 622) b194 s194_12 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_12L8 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_12 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_12L9 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_12Paid : PrimeHeightJob r565 b194 s194_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b194 s194_12 (wheelSubrow_join r565 565 588 611 b194 s194_12 (wheelSubrow_join r565 565 577 588 b194 s194_12 s194_12L0 s194_12L1) (wheelSubrow_join r565 588 598 611 b194 s194_12 s194_12L2 (wheelSubrow_join r565 598 605 611 b194 s194_12 s194_12L3 s194_12L4))) (wheelSubrow_join r565 611 619 625 b194 s194_12 (wheelSubrow_join r565 611 616 619 b194 s194_12 s194_12L5 s194_12L6) (wheelSubrow_join r565 619 622 625 b194 s194_12 s194_12L7 (wheelSubrow_join r565 622 624 625 b194 s194_12 s194_12L8 s194_12L9))))
private theorem s194_13L0 : PrimeHeightJob (wheelSubrow r565 565 576) b194 s194_13 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_13L1 : PrimeHeightJob (wheelSubrow r565 576 587) b194 s194_13 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_13L2 : PrimeHeightJob (wheelSubrow r565 587 597) b194 s194_13 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_13L3 : PrimeHeightJob (wheelSubrow r565 597 605) b194 s194_13 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_13L4 : PrimeHeightJob (wheelSubrow r565 605 611) b194 s194_13 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_13L5 : PrimeHeightJob (wheelSubrow r565 611 616) b194 s194_13 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_13L6 : PrimeHeightJob (wheelSubrow r565 616 619) b194 s194_13 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_13L7 : PrimeHeightJob (wheelSubrow r565 619 622) b194 s194_13 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_13L8 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_13 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_13L9 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_13Paid : PrimeHeightJob r565 b194 s194_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b194 s194_13 (wheelSubrow_join r565 565 587 611 b194 s194_13 (wheelSubrow_join r565 565 576 587 b194 s194_13 s194_13L0 s194_13L1) (wheelSubrow_join r565 587 597 611 b194 s194_13 s194_13L2 (wheelSubrow_join r565 597 605 611 b194 s194_13 s194_13L3 s194_13L4))) (wheelSubrow_join r565 611 619 625 b194 s194_13 (wheelSubrow_join r565 611 616 619 b194 s194_13 s194_13L5 s194_13L6) (wheelSubrow_join r565 619 622 625 b194 s194_13 s194_13L7 (wheelSubrow_join r565 622 624 625 b194 s194_13 s194_13L8 s194_13L9))))
private theorem s194_14L0 : PrimeHeightJob (wheelSubrow r565 565 576) b194 s194_14 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_14L1 : PrimeHeightJob (wheelSubrow r565 576 587) b194 s194_14 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_14L2 : PrimeHeightJob (wheelSubrow r565 587 597) b194 s194_14 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_14L3 : PrimeHeightJob (wheelSubrow r565 597 605) b194 s194_14 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_14L4 : PrimeHeightJob (wheelSubrow r565 605 611) b194 s194_14 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_14L5 : PrimeHeightJob (wheelSubrow r565 611 616) b194 s194_14 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_14L6 : PrimeHeightJob (wheelSubrow r565 616 620) b194 s194_14 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_14L7 : PrimeHeightJob (wheelSubrow r565 620 623) b194 s194_14 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_14L8 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s194_14Paid : PrimeHeightJob r565 b194 s194_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b194 s194_14 (wheelSubrow_join r565 565 587 605 b194 s194_14 (wheelSubrow_join r565 565 576 587 b194 s194_14 s194_14L0 s194_14L1) (wheelSubrow_join r565 587 597 605 b194 s194_14 s194_14L2 s194_14L3)) (wheelSubrow_join r565 605 616 625 b194 s194_14 (wheelSubrow_join r565 605 611 616 b194 s194_14 s194_14L4 s194_14L5) (wheelSubrow_join r565 616 620 625 b194 s194_14 s194_14L6 (wheelSubrow_join r565 620 623 625 b194 s194_14 s194_14L7 s194_14L8))))
private theorem s194_15L0 : PrimeHeightJob (wheelSubrow r565 565 575) b194 s194_15 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_15L1 : PrimeHeightJob (wheelSubrow r565 575 585) b194 s194_15 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_15L2 : PrimeHeightJob (wheelSubrow r565 585 595) b194 s194_15 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_15L3 : PrimeHeightJob (wheelSubrow r565 595 603) b194 s194_15 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_15L4 : PrimeHeightJob (wheelSubrow r565 603 609) b194 s194_15 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_15L5 : PrimeHeightJob (wheelSubrow r565 609 614) b194 s194_15 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_15L6 : PrimeHeightJob (wheelSubrow r565 614 618) b194 s194_15 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_15L7 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_15 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_15L8 : PrimeHeightJob (wheelSubrow r565 621 623) b194 s194_15 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_15L9 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_15Paid : PrimeHeightJob r565 b194 s194_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b194 s194_15 (wheelSubrow_join r565 565 585 609 b194 s194_15 (wheelSubrow_join r565 565 575 585 b194 s194_15 s194_15L0 s194_15L1) (wheelSubrow_join r565 585 595 609 b194 s194_15 s194_15L2 (wheelSubrow_join r565 595 603 609 b194 s194_15 s194_15L3 s194_15L4))) (wheelSubrow_join r565 609 618 625 b194 s194_15 (wheelSubrow_join r565 609 614 618 b194 s194_15 s194_15L5 s194_15L6) (wheelSubrow_join r565 618 621 625 b194 s194_15 s194_15L7 (wheelSubrow_join r565 621 623 625 b194 s194_15 s194_15L8 s194_15L9))))
private theorem s194_16L0 : PrimeHeightJob (wheelSubrow r565 565 574) b194 s194_16 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_16L1 : PrimeHeightJob (wheelSubrow r565 574 584) b194 s194_16 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_16L2 : PrimeHeightJob (wheelSubrow r565 584 594) b194 s194_16 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_16L3 : PrimeHeightJob (wheelSubrow r565 594 602) b194 s194_16 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_16L4 : PrimeHeightJob (wheelSubrow r565 602 609) b194 s194_16 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_16L5 : PrimeHeightJob (wheelSubrow r565 609 614) b194 s194_16 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_16L6 : PrimeHeightJob (wheelSubrow r565 614 618) b194 s194_16 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_16L7 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_16 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_16L8 : PrimeHeightJob (wheelSubrow r565 621 623) b194 s194_16 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_16L9 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_16Paid : PrimeHeightJob r565 b194 s194_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 609 625 b194 s194_16 (wheelSubrow_join r565 565 584 609 b194 s194_16 (wheelSubrow_join r565 565 574 584 b194 s194_16 s194_16L0 s194_16L1) (wheelSubrow_join r565 584 594 609 b194 s194_16 s194_16L2 (wheelSubrow_join r565 594 602 609 b194 s194_16 s194_16L3 s194_16L4))) (wheelSubrow_join r565 609 618 625 b194 s194_16 (wheelSubrow_join r565 609 614 618 b194 s194_16 s194_16L5 s194_16L6) (wheelSubrow_join r565 618 621 625 b194 s194_16 s194_16L7 (wheelSubrow_join r565 621 623 625 b194 s194_16 s194_16L8 s194_16L9))))
private theorem s194_17L0 : PrimeHeightJob (wheelSubrow r565 565 573) b194 s194_17 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_17L1 : PrimeHeightJob (wheelSubrow r565 573 582) b194 s194_17 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_17L2 : PrimeHeightJob (wheelSubrow r565 582 591) b194 s194_17 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_17L3 : PrimeHeightJob (wheelSubrow r565 591 600) b194 s194_17 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_17L4 : PrimeHeightJob (wheelSubrow r565 600 607) b194 s194_17 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_17L5 : PrimeHeightJob (wheelSubrow r565 607 612) b194 s194_17 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_17L6 : PrimeHeightJob (wheelSubrow r565 612 616) b194 s194_17 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_17L7 : PrimeHeightJob (wheelSubrow r565 616 619) b194 s194_17 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_17L8 : PrimeHeightJob (wheelSubrow r565 619 622) b194 s194_17 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_17L9 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_17 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_17L10 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_17Paid : PrimeHeightJob r565 b194 s194_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b194 s194_17 (wheelSubrow_join r565 565 582 607 b194 s194_17 (wheelSubrow_join r565 565 573 582 b194 s194_17 s194_17L0 s194_17L1) (wheelSubrow_join r565 582 591 607 b194 s194_17 s194_17L2 (wheelSubrow_join r565 591 600 607 b194 s194_17 s194_17L3 s194_17L4))) (wheelSubrow_join r565 607 619 625 b194 s194_17 (wheelSubrow_join r565 607 612 619 b194 s194_17 s194_17L5 (wheelSubrow_join r565 612 616 619 b194 s194_17 s194_17L6 s194_17L7)) (wheelSubrow_join r565 619 622 625 b194 s194_17 s194_17L8 (wheelSubrow_join r565 622 624 625 b194 s194_17 s194_17L9 s194_17L10))))
private theorem s194_18L0 : PrimeHeightJob (wheelSubrow r565 565 572) b194 s194_18 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_18L1 : PrimeHeightJob (wheelSubrow r565 572 580) b194 s194_18 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_18L2 : PrimeHeightJob (wheelSubrow r565 580 589) b194 s194_18 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_18L3 : PrimeHeightJob (wheelSubrow r565 589 597) b194 s194_18 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_18L4 : PrimeHeightJob (wheelSubrow r565 597 605) b194 s194_18 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_18L5 : PrimeHeightJob (wheelSubrow r565 605 611) b194 s194_18 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_18L6 : PrimeHeightJob (wheelSubrow r565 611 615) b194 s194_18 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_18L7 : PrimeHeightJob (wheelSubrow r565 615 618) b194 s194_18 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_18L8 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_18 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_18L9 : PrimeHeightJob (wheelSubrow r565 621 623) b194 s194_18 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_18L10 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_18Paid : PrimeHeightJob r565 b194 s194_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b194 s194_18 (wheelSubrow_join r565 565 580 605 b194 s194_18 (wheelSubrow_join r565 565 572 580 b194 s194_18 s194_18L0 s194_18L1) (wheelSubrow_join r565 580 589 605 b194 s194_18 s194_18L2 (wheelSubrow_join r565 589 597 605 b194 s194_18 s194_18L3 s194_18L4))) (wheelSubrow_join r565 605 618 625 b194 s194_18 (wheelSubrow_join r565 605 611 618 b194 s194_18 s194_18L5 (wheelSubrow_join r565 611 615 618 b194 s194_18 s194_18L6 s194_18L7)) (wheelSubrow_join r565 618 621 625 b194 s194_18 s194_18L8 (wheelSubrow_join r565 621 623 625 b194 s194_18 s194_18L9 s194_18L10))))
private theorem s194_19L0 : PrimeHeightJob (wheelSubrow r565 565 571) b194 s194_19 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L1 : PrimeHeightJob (wheelSubrow r565 571 578) b194 s194_19 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L2 : PrimeHeightJob (wheelSubrow r565 578 586) b194 s194_19 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L3 : PrimeHeightJob (wheelSubrow r565 586 594) b194 s194_19 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L4 : PrimeHeightJob (wheelSubrow r565 594 602) b194 s194_19 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L5 : PrimeHeightJob (wheelSubrow r565 602 609) b194 s194_19 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L6 : PrimeHeightJob (wheelSubrow r565 609 614) b194 s194_19 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L7 : PrimeHeightJob (wheelSubrow r565 614 618) b194 s194_19 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_19L8 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_19 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_19L9 : PrimeHeightJob (wheelSubrow r565 621 623) b194 s194_19 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_19L10 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_19Paid : PrimeHeightJob r565 b194 s194_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b194 s194_19 (wheelSubrow_join r565 565 578 602 b194 s194_19 (wheelSubrow_join r565 565 571 578 b194 s194_19 s194_19L0 s194_19L1) (wheelSubrow_join r565 578 586 602 b194 s194_19 s194_19L2 (wheelSubrow_join r565 586 594 602 b194 s194_19 s194_19L3 s194_19L4))) (wheelSubrow_join r565 602 618 625 b194 s194_19 (wheelSubrow_join r565 602 609 618 b194 s194_19 s194_19L5 (wheelSubrow_join r565 609 614 618 b194 s194_19 s194_19L6 s194_19L7)) (wheelSubrow_join r565 618 621 625 b194 s194_19 s194_19L8 (wheelSubrow_join r565 621 623 625 b194 s194_19 s194_19L9 s194_19L10))))
private theorem s194_20L0 : PrimeHeightJob (wheelSubrow r565 565 571) b194 s194_20 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L1 : PrimeHeightJob (wheelSubrow r565 571 578) b194 s194_20 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L2 : PrimeHeightJob (wheelSubrow r565 578 586) b194 s194_20 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L3 : PrimeHeightJob (wheelSubrow r565 586 594) b194 s194_20 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L4 : PrimeHeightJob (wheelSubrow r565 594 602) b194 s194_20 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L5 : PrimeHeightJob (wheelSubrow r565 602 609) b194 s194_20 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L6 : PrimeHeightJob (wheelSubrow r565 609 614) b194 s194_20 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L7 : PrimeHeightJob (wheelSubrow r565 614 618) b194 s194_20 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L8 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_20 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_20L9 : PrimeHeightJob (wheelSubrow r565 621 623) b194 s194_20 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_20L10 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_20Paid : PrimeHeightJob r565 b194 s194_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b194 s194_20 (wheelSubrow_join r565 565 578 602 b194 s194_20 (wheelSubrow_join r565 565 571 578 b194 s194_20 s194_20L0 s194_20L1) (wheelSubrow_join r565 578 586 602 b194 s194_20 s194_20L2 (wheelSubrow_join r565 586 594 602 b194 s194_20 s194_20L3 s194_20L4))) (wheelSubrow_join r565 602 618 625 b194 s194_20 (wheelSubrow_join r565 602 609 618 b194 s194_20 s194_20L5 (wheelSubrow_join r565 609 614 618 b194 s194_20 s194_20L6 s194_20L7)) (wheelSubrow_join r565 618 621 625 b194 s194_20 s194_20L8 (wheelSubrow_join r565 621 623 625 b194 s194_20 s194_20L9 s194_20L10))))
private theorem s194_21L0 : PrimeHeightJob (wheelSubrow r565 565 570) b194 s194_21 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L1 : PrimeHeightJob (wheelSubrow r565 570 576) b194 s194_21 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L2 : PrimeHeightJob (wheelSubrow r565 576 583) b194 s194_21 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L3 : PrimeHeightJob (wheelSubrow r565 583 591) b194 s194_21 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L4 : PrimeHeightJob (wheelSubrow r565 591 599) b194 s194_21 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L5 : PrimeHeightJob (wheelSubrow r565 599 606) b194 s194_21 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L6 : PrimeHeightJob (wheelSubrow r565 606 612) b194 s194_21 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L7 : PrimeHeightJob (wheelSubrow r565 612 617) b194 s194_21 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L8 : PrimeHeightJob (wheelSubrow r565 617 620) b194 s194_21 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L9 : PrimeHeightJob (wheelSubrow r565 620 622) b194 s194_21 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_21L10 : PrimeHeightJob (wheelSubrow r565 622 624) b194 s194_21 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_21L11 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_21Paid : PrimeHeightJob r565 b194 s194_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b194 s194_21 (wheelSubrow_join r565 565 583 606 b194 s194_21 (wheelSubrow_join r565 565 570 583 b194 s194_21 s194_21L0 (wheelSubrow_join r565 570 576 583 b194 s194_21 s194_21L1 s194_21L2)) (wheelSubrow_join r565 583 591 606 b194 s194_21 s194_21L3 (wheelSubrow_join r565 591 599 606 b194 s194_21 s194_21L4 s194_21L5))) (wheelSubrow_join r565 606 620 625 b194 s194_21 (wheelSubrow_join r565 606 612 620 b194 s194_21 s194_21L6 (wheelSubrow_join r565 612 617 620 b194 s194_21 s194_21L7 s194_21L8)) (wheelSubrow_join r565 620 622 625 b194 s194_21 s194_21L9 (wheelSubrow_join r565 622 624 625 b194 s194_21 s194_21L10 s194_21L11))))
private theorem s194_22L0 : PrimeHeightJob (wheelSubrow r565 565 569) b194 s194_22 :=
  wheelSquare_price _ _ _ 569 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 569 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L1 : PrimeHeightJob (wheelSubrow r565 569 574) b194 s194_22 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (569*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 569 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L2 : PrimeHeightJob (wheelSubrow r565 574 580) b194 s194_22 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L3 : PrimeHeightJob (wheelSubrow r565 580 587) b194 s194_22 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L4 : PrimeHeightJob (wheelSubrow r565 587 594) b194 s194_22 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L5 : PrimeHeightJob (wheelSubrow r565 594 601) b194 s194_22 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L6 : PrimeHeightJob (wheelSubrow r565 601 608) b194 s194_22 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L7 : PrimeHeightJob (wheelSubrow r565 608 614) b194 s194_22 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L8 : PrimeHeightJob (wheelSubrow r565 614 618) b194 s194_22 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L9 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_22 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L10 : PrimeHeightJob (wheelSubrow r565 621 623) b194 s194_22 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_22L11 : PrimeHeightJob (wheelSubrow r565 623 625) b194 s194_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s194_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_22Paid : PrimeHeightJob r565 b194 s194_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 601 625 b194 s194_22 (wheelSubrow_join r565 565 580 601 b194 s194_22 (wheelSubrow_join r565 565 569 580 b194 s194_22 s194_22L0 (wheelSubrow_join r565 569 574 580 b194 s194_22 s194_22L1 s194_22L2)) (wheelSubrow_join r565 580 587 601 b194 s194_22 s194_22L3 (wheelSubrow_join r565 587 594 601 b194 s194_22 s194_22L4 s194_22L5))) (wheelSubrow_join r565 601 618 625 b194 s194_22 (wheelSubrow_join r565 601 608 618 b194 s194_22 s194_22L6 (wheelSubrow_join r565 608 614 618 b194 s194_22 s194_22L7 s194_22L8)) (wheelSubrow_join r565 618 621 625 b194 s194_22 s194_22L9 (wheelSubrow_join r565 621 623 625 b194 s194_22 s194_22L10 s194_22L11))))
private theorem s194_23L0 : PrimeHeightJob (wheelSubrow r565 565 569) b194 s194_23 :=
  wheelSquare_price _ _ _ 569 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 569 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L1 : PrimeHeightJob (wheelSubrow r565 569 574) b194 s194_23 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (569*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 569 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L2 : PrimeHeightJob (wheelSubrow r565 574 580) b194 s194_23 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L3 : PrimeHeightJob (wheelSubrow r565 580 587) b194 s194_23 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L4 : PrimeHeightJob (wheelSubrow r565 587 594) b194 s194_23 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L5 : PrimeHeightJob (wheelSubrow r565 594 601) b194 s194_23 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L6 : PrimeHeightJob (wheelSubrow r565 601 608) b194 s194_23 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L7 : PrimeHeightJob (wheelSubrow r565 608 614) b194 s194_23 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L8 : PrimeHeightJob (wheelSubrow r565 614 618) b194 s194_23 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L9 : PrimeHeightJob (wheelSubrow r565 618 621) b194 s194_23 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L10 : PrimeHeightJob (wheelSubrow r565 621 624) b194 s194_23 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s194_23L11 : PrimeHeightJob (wheelSubrow r565 624 625) b194 s194_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s194_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s194_23Paid : PrimeHeightJob r565 b194 s194_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 601 625 b194 s194_23 (wheelSubrow_join r565 565 580 601 b194 s194_23 (wheelSubrow_join r565 565 569 580 b194 s194_23 s194_23L0 (wheelSubrow_join r565 569 574 580 b194 s194_23 s194_23L1 s194_23L2)) (wheelSubrow_join r565 580 587 601 b194 s194_23 s194_23L3 (wheelSubrow_join r565 587 594 601 b194 s194_23 s194_23L4 s194_23L5))) (wheelSubrow_join r565 601 618 625 b194 s194_23 (wheelSubrow_join r565 601 608 618 b194 s194_23 s194_23L6 (wheelSubrow_join r565 608 614 618 b194 s194_23 s194_23L7 s194_23L8)) (wheelSubrow_join r565 618 621 625 b194 s194_23 s194_23L9 (wheelSubrow_join r565 621 624 625 b194 s194_23 s194_23L10 s194_23L11))))
theorem complete194 : (∀ e∈b194.block.steps, PrimeHeightJob r565 b194 e) ∧ OscillationJob r565 b194 := by
  constructor
  · intro e he
    change e∈[s194_0,s194_1,s194_2,s194_3,s194_4,s194_5,s194_6,s194_7,s194_8,s194_9,s194_10,s194_11,s194_12,s194_13,s194_14,s194_15,s194_16,s194_17,s194_18,s194_19,s194_20,s194_21,s194_22,s194_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s194_0Paid
    · exact s194_1Paid
    · exact s194_2Paid
    · exact s194_3Paid
    · exact s194_4Paid
    · exact s194_5Paid
    · exact s194_6Paid
    · exact s194_7Paid
    · exact s194_8Paid
    · exact s194_9Paid
    · exact s194_10Paid
    · exact s194_11Paid
    · exact s194_12Paid
    · exact s194_13Paid
    · exact s194_14Paid
    · exact s194_15Paid
    · exact s194_16Paid
    · exact s194_17Paid
    · exact s194_18Paid
    · exact s194_19Paid
    · exact s194_20Paid
    · exact s194_21Paid
    · exact s194_22Paid
    · exact s194_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b194.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete194
private theorem s195_0L0 : PrimeHeightJob (wheelSubrow r565 565 568) b195 s195_0 :=
  wheelSquare_price _ _ _ 568 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 568 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L1 : PrimeHeightJob (wheelSubrow r565 568 572) b195 s195_0 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (568*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 568 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L2 : PrimeHeightJob (wheelSubrow r565 572 577) b195 s195_0 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L3 : PrimeHeightJob (wheelSubrow r565 577 583) b195 s195_0 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L4 : PrimeHeightJob (wheelSubrow r565 583 590) b195 s195_0 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L5 : PrimeHeightJob (wheelSubrow r565 590 597) b195 s195_0 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L6 : PrimeHeightJob (wheelSubrow r565 597 604) b195 s195_0 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L7 : PrimeHeightJob (wheelSubrow r565 604 610) b195 s195_0 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L8 : PrimeHeightJob (wheelSubrow r565 610 615) b195 s195_0 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L9 : PrimeHeightJob (wheelSubrow r565 615 619) b195 s195_0 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L10 : PrimeHeightJob (wheelSubrow r565 619 622) b195 s195_0 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L11 : PrimeHeightJob (wheelSubrow r565 622 624) b195 s195_0 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0L12 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_0Paid : PrimeHeightJob r565 b195 s195_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 597 625 b195 s195_0 (wheelSubrow_join r565 565 577 597 b195 s195_0 (wheelSubrow_join r565 565 568 577 b195 s195_0 s195_0L0 (wheelSubrow_join r565 568 572 577 b195 s195_0 s195_0L1 s195_0L2)) (wheelSubrow_join r565 577 583 597 b195 s195_0 s195_0L3 (wheelSubrow_join r565 583 590 597 b195 s195_0 s195_0L4 s195_0L5))) (wheelSubrow_join r565 597 615 625 b195 s195_0 (wheelSubrow_join r565 597 604 615 b195 s195_0 s195_0L6 (wheelSubrow_join r565 604 610 615 b195 s195_0 s195_0L7 s195_0L8)) (wheelSubrow_join r565 615 622 625 b195 s195_0 (wheelSubrow_join r565 615 619 622 b195 s195_0 s195_0L9 s195_0L10) (wheelSubrow_join r565 622 624 625 b195 s195_0 s195_0L11 s195_0L12))))
private theorem s195_1L0 : PrimeHeightJob (wheelSubrow r565 565 568) b195 s195_1 :=
  wheelSquare_price _ _ _ 568 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 568 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L1 : PrimeHeightJob (wheelSubrow r565 568 572) b195 s195_1 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (568*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 568 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L2 : PrimeHeightJob (wheelSubrow r565 572 577) b195 s195_1 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L3 : PrimeHeightJob (wheelSubrow r565 577 583) b195 s195_1 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L4 : PrimeHeightJob (wheelSubrow r565 583 589) b195 s195_1 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L5 : PrimeHeightJob (wheelSubrow r565 589 596) b195 s195_1 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L6 : PrimeHeightJob (wheelSubrow r565 596 603) b195 s195_1 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L7 : PrimeHeightJob (wheelSubrow r565 603 609) b195 s195_1 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L8 : PrimeHeightJob (wheelSubrow r565 609 614) b195 s195_1 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L9 : PrimeHeightJob (wheelSubrow r565 614 618) b195 s195_1 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L10 : PrimeHeightJob (wheelSubrow r565 618 621) b195 s195_1 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L11 : PrimeHeightJob (wheelSubrow r565 621 624) b195 s195_1 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1L12 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_1Paid : PrimeHeightJob r565 b195 s195_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 596 625 b195 s195_1 (wheelSubrow_join r565 565 577 596 b195 s195_1 (wheelSubrow_join r565 565 568 577 b195 s195_1 s195_1L0 (wheelSubrow_join r565 568 572 577 b195 s195_1 s195_1L1 s195_1L2)) (wheelSubrow_join r565 577 583 596 b195 s195_1 s195_1L3 (wheelSubrow_join r565 583 589 596 b195 s195_1 s195_1L4 s195_1L5))) (wheelSubrow_join r565 596 614 625 b195 s195_1 (wheelSubrow_join r565 596 603 614 b195 s195_1 s195_1L6 (wheelSubrow_join r565 603 609 614 b195 s195_1 s195_1L7 s195_1L8)) (wheelSubrow_join r565 614 621 625 b195 s195_1 (wheelSubrow_join r565 614 618 621 b195 s195_1 s195_1L9 s195_1L10) (wheelSubrow_join r565 621 624 625 b195 s195_1 s195_1L11 s195_1L12))))
private theorem s195_2L0 : PrimeHeightJob (wheelSubrow r565 565 568) b195 s195_2 :=
  wheelSquare_price _ _ _ 568 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 568 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L1 : PrimeHeightJob (wheelSubrow r565 568 571) b195 s195_2 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (568*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 568 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L2 : PrimeHeightJob (wheelSubrow r565 571 575) b195 s195_2 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L3 : PrimeHeightJob (wheelSubrow r565 575 580) b195 s195_2 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L4 : PrimeHeightJob (wheelSubrow r565 580 586) b195 s195_2 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L5 : PrimeHeightJob (wheelSubrow r565 586 592) b195 s195_2 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L6 : PrimeHeightJob (wheelSubrow r565 592 599) b195 s195_2 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L7 : PrimeHeightJob (wheelSubrow r565 599 605) b195 s195_2 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L8 : PrimeHeightJob (wheelSubrow r565 605 611) b195 s195_2 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L9 : PrimeHeightJob (wheelSubrow r565 611 616) b195 s195_2 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L10 : PrimeHeightJob (wheelSubrow r565 616 620) b195 s195_2 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L11 : PrimeHeightJob (wheelSubrow r565 620 623) b195 s195_2 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2L12 : PrimeHeightJob (wheelSubrow r565 623 625) b195 s195_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_2Paid : PrimeHeightJob r565 b195 s195_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 592 625 b195 s195_2 (wheelSubrow_join r565 565 575 592 b195 s195_2 (wheelSubrow_join r565 565 568 575 b195 s195_2 s195_2L0 (wheelSubrow_join r565 568 571 575 b195 s195_2 s195_2L1 s195_2L2)) (wheelSubrow_join r565 575 580 592 b195 s195_2 s195_2L3 (wheelSubrow_join r565 580 586 592 b195 s195_2 s195_2L4 s195_2L5))) (wheelSubrow_join r565 592 611 625 b195 s195_2 (wheelSubrow_join r565 592 599 611 b195 s195_2 s195_2L6 (wheelSubrow_join r565 599 605 611 b195 s195_2 s195_2L7 s195_2L8)) (wheelSubrow_join r565 611 620 625 b195 s195_2 (wheelSubrow_join r565 611 616 620 b195 s195_2 s195_2L9 s195_2L10) (wheelSubrow_join r565 620 623 625 b195 s195_2 s195_2L11 s195_2L12))))
private theorem s195_3L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_3 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_3 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L2 : PrimeHeightJob (wheelSubrow r565 570 574) b195 s195_3 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L3 : PrimeHeightJob (wheelSubrow r565 574 578) b195 s195_3 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L4 : PrimeHeightJob (wheelSubrow r565 578 583) b195 s195_3 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L5 : PrimeHeightJob (wheelSubrow r565 583 589) b195 s195_3 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L6 : PrimeHeightJob (wheelSubrow r565 589 595) b195 s195_3 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L7 : PrimeHeightJob (wheelSubrow r565 595 601) b195 s195_3 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L8 : PrimeHeightJob (wheelSubrow r565 601 607) b195 s195_3 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L9 : PrimeHeightJob (wheelSubrow r565 607 612) b195 s195_3 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L10 : PrimeHeightJob (wheelSubrow r565 612 617) b195 s195_3 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L11 : PrimeHeightJob (wheelSubrow r565 617 620) b195 s195_3 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L12 : PrimeHeightJob (wheelSubrow r565 620 623) b195 s195_3 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3L13 : PrimeHeightJob (wheelSubrow r565 623 625) b195 s195_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_3Paid : PrimeHeightJob r565 b195 s195_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 b195 s195_3 (wheelSubrow_join r565 565 574 595 b195 s195_3 (wheelSubrow_join r565 565 567 574 b195 s195_3 s195_3L0 (wheelSubrow_join r565 567 570 574 b195 s195_3 s195_3L1 s195_3L2)) (wheelSubrow_join r565 574 583 595 b195 s195_3 (wheelSubrow_join r565 574 578 583 b195 s195_3 s195_3L3 s195_3L4) (wheelSubrow_join r565 583 589 595 b195 s195_3 s195_3L5 s195_3L6))) (wheelSubrow_join r565 595 612 625 b195 s195_3 (wheelSubrow_join r565 595 601 612 b195 s195_3 s195_3L7 (wheelSubrow_join r565 601 607 612 b195 s195_3 s195_3L8 s195_3L9)) (wheelSubrow_join r565 612 620 625 b195 s195_3 (wheelSubrow_join r565 612 617 620 b195 s195_3 s195_3L10 s195_3L11) (wheelSubrow_join r565 620 623 625 b195 s195_3 s195_3L12 s195_3L13))))
private theorem s195_4L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_4 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_4 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L2 : PrimeHeightJob (wheelSubrow r565 570 573) b195 s195_4 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L3 : PrimeHeightJob (wheelSubrow r565 573 577) b195 s195_4 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L4 : PrimeHeightJob (wheelSubrow r565 577 582) b195 s195_4 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L5 : PrimeHeightJob (wheelSubrow r565 582 588) b195 s195_4 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L6 : PrimeHeightJob (wheelSubrow r565 588 595) b195 s195_4 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L7 : PrimeHeightJob (wheelSubrow r565 595 602) b195 s195_4 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L8 : PrimeHeightJob (wheelSubrow r565 602 609) b195 s195_4 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L9 : PrimeHeightJob (wheelSubrow r565 609 615) b195 s195_4 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L10 : PrimeHeightJob (wheelSubrow r565 615 620) b195 s195_4 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L11 : PrimeHeightJob (wheelSubrow r565 620 624) b195 s195_4 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4L12 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_4Paid : PrimeHeightJob r565 b195 s195_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 588 625 b195 s195_4 (wheelSubrow_join r565 565 573 588 b195 s195_4 (wheelSubrow_join r565 565 567 573 b195 s195_4 s195_4L0 (wheelSubrow_join r565 567 570 573 b195 s195_4 s195_4L1 s195_4L2)) (wheelSubrow_join r565 573 577 588 b195 s195_4 s195_4L3 (wheelSubrow_join r565 577 582 588 b195 s195_4 s195_4L4 s195_4L5))) (wheelSubrow_join r565 588 609 625 b195 s195_4 (wheelSubrow_join r565 588 595 609 b195 s195_4 s195_4L6 (wheelSubrow_join r565 595 602 609 b195 s195_4 s195_4L7 s195_4L8)) (wheelSubrow_join r565 609 620 625 b195 s195_4 (wheelSubrow_join r565 609 615 620 b195 s195_4 s195_4L9 s195_4L10) (wheelSubrow_join r565 620 624 625 b195 s195_4 s195_4L11 s195_4L12))))
private theorem s195_5L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_5 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_5 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L2 : PrimeHeightJob (wheelSubrow r565 570 574) b195 s195_5 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L3 : PrimeHeightJob (wheelSubrow r565 574 579) b195 s195_5 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L4 : PrimeHeightJob (wheelSubrow r565 579 585) b195 s195_5 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L5 : PrimeHeightJob (wheelSubrow r565 585 592) b195 s195_5 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L6 : PrimeHeightJob (wheelSubrow r565 592 600) b195 s195_5 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L7 : PrimeHeightJob (wheelSubrow r565 600 608) b195 s195_5 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L8 : PrimeHeightJob (wheelSubrow r565 608 615) b195 s195_5 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L9 : PrimeHeightJob (wheelSubrow r565 615 621) b195 s195_5 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5L10 : PrimeHeightJob (wheelSubrow r565 621 625) b195 s195_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_5Paid : PrimeHeightJob r565 b195 s195_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 585 625 b195 s195_5 (wheelSubrow_join r565 565 570 585 b195 s195_5 (wheelSubrow_join r565 565 567 570 b195 s195_5 s195_5L0 s195_5L1) (wheelSubrow_join r565 570 574 585 b195 s195_5 s195_5L2 (wheelSubrow_join r565 574 579 585 b195 s195_5 s195_5L3 s195_5L4))) (wheelSubrow_join r565 585 608 625 b195 s195_5 (wheelSubrow_join r565 585 592 608 b195 s195_5 s195_5L5 (wheelSubrow_join r565 592 600 608 b195 s195_5 s195_5L6 s195_5L7)) (wheelSubrow_join r565 608 615 625 b195 s195_5 s195_5L8 (wheelSubrow_join r565 615 621 625 b195 s195_5 s195_5L9 s195_5L10))))
private theorem s195_6L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_6 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_6 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L2 : PrimeHeightJob (wheelSubrow r565 570 574) b195 s195_6 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L3 : PrimeHeightJob (wheelSubrow r565 574 579) b195 s195_6 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L4 : PrimeHeightJob (wheelSubrow r565 579 585) b195 s195_6 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L5 : PrimeHeightJob (wheelSubrow r565 585 592) b195 s195_6 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L6 : PrimeHeightJob (wheelSubrow r565 592 600) b195 s195_6 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L7 : PrimeHeightJob (wheelSubrow r565 600 609) b195 s195_6 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L8 : PrimeHeightJob (wheelSubrow r565 609 617) b195 s195_6 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L9 : PrimeHeightJob (wheelSubrow r565 617 624) b195 s195_6 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6L10 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_6Paid : PrimeHeightJob r565 b195 s195_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 585 625 b195 s195_6 (wheelSubrow_join r565 565 570 585 b195 s195_6 (wheelSubrow_join r565 565 567 570 b195 s195_6 s195_6L0 s195_6L1) (wheelSubrow_join r565 570 574 585 b195 s195_6 s195_6L2 (wheelSubrow_join r565 574 579 585 b195 s195_6 s195_6L3 s195_6L4))) (wheelSubrow_join r565 585 609 625 b195 s195_6 (wheelSubrow_join r565 585 592 609 b195 s195_6 s195_6L5 (wheelSubrow_join r565 592 600 609 b195 s195_6 s195_6L6 s195_6L7)) (wheelSubrow_join r565 609 617 625 b195 s195_6 s195_6L8 (wheelSubrow_join r565 617 624 625 b195 s195_6 s195_6L9 s195_6L10))))
private theorem s195_7L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_7 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_7 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L2 : PrimeHeightJob (wheelSubrow r565 570 574) b195 s195_7 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L3 : PrimeHeightJob (wheelSubrow r565 574 579) b195 s195_7 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L4 : PrimeHeightJob (wheelSubrow r565 579 586) b195 s195_7 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L5 : PrimeHeightJob (wheelSubrow r565 586 594) b195 s195_7 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L6 : PrimeHeightJob (wheelSubrow r565 594 603) b195 s195_7 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L7 : PrimeHeightJob (wheelSubrow r565 603 613) b195 s195_7 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L8 : PrimeHeightJob (wheelSubrow r565 613 622) b195 s195_7 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7L9 : PrimeHeightJob (wheelSubrow r565 622 625) b195 s195_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_7Paid : PrimeHeightJob r565 b195 s195_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 586 625 b195 s195_7 (wheelSubrow_join r565 565 570 586 b195 s195_7 (wheelSubrow_join r565 565 567 570 b195 s195_7 s195_7L0 s195_7L1) (wheelSubrow_join r565 570 574 586 b195 s195_7 s195_7L2 (wheelSubrow_join r565 574 579 586 b195 s195_7 s195_7L3 s195_7L4))) (wheelSubrow_join r565 586 603 625 b195 s195_7 (wheelSubrow_join r565 586 594 603 b195 s195_7 s195_7L5 s195_7L6) (wheelSubrow_join r565 603 613 625 b195 s195_7 s195_7L7 (wheelSubrow_join r565 613 622 625 b195 s195_7 s195_7L8 s195_7L9))))
private theorem s195_8L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_8 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_8 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L2 : PrimeHeightJob (wheelSubrow r565 570 574) b195 s195_8 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L3 : PrimeHeightJob (wheelSubrow r565 574 580) b195 s195_8 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L4 : PrimeHeightJob (wheelSubrow r565 580 587) b195 s195_8 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L5 : PrimeHeightJob (wheelSubrow r565 587 596) b195 s195_8 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L6 : PrimeHeightJob (wheelSubrow r565 596 606) b195 s195_8 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L7 : PrimeHeightJob (wheelSubrow r565 606 617) b195 s195_8 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8L8 : PrimeHeightJob (wheelSubrow r565 617 625) b195 s195_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_8Paid : PrimeHeightJob r565 b195 s195_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 580 625 b195 s195_8 (wheelSubrow_join r565 565 570 580 b195 s195_8 (wheelSubrow_join r565 565 567 570 b195 s195_8 s195_8L0 s195_8L1) (wheelSubrow_join r565 570 574 580 b195 s195_8 s195_8L2 s195_8L3)) (wheelSubrow_join r565 580 596 625 b195 s195_8 (wheelSubrow_join r565 580 587 596 b195 s195_8 s195_8L4 s195_8L5) (wheelSubrow_join r565 596 606 625 b195 s195_8 s195_8L6 (wheelSubrow_join r565 606 617 625 b195 s195_8 s195_8L7 s195_8L8))))
private theorem s195_9L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_9 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_9 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L2 : PrimeHeightJob (wheelSubrow r565 570 574) b195 s195_9 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L3 : PrimeHeightJob (wheelSubrow r565 574 580) b195 s195_9 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L4 : PrimeHeightJob (wheelSubrow r565 580 588) b195 s195_9 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L5 : PrimeHeightJob (wheelSubrow r565 588 598) b195 s195_9 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L6 : PrimeHeightJob (wheelSubrow r565 598 610) b195 s195_9 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L7 : PrimeHeightJob (wheelSubrow r565 610 622) b195 s195_9 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9L8 : PrimeHeightJob (wheelSubrow r565 622 625) b195 s195_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_9Paid : PrimeHeightJob r565 b195 s195_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 580 625 b195 s195_9 (wheelSubrow_join r565 565 570 580 b195 s195_9 (wheelSubrow_join r565 565 567 570 b195 s195_9 s195_9L0 s195_9L1) (wheelSubrow_join r565 570 574 580 b195 s195_9 s195_9L2 s195_9L3)) (wheelSubrow_join r565 580 598 625 b195 s195_9 (wheelSubrow_join r565 580 588 598 b195 s195_9 s195_9L4 s195_9L5) (wheelSubrow_join r565 598 610 625 b195 s195_9 s195_9L6 (wheelSubrow_join r565 610 622 625 b195 s195_9 s195_9L7 s195_9L8))))
private theorem s195_10L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_10 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10L1 : PrimeHeightJob (wheelSubrow r565 567 570) b195 s195_10 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10L2 : PrimeHeightJob (wheelSubrow r565 570 574) b195 s195_10 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10L3 : PrimeHeightJob (wheelSubrow r565 574 580) b195 s195_10 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10L4 : PrimeHeightJob (wheelSubrow r565 580 588) b195 s195_10 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10L5 : PrimeHeightJob (wheelSubrow r565 588 599) b195 s195_10 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10L6 : PrimeHeightJob (wheelSubrow r565 599 612) b195 s195_10 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10L7 : PrimeHeightJob (wheelSubrow r565 612 625) b195 s195_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_10Paid : PrimeHeightJob r565 b195 s195_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 580 625 b195 s195_10 (wheelSubrow_join r565 565 570 580 b195 s195_10 (wheelSubrow_join r565 565 567 570 b195 s195_10 s195_10L0 s195_10L1) (wheelSubrow_join r565 570 574 580 b195 s195_10 s195_10L2 s195_10L3)) (wheelSubrow_join r565 580 599 625 b195 s195_10 (wheelSubrow_join r565 580 588 599 b195 s195_10 s195_10L4 s195_10L5) (wheelSubrow_join r565 599 612 625 b195 s195_10 s195_10L6 s195_10L7)))
private theorem s195_11L0 : PrimeHeightJob (wheelSubrow r565 565 567) b195 s195_11 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_11L1 : PrimeHeightJob (wheelSubrow r565 567 569) b195 s195_11 :=
  wheelSquare_price _ _ _ 569 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 569 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11L2 : PrimeHeightJob (wheelSubrow r565 569 573) b195 s195_11 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (569*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 569 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11L3 : PrimeHeightJob (wheelSubrow r565 573 578) b195 s195_11 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11L4 : PrimeHeightJob (wheelSubrow r565 578 586) b195 s195_11 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11L5 : PrimeHeightJob (wheelSubrow r565 586 596) b195 s195_11 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11L6 : PrimeHeightJob (wheelSubrow r565 596 609) b195 s195_11 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11L7 : PrimeHeightJob (wheelSubrow r565 609 623) b195 s195_11 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11L8 : PrimeHeightJob (wheelSubrow r565 623 625) b195 s195_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_11Paid : PrimeHeightJob r565 b195 s195_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 578 625 b195 s195_11 (wheelSubrow_join r565 565 569 578 b195 s195_11 (wheelSubrow_join r565 565 567 569 b195 s195_11 s195_11L0 s195_11L1) (wheelSubrow_join r565 569 573 578 b195 s195_11 s195_11L2 s195_11L3)) (wheelSubrow_join r565 578 596 625 b195 s195_11 (wheelSubrow_join r565 578 586 596 b195 s195_11 s195_11L4 s195_11L5) (wheelSubrow_join r565 596 609 625 b195 s195_11 s195_11L6 (wheelSubrow_join r565 609 623 625 b195 s195_11 s195_11L7 s195_11L8))))
private theorem s195_12L0 : PrimeHeightJob (wheelSubrow r565 565 569) b195 s195_12 :=
  wheelSquare_price _ _ _ 569 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 569 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_12L1 : PrimeHeightJob (wheelSubrow r565 569 571) b195 s195_12 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (569*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 569 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12L2 : PrimeHeightJob (wheelSubrow r565 571 574) b195 s195_12 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12L3 : PrimeHeightJob (wheelSubrow r565 574 578) b195 s195_12 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12L4 : PrimeHeightJob (wheelSubrow r565 578 584) b195 s195_12 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12L5 : PrimeHeightJob (wheelSubrow r565 584 593) b195 s195_12 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12L6 : PrimeHeightJob (wheelSubrow r565 593 604) b195 s195_12 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12L7 : PrimeHeightJob (wheelSubrow r565 604 617) b195 s195_12 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12L8 : PrimeHeightJob (wheelSubrow r565 617 625) b195 s195_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_12Paid : PrimeHeightJob r565 b195 s195_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 578 625 b195 s195_12 (wheelSubrow_join r565 565 571 578 b195 s195_12 (wheelSubrow_join r565 565 569 571 b195 s195_12 s195_12L0 s195_12L1) (wheelSubrow_join r565 571 574 578 b195 s195_12 s195_12L2 s195_12L3)) (wheelSubrow_join r565 578 593 625 b195 s195_12 (wheelSubrow_join r565 578 584 593 b195 s195_12 s195_12L4 s195_12L5) (wheelSubrow_join r565 593 604 625 b195 s195_12 s195_12L6 (wheelSubrow_join r565 604 617 625 b195 s195_12 s195_12L7 s195_12L8))))
private theorem s195_13L0 : PrimeHeightJob (wheelSubrow r565 565 571) b195 s195_13 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_13L1 : PrimeHeightJob (wheelSubrow r565 571 573) b195 s195_13 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13L2 : PrimeHeightJob (wheelSubrow r565 573 576) b195 s195_13 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13L3 : PrimeHeightJob (wheelSubrow r565 576 580) b195 s195_13 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13L4 : PrimeHeightJob (wheelSubrow r565 580 586) b195 s195_13 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13L5 : PrimeHeightJob (wheelSubrow r565 586 595) b195 s195_13 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13L6 : PrimeHeightJob (wheelSubrow r565 595 606) b195 s195_13 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13L7 : PrimeHeightJob (wheelSubrow r565 606 620) b195 s195_13 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13L8 : PrimeHeightJob (wheelSubrow r565 620 625) b195 s195_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s195_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_13Paid : PrimeHeightJob r565 b195 s195_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 580 625 b195 s195_13 (wheelSubrow_join r565 565 573 580 b195 s195_13 (wheelSubrow_join r565 565 571 573 b195 s195_13 s195_13L0 s195_13L1) (wheelSubrow_join r565 573 576 580 b195 s195_13 s195_13L2 s195_13L3)) (wheelSubrow_join r565 580 595 625 b195 s195_13 (wheelSubrow_join r565 580 586 595 b195 s195_13 s195_13L4 s195_13L5) (wheelSubrow_join r565 595 606 625 b195 s195_13 s195_13L6 (wheelSubrow_join r565 606 620 625 b195 s195_13 s195_13L7 s195_13L8))))
private theorem s195_14L0 : PrimeHeightJob (wheelSubrow r565 565 574) b195 s195_14 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_14L1 : PrimeHeightJob (wheelSubrow r565 574 576) b195 s195_14 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_14L2 : PrimeHeightJob (wheelSubrow r565 576 579) b195 s195_14 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_14L3 : PrimeHeightJob (wheelSubrow r565 579 584) b195 s195_14 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_14L4 : PrimeHeightJob (wheelSubrow r565 584 591) b195 s195_14 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_14L5 : PrimeHeightJob (wheelSubrow r565 591 601) b195 s195_14 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_14L6 : PrimeHeightJob (wheelSubrow r565 601 613) b195 s195_14 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_14L7 : PrimeHeightJob (wheelSubrow r565 613 625) b195 s195_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s195_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_14Paid : PrimeHeightJob r565 b195 s195_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 584 625 b195 s195_14 (wheelSubrow_join r565 565 576 584 b195 s195_14 (wheelSubrow_join r565 565 574 576 b195 s195_14 s195_14L0 s195_14L1) (wheelSubrow_join r565 576 579 584 b195 s195_14 s195_14L2 s195_14L3)) (wheelSubrow_join r565 584 601 625 b195 s195_14 (wheelSubrow_join r565 584 591 601 b195 s195_14 s195_14L4 s195_14L5) (wheelSubrow_join r565 601 613 625 b195 s195_14 s195_14L6 s195_14L7)))
private theorem s195_15L0 : PrimeHeightJob (wheelSubrow r565 565 576) b195 s195_15 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_15L1 : PrimeHeightJob (wheelSubrow r565 576 578) b195 s195_15 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_15L2 : PrimeHeightJob (wheelSubrow r565 578 581) b195 s195_15 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_15L3 : PrimeHeightJob (wheelSubrow r565 581 586) b195 s195_15 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_15L4 : PrimeHeightJob (wheelSubrow r565 586 593) b195 s195_15 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_15L5 : PrimeHeightJob (wheelSubrow r565 593 603) b195 s195_15 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_15L6 : PrimeHeightJob (wheelSubrow r565 603 616) b195 s195_15 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_15L7 : PrimeHeightJob (wheelSubrow r565 616 625) b195 s195_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_15Paid : PrimeHeightJob r565 b195 s195_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 586 625 b195 s195_15 (wheelSubrow_join r565 565 578 586 b195 s195_15 (wheelSubrow_join r565 565 576 578 b195 s195_15 s195_15L0 s195_15L1) (wheelSubrow_join r565 578 581 586 b195 s195_15 s195_15L2 s195_15L3)) (wheelSubrow_join r565 586 603 625 b195 s195_15 (wheelSubrow_join r565 586 593 603 b195 s195_15 s195_15L4 s195_15L5) (wheelSubrow_join r565 603 616 625 b195 s195_15 s195_15L6 s195_15L7)))
private theorem s195_16L0 : PrimeHeightJob (wheelSubrow r565 565 578) b195 s195_16 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_16L1 : PrimeHeightJob (wheelSubrow r565 578 580) b195 s195_16 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_16L2 : PrimeHeightJob (wheelSubrow r565 580 583) b195 s195_16 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_16L3 : PrimeHeightJob (wheelSubrow r565 583 587) b195 s195_16 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_16L4 : PrimeHeightJob (wheelSubrow r565 587 593) b195 s195_16 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_16L5 : PrimeHeightJob (wheelSubrow r565 593 601) b195 s195_16 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_16L6 : PrimeHeightJob (wheelSubrow r565 601 612) b195 s195_16 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_16L7 : PrimeHeightJob (wheelSubrow r565 612 625) b195 s195_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s195_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_16Paid : PrimeHeightJob r565 b195 s195_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 587 625 b195 s195_16 (wheelSubrow_join r565 565 580 587 b195 s195_16 (wheelSubrow_join r565 565 578 580 b195 s195_16 s195_16L0 s195_16L1) (wheelSubrow_join r565 580 583 587 b195 s195_16 s195_16L2 s195_16L3)) (wheelSubrow_join r565 587 601 625 b195 s195_16 (wheelSubrow_join r565 587 593 601 b195 s195_16 s195_16L4 s195_16L5) (wheelSubrow_join r565 601 612 625 b195 s195_16 s195_16L6 s195_16L7)))
private theorem s195_17L0 : PrimeHeightJob (wheelSubrow r565 565 580) b195 s195_17 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_17L1 : PrimeHeightJob (wheelSubrow r565 580 581) b195 s195_17 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_17L2 : PrimeHeightJob (wheelSubrow r565 581 583) b195 s195_17 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_17L3 : PrimeHeightJob (wheelSubrow r565 583 586) b195 s195_17 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_17L4 : PrimeHeightJob (wheelSubrow r565 586 590) b195 s195_17 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_17L5 : PrimeHeightJob (wheelSubrow r565 590 596) b195 s195_17 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_17L6 : PrimeHeightJob (wheelSubrow r565 596 605) b195 s195_17 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_17L7 : PrimeHeightJob (wheelSubrow r565 605 616) b195 s195_17 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_17L8 : PrimeHeightJob (wheelSubrow r565 616 625) b195 s195_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_17Paid : PrimeHeightJob r565 b195 s195_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 586 625 b195 s195_17 (wheelSubrow_join r565 565 581 586 b195 s195_17 (wheelSubrow_join r565 565 580 581 b195 s195_17 s195_17L0 s195_17L1) (wheelSubrow_join r565 581 583 586 b195 s195_17 s195_17L2 s195_17L3)) (wheelSubrow_join r565 586 596 625 b195 s195_17 (wheelSubrow_join r565 586 590 596 b195 s195_17 s195_17L4 s195_17L5) (wheelSubrow_join r565 596 605 625 b195 s195_17 s195_17L6 (wheelSubrow_join r565 605 616 625 b195 s195_17 s195_17L7 s195_17L8))))
private theorem s195_18L0 : PrimeHeightJob (wheelSubrow r565 565 583) b195 s195_18 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_18L1 : PrimeHeightJob (wheelSubrow r565 583 585) b195 s195_18 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_18L2 : PrimeHeightJob (wheelSubrow r565 585 588) b195 s195_18 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_18L3 : PrimeHeightJob (wheelSubrow r565 588 592) b195 s195_18 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_18L4 : PrimeHeightJob (wheelSubrow r565 592 598) b195 s195_18 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_18L5 : PrimeHeightJob (wheelSubrow r565 598 607) b195 s195_18 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_18L6 : PrimeHeightJob (wheelSubrow r565 607 619) b195 s195_18 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_18L7 : PrimeHeightJob (wheelSubrow r565 619 625) b195 s195_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s195_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_18Paid : PrimeHeightJob r565 b195 s195_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 592 625 b195 s195_18 (wheelSubrow_join r565 565 585 592 b195 s195_18 (wheelSubrow_join r565 565 583 585 b195 s195_18 s195_18L0 s195_18L1) (wheelSubrow_join r565 585 588 592 b195 s195_18 s195_18L2 s195_18L3)) (wheelSubrow_join r565 592 607 625 b195 s195_18 (wheelSubrow_join r565 592 598 607 b195 s195_18 s195_18L4 s195_18L5) (wheelSubrow_join r565 607 619 625 b195 s195_18 s195_18L6 s195_18L7)))
private theorem s195_19L0 : PrimeHeightJob (wheelSubrow r565 565 585) b195 s195_19 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_19L1 : PrimeHeightJob (wheelSubrow r565 585 587) b195 s195_19 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_19L2 : PrimeHeightJob (wheelSubrow r565 587 590) b195 s195_19 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_19L3 : PrimeHeightJob (wheelSubrow r565 590 594) b195 s195_19 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_19L4 : PrimeHeightJob (wheelSubrow r565 594 600) b195 s195_19 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_19L5 : PrimeHeightJob (wheelSubrow r565 600 609) b195 s195_19 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_19L6 : PrimeHeightJob (wheelSubrow r565 609 621) b195 s195_19 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_19L7 : PrimeHeightJob (wheelSubrow r565 621 625) b195 s195_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s195_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_19Paid : PrimeHeightJob r565 b195 s195_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 594 625 b195 s195_19 (wheelSubrow_join r565 565 587 594 b195 s195_19 (wheelSubrow_join r565 565 585 587 b195 s195_19 s195_19L0 s195_19L1) (wheelSubrow_join r565 587 590 594 b195 s195_19 s195_19L2 s195_19L3)) (wheelSubrow_join r565 594 609 625 b195 s195_19 (wheelSubrow_join r565 594 600 609 b195 s195_19 s195_19L4 s195_19L5) (wheelSubrow_join r565 609 621 625 b195 s195_19 s195_19L6 s195_19L7)))
private theorem s195_20L0 : PrimeHeightJob (wheelSubrow r565 565 587) b195 s195_20 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_20L1 : PrimeHeightJob (wheelSubrow r565 587 589) b195 s195_20 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_20L2 : PrimeHeightJob (wheelSubrow r565 589 591) b195 s195_20 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_20L3 : PrimeHeightJob (wheelSubrow r565 591 594) b195 s195_20 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_20L4 : PrimeHeightJob (wheelSubrow r565 594 598) b195 s195_20 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_20L5 : PrimeHeightJob (wheelSubrow r565 598 604) b195 s195_20 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_20L6 : PrimeHeightJob (wheelSubrow r565 604 613) b195 s195_20 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_20L7 : PrimeHeightJob (wheelSubrow r565 613 624) b195 s195_20 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_20L8 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_20Paid : PrimeHeightJob r565 b195 s195_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 594 625 b195 s195_20 (wheelSubrow_join r565 565 589 594 b195 s195_20 (wheelSubrow_join r565 565 587 589 b195 s195_20 s195_20L0 s195_20L1) (wheelSubrow_join r565 589 591 594 b195 s195_20 s195_20L2 s195_20L3)) (wheelSubrow_join r565 594 604 625 b195 s195_20 (wheelSubrow_join r565 594 598 604 b195 s195_20 s195_20L4 s195_20L5) (wheelSubrow_join r565 604 613 625 b195 s195_20 s195_20L6 (wheelSubrow_join r565 613 624 625 b195 s195_20 s195_20L7 s195_20L8))))
private theorem s195_21L0 : PrimeHeightJob (wheelSubrow r565 565 589) b195 s195_21 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_21L1 : PrimeHeightJob (wheelSubrow r565 589 592) b195 s195_21 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_21L2 : PrimeHeightJob (wheelSubrow r565 592 594) b195 s195_21 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_21L3 : PrimeHeightJob (wheelSubrow r565 594 597) b195 s195_21 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_21L4 : PrimeHeightJob (wheelSubrow r565 597 602) b195 s195_21 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_21L5 : PrimeHeightJob (wheelSubrow r565 602 609) b195 s195_21 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_21L6 : PrimeHeightJob (wheelSubrow r565 609 619) b195 s195_21 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_21L7 : PrimeHeightJob (wheelSubrow r565 619 625) b195 s195_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s195_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_21Paid : PrimeHeightJob r565 b195 s195_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 597 625 b195 s195_21 (wheelSubrow_join r565 565 592 597 b195 s195_21 (wheelSubrow_join r565 565 589 592 b195 s195_21 s195_21L0 s195_21L1) (wheelSubrow_join r565 592 594 597 b195 s195_21 s195_21L2 s195_21L3)) (wheelSubrow_join r565 597 609 625 b195 s195_21 (wheelSubrow_join r565 597 602 609 b195 s195_21 s195_21L4 s195_21L5) (wheelSubrow_join r565 609 619 625 b195 s195_21 s195_21L6 s195_21L7)))
private theorem s195_22L0 : PrimeHeightJob (wheelSubrow r565 565 592) b195 s195_22 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_22L1 : PrimeHeightJob (wheelSubrow r565 592 595) b195 s195_22 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s195_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_22L2 : PrimeHeightJob (wheelSubrow r565 595 598) b195 s195_22 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s195_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_22L3 : PrimeHeightJob (wheelSubrow r565 598 602) b195 s195_22 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s195_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_22L4 : PrimeHeightJob (wheelSubrow r565 602 608) b195 s195_22 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s195_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_22L5 : PrimeHeightJob (wheelSubrow r565 608 617) b195 s195_22 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s195_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_22L6 : PrimeHeightJob (wheelSubrow r565 617 625) b195 s195_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_22Paid : PrimeHeightJob r565 b195 s195_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 598 625 b195 s195_22 (wheelSubrow_join r565 565 592 598 b195 s195_22 s195_22L0 (wheelSubrow_join r565 592 595 598 b195 s195_22 s195_22L1 s195_22L2)) (wheelSubrow_join r565 598 608 625 b195 s195_22 (wheelSubrow_join r565 598 602 608 b195 s195_22 s195_22L3 s195_22L4) (wheelSubrow_join r565 608 617 625 b195 s195_22 s195_22L5 s195_22L6)))
private theorem s195_23L0 : PrimeHeightJob (wheelSubrow r565 565 594) b195 s195_23 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_23L1 : PrimeHeightJob (wheelSubrow r565 594 597) b195 s195_23 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_23L2 : PrimeHeightJob (wheelSubrow r565 597 599) b195 s195_23 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_23L3 : PrimeHeightJob (wheelSubrow r565 599 602) b195 s195_23 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_23L4 : PrimeHeightJob (wheelSubrow r565 602 607) b195 s195_23 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_23L5 : PrimeHeightJob (wheelSubrow r565 607 614) b195 s195_23 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_23L6 : PrimeHeightJob (wheelSubrow r565 614 624) b195 s195_23 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_23L7 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_23Paid : PrimeHeightJob r565 b195 s195_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b195 s195_23 (wheelSubrow_join r565 565 597 602 b195 s195_23 (wheelSubrow_join r565 565 594 597 b195 s195_23 s195_23L0 s195_23L1) (wheelSubrow_join r565 597 599 602 b195 s195_23 s195_23L2 s195_23L3)) (wheelSubrow_join r565 602 614 625 b195 s195_23 (wheelSubrow_join r565 602 607 614 b195 s195_23 s195_23L4 s195_23L5) (wheelSubrow_join r565 614 624 625 b195 s195_23 s195_23L6 s195_23L7)))
private theorem s195_24L0 : PrimeHeightJob (wheelSubrow r565 565 596) b195 s195_24 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_24L1 : PrimeHeightJob (wheelSubrow r565 596 599) b195 s195_24 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_24L2 : PrimeHeightJob (wheelSubrow r565 599 601) b195 s195_24 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_24L3 : PrimeHeightJob (wheelSubrow r565 601 604) b195 s195_24 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_24L4 : PrimeHeightJob (wheelSubrow r565 604 608) b195 s195_24 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_24L5 : PrimeHeightJob (wheelSubrow r565 608 614) b195 s195_24 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_24L6 : PrimeHeightJob (wheelSubrow r565 614 623) b195 s195_24 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_24L7 : PrimeHeightJob (wheelSubrow r565 623 625) b195 s195_24 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s195_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_24Paid : PrimeHeightJob r565 b195 s195_24 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 604 625 b195 s195_24 (wheelSubrow_join r565 565 599 604 b195 s195_24 (wheelSubrow_join r565 565 596 599 b195 s195_24 s195_24L0 s195_24L1) (wheelSubrow_join r565 599 601 604 b195 s195_24 s195_24L2 s195_24L3)) (wheelSubrow_join r565 604 614 625 b195 s195_24 (wheelSubrow_join r565 604 608 614 b195 s195_24 s195_24L4 s195_24L5) (wheelSubrow_join r565 614 623 625 b195 s195_24 s195_24L6 s195_24L7)))
private theorem s195_25L0 : PrimeHeightJob (wheelSubrow r565 565 599) b195 s195_25 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_25L1 : PrimeHeightJob (wheelSubrow r565 599 603) b195 s195_25 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s195_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_25L2 : PrimeHeightJob (wheelSubrow r565 603 606) b195 s195_25 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s195_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_25L3 : PrimeHeightJob (wheelSubrow r565 606 610) b195 s195_25 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s195_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_25L4 : PrimeHeightJob (wheelSubrow r565 610 616) b195 s195_25 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s195_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_25L5 : PrimeHeightJob (wheelSubrow r565 616 625) b195 s195_25 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_25Paid : PrimeHeightJob r565 b195 s195_25 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b195 s195_25 (wheelSubrow_join r565 565 599 606 b195 s195_25 s195_25L0 (wheelSubrow_join r565 599 603 606 b195 s195_25 s195_25L1 s195_25L2)) (wheelSubrow_join r565 606 610 625 b195 s195_25 s195_25L3 (wheelSubrow_join r565 610 616 625 b195 s195_25 s195_25L4 s195_25L5)))
private theorem s195_26L0 : PrimeHeightJob (wheelSubrow r565 565 601) b195 s195_26 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_26L1 : PrimeHeightJob (wheelSubrow r565 601 605) b195 s195_26 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s195_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_26L2 : PrimeHeightJob (wheelSubrow r565 605 607) b195 s195_26 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s195_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_26L3 : PrimeHeightJob (wheelSubrow r565 607 610) b195 s195_26 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s195_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_26L4 : PrimeHeightJob (wheelSubrow r565 610 615) b195 s195_26 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s195_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_26L5 : PrimeHeightJob (wheelSubrow r565 615 622) b195 s195_26 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s195_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_26L6 : PrimeHeightJob (wheelSubrow r565 622 625) b195 s195_26 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s195_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_26Paid : PrimeHeightJob r565 b195 s195_26 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b195 s195_26 (wheelSubrow_join r565 565 601 607 b195 s195_26 s195_26L0 (wheelSubrow_join r565 601 605 607 b195 s195_26 s195_26L1 s195_26L2)) (wheelSubrow_join r565 607 615 625 b195 s195_26 (wheelSubrow_join r565 607 610 615 b195 s195_26 s195_26L3 s195_26L4) (wheelSubrow_join r565 615 622 625 b195 s195_26 s195_26L5 s195_26L6)))
private theorem s195_27L0 : PrimeHeightJob (wheelSubrow r565 565 604) b195 s195_27 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_27L1 : PrimeHeightJob (wheelSubrow r565 604 608) b195 s195_27 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s195_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_27L2 : PrimeHeightJob (wheelSubrow r565 608 610) b195 s195_27 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s195_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_27L3 : PrimeHeightJob (wheelSubrow r565 610 613) b195 s195_27 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s195_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_27L4 : PrimeHeightJob (wheelSubrow r565 613 618) b195 s195_27 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s195_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_27L5 : PrimeHeightJob (wheelSubrow r565 618 625) b195 s195_27 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_27Paid : PrimeHeightJob r565 b195 s195_27 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b195 s195_27 (wheelSubrow_join r565 565 604 610 b195 s195_27 s195_27L0 (wheelSubrow_join r565 604 608 610 b195 s195_27 s195_27L1 s195_27L2)) (wheelSubrow_join r565 610 613 625 b195 s195_27 s195_27L3 (wheelSubrow_join r565 613 618 625 b195 s195_27 s195_27L4 s195_27L5)))
private theorem s195_28L0 : PrimeHeightJob (wheelSubrow r565 565 606) b195 s195_28 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_28L1 : PrimeHeightJob (wheelSubrow r565 606 611) b195 s195_28 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s195_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_28L2 : PrimeHeightJob (wheelSubrow r565 611 614) b195 s195_28 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s195_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_28L3 : PrimeHeightJob (wheelSubrow r565 614 618) b195 s195_28 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s195_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_28L4 : PrimeHeightJob (wheelSubrow r565 618 624) b195 s195_28 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_28L5 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_28 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_28Paid : PrimeHeightJob r565 b195 s195_28 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b195 s195_28 (wheelSubrow_join r565 565 606 614 b195 s195_28 s195_28L0 (wheelSubrow_join r565 606 611 614 b195 s195_28 s195_28L1 s195_28L2)) (wheelSubrow_join r565 614 618 625 b195 s195_28 s195_28L3 (wheelSubrow_join r565 618 624 625 b195 s195_28 s195_28L4 s195_28L5)))
private theorem s195_29L0 : PrimeHeightJob (wheelSubrow r565 565 608) b195 s195_29 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_29L1 : PrimeHeightJob (wheelSubrow r565 608 613) b195 s195_29 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s195_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_29L2 : PrimeHeightJob (wheelSubrow r565 613 615) b195 s195_29 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s195_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_29L3 : PrimeHeightJob (wheelSubrow r565 615 618) b195 s195_29 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s195_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_29L4 : PrimeHeightJob (wheelSubrow r565 618 622) b195 s195_29 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_29L5 : PrimeHeightJob (wheelSubrow r565 622 625) b195 s195_29 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s195_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_29Paid : PrimeHeightJob r565 b195 s195_29 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 615 625 b195 s195_29 (wheelSubrow_join r565 565 608 615 b195 s195_29 s195_29L0 (wheelSubrow_join r565 608 613 615 b195 s195_29 s195_29L1 s195_29L2)) (wheelSubrow_join r565 615 618 625 b195 s195_29 s195_29L3 (wheelSubrow_join r565 618 622 625 b195 s195_29 s195_29L4 s195_29L5)))
private theorem s195_30L0 : PrimeHeightJob (wheelSubrow r565 565 611) b195 s195_30 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_30L1 : PrimeHeightJob (wheelSubrow r565 611 616) b195 s195_30 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s195_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_30L2 : PrimeHeightJob (wheelSubrow r565 616 618) b195 s195_30 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_30L3 : PrimeHeightJob (wheelSubrow r565 618 622) b195 s195_30 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_30L4 : PrimeHeightJob (wheelSubrow r565 622 625) b195 s195_30 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s195_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_30Paid : PrimeHeightJob r565 b195 s195_30 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b195 s195_30 (wheelSubrow_join r565 565 611 616 b195 s195_30 s195_30L0 s195_30L1) (wheelSubrow_join r565 616 618 625 b195 s195_30 s195_30L2 (wheelSubrow_join r565 618 622 625 b195 s195_30 s195_30L3 s195_30L4)))
private theorem s195_31L0 : PrimeHeightJob (wheelSubrow r565 565 613) b195 s195_31 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_31L1 : PrimeHeightJob (wheelSubrow r565 613 619) b195 s195_31 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s195_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_31L2 : PrimeHeightJob (wheelSubrow r565 619 621) b195 s195_31 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s195_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_31L3 : PrimeHeightJob (wheelSubrow r565 621 624) b195 s195_31 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s195_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_31L4 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_31 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_31Paid : PrimeHeightJob r565 b195 s195_31 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b195 s195_31 (wheelSubrow_join r565 565 613 619 b195 s195_31 s195_31L0 s195_31L1) (wheelSubrow_join r565 619 621 625 b195 s195_31 s195_31L2 (wheelSubrow_join r565 621 624 625 b195 s195_31 s195_31L3 s195_31L4)))
private theorem s195_32L0 : PrimeHeightJob (wheelSubrow r565 565 616) b195 s195_32 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_32.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_32L1 : PrimeHeightJob (wheelSubrow r565 616 622) b195 s195_32 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_32.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_32L2 : PrimeHeightJob (wheelSubrow r565 622 624) b195 s195_32 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s195_32.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_32L3 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_32 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_32.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s195_32Paid : PrimeHeightJob r565 b195 s195_32 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b195 s195_32 (wheelSubrow_join r565 565 616 622 b195 s195_32 s195_32L0 s195_32L1) (wheelSubrow_join r565 622 624 625 b195 s195_32 s195_32L2 s195_32L3))
private theorem s195_33L0 : PrimeHeightJob (wheelSubrow r565 565 618) b195 s195_33 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_33.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_33L1 : PrimeHeightJob (wheelSubrow r565 618 625) b195 s195_33 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_33.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_33Paid : PrimeHeightJob r565 b195 s195_33 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b195 s195_33 s195_33L0 s195_33L1)
private theorem s195_34L0 : PrimeHeightJob (wheelSubrow r565 565 618) b195 s195_34 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_34.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_34L1 : PrimeHeightJob (wheelSubrow r565 618 625) b195 s195_34 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_34.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_34Paid : PrimeHeightJob r565 b195 s195_34 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b195 s195_34 s195_34L0 s195_34L1)
private theorem s195_35L0 : PrimeHeightJob (wheelSubrow r565 565 618) b195 s195_35 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_35.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_35L1 : PrimeHeightJob (wheelSubrow r565 618 625) b195 s195_35 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_35.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_35Paid : PrimeHeightJob r565 b195 s195_35 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b195 s195_35 s195_35L0 s195_35L1)
private theorem s195_36L0 : PrimeHeightJob (wheelSubrow r565 565 618) b195 s195_36 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_36.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_36L1 : PrimeHeightJob (wheelSubrow r565 618 624) b195 s195_36 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_36.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_36L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_36 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_36.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_36Paid : PrimeHeightJob r565 b195 s195_36 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b195 s195_36 s195_36L0 (wheelSubrow_join r565 618 624 625 b195 s195_36 s195_36L1 s195_36L2))
private theorem s195_37L0 : PrimeHeightJob (wheelSubrow r565 565 618) b195 s195_37 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_37.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_37L1 : PrimeHeightJob (wheelSubrow r565 618 624) b195 s195_37 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s195_37.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_37L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_37 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_37.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_37Paid : PrimeHeightJob r565 b195 s195_37 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 618 625 b195 s195_37 s195_37L0 (wheelSubrow_join r565 618 624 625 b195 s195_37 s195_37L1 s195_37L2))
private theorem s195_38L0 : PrimeHeightJob (wheelSubrow r565 565 617) b195 s195_38 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_38.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_38L1 : PrimeHeightJob (wheelSubrow r565 617 624) b195 s195_38 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_38.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_38L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_38 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_38.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_38Paid : PrimeHeightJob r565 b195 s195_38 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b195 s195_38 s195_38L0 (wheelSubrow_join r565 617 624 625 b195 s195_38 s195_38L1 s195_38L2))
private theorem s195_39L0 : PrimeHeightJob (wheelSubrow r565 565 617) b195 s195_39 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_39.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_39L1 : PrimeHeightJob (wheelSubrow r565 617 624) b195 s195_39 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_39.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_39L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_39 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_39.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_39Paid : PrimeHeightJob r565 b195 s195_39 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b195 s195_39 s195_39L0 (wheelSubrow_join r565 617 624 625 b195 s195_39 s195_39L1 s195_39L2))
private theorem s195_40L0 : PrimeHeightJob (wheelSubrow r565 565 617) b195 s195_40 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_40.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_40L1 : PrimeHeightJob (wheelSubrow r565 617 624) b195 s195_40 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_40.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_40L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_40 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_40.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_40Paid : PrimeHeightJob r565 b195 s195_40 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b195 s195_40 s195_40L0 (wheelSubrow_join r565 617 624 625 b195 s195_40 s195_40L1 s195_40L2))
private theorem s195_41L0 : PrimeHeightJob (wheelSubrow r565 565 617) b195 s195_41 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_41.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_41L1 : PrimeHeightJob (wheelSubrow r565 617 624) b195 s195_41 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s195_41.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_41L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_41 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_41.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_41Paid : PrimeHeightJob r565 b195 s195_41 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b195 s195_41 s195_41L0 (wheelSubrow_join r565 617 624 625 b195 s195_41 s195_41L1 s195_41L2))
private theorem s195_42L0 : PrimeHeightJob (wheelSubrow r565 565 616) b195 s195_42 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_42.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_42L1 : PrimeHeightJob (wheelSubrow r565 616 624) b195 s195_42 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_42.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_42L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_42 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_42.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_42Paid : PrimeHeightJob r565 b195 s195_42 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b195 s195_42 s195_42L0 (wheelSubrow_join r565 616 624 625 b195 s195_42 s195_42L1 s195_42L2))
private theorem s195_43L0 : PrimeHeightJob (wheelSubrow r565 565 616) b195 s195_43 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_43.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_43L1 : PrimeHeightJob (wheelSubrow r565 616 624) b195 s195_43 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_43.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_43L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_43 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_43.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_43Paid : PrimeHeightJob r565 b195 s195_43 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b195 s195_43 s195_43L0 (wheelSubrow_join r565 616 624 625 b195 s195_43 s195_43L1 s195_43L2))
private theorem s195_44L0 : PrimeHeightJob (wheelSubrow r565 565 616) b195 s195_44 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_44.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_44L1 : PrimeHeightJob (wheelSubrow r565 616 624) b195 s195_44 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_44.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_44L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_44 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_44.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_44Paid : PrimeHeightJob r565 b195 s195_44 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b195 s195_44 s195_44L0 (wheelSubrow_join r565 616 624 625 b195 s195_44 s195_44L1 s195_44L2))
private theorem s195_45L0 : PrimeHeightJob (wheelSubrow r565 565 616) b195 s195_45 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_45.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_45L1 : PrimeHeightJob (wheelSubrow r565 616 624) b195 s195_45 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_45.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_45L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_45 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_45.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_45Paid : PrimeHeightJob r565 b195 s195_45 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b195 s195_45 s195_45L0 (wheelSubrow_join r565 616 624 625 b195 s195_45 s195_45L1 s195_45L2))
private theorem s195_46L0 : PrimeHeightJob (wheelSubrow r565 565 616) b195 s195_46 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_46.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_46L1 : PrimeHeightJob (wheelSubrow r565 616 624) b195 s195_46 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_46.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_46L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_46 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_46.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_46Paid : PrimeHeightJob r565 b195 s195_46 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b195 s195_46 s195_46L0 (wheelSubrow_join r565 616 624 625 b195 s195_46 s195_46L1 s195_46L2))
private theorem s195_47L0 : PrimeHeightJob (wheelSubrow r565 565 616) b195 s195_47 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s195_47.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_47L1 : PrimeHeightJob (wheelSubrow r565 616 624) b195 s195_47 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s195_47.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_47L2 : PrimeHeightJob (wheelSubrow r565 624 625) b195 s195_47 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s195_47.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s195_47Paid : PrimeHeightJob r565 b195 s195_47 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 616 625 b195 s195_47 s195_47L0 (wheelSubrow_join r565 616 624 625 b195 s195_47 s195_47L1 s195_47L2))
theorem complete195 : (∀ e∈b195.block.steps, PrimeHeightJob r565 b195 e) ∧ OscillationJob r565 b195 := by
  constructor
  · intro e he
    change e∈[s195_0,s195_1,s195_2,s195_3,s195_4,s195_5,s195_6,s195_7,s195_8,s195_9,s195_10,s195_11,s195_12,s195_13,s195_14,s195_15,s195_16,s195_17,s195_18,s195_19,s195_20,s195_21,s195_22,s195_23,s195_24,s195_25,s195_26,s195_27,s195_28,s195_29,s195_30,s195_31,s195_32,s195_33,s195_34,s195_35,s195_36,s195_37,s195_38,s195_39,s195_40,s195_41,s195_42,s195_43,s195_44,s195_45,s195_46,s195_47] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s195_0Paid
    · exact s195_1Paid
    · exact s195_2Paid
    · exact s195_3Paid
    · exact s195_4Paid
    · exact s195_5Paid
    · exact s195_6Paid
    · exact s195_7Paid
    · exact s195_8Paid
    · exact s195_9Paid
    · exact s195_10Paid
    · exact s195_11Paid
    · exact s195_12Paid
    · exact s195_13Paid
    · exact s195_14Paid
    · exact s195_15Paid
    · exact s195_16Paid
    · exact s195_17Paid
    · exact s195_18Paid
    · exact s195_19Paid
    · exact s195_20Paid
    · exact s195_21Paid
    · exact s195_22Paid
    · exact s195_23Paid
    · exact s195_24Paid
    · exact s195_25Paid
    · exact s195_26Paid
    · exact s195_27Paid
    · exact s195_28Paid
    · exact s195_29Paid
    · exact s195_30Paid
    · exact s195_31Paid
    · exact s195_32Paid
    · exact s195_33Paid
    · exact s195_34Paid
    · exact s195_35Paid
    · exact s195_36Paid
    · exact s195_37Paid
    · exact s195_38Paid
    · exact s195_39Paid
    · exact s195_40Paid
    · exact s195_41Paid
    · exact s195_42Paid
    · exact s195_43Paid
    · exact s195_44Paid
    · exact s195_45Paid
    · exact s195_46Paid
    · exact s195_47Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b195.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete195
end Odd565
end
end K1Next
