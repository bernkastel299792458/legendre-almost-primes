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

private theorem s184_0L0 : PrimeHeightJob (wheelSubrow r565 565 587) b184 s184_0 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_0L1 : PrimeHeightJob (wheelSubrow r565 587 607) b184 s184_0 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s184_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_0L2 : PrimeHeightJob (wheelSubrow r565 607 619) b184 s184_0 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s184_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_0L3 : PrimeHeightJob (wheelSubrow r565 619 624) b184 s184_0 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s184_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_0L4 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_0Paid : PrimeHeightJob r565 b184 s184_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b184 s184_0 (wheelSubrow_join r565 565 587 607 b184 s184_0 s184_0L0 s184_0L1) (wheelSubrow_join r565 607 619 625 b184 s184_0 s184_0L2 (wheelSubrow_join r565 619 624 625 b184 s184_0 s184_0L3 s184_0L4)))
private theorem s184_1L0 : PrimeHeightJob (wheelSubrow r565 565 587) b184 s184_1 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_1L1 : PrimeHeightJob (wheelSubrow r565 587 606) b184 s184_1 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s184_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_1L2 : PrimeHeightJob (wheelSubrow r565 606 618) b184 s184_1 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_1L3 : PrimeHeightJob (wheelSubrow r565 618 623) b184 s184_1 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s184_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_1L4 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_1Paid : PrimeHeightJob r565 b184 s184_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b184 s184_1 (wheelSubrow_join r565 565 587 606 b184 s184_1 s184_1L0 s184_1L1) (wheelSubrow_join r565 606 618 625 b184 s184_1 s184_1L2 (wheelSubrow_join r565 618 623 625 b184 s184_1 s184_1L3 s184_1L4)))
private theorem s184_2L0 : PrimeHeightJob (wheelSubrow r565 565 587) b184 s184_2 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_2L1 : PrimeHeightJob (wheelSubrow r565 587 606) b184 s184_2 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s184_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_2L2 : PrimeHeightJob (wheelSubrow r565 606 618) b184 s184_2 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_2L3 : PrimeHeightJob (wheelSubrow r565 618 623) b184 s184_2 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s184_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_2L4 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_2Paid : PrimeHeightJob r565 b184 s184_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b184 s184_2 (wheelSubrow_join r565 565 587 606 b184 s184_2 s184_2L0 s184_2L1) (wheelSubrow_join r565 606 618 625 b184 s184_2 s184_2L2 (wheelSubrow_join r565 618 623 625 b184 s184_2 s184_2L3 s184_2L4)))
private theorem s184_3L0 : PrimeHeightJob (wheelSubrow r565 565 587) b184 s184_3 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_3L1 : PrimeHeightJob (wheelSubrow r565 587 606) b184 s184_3 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s184_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_3L2 : PrimeHeightJob (wheelSubrow r565 606 618) b184 s184_3 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_3L3 : PrimeHeightJob (wheelSubrow r565 618 623) b184 s184_3 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s184_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_3L4 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_3Paid : PrimeHeightJob r565 b184 s184_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b184 s184_3 (wheelSubrow_join r565 565 587 606 b184 s184_3 s184_3L0 s184_3L1) (wheelSubrow_join r565 606 618 625 b184 s184_3 s184_3L2 (wheelSubrow_join r565 618 623 625 b184 s184_3 s184_3L3 s184_3L4)))
private theorem s184_4L0 : PrimeHeightJob (wheelSubrow r565 565 586) b184 s184_4 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_4L1 : PrimeHeightJob (wheelSubrow r565 586 605) b184 s184_4 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s184_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_4L2 : PrimeHeightJob (wheelSubrow r565 605 617) b184 s184_4 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s184_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_4L3 : PrimeHeightJob (wheelSubrow r565 617 623) b184 s184_4 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s184_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_4L4 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_4Paid : PrimeHeightJob r565 b184 s184_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b184 s184_4 (wheelSubrow_join r565 565 586 605 b184 s184_4 s184_4L0 s184_4L1) (wheelSubrow_join r565 605 617 625 b184 s184_4 s184_4L2 (wheelSubrow_join r565 617 623 625 b184 s184_4 s184_4L3 s184_4L4)))
private theorem s184_5L0 : PrimeHeightJob (wheelSubrow r565 565 585) b184 s184_5 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_5L1 : PrimeHeightJob (wheelSubrow r565 585 603) b184 s184_5 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s184_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_5L2 : PrimeHeightJob (wheelSubrow r565 603 616) b184 s184_5 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s184_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_5L3 : PrimeHeightJob (wheelSubrow r565 616 622) b184 s184_5 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s184_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_5L4 : PrimeHeightJob (wheelSubrow r565 622 625) b184 s184_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s184_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_5Paid : PrimeHeightJob r565 b184 s184_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 603 625 b184 s184_5 (wheelSubrow_join r565 565 585 603 b184 s184_5 s184_5L0 s184_5L1) (wheelSubrow_join r565 603 616 625 b184 s184_5 s184_5L2 (wheelSubrow_join r565 616 622 625 b184 s184_5 s184_5L3 s184_5L4)))
private theorem s184_6L0 : PrimeHeightJob (wheelSubrow r565 565 584) b184 s184_6 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_6L1 : PrimeHeightJob (wheelSubrow r565 584 602) b184 s184_6 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s184_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_6L2 : PrimeHeightJob (wheelSubrow r565 602 615) b184 s184_6 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s184_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_6L3 : PrimeHeightJob (wheelSubrow r565 615 622) b184 s184_6 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s184_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_6L4 : PrimeHeightJob (wheelSubrow r565 622 625) b184 s184_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s184_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_6Paid : PrimeHeightJob r565 b184 s184_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b184 s184_6 (wheelSubrow_join r565 565 584 602 b184 s184_6 s184_6L0 s184_6L1) (wheelSubrow_join r565 602 615 625 b184 s184_6 s184_6L2 (wheelSubrow_join r565 615 622 625 b184 s184_6 s184_6L3 s184_6L4)))
private theorem s184_7L0 : PrimeHeightJob (wheelSubrow r565 565 583) b184 s184_7 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_7L1 : PrimeHeightJob (wheelSubrow r565 583 600) b184 s184_7 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s184_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_7L2 : PrimeHeightJob (wheelSubrow r565 600 614) b184 s184_7 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s184_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_7L3 : PrimeHeightJob (wheelSubrow r565 614 621) b184 s184_7 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s184_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_7L4 : PrimeHeightJob (wheelSubrow r565 621 624) b184 s184_7 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s184_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_7L5 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_7Paid : PrimeHeightJob r565 b184 s184_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b184 s184_7 (wheelSubrow_join r565 565 583 614 b184 s184_7 s184_7L0 (wheelSubrow_join r565 583 600 614 b184 s184_7 s184_7L1 s184_7L2)) (wheelSubrow_join r565 614 621 625 b184 s184_7 s184_7L3 (wheelSubrow_join r565 621 624 625 b184 s184_7 s184_7L4 s184_7L5)))
private theorem s184_8L0 : PrimeHeightJob (wheelSubrow r565 565 582) b184 s184_8 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_8L1 : PrimeHeightJob (wheelSubrow r565 582 599) b184 s184_8 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s184_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_8L2 : PrimeHeightJob (wheelSubrow r565 599 613) b184 s184_8 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s184_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_8L3 : PrimeHeightJob (wheelSubrow r565 613 621) b184 s184_8 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s184_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_8L4 : PrimeHeightJob (wheelSubrow r565 621 624) b184 s184_8 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s184_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_8L5 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_8Paid : PrimeHeightJob r565 b184 s184_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b184 s184_8 (wheelSubrow_join r565 565 582 613 b184 s184_8 s184_8L0 (wheelSubrow_join r565 582 599 613 b184 s184_8 s184_8L1 s184_8L2)) (wheelSubrow_join r565 613 621 625 b184 s184_8 s184_8L3 (wheelSubrow_join r565 621 624 625 b184 s184_8 s184_8L4 s184_8L5)))
private theorem s184_9L0 : PrimeHeightJob (wheelSubrow r565 565 581) b184 s184_9 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_9L1 : PrimeHeightJob (wheelSubrow r565 581 598) b184 s184_9 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s184_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_9L2 : PrimeHeightJob (wheelSubrow r565 598 612) b184 s184_9 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s184_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_9L3 : PrimeHeightJob (wheelSubrow r565 612 620) b184 s184_9 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s184_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_9L4 : PrimeHeightJob (wheelSubrow r565 620 624) b184 s184_9 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s184_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_9L5 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_9Paid : PrimeHeightJob r565 b184 s184_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 612 625 b184 s184_9 (wheelSubrow_join r565 565 581 612 b184 s184_9 s184_9L0 (wheelSubrow_join r565 581 598 612 b184 s184_9 s184_9L1 s184_9L2)) (wheelSubrow_join r565 612 620 625 b184 s184_9 s184_9L3 (wheelSubrow_join r565 620 624 625 b184 s184_9 s184_9L4 s184_9L5)))
private theorem s184_10L0 : PrimeHeightJob (wheelSubrow r565 565 580) b184 s184_10 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_10L1 : PrimeHeightJob (wheelSubrow r565 580 596) b184 s184_10 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s184_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_10L2 : PrimeHeightJob (wheelSubrow r565 596 610) b184 s184_10 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s184_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_10L3 : PrimeHeightJob (wheelSubrow r565 610 619) b184 s184_10 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s184_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_10L4 : PrimeHeightJob (wheelSubrow r565 619 623) b184 s184_10 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s184_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_10L5 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_10Paid : PrimeHeightJob r565 b184 s184_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b184 s184_10 (wheelSubrow_join r565 565 580 610 b184 s184_10 s184_10L0 (wheelSubrow_join r565 580 596 610 b184 s184_10 s184_10L1 s184_10L2)) (wheelSubrow_join r565 610 619 625 b184 s184_10 s184_10L3 (wheelSubrow_join r565 619 623 625 b184 s184_10 s184_10L4 s184_10L5)))
private theorem s184_11L0 : PrimeHeightJob (wheelSubrow r565 565 579) b184 s184_11 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_11L1 : PrimeHeightJob (wheelSubrow r565 579 595) b184 s184_11 :=
  wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s184_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_11L2 : PrimeHeightJob (wheelSubrow r565 595 608) b184 s184_11 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s184_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_11L3 : PrimeHeightJob (wheelSubrow r565 608 617) b184 s184_11 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s184_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_11L4 : PrimeHeightJob (wheelSubrow r565 617 622) b184 s184_11 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s184_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_11L5 : PrimeHeightJob (wheelSubrow r565 622 625) b184 s184_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s184_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_11Paid : PrimeHeightJob r565 b184 s184_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 608 625 b184 s184_11 (wheelSubrow_join r565 565 579 608 b184 s184_11 s184_11L0 (wheelSubrow_join r565 579 595 608 b184 s184_11 s184_11L1 s184_11L2)) (wheelSubrow_join r565 608 617 625 b184 s184_11 s184_11L3 (wheelSubrow_join r565 617 622 625 b184 s184_11 s184_11L4 s184_11L5)))
private theorem s184_12L0 : PrimeHeightJob (wheelSubrow r565 565 578) b184 s184_12 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_12L1 : PrimeHeightJob (wheelSubrow r565 578 593) b184 s184_12 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s184_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_12L2 : PrimeHeightJob (wheelSubrow r565 593 606) b184 s184_12 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s184_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_12L3 : PrimeHeightJob (wheelSubrow r565 606 616) b184 s184_12 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_12L4 : PrimeHeightJob (wheelSubrow r565 616 622) b184 s184_12 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s184_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_12L5 : PrimeHeightJob (wheelSubrow r565 622 625) b184 s184_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s184_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_12Paid : PrimeHeightJob r565 b184 s184_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 606 625 b184 s184_12 (wheelSubrow_join r565 565 578 606 b184 s184_12 s184_12L0 (wheelSubrow_join r565 578 593 606 b184 s184_12 s184_12L1 s184_12L2)) (wheelSubrow_join r565 606 616 625 b184 s184_12 s184_12L3 (wheelSubrow_join r565 616 622 625 b184 s184_12 s184_12L4 s184_12L5)))
private theorem s184_13L0 : PrimeHeightJob (wheelSubrow r565 565 577) b184 s184_13 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_13L1 : PrimeHeightJob (wheelSubrow r565 577 591) b184 s184_13 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s184_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_13L2 : PrimeHeightJob (wheelSubrow r565 591 604) b184 s184_13 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s184_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_13L3 : PrimeHeightJob (wheelSubrow r565 604 614) b184 s184_13 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s184_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_13L4 : PrimeHeightJob (wheelSubrow r565 614 621) b184 s184_13 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s184_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_13L5 : PrimeHeightJob (wheelSubrow r565 621 624) b184 s184_13 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s184_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_13L6 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_13Paid : PrimeHeightJob r565 b184 s184_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 604 625 b184 s184_13 (wheelSubrow_join r565 565 577 604 b184 s184_13 s184_13L0 (wheelSubrow_join r565 577 591 604 b184 s184_13 s184_13L1 s184_13L2)) (wheelSubrow_join r565 604 621 625 b184 s184_13 (wheelSubrow_join r565 604 614 621 b184 s184_13 s184_13L3 s184_13L4) (wheelSubrow_join r565 621 624 625 b184 s184_13 s184_13L5 s184_13L6)))
private theorem s184_14L0 : PrimeHeightJob (wheelSubrow r565 565 576) b184 s184_14 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_14L1 : PrimeHeightJob (wheelSubrow r565 576 589) b184 s184_14 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s184_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_14L2 : PrimeHeightJob (wheelSubrow r565 589 602) b184 s184_14 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s184_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_14L3 : PrimeHeightJob (wheelSubrow r565 602 613) b184 s184_14 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s184_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_14L4 : PrimeHeightJob (wheelSubrow r565 613 620) b184 s184_14 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s184_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_14L5 : PrimeHeightJob (wheelSubrow r565 620 624) b184 s184_14 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s184_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_14L6 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_14Paid : PrimeHeightJob r565 b184 s184_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b184 s184_14 (wheelSubrow_join r565 565 576 602 b184 s184_14 s184_14L0 (wheelSubrow_join r565 576 589 602 b184 s184_14 s184_14L1 s184_14L2)) (wheelSubrow_join r565 602 620 625 b184 s184_14 (wheelSubrow_join r565 602 613 620 b184 s184_14 s184_14L3 s184_14L4) (wheelSubrow_join r565 620 624 625 b184 s184_14 s184_14L5 s184_14L6)))
private theorem s184_15L0 : PrimeHeightJob (wheelSubrow r565 565 574) b184 s184_15 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_15L1 : PrimeHeightJob (wheelSubrow r565 574 586) b184 s184_15 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_15L2 : PrimeHeightJob (wheelSubrow r565 586 599) b184 s184_15 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_15L3 : PrimeHeightJob (wheelSubrow r565 599 610) b184 s184_15 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_15L4 : PrimeHeightJob (wheelSubrow r565 610 618) b184 s184_15 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_15L5 : PrimeHeightJob (wheelSubrow r565 618 622) b184 s184_15 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_15L6 : PrimeHeightJob (wheelSubrow r565 622 624) b184 s184_15 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_15L7 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_15Paid : PrimeHeightJob r565 b184 s184_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b184 s184_15 (wheelSubrow_join r565 565 586 610 b184 s184_15 (wheelSubrow_join r565 565 574 586 b184 s184_15 s184_15L0 s184_15L1) (wheelSubrow_join r565 586 599 610 b184 s184_15 s184_15L2 s184_15L3)) (wheelSubrow_join r565 610 622 625 b184 s184_15 (wheelSubrow_join r565 610 618 622 b184 s184_15 s184_15L4 s184_15L5) (wheelSubrow_join r565 622 624 625 b184 s184_15 s184_15L6 s184_15L7)))
private theorem s184_16L0 : PrimeHeightJob (wheelSubrow r565 565 573) b184 s184_16 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_16L1 : PrimeHeightJob (wheelSubrow r565 573 584) b184 s184_16 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_16L2 : PrimeHeightJob (wheelSubrow r565 584 596) b184 s184_16 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_16L3 : PrimeHeightJob (wheelSubrow r565 596 607) b184 s184_16 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_16L4 : PrimeHeightJob (wheelSubrow r565 607 616) b184 s184_16 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_16L5 : PrimeHeightJob (wheelSubrow r565 616 621) b184 s184_16 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_16L6 : PrimeHeightJob (wheelSubrow r565 621 624) b184 s184_16 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_16L7 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_16Paid : PrimeHeightJob r565 b184 s184_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b184 s184_16 (wheelSubrow_join r565 565 584 607 b184 s184_16 (wheelSubrow_join r565 565 573 584 b184 s184_16 s184_16L0 s184_16L1) (wheelSubrow_join r565 584 596 607 b184 s184_16 s184_16L2 s184_16L3)) (wheelSubrow_join r565 607 621 625 b184 s184_16 (wheelSubrow_join r565 607 616 621 b184 s184_16 s184_16L4 s184_16L5) (wheelSubrow_join r565 621 624 625 b184 s184_16 s184_16L6 s184_16L7)))
private theorem s184_17L0 : PrimeHeightJob (wheelSubrow r565 565 572) b184 s184_17 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_17L1 : PrimeHeightJob (wheelSubrow r565 572 582) b184 s184_17 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_17L2 : PrimeHeightJob (wheelSubrow r565 582 594) b184 s184_17 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_17L3 : PrimeHeightJob (wheelSubrow r565 594 605) b184 s184_17 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_17L4 : PrimeHeightJob (wheelSubrow r565 605 614) b184 s184_17 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_17L5 : PrimeHeightJob (wheelSubrow r565 614 620) b184 s184_17 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_17L6 : PrimeHeightJob (wheelSubrow r565 620 623) b184 s184_17 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_17L7 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_17Paid : PrimeHeightJob r565 b184 s184_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 605 625 b184 s184_17 (wheelSubrow_join r565 565 582 605 b184 s184_17 (wheelSubrow_join r565 565 572 582 b184 s184_17 s184_17L0 s184_17L1) (wheelSubrow_join r565 582 594 605 b184 s184_17 s184_17L2 s184_17L3)) (wheelSubrow_join r565 605 620 625 b184 s184_17 (wheelSubrow_join r565 605 614 620 b184 s184_17 s184_17L4 s184_17L5) (wheelSubrow_join r565 620 623 625 b184 s184_17 s184_17L6 s184_17L7)))
private theorem s184_18L0 : PrimeHeightJob (wheelSubrow r565 565 571) b184 s184_18 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_18L1 : PrimeHeightJob (wheelSubrow r565 571 580) b184 s184_18 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_18L2 : PrimeHeightJob (wheelSubrow r565 580 591) b184 s184_18 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_18L3 : PrimeHeightJob (wheelSubrow r565 591 602) b184 s184_18 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_18L4 : PrimeHeightJob (wheelSubrow r565 602 611) b184 s184_18 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_18L5 : PrimeHeightJob (wheelSubrow r565 611 618) b184 s184_18 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_18L6 : PrimeHeightJob (wheelSubrow r565 618 622) b184 s184_18 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_18L7 : PrimeHeightJob (wheelSubrow r565 622 624) b184 s184_18 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_18L8 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_18Paid : PrimeHeightJob r565 b184 s184_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b184 s184_18 (wheelSubrow_join r565 565 580 602 b184 s184_18 (wheelSubrow_join r565 565 571 580 b184 s184_18 s184_18L0 s184_18L1) (wheelSubrow_join r565 580 591 602 b184 s184_18 s184_18L2 s184_18L3)) (wheelSubrow_join r565 602 618 625 b184 s184_18 (wheelSubrow_join r565 602 611 618 b184 s184_18 s184_18L4 s184_18L5) (wheelSubrow_join r565 618 622 625 b184 s184_18 s184_18L6 (wheelSubrow_join r565 622 624 625 b184 s184_18 s184_18L7 s184_18L8))))
private theorem s184_19L0 : PrimeHeightJob (wheelSubrow r565 565 570) b184 s184_19 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_19L1 : PrimeHeightJob (wheelSubrow r565 570 577) b184 s184_19 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_19L2 : PrimeHeightJob (wheelSubrow r565 577 586) b184 s184_19 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_19L3 : PrimeHeightJob (wheelSubrow r565 586 597) b184 s184_19 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_19L4 : PrimeHeightJob (wheelSubrow r565 597 606) b184 s184_19 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_19L5 : PrimeHeightJob (wheelSubrow r565 606 614) b184 s184_19 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_19L6 : PrimeHeightJob (wheelSubrow r565 614 620) b184 s184_19 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_19L7 : PrimeHeightJob (wheelSubrow r565 620 623) b184 s184_19 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_19L8 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_19Paid : PrimeHeightJob r565 b184 s184_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 597 625 b184 s184_19 (wheelSubrow_join r565 565 577 597 b184 s184_19 (wheelSubrow_join r565 565 570 577 b184 s184_19 s184_19L0 s184_19L1) (wheelSubrow_join r565 577 586 597 b184 s184_19 s184_19L2 s184_19L3)) (wheelSubrow_join r565 597 614 625 b184 s184_19 (wheelSubrow_join r565 597 606 614 b184 s184_19 s184_19L4 s184_19L5) (wheelSubrow_join r565 614 620 625 b184 s184_19 s184_19L6 (wheelSubrow_join r565 620 623 625 b184 s184_19 s184_19L7 s184_19L8))))
private theorem s184_20L0 : PrimeHeightJob (wheelSubrow r565 565 568) b184 s184_20 :=
  wheelSquare_price _ _ _ 568 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 568 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_20L1 : PrimeHeightJob (wheelSubrow r565 568 573) b184 s184_20 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (568*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 568 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_20L2 : PrimeHeightJob (wheelSubrow r565 573 580) b184 s184_20 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_20L3 : PrimeHeightJob (wheelSubrow r565 580 589) b184 s184_20 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_20L4 : PrimeHeightJob (wheelSubrow r565 589 599) b184 s184_20 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_20L5 : PrimeHeightJob (wheelSubrow r565 599 608) b184 s184_20 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_20L6 : PrimeHeightJob (wheelSubrow r565 608 615) b184 s184_20 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_20L7 : PrimeHeightJob (wheelSubrow r565 615 620) b184 s184_20 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_20L8 : PrimeHeightJob (wheelSubrow r565 620 623) b184 s184_20 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_20L9 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_20Paid : PrimeHeightJob r565 b184 s184_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 599 625 b184 s184_20 (wheelSubrow_join r565 565 573 599 b184 s184_20 (wheelSubrow_join r565 565 568 573 b184 s184_20 s184_20L0 s184_20L1) (wheelSubrow_join r565 573 580 599 b184 s184_20 s184_20L2 (wheelSubrow_join r565 580 589 599 b184 s184_20 s184_20L3 s184_20L4))) (wheelSubrow_join r565 599 615 625 b184 s184_20 (wheelSubrow_join r565 599 608 615 b184 s184_20 s184_20L5 s184_20L6) (wheelSubrow_join r565 615 620 625 b184 s184_20 s184_20L7 (wheelSubrow_join r565 620 623 625 b184 s184_20 s184_20L8 s184_20L9))))
private theorem s184_21L0 : PrimeHeightJob (wheelSubrow r565 565 567) b184 s184_21 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_21L1 : PrimeHeightJob (wheelSubrow r565 567 570) b184 s184_21 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_21L2 : PrimeHeightJob (wheelSubrow r565 570 575) b184 s184_21 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_21L3 : PrimeHeightJob (wheelSubrow r565 575 582) b184 s184_21 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_21L4 : PrimeHeightJob (wheelSubrow r565 582 591) b184 s184_21 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_21L5 : PrimeHeightJob (wheelSubrow r565 591 600) b184 s184_21 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_21L6 : PrimeHeightJob (wheelSubrow r565 600 608) b184 s184_21 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_21L7 : PrimeHeightJob (wheelSubrow r565 608 615) b184 s184_21 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_21L8 : PrimeHeightJob (wheelSubrow r565 615 620) b184 s184_21 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_21L9 : PrimeHeightJob (wheelSubrow r565 620 623) b184 s184_21 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_21L10 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_21Paid : PrimeHeightJob r565 b184 s184_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 591 625 b184 s184_21 (wheelSubrow_join r565 565 570 591 b184 s184_21 (wheelSubrow_join r565 565 567 570 b184 s184_21 s184_21L0 s184_21L1) (wheelSubrow_join r565 570 575 591 b184 s184_21 s184_21L2 (wheelSubrow_join r565 575 582 591 b184 s184_21 s184_21L3 s184_21L4))) (wheelSubrow_join r565 591 615 625 b184 s184_21 (wheelSubrow_join r565 591 600 615 b184 s184_21 s184_21L5 (wheelSubrow_join r565 600 608 615 b184 s184_21 s184_21L6 s184_21L7)) (wheelSubrow_join r565 615 620 625 b184 s184_21 s184_21L8 (wheelSubrow_join r565 620 623 625 b184 s184_21 s184_21L9 s184_21L10))))
private theorem s184_22L0 : PrimeHeightJob (wheelSubrow r565 565 567) b184 s184_22 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_22L1 : PrimeHeightJob (wheelSubrow r565 567 570) b184 s184_22 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_22L2 : PrimeHeightJob (wheelSubrow r565 570 575) b184 s184_22 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_22L3 : PrimeHeightJob (wheelSubrow r565 575 582) b184 s184_22 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_22L4 : PrimeHeightJob (wheelSubrow r565 582 592) b184 s184_22 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_22L5 : PrimeHeightJob (wheelSubrow r565 592 602) b184 s184_22 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_22L6 : PrimeHeightJob (wheelSubrow r565 602 611) b184 s184_22 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_22L7 : PrimeHeightJob (wheelSubrow r565 611 618) b184 s184_22 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_22L8 : PrimeHeightJob (wheelSubrow r565 618 623) b184 s184_22 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_22L9 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_22Paid : PrimeHeightJob r565 b184 s184_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 592 625 b184 s184_22 (wheelSubrow_join r565 565 570 592 b184 s184_22 (wheelSubrow_join r565 565 567 570 b184 s184_22 s184_22L0 s184_22L1) (wheelSubrow_join r565 570 575 592 b184 s184_22 s184_22L2 (wheelSubrow_join r565 575 582 592 b184 s184_22 s184_22L3 s184_22L4))) (wheelSubrow_join r565 592 611 625 b184 s184_22 (wheelSubrow_join r565 592 602 611 b184 s184_22 s184_22L5 s184_22L6) (wheelSubrow_join r565 611 618 625 b184 s184_22 s184_22L7 (wheelSubrow_join r565 618 623 625 b184 s184_22 s184_22L8 s184_22L9))))
private theorem s184_23L0 : PrimeHeightJob (wheelSubrow r565 565 567) b184 s184_23 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_23L1 : PrimeHeightJob (wheelSubrow r565 567 570) b184 s184_23 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_23L2 : PrimeHeightJob (wheelSubrow r565 570 575) b184 s184_23 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_23L3 : PrimeHeightJob (wheelSubrow r565 575 583) b184 s184_23 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_23L4 : PrimeHeightJob (wheelSubrow r565 583 593) b184 s184_23 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_23L5 : PrimeHeightJob (wheelSubrow r565 593 604) b184 s184_23 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_23L6 : PrimeHeightJob (wheelSubrow r565 604 614) b184 s184_23 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_23L7 : PrimeHeightJob (wheelSubrow r565 614 622) b184 s184_23 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_23L8 : PrimeHeightJob (wheelSubrow r565 622 625) b184 s184_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s184_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_23Paid : PrimeHeightJob r565 b184 s184_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 583 625 b184 s184_23 (wheelSubrow_join r565 565 570 583 b184 s184_23 (wheelSubrow_join r565 565 567 570 b184 s184_23 s184_23L0 s184_23L1) (wheelSubrow_join r565 570 575 583 b184 s184_23 s184_23L2 s184_23L3)) (wheelSubrow_join r565 583 604 625 b184 s184_23 (wheelSubrow_join r565 583 593 604 b184 s184_23 s184_23L4 s184_23L5) (wheelSubrow_join r565 604 614 625 b184 s184_23 s184_23L6 (wheelSubrow_join r565 614 622 625 b184 s184_23 s184_23L7 s184_23L8))))
private theorem s184_24L0 : PrimeHeightJob (wheelSubrow r565 565 567) b184 s184_24 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_24L1 : PrimeHeightJob (wheelSubrow r565 567 570) b184 s184_24 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_24L2 : PrimeHeightJob (wheelSubrow r565 570 575) b184 s184_24 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_24L3 : PrimeHeightJob (wheelSubrow r565 575 583) b184 s184_24 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_24L4 : PrimeHeightJob (wheelSubrow r565 583 594) b184 s184_24 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_24L5 : PrimeHeightJob (wheelSubrow r565 594 605) b184 s184_24 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_24L6 : PrimeHeightJob (wheelSubrow r565 605 615) b184 s184_24 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_24L7 : PrimeHeightJob (wheelSubrow r565 615 623) b184 s184_24 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_24L8 : PrimeHeightJob (wheelSubrow r565 623 625) b184 s184_24 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s184_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_24Paid : PrimeHeightJob r565 b184 s184_24 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 583 625 b184 s184_24 (wheelSubrow_join r565 565 570 583 b184 s184_24 (wheelSubrow_join r565 565 567 570 b184 s184_24 s184_24L0 s184_24L1) (wheelSubrow_join r565 570 575 583 b184 s184_24 s184_24L2 s184_24L3)) (wheelSubrow_join r565 583 605 625 b184 s184_24 (wheelSubrow_join r565 583 594 605 b184 s184_24 s184_24L4 s184_24L5) (wheelSubrow_join r565 605 615 625 b184 s184_24 s184_24L6 (wheelSubrow_join r565 615 623 625 b184 s184_24 s184_24L7 s184_24L8))))
private theorem s184_25L0 : PrimeHeightJob (wheelSubrow r565 565 567) b184 s184_25 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_25L1 : PrimeHeightJob (wheelSubrow r565 567 570) b184 s184_25 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_25L2 : PrimeHeightJob (wheelSubrow r565 570 575) b184 s184_25 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_25L3 : PrimeHeightJob (wheelSubrow r565 575 583) b184 s184_25 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_25L4 : PrimeHeightJob (wheelSubrow r565 583 594) b184 s184_25 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_25L5 : PrimeHeightJob (wheelSubrow r565 594 606) b184 s184_25 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_25L6 : PrimeHeightJob (wheelSubrow r565 606 616) b184 s184_25 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_25L7 : PrimeHeightJob (wheelSubrow r565 616 624) b184 s184_25 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_25L8 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_25 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_25Paid : PrimeHeightJob r565 b184 s184_25 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 583 625 b184 s184_25 (wheelSubrow_join r565 565 570 583 b184 s184_25 (wheelSubrow_join r565 565 567 570 b184 s184_25 s184_25L0 s184_25L1) (wheelSubrow_join r565 570 575 583 b184 s184_25 s184_25L2 s184_25L3)) (wheelSubrow_join r565 583 606 625 b184 s184_25 (wheelSubrow_join r565 583 594 606 b184 s184_25 s184_25L4 s184_25L5) (wheelSubrow_join r565 606 616 625 b184 s184_25 s184_25L6 (wheelSubrow_join r565 616 624 625 b184 s184_25 s184_25L7 s184_25L8))))
private theorem s184_26L0 : PrimeHeightJob (wheelSubrow r565 565 567) b184 s184_26 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_26L1 : PrimeHeightJob (wheelSubrow r565 567 570) b184 s184_26 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_26L2 : PrimeHeightJob (wheelSubrow r565 570 575) b184 s184_26 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_26L3 : PrimeHeightJob (wheelSubrow r565 575 583) b184 s184_26 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_26L4 : PrimeHeightJob (wheelSubrow r565 583 594) b184 s184_26 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_26L5 : PrimeHeightJob (wheelSubrow r565 594 606) b184 s184_26 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_26L6 : PrimeHeightJob (wheelSubrow r565 606 616) b184 s184_26 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_26L7 : PrimeHeightJob (wheelSubrow r565 616 624) b184 s184_26 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_26L8 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_26 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_26Paid : PrimeHeightJob r565 b184 s184_26 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 583 625 b184 s184_26 (wheelSubrow_join r565 565 570 583 b184 s184_26 (wheelSubrow_join r565 565 567 570 b184 s184_26 s184_26L0 s184_26L1) (wheelSubrow_join r565 570 575 583 b184 s184_26 s184_26L2 s184_26L3)) (wheelSubrow_join r565 583 606 625 b184 s184_26 (wheelSubrow_join r565 583 594 606 b184 s184_26 s184_26L4 s184_26L5) (wheelSubrow_join r565 606 616 625 b184 s184_26 s184_26L6 (wheelSubrow_join r565 616 624 625 b184 s184_26 s184_26L7 s184_26L8))))
private theorem s184_27L0 : PrimeHeightJob (wheelSubrow r565 565 567) b184 s184_27 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_27L1 : PrimeHeightJob (wheelSubrow r565 567 570) b184 s184_27 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_27L2 : PrimeHeightJob (wheelSubrow r565 570 575) b184 s184_27 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_27L3 : PrimeHeightJob (wheelSubrow r565 575 583) b184 s184_27 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_27L4 : PrimeHeightJob (wheelSubrow r565 583 594) b184 s184_27 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_27L5 : PrimeHeightJob (wheelSubrow r565 594 606) b184 s184_27 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_27L6 : PrimeHeightJob (wheelSubrow r565 606 616) b184 s184_27 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s184_27L7 : PrimeHeightJob (wheelSubrow r565 616 624) b184 s184_27 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_27L8 : PrimeHeightJob (wheelSubrow r565 624 625) b184 s184_27 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s184_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s184_27Paid : PrimeHeightJob r565 b184 s184_27 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 583 625 b184 s184_27 (wheelSubrow_join r565 565 570 583 b184 s184_27 (wheelSubrow_join r565 565 567 570 b184 s184_27 s184_27L0 s184_27L1) (wheelSubrow_join r565 570 575 583 b184 s184_27 s184_27L2 s184_27L3)) (wheelSubrow_join r565 583 606 625 b184 s184_27 (wheelSubrow_join r565 583 594 606 b184 s184_27 s184_27L4 s184_27L5) (wheelSubrow_join r565 606 616 625 b184 s184_27 s184_27L6 (wheelSubrow_join r565 616 624 625 b184 s184_27 s184_27L7 s184_27L8))))
theorem complete184 : (∀ e∈b184.block.steps, PrimeHeightJob r565 b184 e) ∧ OscillationJob r565 b184 := by
  constructor
  · intro e he
    change e∈[s184_0,s184_1,s184_2,s184_3,s184_4,s184_5,s184_6,s184_7,s184_8,s184_9,s184_10,s184_11,s184_12,s184_13,s184_14,s184_15,s184_16,s184_17,s184_18,s184_19,s184_20,s184_21,s184_22,s184_23,s184_24,s184_25,s184_26,s184_27] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s184_0Paid
    · exact s184_1Paid
    · exact s184_2Paid
    · exact s184_3Paid
    · exact s184_4Paid
    · exact s184_5Paid
    · exact s184_6Paid
    · exact s184_7Paid
    · exact s184_8Paid
    · exact s184_9Paid
    · exact s184_10Paid
    · exact s184_11Paid
    · exact s184_12Paid
    · exact s184_13Paid
    · exact s184_14Paid
    · exact s184_15Paid
    · exact s184_16Paid
    · exact s184_17Paid
    · exact s184_18Paid
    · exact s184_19Paid
    · exact s184_20Paid
    · exact s184_21Paid
    · exact s184_22Paid
    · exact s184_23Paid
    · exact s184_24Paid
    · exact s184_25Paid
    · exact s184_26Paid
    · exact s184_27Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b184.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete184
private theorem s185_0L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_0 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_0L1 : PrimeHeightJob (wheelSubrow r565 567 570) b185 s185_0 :=
  wheelSquare_price _ _ _ 570 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 570 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_0L2 : PrimeHeightJob (wheelSubrow r565 570 576) b185 s185_0 :=
  wheelSquare_price _ _ _ 576 (2*(LegendreP2.Interval.expPoint 32 (570*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 570 576 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_0L3 : PrimeHeightJob (wheelSubrow r565 576 585) b185 s185_0 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (576*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 576 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_0L4 : PrimeHeightJob (wheelSubrow r565 585 597) b185 s185_0 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_0L5 : PrimeHeightJob (wheelSubrow r565 597 610) b185 s185_0 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_0L6 : PrimeHeightJob (wheelSubrow r565 610 621) b185 s185_0 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_0L7 : PrimeHeightJob (wheelSubrow r565 621 625) b185 s185_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_0Paid : PrimeHeightJob r565 b185 s185_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 585 625 b185 s185_0 (wheelSubrow_join r565 565 570 585 b185 s185_0 (wheelSubrow_join r565 565 567 570 b185 s185_0 s185_0L0 s185_0L1) (wheelSubrow_join r565 570 576 585 b185 s185_0 s185_0L2 s185_0L3)) (wheelSubrow_join r565 585 610 625 b185 s185_0 (wheelSubrow_join r565 585 597 610 b185 s185_0 s185_0L4 s185_0L5) (wheelSubrow_join r565 610 621 625 b185 s185_0 s185_0L6 s185_0L7)))
private theorem s185_1L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_1 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_1L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_1 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_1L2 : PrimeHeightJob (wheelSubrow r565 571 577) b185 s185_1 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_1L3 : PrimeHeightJob (wheelSubrow r565 577 587) b185 s185_1 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_1L4 : PrimeHeightJob (wheelSubrow r565 587 600) b185 s185_1 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_1L5 : PrimeHeightJob (wheelSubrow r565 600 614) b185 s185_1 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_1L6 : PrimeHeightJob (wheelSubrow r565 614 625) b185 s185_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_1Paid : PrimeHeightJob r565 b185 s185_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 577 625 b185 s185_1 (wheelSubrow_join r565 565 567 577 b185 s185_1 s185_1L0 (wheelSubrow_join r565 567 571 577 b185 s185_1 s185_1L1 s185_1L2)) (wheelSubrow_join r565 577 600 625 b185 s185_1 (wheelSubrow_join r565 577 587 600 b185 s185_1 s185_1L3 s185_1L4) (wheelSubrow_join r565 600 614 625 b185 s185_1 s185_1L5 s185_1L6)))
private theorem s185_2L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_2 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_2L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_2 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_2L2 : PrimeHeightJob (wheelSubrow r565 571 578) b185 s185_2 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_2L3 : PrimeHeightJob (wheelSubrow r565 578 589) b185 s185_2 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_2L4 : PrimeHeightJob (wheelSubrow r565 589 603) b185 s185_2 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_2L5 : PrimeHeightJob (wheelSubrow r565 603 617) b185 s185_2 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_2L6 : PrimeHeightJob (wheelSubrow r565 617 625) b185 s185_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_2Paid : PrimeHeightJob r565 b185 s185_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 578 625 b185 s185_2 (wheelSubrow_join r565 565 567 578 b185 s185_2 s185_2L0 (wheelSubrow_join r565 567 571 578 b185 s185_2 s185_2L1 s185_2L2)) (wheelSubrow_join r565 578 603 625 b185 s185_2 (wheelSubrow_join r565 578 589 603 b185 s185_2 s185_2L3 s185_2L4) (wheelSubrow_join r565 603 617 625 b185 s185_2 s185_2L5 s185_2L6)))
private theorem s185_3L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_3 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_3L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_3 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_3L2 : PrimeHeightJob (wheelSubrow r565 571 578) b185 s185_3 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_3L3 : PrimeHeightJob (wheelSubrow r565 578 589) b185 s185_3 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_3L4 : PrimeHeightJob (wheelSubrow r565 589 604) b185 s185_3 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_3L5 : PrimeHeightJob (wheelSubrow r565 604 619) b185 s185_3 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_3L6 : PrimeHeightJob (wheelSubrow r565 619 625) b185 s185_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_3Paid : PrimeHeightJob r565 b185 s185_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 578 625 b185 s185_3 (wheelSubrow_join r565 565 567 578 b185 s185_3 s185_3L0 (wheelSubrow_join r565 567 571 578 b185 s185_3 s185_3L1 s185_3L2)) (wheelSubrow_join r565 578 604 625 b185 s185_3 (wheelSubrow_join r565 578 589 604 b185 s185_3 s185_3L3 s185_3L4) (wheelSubrow_join r565 604 619 625 b185 s185_3 s185_3L5 s185_3L6)))
private theorem s185_4L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_4 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_4L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_4 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_4L2 : PrimeHeightJob (wheelSubrow r565 571 578) b185 s185_4 :=
  wheelSquare_price _ _ _ 578 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 578 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_4L3 : PrimeHeightJob (wheelSubrow r565 578 590) b185 s185_4 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (578*(1/2-r565.tau*s185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 578 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_4L4 : PrimeHeightJob (wheelSubrow r565 590 606) b185 s185_4 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_4L5 : PrimeHeightJob (wheelSubrow r565 606 623) b185 s185_4 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_4L6 : PrimeHeightJob (wheelSubrow r565 623 625) b185 s185_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_4Paid : PrimeHeightJob r565 b185 s185_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 578 625 b185 s185_4 (wheelSubrow_join r565 565 567 578 b185 s185_4 s185_4L0 (wheelSubrow_join r565 567 571 578 b185 s185_4 s185_4L1 s185_4L2)) (wheelSubrow_join r565 578 606 625 b185 s185_4 (wheelSubrow_join r565 578 590 606 b185 s185_4 s185_4L3 s185_4L4) (wheelSubrow_join r565 606 623 625 b185 s185_4 s185_4L5 s185_4L6)))
private theorem s185_5L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_5 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_5L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_5 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_5L2 : PrimeHeightJob (wheelSubrow r565 571 579) b185 s185_5 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_5L3 : PrimeHeightJob (wheelSubrow r565 579 592) b185 s185_5 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s185_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_5L4 : PrimeHeightJob (wheelSubrow r565 592 610) b185 s185_5 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s185_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_5L5 : PrimeHeightJob (wheelSubrow r565 610 625) b185 s185_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s185_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_5Paid : PrimeHeightJob r565 b185 s185_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 579 625 b185 s185_5 (wheelSubrow_join r565 565 567 579 b185 s185_5 s185_5L0 (wheelSubrow_join r565 567 571 579 b185 s185_5 s185_5L1 s185_5L2)) (wheelSubrow_join r565 579 592 625 b185 s185_5 s185_5L3 (wheelSubrow_join r565 592 610 625 b185 s185_5 s185_5L4 s185_5L5)))
private theorem s185_6L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_6 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_6L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_6 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_6L2 : PrimeHeightJob (wheelSubrow r565 571 579) b185 s185_6 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_6L3 : PrimeHeightJob (wheelSubrow r565 579 593) b185 s185_6 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s185_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_6L4 : PrimeHeightJob (wheelSubrow r565 593 612) b185 s185_6 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s185_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_6L5 : PrimeHeightJob (wheelSubrow r565 612 625) b185 s185_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s185_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_6Paid : PrimeHeightJob r565 b185 s185_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 579 625 b185 s185_6 (wheelSubrow_join r565 565 567 579 b185 s185_6 s185_6L0 (wheelSubrow_join r565 567 571 579 b185 s185_6 s185_6L1 s185_6L2)) (wheelSubrow_join r565 579 593 625 b185 s185_6 s185_6L3 (wheelSubrow_join r565 593 612 625 b185 s185_6 s185_6L4 s185_6L5)))
private theorem s185_7L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_7 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_7L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_7 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_7L2 : PrimeHeightJob (wheelSubrow r565 571 579) b185 s185_7 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_7L3 : PrimeHeightJob (wheelSubrow r565 579 593) b185 s185_7 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s185_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_7L4 : PrimeHeightJob (wheelSubrow r565 593 614) b185 s185_7 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s185_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_7L5 : PrimeHeightJob (wheelSubrow r565 614 625) b185 s185_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s185_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_7Paid : PrimeHeightJob r565 b185 s185_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 579 625 b185 s185_7 (wheelSubrow_join r565 565 567 579 b185 s185_7 s185_7L0 (wheelSubrow_join r565 567 571 579 b185 s185_7 s185_7L1 s185_7L2)) (wheelSubrow_join r565 579 593 625 b185 s185_7 s185_7L3 (wheelSubrow_join r565 593 614 625 b185 s185_7 s185_7L4 s185_7L5)))
private theorem s185_8L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_8 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_8L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_8 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_8L2 : PrimeHeightJob (wheelSubrow r565 571 579) b185 s185_8 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_8L3 : PrimeHeightJob (wheelSubrow r565 579 594) b185 s185_8 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s185_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_8L4 : PrimeHeightJob (wheelSubrow r565 594 616) b185 s185_8 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s185_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_8L5 : PrimeHeightJob (wheelSubrow r565 616 625) b185 s185_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s185_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_8Paid : PrimeHeightJob r565 b185 s185_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 579 625 b185 s185_8 (wheelSubrow_join r565 565 567 579 b185 s185_8 s185_8L0 (wheelSubrow_join r565 567 571 579 b185 s185_8 s185_8L1 s185_8L2)) (wheelSubrow_join r565 579 594 625 b185 s185_8 s185_8L3 (wheelSubrow_join r565 594 616 625 b185 s185_8 s185_8L4 s185_8L5)))
private theorem s185_9L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_9 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_9L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_9 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_9L2 : PrimeHeightJob (wheelSubrow r565 571 580) b185 s185_9 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_9L3 : PrimeHeightJob (wheelSubrow r565 580 597) b185 s185_9 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s185_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_9L4 : PrimeHeightJob (wheelSubrow r565 597 621) b185 s185_9 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s185_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_9L5 : PrimeHeightJob (wheelSubrow r565 621 625) b185 s185_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s185_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_9Paid : PrimeHeightJob r565 b185 s185_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 580 625 b185 s185_9 (wheelSubrow_join r565 565 567 580 b185 s185_9 s185_9L0 (wheelSubrow_join r565 567 571 580 b185 s185_9 s185_9L1 s185_9L2)) (wheelSubrow_join r565 580 597 625 b185 s185_9 s185_9L3 (wheelSubrow_join r565 597 621 625 b185 s185_9 s185_9L4 s185_9L5)))
private theorem s185_10L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_10 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_10L1 : PrimeHeightJob (wheelSubrow r565 567 571) b185 s185_10 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_10L2 : PrimeHeightJob (wheelSubrow r565 571 580) b185 s185_10 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s185_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_10L3 : PrimeHeightJob (wheelSubrow r565 580 597) b185 s185_10 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s185_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_10L4 : PrimeHeightJob (wheelSubrow r565 597 623) b185 s185_10 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s185_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_10L5 : PrimeHeightJob (wheelSubrow r565 623 625) b185 s185_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s185_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s185_10Paid : PrimeHeightJob r565 b185 s185_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 580 625 b185 s185_10 (wheelSubrow_join r565 565 567 580 b185 s185_10 s185_10L0 (wheelSubrow_join r565 567 571 580 b185 s185_10 s185_10L1 s185_10L2)) (wheelSubrow_join r565 580 597 625 b185 s185_10 s185_10L3 (wheelSubrow_join r565 597 623 625 b185 s185_10 s185_10L4 s185_10L5)))
private theorem s185_11L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_11 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_11L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_11 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_11L2 : PrimeHeightJob (wheelSubrow r565 572 583) b185 s185_11 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_11L3 : PrimeHeightJob (wheelSubrow r565 583 603) b185 s185_11 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s185_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_11L4 : PrimeHeightJob (wheelSubrow r565 603 625) b185 s185_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s185_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_11Paid : PrimeHeightJob r565 b185 s185_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_11 (wheelSubrow_join r565 565 567 572 b185 s185_11 s185_11L0 s185_11L1) (wheelSubrow_join r565 572 583 625 b185 s185_11 s185_11L2 (wheelSubrow_join r565 583 603 625 b185 s185_11 s185_11L3 s185_11L4)))
private theorem s185_12L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_12 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_12L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_12 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_12L2 : PrimeHeightJob (wheelSubrow r565 572 583) b185 s185_12 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_12L3 : PrimeHeightJob (wheelSubrow r565 583 604) b185 s185_12 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s185_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_12L4 : PrimeHeightJob (wheelSubrow r565 604 625) b185 s185_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s185_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_12Paid : PrimeHeightJob r565 b185 s185_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_12 (wheelSubrow_join r565 565 567 572 b185 s185_12 s185_12L0 s185_12L1) (wheelSubrow_join r565 572 583 625 b185 s185_12 s185_12L2 (wheelSubrow_join r565 583 604 625 b185 s185_12 s185_12L3 s185_12L4)))
private theorem s185_13L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_13 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_13L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_13 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_13L2 : PrimeHeightJob (wheelSubrow r565 572 583) b185 s185_13 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_13L3 : PrimeHeightJob (wheelSubrow r565 583 605) b185 s185_13 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s185_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_13L4 : PrimeHeightJob (wheelSubrow r565 605 625) b185 s185_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s185_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_13Paid : PrimeHeightJob r565 b185 s185_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_13 (wheelSubrow_join r565 565 567 572 b185 s185_13 s185_13L0 s185_13L1) (wheelSubrow_join r565 572 583 625 b185 s185_13 s185_13L2 (wheelSubrow_join r565 583 605 625 b185 s185_13 s185_13L3 s185_13L4)))
private theorem s185_14L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_14 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_14L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_14 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_14L2 : PrimeHeightJob (wheelSubrow r565 572 584) b185 s185_14 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_14L3 : PrimeHeightJob (wheelSubrow r565 584 608) b185 s185_14 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s185_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_14L4 : PrimeHeightJob (wheelSubrow r565 608 625) b185 s185_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s185_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_14Paid : PrimeHeightJob r565 b185 s185_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_14 (wheelSubrow_join r565 565 567 572 b185 s185_14 s185_14L0 s185_14L1) (wheelSubrow_join r565 572 584 625 b185 s185_14 s185_14L2 (wheelSubrow_join r565 584 608 625 b185 s185_14 s185_14L3 s185_14L4)))
private theorem s185_15L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_15 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_15L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_15 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_15L2 : PrimeHeightJob (wheelSubrow r565 572 584) b185 s185_15 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_15L3 : PrimeHeightJob (wheelSubrow r565 584 609) b185 s185_15 :=
  wheelSquare_price _ _ _ 609 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s185_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 609 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_15L4 : PrimeHeightJob (wheelSubrow r565 609 625) b185 s185_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (609*(1/2-r565.tau*s185_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 609 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_15Paid : PrimeHeightJob r565 b185 s185_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_15 (wheelSubrow_join r565 565 567 572 b185 s185_15 s185_15L0 s185_15L1) (wheelSubrow_join r565 572 584 625 b185 s185_15 s185_15L2 (wheelSubrow_join r565 584 609 625 b185 s185_15 s185_15L3 s185_15L4)))
private theorem s185_16L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_16 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_16L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_16 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_16L2 : PrimeHeightJob (wheelSubrow r565 572 585) b185 s185_16 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_16L3 : PrimeHeightJob (wheelSubrow r565 585 612) b185 s185_16 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s185_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_16L4 : PrimeHeightJob (wheelSubrow r565 612 625) b185 s185_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s185_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_16Paid : PrimeHeightJob r565 b185 s185_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_16 (wheelSubrow_join r565 565 567 572 b185 s185_16 s185_16L0 s185_16L1) (wheelSubrow_join r565 572 585 625 b185 s185_16 s185_16L2 (wheelSubrow_join r565 585 612 625 b185 s185_16 s185_16L3 s185_16L4)))
private theorem s185_17L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_17 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_17L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_17 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_17L2 : PrimeHeightJob (wheelSubrow r565 572 585) b185 s185_17 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_17L3 : PrimeHeightJob (wheelSubrow r565 585 613) b185 s185_17 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s185_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_17L4 : PrimeHeightJob (wheelSubrow r565 613 625) b185 s185_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s185_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_17Paid : PrimeHeightJob r565 b185 s185_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_17 (wheelSubrow_join r565 565 567 572 b185 s185_17 s185_17L0 s185_17L1) (wheelSubrow_join r565 572 585 625 b185 s185_17 s185_17L2 (wheelSubrow_join r565 585 613 625 b185 s185_17 s185_17L3 s185_17L4)))
private theorem s185_18L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_18 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_18L1 : PrimeHeightJob (wheelSubrow r565 567 572) b185 s185_18 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_18L2 : PrimeHeightJob (wheelSubrow r565 572 585) b185 s185_18 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s185_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_18L3 : PrimeHeightJob (wheelSubrow r565 585 615) b185 s185_18 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s185_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_18L4 : PrimeHeightJob (wheelSubrow r565 615 625) b185 s185_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s185_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_18Paid : PrimeHeightJob r565 b185 s185_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 572 625 b185 s185_18 (wheelSubrow_join r565 565 567 572 b185 s185_18 s185_18L0 s185_18L1) (wheelSubrow_join r565 572 585 625 b185 s185_18 s185_18L2 (wheelSubrow_join r565 585 615 625 b185 s185_18 s185_18L3 s185_18L4)))
private theorem s185_19L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_19 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_19L1 : PrimeHeightJob (wheelSubrow r565 567 573) b185 s185_19 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_19L2 : PrimeHeightJob (wheelSubrow r565 573 588) b185 s185_19 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s185_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_19L3 : PrimeHeightJob (wheelSubrow r565 588 622) b185 s185_19 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s185_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_19L4 : PrimeHeightJob (wheelSubrow r565 622 625) b185 s185_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s185_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_19Paid : PrimeHeightJob r565 b185 s185_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b185 s185_19 (wheelSubrow_join r565 565 567 573 b185 s185_19 s185_19L0 s185_19L1) (wheelSubrow_join r565 573 588 625 b185 s185_19 s185_19L2 (wheelSubrow_join r565 588 622 625 b185 s185_19 s185_19L3 s185_19L4)))
private theorem s185_20L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_20 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_20L1 : PrimeHeightJob (wheelSubrow r565 567 573) b185 s185_20 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_20L2 : PrimeHeightJob (wheelSubrow r565 573 589) b185 s185_20 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s185_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_20L3 : PrimeHeightJob (wheelSubrow r565 589 625) b185 s185_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s185_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_20Paid : PrimeHeightJob r565 b185 s185_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b185 s185_20 (wheelSubrow_join r565 565 567 573 b185 s185_20 s185_20L0 s185_20L1) (wheelSubrow_join r565 573 589 625 b185 s185_20 s185_20L2 s185_20L3))
private theorem s185_21L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_21 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_21L1 : PrimeHeightJob (wheelSubrow r565 567 573) b185 s185_21 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_21L2 : PrimeHeightJob (wheelSubrow r565 573 589) b185 s185_21 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s185_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_21L3 : PrimeHeightJob (wheelSubrow r565 589 625) b185 s185_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s185_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_21Paid : PrimeHeightJob r565 b185 s185_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b185 s185_21 (wheelSubrow_join r565 565 567 573 b185 s185_21 s185_21L0 s185_21L1) (wheelSubrow_join r565 573 589 625 b185 s185_21 s185_21L2 s185_21L3))
private theorem s185_22L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_22 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_22L1 : PrimeHeightJob (wheelSubrow r565 567 573) b185 s185_22 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_22L2 : PrimeHeightJob (wheelSubrow r565 573 589) b185 s185_22 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s185_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_22L3 : PrimeHeightJob (wheelSubrow r565 589 625) b185 s185_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s185_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_22Paid : PrimeHeightJob r565 b185 s185_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b185 s185_22 (wheelSubrow_join r565 565 567 573 b185 s185_22 s185_22L0 s185_22L1) (wheelSubrow_join r565 573 589 625 b185 s185_22 s185_22L2 s185_22L3))
private theorem s185_23L0 : PrimeHeightJob (wheelSubrow r565 565 567) b185 s185_23 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s185_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_23L1 : PrimeHeightJob (wheelSubrow r565 567 573) b185 s185_23 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s185_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_23L2 : PrimeHeightJob (wheelSubrow r565 573 589) b185 s185_23 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s185_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_23L3 : PrimeHeightJob (wheelSubrow r565 589 625) b185 s185_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s185_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s185_23Paid : PrimeHeightJob r565 b185 s185_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b185 s185_23 (wheelSubrow_join r565 565 567 573 b185 s185_23 s185_23L0 s185_23L1) (wheelSubrow_join r565 573 589 625 b185 s185_23 s185_23L2 s185_23L3))
theorem complete185 : (∀ e∈b185.block.steps, PrimeHeightJob r565 b185 e) ∧ OscillationJob r565 b185 := by
  constructor
  · intro e he
    change e∈[s185_0,s185_1,s185_2,s185_3,s185_4,s185_5,s185_6,s185_7,s185_8,s185_9,s185_10,s185_11,s185_12,s185_13,s185_14,s185_15,s185_16,s185_17,s185_18,s185_19,s185_20,s185_21,s185_22,s185_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s185_0Paid
    · exact s185_1Paid
    · exact s185_2Paid
    · exact s185_3Paid
    · exact s185_4Paid
    · exact s185_5Paid
    · exact s185_6Paid
    · exact s185_7Paid
    · exact s185_8Paid
    · exact s185_9Paid
    · exact s185_10Paid
    · exact s185_11Paid
    · exact s185_12Paid
    · exact s185_13Paid
    · exact s185_14Paid
    · exact s185_15Paid
    · exact s185_16Paid
    · exact s185_17Paid
    · exact s185_18Paid
    · exact s185_19Paid
    · exact s185_20Paid
    · exact s185_21Paid
    · exact s185_22Paid
    · exact s185_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b185.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete185
private theorem s186_0L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_0 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_0L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_0 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_0L2 : PrimeHeightJob (wheelSubrow r565 573 590) b186 s186_0 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_0L3 : PrimeHeightJob (wheelSubrow r565 590 625) b186 s186_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s186_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_0Paid : PrimeHeightJob r565 b186 s186_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_0 (wheelSubrow_join r565 565 567 573 b186 s186_0 s186_0L0 s186_0L1) (wheelSubrow_join r565 573 590 625 b186 s186_0 s186_0L2 s186_0L3))
private theorem s186_1L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_1 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_1L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_1 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_1L2 : PrimeHeightJob (wheelSubrow r565 573 590) b186 s186_1 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_1L3 : PrimeHeightJob (wheelSubrow r565 590 625) b186 s186_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s186_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_1Paid : PrimeHeightJob r565 b186 s186_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_1 (wheelSubrow_join r565 565 567 573 b186 s186_1 s186_1L0 s186_1L1) (wheelSubrow_join r565 573 590 625 b186 s186_1 s186_1L2 s186_1L3))
private theorem s186_2L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_2 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_2L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_2 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_2L2 : PrimeHeightJob (wheelSubrow r565 573 590) b186 s186_2 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_2L3 : PrimeHeightJob (wheelSubrow r565 590 625) b186 s186_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s186_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_2Paid : PrimeHeightJob r565 b186 s186_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_2 (wheelSubrow_join r565 565 567 573 b186 s186_2 s186_2L0 s186_2L1) (wheelSubrow_join r565 573 590 625 b186 s186_2 s186_2L2 s186_2L3))
private theorem s186_3L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_3 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_3L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_3 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_3L2 : PrimeHeightJob (wheelSubrow r565 573 591) b186 s186_3 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_3L3 : PrimeHeightJob (wheelSubrow r565 591 625) b186 s186_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s186_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_3Paid : PrimeHeightJob r565 b186 s186_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_3 (wheelSubrow_join r565 565 567 573 b186 s186_3 s186_3L0 s186_3L1) (wheelSubrow_join r565 573 591 625 b186 s186_3 s186_3L2 s186_3L3))
private theorem s186_4L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_4 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_4L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_4 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_4L2 : PrimeHeightJob (wheelSubrow r565 573 591) b186 s186_4 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_4L3 : PrimeHeightJob (wheelSubrow r565 591 625) b186 s186_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s186_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_4Paid : PrimeHeightJob r565 b186 s186_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_4 (wheelSubrow_join r565 565 567 573 b186 s186_4 s186_4L0 s186_4L1) (wheelSubrow_join r565 573 591 625 b186 s186_4 s186_4L2 s186_4L3))
private theorem s186_5L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_5 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_5L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_5 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_5L2 : PrimeHeightJob (wheelSubrow r565 573 592) b186 s186_5 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_5L3 : PrimeHeightJob (wheelSubrow r565 592 625) b186 s186_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s186_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_5Paid : PrimeHeightJob r565 b186 s186_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_5 (wheelSubrow_join r565 565 567 573 b186 s186_5 s186_5L0 s186_5L1) (wheelSubrow_join r565 573 592 625 b186 s186_5 s186_5L2 s186_5L3))
private theorem s186_6L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_6 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_6L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_6 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_6L2 : PrimeHeightJob (wheelSubrow r565 573 592) b186 s186_6 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_6L3 : PrimeHeightJob (wheelSubrow r565 592 625) b186 s186_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s186_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_6Paid : PrimeHeightJob r565 b186 s186_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_6 (wheelSubrow_join r565 565 567 573 b186 s186_6 s186_6L0 s186_6L1) (wheelSubrow_join r565 573 592 625 b186 s186_6 s186_6L2 s186_6L3))
private theorem s186_7L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_7 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_7L1 : PrimeHeightJob (wheelSubrow r565 567 574) b186 s186_7 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_7L2 : PrimeHeightJob (wheelSubrow r565 574 596) b186 s186_7 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_7L3 : PrimeHeightJob (wheelSubrow r565 596 625) b186 s186_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s186_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_7Paid : PrimeHeightJob r565 b186 s186_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_7 (wheelSubrow_join r565 565 567 574 b186 s186_7 s186_7L0 s186_7L1) (wheelSubrow_join r565 574 596 625 b186 s186_7 s186_7L2 s186_7L3))
private theorem s186_8L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_8 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_8L1 : PrimeHeightJob (wheelSubrow r565 567 574) b186 s186_8 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_8L2 : PrimeHeightJob (wheelSubrow r565 574 596) b186 s186_8 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_8L3 : PrimeHeightJob (wheelSubrow r565 596 625) b186 s186_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s186_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_8Paid : PrimeHeightJob r565 b186 s186_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_8 (wheelSubrow_join r565 565 567 574 b186 s186_8 s186_8L0 s186_8L1) (wheelSubrow_join r565 574 596 625 b186 s186_8 s186_8L2 s186_8L3))
private theorem s186_9L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_9 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_9L1 : PrimeHeightJob (wheelSubrow r565 567 574) b186 s186_9 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_9L2 : PrimeHeightJob (wheelSubrow r565 574 597) b186 s186_9 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_9L3 : PrimeHeightJob (wheelSubrow r565 597 625) b186 s186_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s186_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_9Paid : PrimeHeightJob r565 b186 s186_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_9 (wheelSubrow_join r565 565 567 574 b186 s186_9 s186_9L0 s186_9L1) (wheelSubrow_join r565 574 597 625 b186 s186_9 s186_9L2 s186_9L3))
private theorem s186_10L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_10 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_10L1 : PrimeHeightJob (wheelSubrow r565 567 574) b186 s186_10 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_10L2 : PrimeHeightJob (wheelSubrow r565 574 598) b186 s186_10 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_10L3 : PrimeHeightJob (wheelSubrow r565 598 625) b186 s186_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s186_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_10Paid : PrimeHeightJob r565 b186 s186_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_10 (wheelSubrow_join r565 565 567 574 b186 s186_10 s186_10L0 s186_10L1) (wheelSubrow_join r565 574 598 625 b186 s186_10 s186_10L2 s186_10L3))
private theorem s186_11L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_11 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_11L1 : PrimeHeightJob (wheelSubrow r565 567 574) b186 s186_11 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_11L2 : PrimeHeightJob (wheelSubrow r565 574 599) b186 s186_11 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_11L3 : PrimeHeightJob (wheelSubrow r565 599 625) b186 s186_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s186_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_11Paid : PrimeHeightJob r565 b186 s186_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_11 (wheelSubrow_join r565 565 567 574 b186 s186_11 s186_11L0 s186_11L1) (wheelSubrow_join r565 574 599 625 b186 s186_11 s186_11L2 s186_11L3))
private theorem s186_12L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_12 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_12L1 : PrimeHeightJob (wheelSubrow r565 567 574) b186 s186_12 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_12L2 : PrimeHeightJob (wheelSubrow r565 574 599) b186 s186_12 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_12L3 : PrimeHeightJob (wheelSubrow r565 599 625) b186 s186_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s186_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_12Paid : PrimeHeightJob r565 b186 s186_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_12 (wheelSubrow_join r565 565 567 574 b186 s186_12 s186_12L0 s186_12L1) (wheelSubrow_join r565 574 599 625 b186 s186_12 s186_12L2 s186_12L3))
private theorem s186_13L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_13 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_13L1 : PrimeHeightJob (wheelSubrow r565 567 575) b186 s186_13 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_13L2 : PrimeHeightJob (wheelSubrow r565 575 603) b186 s186_13 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s186_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_13L3 : PrimeHeightJob (wheelSubrow r565 603 625) b186 s186_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s186_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_13Paid : PrimeHeightJob r565 b186 s186_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 575 625 b186 s186_13 (wheelSubrow_join r565 565 567 575 b186 s186_13 s186_13L0 s186_13L1) (wheelSubrow_join r565 575 603 625 b186 s186_13 s186_13L2 s186_13L3))
private theorem s186_14L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_14 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_14L1 : PrimeHeightJob (wheelSubrow r565 567 575) b186 s186_14 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_14L2 : PrimeHeightJob (wheelSubrow r565 575 604) b186 s186_14 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s186_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_14L3 : PrimeHeightJob (wheelSubrow r565 604 625) b186 s186_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s186_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_14Paid : PrimeHeightJob r565 b186 s186_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 575 625 b186 s186_14 (wheelSubrow_join r565 565 567 575 b186 s186_14 s186_14L0 s186_14L1) (wheelSubrow_join r565 575 604 625 b186 s186_14 s186_14L2 s186_14L3))
private theorem s186_15L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_15 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_15L1 : PrimeHeightJob (wheelSubrow r565 567 575) b186 s186_15 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_15L2 : PrimeHeightJob (wheelSubrow r565 575 605) b186 s186_15 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s186_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_15L3 : PrimeHeightJob (wheelSubrow r565 605 625) b186 s186_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s186_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_15Paid : PrimeHeightJob r565 b186 s186_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 575 625 b186 s186_15 (wheelSubrow_join r565 565 567 575 b186 s186_15 s186_15L0 s186_15L1) (wheelSubrow_join r565 575 605 625 b186 s186_15 s186_15L2 s186_15L3))
private theorem s186_16L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_16 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_16L1 : PrimeHeightJob (wheelSubrow r565 567 575) b186 s186_16 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_16L2 : PrimeHeightJob (wheelSubrow r565 575 606) b186 s186_16 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s186_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_16L3 : PrimeHeightJob (wheelSubrow r565 606 625) b186 s186_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s186_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_16Paid : PrimeHeightJob r565 b186 s186_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 575 625 b186 s186_16 (wheelSubrow_join r565 565 567 575 b186 s186_16 s186_16L0 s186_16L1) (wheelSubrow_join r565 575 606 625 b186 s186_16 s186_16L2 s186_16L3))
private theorem s186_17L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_17 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_17L1 : PrimeHeightJob (wheelSubrow r565 567 575) b186 s186_17 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_17L2 : PrimeHeightJob (wheelSubrow r565 575 607) b186 s186_17 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s186_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_17L3 : PrimeHeightJob (wheelSubrow r565 607 625) b186 s186_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s186_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_17Paid : PrimeHeightJob r565 b186 s186_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 575 625 b186 s186_17 (wheelSubrow_join r565 565 567 575 b186 s186_17 s186_17L0 s186_17L1) (wheelSubrow_join r565 575 607 625 b186 s186_17 s186_17L2 s186_17L3))
private theorem s186_18L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_18 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_18L1 : PrimeHeightJob (wheelSubrow r565 567 575) b186 s186_18 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_18L2 : PrimeHeightJob (wheelSubrow r565 575 607) b186 s186_18 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s186_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_18L3 : PrimeHeightJob (wheelSubrow r565 607 625) b186 s186_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s186_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_18Paid : PrimeHeightJob r565 b186 s186_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 575 625 b186 s186_18 (wheelSubrow_join r565 565 567 575 b186 s186_18 s186_18L0 s186_18L1) (wheelSubrow_join r565 575 607 625 b186 s186_18 s186_18L2 s186_18L3))
private theorem s186_19L0 : PrimeHeightJob (wheelSubrow r565 565 567) b186 s186_19 :=
  wheelSquare_price _ _ _ 567 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 567 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s186_19L1 : PrimeHeightJob (wheelSubrow r565 567 573) b186 s186_19 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (567*(1/2-r565.tau*s186_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 567 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_19L2 : PrimeHeightJob (wheelSubrow r565 573 598) b186 s186_19 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_19L3 : PrimeHeightJob (wheelSubrow r565 598 625) b186 s186_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s186_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_19Paid : PrimeHeightJob r565 b186 s186_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_19 (wheelSubrow_join r565 565 567 573 b186 s186_19 s186_19L0 s186_19L1) (wheelSubrow_join r565 573 598 625 b186 s186_19 s186_19L2 s186_19L3))
private theorem s186_20L0 : PrimeHeightJob (wheelSubrow r565 565 568) b186 s186_20 :=
  wheelSquare_price _ _ _ 568 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 568 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s186_20L1 : PrimeHeightJob (wheelSubrow r565 568 573) b186 s186_20 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (568*(1/2-r565.tau*s186_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 568 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_20L2 : PrimeHeightJob (wheelSubrow r565 573 594) b186 s186_20 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s186_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_20L3 : PrimeHeightJob (wheelSubrow r565 594 625) b186 s186_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s186_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_20Paid : PrimeHeightJob r565 b186 s186_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b186 s186_20 (wheelSubrow_join r565 565 568 573 b186 s186_20 s186_20L0 s186_20L1) (wheelSubrow_join r565 573 594 625 b186 s186_20 s186_20L2 s186_20L3))
private theorem s186_21L0 : PrimeHeightJob (wheelSubrow r565 565 569) b186 s186_21 :=
  wheelSquare_price _ _ _ 569 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 569 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s186_21L1 : PrimeHeightJob (wheelSubrow r565 569 574) b186 s186_21 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (569*(1/2-r565.tau*s186_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 569 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_21L2 : PrimeHeightJob (wheelSubrow r565 574 594) b186 s186_21 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_21L3 : PrimeHeightJob (wheelSubrow r565 594 625) b186 s186_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s186_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_21Paid : PrimeHeightJob r565 b186 s186_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_21 (wheelSubrow_join r565 565 569 574 b186 s186_21 s186_21L0 s186_21L1) (wheelSubrow_join r565 574 594 625 b186 s186_21 s186_21L2 s186_21L3))
private theorem s186_22L0 : PrimeHeightJob (wheelSubrow r565 565 571) b186 s186_22 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s186_22L1 : PrimeHeightJob (wheelSubrow r565 571 579) b186 s186_22 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s186_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_22L2 : PrimeHeightJob (wheelSubrow r565 579 612) b186 s186_22 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s186_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_22L3 : PrimeHeightJob (wheelSubrow r565 612 625) b186 s186_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s186_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_22Paid : PrimeHeightJob r565 b186 s186_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 579 625 b186 s186_22 (wheelSubrow_join r565 565 571 579 b186 s186_22 s186_22L0 s186_22L1) (wheelSubrow_join r565 579 612 625 b186 s186_22 s186_22L2 s186_22L3))
private theorem s186_23L0 : PrimeHeightJob (wheelSubrow r565 565 571) b186 s186_23 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s186_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s186_23L1 : PrimeHeightJob (wheelSubrow r565 571 574) b186 s186_23 :=
  wheelSquare_price _ _ _ 574 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s186_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 574 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_23L2 : PrimeHeightJob (wheelSubrow r565 574 587) b186 s186_23 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (574*(1/2-r565.tau*s186_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 574 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_23L3 : PrimeHeightJob (wheelSubrow r565 587 625) b186 s186_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s186_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s186_23Paid : PrimeHeightJob r565 b186 s186_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 574 625 b186 s186_23 (wheelSubrow_join r565 565 571 574 b186 s186_23 s186_23L0 s186_23L1) (wheelSubrow_join r565 574 587 625 b186 s186_23 s186_23L2 s186_23L3))
theorem complete186 : (∀ e∈b186.block.steps, PrimeHeightJob r565 b186 e) ∧ OscillationJob r565 b186 := by
  constructor
  · intro e he
    change e∈[s186_0,s186_1,s186_2,s186_3,s186_4,s186_5,s186_6,s186_7,s186_8,s186_9,s186_10,s186_11,s186_12,s186_13,s186_14,s186_15,s186_16,s186_17,s186_18,s186_19,s186_20,s186_21,s186_22,s186_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s186_0Paid
    · exact s186_1Paid
    · exact s186_2Paid
    · exact s186_3Paid
    · exact s186_4Paid
    · exact s186_5Paid
    · exact s186_6Paid
    · exact s186_7Paid
    · exact s186_8Paid
    · exact s186_9Paid
    · exact s186_10Paid
    · exact s186_11Paid
    · exact s186_12Paid
    · exact s186_13Paid
    · exact s186_14Paid
    · exact s186_15Paid
    · exact s186_16Paid
    · exact s186_17Paid
    · exact s186_18Paid
    · exact s186_19Paid
    · exact s186_20Paid
    · exact s186_21Paid
    · exact s186_22Paid
    · exact s186_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b186.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete186
private theorem s187_0L0 : PrimeHeightJob (wheelSubrow r565 565 571) b187 s187_0 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_0L1 : PrimeHeightJob (wheelSubrow r565 571 573) b187 s187_0 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s187_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_0L2 : PrimeHeightJob (wheelSubrow r565 573 582) b187 s187_0 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s187_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_0L3 : PrimeHeightJob (wheelSubrow r565 582 618) b187 s187_0 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s187_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_0L4 : PrimeHeightJob (wheelSubrow r565 618 625) b187 s187_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s187_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_0Paid : PrimeHeightJob r565 b187 s187_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b187 s187_0 (wheelSubrow_join r565 565 571 573 b187 s187_0 s187_0L0 s187_0L1) (wheelSubrow_join r565 573 582 625 b187 s187_0 s187_0L2 (wheelSubrow_join r565 582 618 625 b187 s187_0 s187_0L3 s187_0L4)))
private theorem s187_1L0 : PrimeHeightJob (wheelSubrow r565 565 571) b187 s187_1 :=
  wheelSquare_price _ _ _ 571 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 571 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_1L1 : PrimeHeightJob (wheelSubrow r565 571 573) b187 s187_1 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (571*(1/2-r565.tau*s187_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 571 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_1L2 : PrimeHeightJob (wheelSubrow r565 573 581) b187 s187_1 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s187_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_1L3 : PrimeHeightJob (wheelSubrow r565 581 614) b187 s187_1 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s187_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_1L4 : PrimeHeightJob (wheelSubrow r565 614 625) b187 s187_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s187_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_1Paid : PrimeHeightJob r565 b187 s187_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 573 625 b187 s187_1 (wheelSubrow_join r565 565 571 573 b187 s187_1 s187_1L0 s187_1L1) (wheelSubrow_join r565 573 581 625 b187 s187_1 s187_1L2 (wheelSubrow_join r565 581 614 625 b187 s187_1 s187_1L3 s187_1L4)))
private theorem s187_2L0 : PrimeHeightJob (wheelSubrow r565 565 572) b187 s187_2 :=
  wheelSquare_price _ _ _ 572 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 572 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_2L1 : PrimeHeightJob (wheelSubrow r565 572 577) b187 s187_2 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (572*(1/2-r565.tau*s187_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 572 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_2L2 : PrimeHeightJob (wheelSubrow r565 577 598) b187 s187_2 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s187_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_2L3 : PrimeHeightJob (wheelSubrow r565 598 625) b187 s187_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s187_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_2Paid : PrimeHeightJob r565 b187 s187_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 577 625 b187 s187_2 (wheelSubrow_join r565 565 572 577 b187 s187_2 s187_2L0 s187_2L1) (wheelSubrow_join r565 577 598 625 b187 s187_2 s187_2L2 s187_2L3))
private theorem s187_3L0 : PrimeHeightJob (wheelSubrow r565 565 573) b187 s187_3 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_3L1 : PrimeHeightJob (wheelSubrow r565 573 581) b187 s187_3 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s187_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_3L2 : PrimeHeightJob (wheelSubrow r565 581 614) b187 s187_3 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s187_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_3L3 : PrimeHeightJob (wheelSubrow r565 614 625) b187 s187_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s187_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_3Paid : PrimeHeightJob r565 b187 s187_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 581 625 b187 s187_3 (wheelSubrow_join r565 565 573 581 b187 s187_3 s187_3L0 s187_3L1) (wheelSubrow_join r565 581 614 625 b187 s187_3 s187_3L2 s187_3L3))
private theorem s187_4L0 : PrimeHeightJob (wheelSubrow r565 565 573) b187 s187_4 :=
  wheelSquare_price _ _ _ 573 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 573 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_4L1 : PrimeHeightJob (wheelSubrow r565 573 575) b187 s187_4 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (573*(1/2-r565.tau*s187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 573 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_4L2 : PrimeHeightJob (wheelSubrow r565 575 584) b187 s187_4 :=
  wheelSquare_price _ _ _ 584 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 584 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_4L3 : PrimeHeightJob (wheelSubrow r565 584 620) b187 s187_4 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (584*(1/2-r565.tau*s187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 584 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_4L4 : PrimeHeightJob (wheelSubrow r565 620 625) b187 s187_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_4Paid : PrimeHeightJob r565 b187 s187_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 575 625 b187 s187_4 (wheelSubrow_join r565 565 573 575 b187 s187_4 s187_4L0 s187_4L1) (wheelSubrow_join r565 575 584 625 b187 s187_4 s187_4L2 (wheelSubrow_join r565 584 620 625 b187 s187_4 s187_4L3 s187_4L4)))
private theorem s187_5L0 : PrimeHeightJob (wheelSubrow r565 565 575) b187 s187_5 :=
  wheelSquare_price _ _ _ 575 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 575 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_5L1 : PrimeHeightJob (wheelSubrow r565 575 580) b187 s187_5 :=
  wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (575*(1/2-r565.tau*s187_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 575 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_5L2 : PrimeHeightJob (wheelSubrow r565 580 601) b187 s187_5 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s187_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_5L3 : PrimeHeightJob (wheelSubrow r565 601 625) b187 s187_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s187_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_5Paid : PrimeHeightJob r565 b187 s187_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 580 625 b187 s187_5 (wheelSubrow_join r565 565 575 580 b187 s187_5 s187_5L0 s187_5L1) (wheelSubrow_join r565 580 601 625 b187 s187_5 s187_5L2 s187_5L3))
private theorem s187_6L0 : PrimeHeightJob (wheelSubrow r565 565 577) b187 s187_6 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_6L1 : PrimeHeightJob (wheelSubrow r565 577 585) b187 s187_6 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s187_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_6L2 : PrimeHeightJob (wheelSubrow r565 585 617) b187 s187_6 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s187_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_6L3 : PrimeHeightJob (wheelSubrow r565 617 625) b187 s187_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s187_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_6Paid : PrimeHeightJob r565 b187 s187_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 585 625 b187 s187_6 (wheelSubrow_join r565 565 577 585 b187 s187_6 s187_6L0 s187_6L1) (wheelSubrow_join r565 585 617 625 b187 s187_6 s187_6L2 s187_6L3))
private theorem s187_7L0 : PrimeHeightJob (wheelSubrow r565 565 577) b187 s187_7 :=
  wheelSquare_price _ _ _ 577 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 577 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_7L1 : PrimeHeightJob (wheelSubrow r565 577 579) b187 s187_7 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (577*(1/2-r565.tau*s187_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 577 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_7L2 : PrimeHeightJob (wheelSubrow r565 579 587) b187 s187_7 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s187_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_7L3 : PrimeHeightJob (wheelSubrow r565 587 620) b187 s187_7 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s187_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_7L4 : PrimeHeightJob (wheelSubrow r565 620 625) b187 s187_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s187_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_7Paid : PrimeHeightJob r565 b187 s187_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 579 625 b187 s187_7 (wheelSubrow_join r565 565 577 579 b187 s187_7 s187_7L0 s187_7L1) (wheelSubrow_join r565 579 587 625 b187 s187_7 s187_7L2 (wheelSubrow_join r565 587 620 625 b187 s187_7 s187_7L3 s187_7L4)))
private theorem s187_8L0 : PrimeHeightJob (wheelSubrow r565 565 579) b187 s187_8 :=
  wheelSquare_price _ _ _ 579 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 579 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_8L1 : PrimeHeightJob (wheelSubrow r565 579 583) b187 s187_8 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (579*(1/2-r565.tau*s187_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 579 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_8L2 : PrimeHeightJob (wheelSubrow r565 583 600) b187 s187_8 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s187_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_8L3 : PrimeHeightJob (wheelSubrow r565 600 625) b187 s187_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s187_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_8Paid : PrimeHeightJob r565 b187 s187_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 583 625 b187 s187_8 (wheelSubrow_join r565 565 579 583 b187 s187_8 s187_8L0 s187_8L1) (wheelSubrow_join r565 583 600 625 b187 s187_8 s187_8L2 s187_8L3))
private theorem s187_9L0 : PrimeHeightJob (wheelSubrow r565 565 581) b187 s187_9 :=
  wheelSquare_price _ _ _ 581 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 581 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_9L1 : PrimeHeightJob (wheelSubrow r565 581 588) b187 s187_9 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (581*(1/2-r565.tau*s187_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 581 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_9L2 : PrimeHeightJob (wheelSubrow r565 588 617) b187 s187_9 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s187_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_9L3 : PrimeHeightJob (wheelSubrow r565 617 625) b187 s187_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s187_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_9Paid : PrimeHeightJob r565 b187 s187_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 588 625 b187 s187_9 (wheelSubrow_join r565 565 581 588 b187 s187_9 s187_9L0 s187_9L1) (wheelSubrow_join r565 588 617 625 b187 s187_9 s187_9L2 s187_9L3))
private theorem s187_10L0 : PrimeHeightJob (wheelSubrow r565 565 582) b187 s187_10 :=
  wheelSquare_price _ _ _ 582 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 582 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_10L1 : PrimeHeightJob (wheelSubrow r565 582 587) b187 s187_10 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (582*(1/2-r565.tau*s187_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 582 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_10L2 : PrimeHeightJob (wheelSubrow r565 587 608) b187 s187_10 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s187_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_10L3 : PrimeHeightJob (wheelSubrow r565 608 625) b187 s187_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s187_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_10Paid : PrimeHeightJob r565 b187 s187_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 587 625 b187 s187_10 (wheelSubrow_join r565 565 582 587 b187 s187_10 s187_10L0 s187_10L1) (wheelSubrow_join r565 587 608 625 b187 s187_10 s187_10L2 s187_10L3))
private theorem s187_11L0 : PrimeHeightJob (wheelSubrow r565 565 583) b187 s187_11 :=
  wheelSquare_price _ _ _ 583 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 583 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_11L1 : PrimeHeightJob (wheelSubrow r565 583 586) b187 s187_11 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (583*(1/2-r565.tau*s187_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 583 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_11L2 : PrimeHeightJob (wheelSubrow r565 586 599) b187 s187_11 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s187_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_11L3 : PrimeHeightJob (wheelSubrow r565 599 625) b187 s187_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s187_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_11Paid : PrimeHeightJob r565 b187 s187_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 586 625 b187 s187_11 (wheelSubrow_join r565 565 583 586 b187 s187_11 s187_11L0 s187_11L1) (wheelSubrow_join r565 586 599 625 b187 s187_11 s187_11L2 s187_11L3))
private theorem s187_12L0 : PrimeHeightJob (wheelSubrow r565 565 585) b187 s187_12 :=
  wheelSquare_price _ _ _ 585 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 585 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_12L1 : PrimeHeightJob (wheelSubrow r565 585 591) b187 s187_12 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (585*(1/2-r565.tau*s187_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 585 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_12L2 : PrimeHeightJob (wheelSubrow r565 591 616) b187 s187_12 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s187_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_12L3 : PrimeHeightJob (wheelSubrow r565 616 625) b187 s187_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s187_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_12Paid : PrimeHeightJob r565 b187 s187_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 591 625 b187 s187_12 (wheelSubrow_join r565 565 585 591 b187 s187_12 s187_12L0 s187_12L1) (wheelSubrow_join r565 591 616 625 b187 s187_12 s187_12L2 s187_12L3))
private theorem s187_13L0 : PrimeHeightJob (wheelSubrow r565 565 586) b187 s187_13 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_13L1 : PrimeHeightJob (wheelSubrow r565 586 591) b187 s187_13 :=
  wheelSquare_price _ _ _ 591 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s187_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 591 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_13L2 : PrimeHeightJob (wheelSubrow r565 591 612) b187 s187_13 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (591*(1/2-r565.tau*s187_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 591 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_13L3 : PrimeHeightJob (wheelSubrow r565 612 625) b187 s187_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s187_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_13Paid : PrimeHeightJob r565 b187 s187_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 591 625 b187 s187_13 (wheelSubrow_join r565 565 586 591 b187 s187_13 s187_13L0 s187_13L1) (wheelSubrow_join r565 591 612 625 b187 s187_13 s187_13L2 s187_13L3))
private theorem s187_14L0 : PrimeHeightJob (wheelSubrow r565 565 586) b187 s187_14 :=
  wheelSquare_price _ _ _ 586 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 586 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_14L1 : PrimeHeightJob (wheelSubrow r565 586 587) b187 s187_14 :=
  wheelSquare_price _ _ _ 587 (2*(LegendreP2.Interval.expPoint 32 (586*(1/2-r565.tau*s187_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 586 587 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_14L2 : PrimeHeightJob (wheelSubrow r565 587 589) b187 s187_14 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (587*(1/2-r565.tau*s187_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 587 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_14L3 : PrimeHeightJob (wheelSubrow r565 589 597) b187 s187_14 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s187_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_14L4 : PrimeHeightJob (wheelSubrow r565 597 625) b187 s187_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s187_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_14Paid : PrimeHeightJob r565 b187 s187_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 587 625 b187 s187_14 (wheelSubrow_join r565 565 586 587 b187 s187_14 s187_14L0 s187_14L1) (wheelSubrow_join r565 587 589 625 b187 s187_14 s187_14L2 (wheelSubrow_join r565 589 597 625 b187 s187_14 s187_14L3 s187_14L4)))
private theorem s187_15L0 : PrimeHeightJob (wheelSubrow r565 565 588) b187 s187_15 :=
  wheelSquare_price _ _ _ 588 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 588 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_15L1 : PrimeHeightJob (wheelSubrow r565 588 589) b187 s187_15 :=
  wheelSquare_price _ _ _ 589 (2*(LegendreP2.Interval.expPoint 32 (588*(1/2-r565.tau*s187_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 588 589 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_15L2 : PrimeHeightJob (wheelSubrow r565 589 593) b187 s187_15 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (589*(1/2-r565.tau*s187_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 589 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_15L3 : PrimeHeightJob (wheelSubrow r565 593 610) b187 s187_15 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s187_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_15L4 : PrimeHeightJob (wheelSubrow r565 610 625) b187 s187_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s187_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_15Paid : PrimeHeightJob r565 b187 s187_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 589 625 b187 s187_15 (wheelSubrow_join r565 565 588 589 b187 s187_15 s187_15L0 s187_15L1) (wheelSubrow_join r565 589 593 625 b187 s187_15 s187_15L2 (wheelSubrow_join r565 593 610 625 b187 s187_15 s187_15L3 s187_15L4)))
private theorem s187_16L0 : PrimeHeightJob (wheelSubrow r565 565 590) b187 s187_16 :=
  wheelSquare_price _ _ _ 590 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 590 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_16L1 : PrimeHeightJob (wheelSubrow r565 590 593) b187 s187_16 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (590*(1/2-r565.tau*s187_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 590 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_16L2 : PrimeHeightJob (wheelSubrow r565 593 606) b187 s187_16 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s187_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_16L3 : PrimeHeightJob (wheelSubrow r565 606 625) b187 s187_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s187_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_16Paid : PrimeHeightJob r565 b187 s187_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 593 625 b187 s187_16 (wheelSubrow_join r565 565 590 593 b187 s187_16 s187_16L0 s187_16L1) (wheelSubrow_join r565 593 606 625 b187 s187_16 s187_16L2 s187_16L3))
private theorem s187_17L0 : PrimeHeightJob (wheelSubrow r565 565 592) b187 s187_17 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_17L1 : PrimeHeightJob (wheelSubrow r565 592 597) b187 s187_17 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s187_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_17L2 : PrimeHeightJob (wheelSubrow r565 597 618) b187 s187_17 :=
  wheelSquare_price _ _ _ 618 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s187_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 618 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_17L3 : PrimeHeightJob (wheelSubrow r565 618 625) b187 s187_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (618*(1/2-r565.tau*s187_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 618 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_17Paid : PrimeHeightJob r565 b187 s187_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 597 625 b187 s187_17 (wheelSubrow_join r565 565 592 597 b187 s187_17 s187_17L0 s187_17L1) (wheelSubrow_join r565 597 618 625 b187 s187_17 s187_17L2 s187_17L3))
private theorem s187_18L0 : PrimeHeightJob (wheelSubrow r565 565 592) b187 s187_18 :=
  wheelSquare_price _ _ _ 592 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 592 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_18L1 : PrimeHeightJob (wheelSubrow r565 592 593) b187 s187_18 :=
  wheelSquare_price _ _ _ 593 (2*(LegendreP2.Interval.expPoint 32 (592*(1/2-r565.tau*s187_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 592 593 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_18L2 : PrimeHeightJob (wheelSubrow r565 593 596) b187 s187_18 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (593*(1/2-r565.tau*s187_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 593 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_18L3 : PrimeHeightJob (wheelSubrow r565 596 608) b187 s187_18 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s187_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_18L4 : PrimeHeightJob (wheelSubrow r565 608 625) b187 s187_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s187_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_18Paid : PrimeHeightJob r565 b187 s187_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 593 625 b187 s187_18 (wheelSubrow_join r565 565 592 593 b187 s187_18 s187_18L0 s187_18L1) (wheelSubrow_join r565 593 596 625 b187 s187_18 s187_18L2 (wheelSubrow_join r565 596 608 625 b187 s187_18 s187_18L3 s187_18L4)))
private theorem s187_19L0 : PrimeHeightJob (wheelSubrow r565 565 594) b187 s187_19 :=
  wheelSquare_price _ _ _ 594 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 594 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_19L1 : PrimeHeightJob (wheelSubrow r565 594 596) b187 s187_19 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (594*(1/2-r565.tau*s187_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 594 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_19L2 : PrimeHeightJob (wheelSubrow r565 596 604) b187 s187_19 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s187_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_19L3 : PrimeHeightJob (wheelSubrow r565 604 625) b187 s187_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s187_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_19Paid : PrimeHeightJob r565 b187 s187_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 596 625 b187 s187_19 (wheelSubrow_join r565 565 594 596 b187 s187_19 s187_19L0 s187_19L1) (wheelSubrow_join r565 596 604 625 b187 s187_19 s187_19L2 s187_19L3))
private theorem s187_20L0 : PrimeHeightJob (wheelSubrow r565 565 596) b187 s187_20 :=
  wheelSquare_price _ _ _ 596 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 596 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_20L1 : PrimeHeightJob (wheelSubrow r565 596 600) b187 s187_20 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (596*(1/2-r565.tau*s187_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 596 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_20L2 : PrimeHeightJob (wheelSubrow r565 600 617) b187 s187_20 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s187_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_20L3 : PrimeHeightJob (wheelSubrow r565 617 625) b187 s187_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s187_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_20Paid : PrimeHeightJob r565 b187 s187_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 600 625 b187 s187_20 (wheelSubrow_join r565 565 596 600 b187 s187_20 s187_20L0 s187_20L1) (wheelSubrow_join r565 600 617 625 b187 s187_20 s187_20L2 s187_20L3))
private theorem s187_21L0 : PrimeHeightJob (wheelSubrow r565 565 597) b187 s187_21 :=
  wheelSquare_price _ _ _ 597 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 597 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_21L1 : PrimeHeightJob (wheelSubrow r565 597 599) b187 s187_21 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (597*(1/2-r565.tau*s187_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 597 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_21L2 : PrimeHeightJob (wheelSubrow r565 599 607) b187 s187_21 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s187_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_21L3 : PrimeHeightJob (wheelSubrow r565 607 625) b187 s187_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s187_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_21Paid : PrimeHeightJob r565 b187 s187_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 599 625 b187 s187_21 (wheelSubrow_join r565 565 597 599 b187 s187_21 s187_21L0 s187_21L1) (wheelSubrow_join r565 599 607 625 b187 s187_21 s187_21L2 s187_21L3))
private theorem s187_22L0 : PrimeHeightJob (wheelSubrow r565 565 598) b187 s187_22 :=
  wheelSquare_price _ _ _ 598 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 598 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_22L1 : PrimeHeightJob (wheelSubrow r565 598 599) b187 s187_22 :=
  wheelSquare_price _ _ _ 599 (2*(LegendreP2.Interval.expPoint 32 (598*(1/2-r565.tau*s187_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 598 599 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_22L2 : PrimeHeightJob (wheelSubrow r565 599 602) b187 s187_22 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (599*(1/2-r565.tau*s187_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 599 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_22L3 : PrimeHeightJob (wheelSubrow r565 602 615) b187 s187_22 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s187_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_22L4 : PrimeHeightJob (wheelSubrow r565 615 625) b187 s187_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s187_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_22Paid : PrimeHeightJob r565 b187 s187_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 599 625 b187 s187_22 (wheelSubrow_join r565 565 598 599 b187 s187_22 s187_22L0 s187_22L1) (wheelSubrow_join r565 599 602 625 b187 s187_22 s187_22L2 (wheelSubrow_join r565 602 615 625 b187 s187_22 s187_22L3 s187_22L4)))
private theorem s187_23L0 : PrimeHeightJob (wheelSubrow r565 565 600) b187 s187_23 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_23L1 : PrimeHeightJob (wheelSubrow r565 600 602) b187 s187_23 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s187_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_23L2 : PrimeHeightJob (wheelSubrow r565 602 610) b187 s187_23 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s187_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_23L3 : PrimeHeightJob (wheelSubrow r565 610 625) b187 s187_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s187_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_23Paid : PrimeHeightJob r565 b187 s187_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b187 s187_23 (wheelSubrow_join r565 565 600 602 b187 s187_23 s187_23L0 s187_23L1) (wheelSubrow_join r565 602 610 625 b187 s187_23 s187_23L2 s187_23L3))
private theorem s187_24L0 : PrimeHeightJob (wheelSubrow r565 565 600) b187 s187_24 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_24L1 : PrimeHeightJob (wheelSubrow r565 600 601) b187 s187_24 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s187_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_24L2 : PrimeHeightJob (wheelSubrow r565 601 605) b187 s187_24 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s187_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_24L3 : PrimeHeightJob (wheelSubrow r565 605 621) b187 s187_24 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s187_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_24L4 : PrimeHeightJob (wheelSubrow r565 621 625) b187 s187_24 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s187_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_24Paid : PrimeHeightJob r565 b187 s187_24 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 601 625 b187 s187_24 (wheelSubrow_join r565 565 600 601 b187 s187_24 s187_24L0 s187_24L1) (wheelSubrow_join r565 601 605 625 b187 s187_24 s187_24L2 (wheelSubrow_join r565 605 621 625 b187 s187_24 s187_24L3 s187_24L4)))
private theorem s187_25L0 : PrimeHeightJob (wheelSubrow r565 565 600) b187 s187_25 :=
  wheelSquare_price _ _ _ 600 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 600 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_25L1 : PrimeHeightJob (wheelSubrow r565 600 601) b187 s187_25 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (600*(1/2-r565.tau*s187_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 600 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_25L2 : PrimeHeightJob (wheelSubrow r565 601 603) b187 s187_25 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s187_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_25L3 : PrimeHeightJob (wheelSubrow r565 603 612) b187 s187_25 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s187_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_25L4 : PrimeHeightJob (wheelSubrow r565 612 625) b187 s187_25 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s187_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_25Paid : PrimeHeightJob r565 b187 s187_25 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 601 625 b187 s187_25 (wheelSubrow_join r565 565 600 601 b187 s187_25 s187_25L0 s187_25L1) (wheelSubrow_join r565 601 603 625 b187 s187_25 s187_25L2 (wheelSubrow_join r565 603 612 625 b187 s187_25 s187_25L3 s187_25L4)))
private theorem s187_26L0 : PrimeHeightJob (wheelSubrow r565 565 601) b187 s187_26 :=
  wheelSquare_price _ _ _ 601 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 601 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_26L1 : PrimeHeightJob (wheelSubrow r565 601 603) b187 s187_26 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (601*(1/2-r565.tau*s187_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 601 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_26L2 : PrimeHeightJob (wheelSubrow r565 603 611) b187 s187_26 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s187_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_26L3 : PrimeHeightJob (wheelSubrow r565 611 625) b187 s187_26 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s187_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_26Paid : PrimeHeightJob r565 b187 s187_26 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 603 625 b187 s187_26 (wheelSubrow_join r565 565 601 603 b187 s187_26 s187_26L0 s187_26L1) (wheelSubrow_join r565 603 611 625 b187 s187_26 s187_26L2 s187_26L3))
private theorem s187_27L0 : PrimeHeightJob (wheelSubrow r565 565 602) b187 s187_27 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s187_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s187_27L1 : PrimeHeightJob (wheelSubrow r565 602 607) b187 s187_27 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s187_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_27L2 : PrimeHeightJob (wheelSubrow r565 607 625) b187 s187_27 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s187_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s187_27Paid : PrimeHeightJob r565 b187 s187_27 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 602 625 b187 s187_27 s187_27L0 (wheelSubrow_join r565 602 607 625 b187 s187_27 s187_27L1 s187_27L2))
theorem complete187 : (∀ e∈b187.block.steps, PrimeHeightJob r565 b187 e) ∧ OscillationJob r565 b187 := by
  constructor
  · intro e he
    change e∈[s187_0,s187_1,s187_2,s187_3,s187_4,s187_5,s187_6,s187_7,s187_8,s187_9,s187_10,s187_11,s187_12,s187_13,s187_14,s187_15,s187_16,s187_17,s187_18,s187_19,s187_20,s187_21,s187_22,s187_23,s187_24,s187_25,s187_26,s187_27] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s187_0Paid
    · exact s187_1Paid
    · exact s187_2Paid
    · exact s187_3Paid
    · exact s187_4Paid
    · exact s187_5Paid
    · exact s187_6Paid
    · exact s187_7Paid
    · exact s187_8Paid
    · exact s187_9Paid
    · exact s187_10Paid
    · exact s187_11Paid
    · exact s187_12Paid
    · exact s187_13Paid
    · exact s187_14Paid
    · exact s187_15Paid
    · exact s187_16Paid
    · exact s187_17Paid
    · exact s187_18Paid
    · exact s187_19Paid
    · exact s187_20Paid
    · exact s187_21Paid
    · exact s187_22Paid
    · exact s187_23Paid
    · exact s187_24Paid
    · exact s187_25Paid
    · exact s187_26Paid
    · exact s187_27Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b187.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete187
private theorem s188_0L0 : PrimeHeightJob (wheelSubrow r565 565 602) b188 s188_0 :=
  wheelSquare_price _ _ _ 602 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 602 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_0L1 : PrimeHeightJob (wheelSubrow r565 602 603) b188 s188_0 :=
  wheelSquare_price _ _ _ 603 (2*(LegendreP2.Interval.expPoint 32 (602*(1/2-r565.tau*s188_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 602 603 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_0L2 : PrimeHeightJob (wheelSubrow r565 603 606) b188 s188_0 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (603*(1/2-r565.tau*s188_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 603 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_0L3 : PrimeHeightJob (wheelSubrow r565 606 619) b188 s188_0 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s188_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_0L4 : PrimeHeightJob (wheelSubrow r565 619 625) b188 s188_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s188_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_0Paid : PrimeHeightJob r565 b188 s188_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 603 625 b188 s188_0 (wheelSubrow_join r565 565 602 603 b188 s188_0 s188_0L0 s188_0L1) (wheelSubrow_join r565 603 606 625 b188 s188_0 s188_0L2 (wheelSubrow_join r565 606 619 625 b188 s188_0 s188_0L3 s188_0L4)))
private theorem s188_1L0 : PrimeHeightJob (wheelSubrow r565 565 604) b188 s188_1 :=
  wheelSquare_price _ _ _ 604 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 604 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_1L1 : PrimeHeightJob (wheelSubrow r565 604 607) b188 s188_1 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (604*(1/2-r565.tau*s188_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 604 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_1L2 : PrimeHeightJob (wheelSubrow r565 607 620) b188 s188_1 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s188_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_1L3 : PrimeHeightJob (wheelSubrow r565 620 625) b188 s188_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s188_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_1Paid : PrimeHeightJob r565 b188 s188_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b188 s188_1 (wheelSubrow_join r565 565 604 607 b188 s188_1 s188_1L0 s188_1L1) (wheelSubrow_join r565 607 620 625 b188 s188_1 s188_1L2 s188_1L3))
private theorem s188_2L0 : PrimeHeightJob (wheelSubrow r565 565 605) b188 s188_2 :=
  wheelSquare_price _ _ _ 605 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 605 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_2L1 : PrimeHeightJob (wheelSubrow r565 605 607) b188 s188_2 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (605*(1/2-r565.tau*s188_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 605 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_2L2 : PrimeHeightJob (wheelSubrow r565 607 615) b188 s188_2 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s188_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_2L3 : PrimeHeightJob (wheelSubrow r565 615 625) b188 s188_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s188_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_2Paid : PrimeHeightJob r565 b188 s188_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b188 s188_2 (wheelSubrow_join r565 565 605 607 b188 s188_2 s188_2L0 s188_2L1) (wheelSubrow_join r565 607 615 625 b188 s188_2 s188_2L2 s188_2L3))
private theorem s188_3L0 : PrimeHeightJob (wheelSubrow r565 565 606) b188 s188_3 :=
  wheelSquare_price _ _ _ 606 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 606 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_3L1 : PrimeHeightJob (wheelSubrow r565 606 607) b188 s188_3 :=
  wheelSquare_price _ _ _ 607 (2*(LegendreP2.Interval.expPoint 32 (606*(1/2-r565.tau*s188_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 606 607 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_3L2 : PrimeHeightJob (wheelSubrow r565 607 612) b188 s188_3 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (607*(1/2-r565.tau*s188_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 607 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_3L3 : PrimeHeightJob (wheelSubrow r565 612 625) b188 s188_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s188_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_3Paid : PrimeHeightJob r565 b188 s188_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 607 625 b188 s188_3 (wheelSubrow_join r565 565 606 607 b188 s188_3 s188_3L0 s188_3L1) (wheelSubrow_join r565 607 612 625 b188 s188_3 s188_3L2 s188_3L3))
private theorem s188_4L0 : PrimeHeightJob (wheelSubrow r565 565 608) b188 s188_4 :=
  wheelSquare_price _ _ _ 608 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 608 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_4L1 : PrimeHeightJob (wheelSubrow r565 608 611) b188 s188_4 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (608*(1/2-r565.tau*s188_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 608 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_4L2 : PrimeHeightJob (wheelSubrow r565 611 624) b188 s188_4 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s188_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_4L3 : PrimeHeightJob (wheelSubrow r565 624 625) b188 s188_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s188_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_4Paid : PrimeHeightJob r565 b188 s188_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b188 s188_4 (wheelSubrow_join r565 565 608 611 b188 s188_4 s188_4L0 s188_4L1) (wheelSubrow_join r565 611 624 625 b188 s188_4 s188_4L2 s188_4L3))
private theorem s188_5L0 : PrimeHeightJob (wheelSubrow r565 565 610) b188 s188_5 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_5L1 : PrimeHeightJob (wheelSubrow r565 610 615) b188 s188_5 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s188_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_5L2 : PrimeHeightJob (wheelSubrow r565 615 625) b188 s188_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s188_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_5Paid : PrimeHeightJob r565 b188 s188_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 610 625 b188 s188_5 s188_5L0 (wheelSubrow_join r565 610 615 625 b188 s188_5 s188_5L1 s188_5L2))
private theorem s188_6L0 : PrimeHeightJob (wheelSubrow r565 565 610) b188 s188_6 :=
  wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_6L1 : PrimeHeightJob (wheelSubrow r565 610 611) b188 s188_6 :=
  wheelSquare_price _ _ _ 611 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s188_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 611 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_6L2 : PrimeHeightJob (wheelSubrow r565 611 613) b188 s188_6 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (611*(1/2-r565.tau*s188_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 611 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_6L3 : PrimeHeightJob (wheelSubrow r565 613 621) b188 s188_6 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s188_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_6L4 : PrimeHeightJob (wheelSubrow r565 621 625) b188 s188_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s188_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_6Paid : PrimeHeightJob r565 b188 s188_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 611 625 b188 s188_6 (wheelSubrow_join r565 565 610 611 b188 s188_6 s188_6L0 s188_6L1) (wheelSubrow_join r565 611 613 625 b188 s188_6 s188_6L2 (wheelSubrow_join r565 613 621 625 b188 s188_6 s188_6L3 s188_6L4)))
private theorem s188_7L0 : PrimeHeightJob (wheelSubrow r565 565 612) b188 s188_7 :=
  wheelSquare_price _ _ _ 612 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 612 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_7L1 : PrimeHeightJob (wheelSubrow r565 612 613) b188 s188_7 :=
  wheelSquare_price _ _ _ 613 (2*(LegendreP2.Interval.expPoint 32 (612*(1/2-r565.tau*s188_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 612 613 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_7L2 : PrimeHeightJob (wheelSubrow r565 613 617) b188 s188_7 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (613*(1/2-r565.tau*s188_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 613 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_7L3 : PrimeHeightJob (wheelSubrow r565 617 625) b188 s188_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s188_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_7Paid : PrimeHeightJob r565 b188 s188_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 613 625 b188 s188_7 (wheelSubrow_join r565 565 612 613 b188 s188_7 s188_7L0 s188_7L1) (wheelSubrow_join r565 613 617 625 b188 s188_7 s188_7L2 s188_7L3))
private theorem s188_8L0 : PrimeHeightJob (wheelSubrow r565 565 614) b188 s188_8 :=
  wheelSquare_price _ _ _ 614 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 614 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_8L1 : PrimeHeightJob (wheelSubrow r565 614 616) b188 s188_8 :=
  wheelSquare_price _ _ _ 616 (2*(LegendreP2.Interval.expPoint 32 (614*(1/2-r565.tau*s188_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 614 616 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_8L2 : PrimeHeightJob (wheelSubrow r565 616 625) b188 s188_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (616*(1/2-r565.tau*s188_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 616 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_8Paid : PrimeHeightJob r565 b188 s188_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 614 625 b188 s188_8 s188_8L0 (wheelSubrow_join r565 614 616 625 b188 s188_8 s188_8L1 s188_8L2))
private theorem s188_9L0 : PrimeHeightJob (wheelSubrow r565 565 615) b188 s188_9 :=
  wheelSquare_price _ _ _ 615 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 615 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_9L1 : PrimeHeightJob (wheelSubrow r565 615 617) b188 s188_9 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (615*(1/2-r565.tau*s188_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 615 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_9L2 : PrimeHeightJob (wheelSubrow r565 617 624) b188 s188_9 :=
  wheelSquare_price _ _ _ 624 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s188_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 624 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_9L3 : PrimeHeightJob (wheelSubrow r565 624 625) b188 s188_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (624*(1/2-r565.tau*s188_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 624 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_9Paid : PrimeHeightJob r565 b188 s188_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b188 s188_9 (wheelSubrow_join r565 565 615 617 b188 s188_9 s188_9L0 s188_9L1) (wheelSubrow_join r565 617 624 625 b188 s188_9 s188_9L2 s188_9L3))
private theorem s188_10L0 : PrimeHeightJob (wheelSubrow r565 565 617) b188 s188_10 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_10L1 : PrimeHeightJob (wheelSubrow r565 617 619) b188 s188_10 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s188_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_10L2 : PrimeHeightJob (wheelSubrow r565 619 625) b188 s188_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s188_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_10Paid : PrimeHeightJob r565 b188 s188_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 617 625 b188 s188_10 s188_10L0 (wheelSubrow_join r565 617 619 625 b188 s188_10 s188_10L1 s188_10L2))
private theorem s188_11L0 : PrimeHeightJob (wheelSubrow r565 565 617) b188 s188_11 :=
  wheelSquare_price _ _ _ 617 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 617 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_11L1 : PrimeHeightJob (wheelSubrow r565 617 619) b188 s188_11 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (617*(1/2-r565.tau*s188_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 617 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_11L2 : PrimeHeightJob (wheelSubrow r565 619 621) b188 s188_11 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s188_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_11L3 : PrimeHeightJob (wheelSubrow r565 621 625) b188 s188_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s188_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_11Paid : PrimeHeightJob r565 b188 s188_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b188 s188_11 (wheelSubrow_join r565 565 617 619 b188 s188_11 s188_11L0 s188_11L1) (wheelSubrow_join r565 619 621 625 b188 s188_11 s188_11L2 s188_11L3))
private theorem s188_12L0 : PrimeHeightJob (wheelSubrow r565 565 619) b188 s188_12 :=
  wheelSquare_price _ _ _ 619 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 619 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_12L1 : PrimeHeightJob (wheelSubrow r565 619 621) b188 s188_12 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (619*(1/2-r565.tau*s188_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 619 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_12L2 : PrimeHeightJob (wheelSubrow r565 621 625) b188 s188_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s188_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_12Paid : PrimeHeightJob r565 b188 s188_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 619 625 b188 s188_12 s188_12L0 (wheelSubrow_join r565 619 621 625 b188 s188_12 s188_12L1 s188_12L2))
private theorem s188_13L0 : PrimeHeightJob (wheelSubrow r565 565 621) b188 s188_13 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_13L1 : PrimeHeightJob (wheelSubrow r565 621 623) b188 s188_13 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s188_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_13L2 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s188_13Paid : PrimeHeightJob r565 b188 s188_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b188 s188_13 s188_13L0 (wheelSubrow_join r565 621 623 625 b188 s188_13 s188_13L1 s188_13L2))
private theorem s188_14L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_14 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_14L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_14Paid : PrimeHeightJob r565 b188 s188_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_14 s188_14L0 s188_14L1)
private theorem s188_15L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_15 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_15L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_15Paid : PrimeHeightJob r565 b188 s188_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_15 s188_15L0 s188_15L1)
private theorem s188_16L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_16 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_16L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_16Paid : PrimeHeightJob r565 b188 s188_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_16 s188_16L0 s188_16L1)
private theorem s188_17L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_17 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_17L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_17Paid : PrimeHeightJob r565 b188 s188_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_17 s188_17L0 s188_17L1)
private theorem s188_18L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_18 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_18L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_18Paid : PrimeHeightJob r565 b188 s188_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_18 s188_18L0 s188_18L1)
private theorem s188_19L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_19 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_19L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_19Paid : PrimeHeightJob r565 b188 s188_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_19 s188_19L0 s188_19L1)
private theorem s188_20L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_20 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_20L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_20Paid : PrimeHeightJob r565 b188 s188_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_20 s188_20L0 s188_20L1)
private theorem s188_21L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_21 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_21L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_21Paid : PrimeHeightJob r565 b188 s188_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_21 s188_21L0 s188_21L1)
private theorem s188_22L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_22 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_22L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_22Paid : PrimeHeightJob r565 b188 s188_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_22 s188_22L0 s188_22L1)
private theorem s188_23L0 : PrimeHeightJob (wheelSubrow r565 565 623) b188 s188_23 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s188_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_23L1 : PrimeHeightJob (wheelSubrow r565 623 625) b188 s188_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s188_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s188_23Paid : PrimeHeightJob r565 b188 s188_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b188 s188_23 s188_23L0 s188_23L1)
theorem complete188 : (∀ e∈b188.block.steps, PrimeHeightJob r565 b188 e) ∧ OscillationJob r565 b188 := by
  constructor
  · intro e he
    change e∈[s188_0,s188_1,s188_2,s188_3,s188_4,s188_5,s188_6,s188_7,s188_8,s188_9,s188_10,s188_11,s188_12,s188_13,s188_14,s188_15,s188_16,s188_17,s188_18,s188_19,s188_20,s188_21,s188_22,s188_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s188_0Paid
    · exact s188_1Paid
    · exact s188_2Paid
    · exact s188_3Paid
    · exact s188_4Paid
    · exact s188_5Paid
    · exact s188_6Paid
    · exact s188_7Paid
    · exact s188_8Paid
    · exact s188_9Paid
    · exact s188_10Paid
    · exact s188_11Paid
    · exact s188_12Paid
    · exact s188_13Paid
    · exact s188_14Paid
    · exact s188_15Paid
    · exact s188_16Paid
    · exact s188_17Paid
    · exact s188_18Paid
    · exact s188_19Paid
    · exact s188_20Paid
    · exact s188_21Paid
    · exact s188_22Paid
    · exact s188_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b188.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete188
private theorem s189_0L0 : PrimeHeightJob (wheelSubrow r565 565 623) b189 s189_0 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_0L1 : PrimeHeightJob (wheelSubrow r565 623 625) b189 s189_0 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s189_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_0Paid : PrimeHeightJob r565 b189 s189_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b189 s189_0 s189_0L0 s189_0L1)
private theorem s189_1L0 : PrimeHeightJob (wheelSubrow r565 565 623) b189 s189_1 :=
  wheelSquare_price _ _ _ 623 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 623 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_1L1 : PrimeHeightJob (wheelSubrow r565 623 625) b189 s189_1 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (623*(1/2-r565.tau*s189_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 623 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_1Paid : PrimeHeightJob r565 b189 s189_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 623 625 b189 s189_1 s189_1L0 s189_1L1)
private theorem s189_2L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_2 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_2L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_2 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_2Paid : PrimeHeightJob r565 b189 s189_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_2 s189_2L0 s189_2L1)
private theorem s189_3L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_3 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_3L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_3 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_3Paid : PrimeHeightJob r565 b189 s189_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_3 s189_3L0 s189_3L1)
private theorem s189_4L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_4 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_4L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_4 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_4Paid : PrimeHeightJob r565 b189 s189_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_4 s189_4L0 s189_4L1)
private theorem s189_5L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_5 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_5L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_5 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_5Paid : PrimeHeightJob r565 b189 s189_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_5 s189_5L0 s189_5L1)
private theorem s189_6L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_6 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_6L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_6 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_6Paid : PrimeHeightJob r565 b189 s189_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_6 s189_6L0 s189_6L1)
private theorem s189_7L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_7 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_7L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_7 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_7Paid : PrimeHeightJob r565 b189 s189_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_7 s189_7L0 s189_7L1)
private theorem s189_8L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_8 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_8L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_8 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_8Paid : PrimeHeightJob r565 b189 s189_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_8 s189_8L0 s189_8L1)
private theorem s189_9L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_9 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_9L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_9 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_9Paid : PrimeHeightJob r565 b189 s189_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_9 s189_9L0 s189_9L1)
private theorem s189_10L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_10 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_10L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_10 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_10Paid : PrimeHeightJob r565 b189 s189_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_10 s189_10L0 s189_10L1)
private theorem s189_11L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_11 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_11L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_11 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_11Paid : PrimeHeightJob r565 b189 s189_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_11 s189_11L0 s189_11L1)
private theorem s189_12L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_12 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_12L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_12 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_12Paid : PrimeHeightJob r565 b189 s189_12 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_12 s189_12L0 s189_12L1)
private theorem s189_13L0 : PrimeHeightJob (wheelSubrow r565 565 622) b189 s189_13 :=
  wheelSquare_price _ _ _ 622 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 622 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_13L1 : PrimeHeightJob (wheelSubrow r565 622 625) b189 s189_13 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (622*(1/2-r565.tau*s189_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 622 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_13Paid : PrimeHeightJob r565 b189 s189_13 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 622 625 b189 s189_13 s189_13L0 s189_13L1)
private theorem s189_14L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_14 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_14L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_14 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_14Paid : PrimeHeightJob r565 b189 s189_14 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_14 s189_14L0 s189_14L1)
private theorem s189_15L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_15 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_15L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_15 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_15Paid : PrimeHeightJob r565 b189 s189_15 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_15 s189_15L0 s189_15L1)
private theorem s189_16L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_16 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_16L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_16 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_16Paid : PrimeHeightJob r565 b189 s189_16 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_16 s189_16L0 s189_16L1)
private theorem s189_17L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_17 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_17L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_17 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_17Paid : PrimeHeightJob r565 b189 s189_17 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_17 s189_17L0 s189_17L1)
private theorem s189_18L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_18 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_18L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_18 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_18Paid : PrimeHeightJob r565 b189 s189_18 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_18 s189_18L0 s189_18L1)
private theorem s189_19L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_19 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_19L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_19 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_19Paid : PrimeHeightJob r565 b189 s189_19 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_19 s189_19L0 s189_19L1)
private theorem s189_20L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_20 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_20L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_20 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_20Paid : PrimeHeightJob r565 b189 s189_20 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_20 s189_20L0 s189_20L1)
private theorem s189_21L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_21 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_21L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_21 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_21Paid : PrimeHeightJob r565 b189 s189_21 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_21 s189_21L0 s189_21L1)
private theorem s189_22L0 : PrimeHeightJob (wheelSubrow r565 565 621) b189 s189_22 :=
  wheelSquare_price _ _ _ 621 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 621 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_22L1 : PrimeHeightJob (wheelSubrow r565 621 625) b189 s189_22 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (621*(1/2-r565.tau*s189_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 621 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_22Paid : PrimeHeightJob r565 b189 s189_22 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 621 625 b189 s189_22 s189_22L0 s189_22L1)
private theorem s189_23L0 : PrimeHeightJob (wheelSubrow r565 565 620) b189 s189_23 :=
  wheelSquare_price _ _ _ 620 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s189_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 620 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_23L1 : PrimeHeightJob (wheelSubrow r565 620 625) b189 s189_23 :=
  wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (620*(1/2-r565.tau*s189_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 620 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s189_23Paid : PrimeHeightJob r565 b189 s189_23 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 620 625 b189 s189_23 s189_23L0 s189_23L1)
theorem complete189 : (∀ e∈b189.block.steps, PrimeHeightJob r565 b189 e) ∧ OscillationJob r565 b189 := by
  constructor
  · intro e he
    change e∈[s189_0,s189_1,s189_2,s189_3,s189_4,s189_5,s189_6,s189_7,s189_8,s189_9,s189_10,s189_11,s189_12,s189_13,s189_14,s189_15,s189_16,s189_17,s189_18,s189_19,s189_20,s189_21,s189_22,s189_23] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s189_0Paid
    · exact s189_1Paid
    · exact s189_2Paid
    · exact s189_3Paid
    · exact s189_4Paid
    · exact s189_5Paid
    · exact s189_6Paid
    · exact s189_7Paid
    · exact s189_8Paid
    · exact s189_9Paid
    · exact s189_10Paid
    · exact s189_11Paid
    · exact s189_12Paid
    · exact s189_13Paid
    · exact s189_14Paid
    · exact s189_15Paid
    · exact s189_16Paid
    · exact s189_17Paid
    · exact s189_18Paid
    · exact s189_19Paid
    · exact s189_20Paid
    · exact s189_21Paid
    · exact s189_22Paid
    · exact s189_23Paid
  · intro n hn hc
    exact pointwiseOsc r565 n b189.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
#print axioms complete189
end Odd565
end
end K1Next
