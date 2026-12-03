import ParityPrice
import Odd625Data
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
namespace Odd625

private theorem s175_0L0 : PrimeHeightJob (wheelSubrow r625 625 683) b175 s175_0 :=
  wheelSquare_price _ _ _ 683 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 683 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_0L1 : PrimeHeightJob (wheelSubrow r625 683 685) b175 s175_0 :=
  wheelSquare_price _ _ _ 685 (2*(LegendreP2.Interval.expPoint 32 (683*(1/2-r625.tau*s175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 683 685 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_0L2 : PrimeHeightJob (wheelSubrow r625 685 688) b175 s175_0 :=
  wheelSquare_price _ _ _ 688 (2*(LegendreP2.Interval.expPoint 32 (685*(1/2-r625.tau*s175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 685 688 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_0L3 : PrimeHeightJob (wheelSubrow r625 688 701) b175 s175_0 :=
  wheelSquare_price _ _ _ 701 (2*(LegendreP2.Interval.expPoint 32 (688*(1/2-r625.tau*s175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 688 701 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_0L4 : PrimeHeightJob (wheelSubrow r625 701 752) b175 s175_0 :=
  wheelSquare_price _ _ _ 752 (2*(LegendreP2.Interval.expPoint 32 (701*(1/2-r625.tau*s175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 701 752 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_0L5 : PrimeHeightJob (wheelSubrow r625 752 896) b175 s175_0 :=
  wheelSquare_price _ _ _ 896 (2*(LegendreP2.Interval.expPoint 32 (752*(1/2-r625.tau*s175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 752 896 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_0L6 : PrimeHeightJob (wheelSubrow r625 896 950) b175 s175_0 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (896*(1/2-r625.tau*s175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 896 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_0Paid : PrimeHeightJob r625 b175 s175_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 688 950 b175 s175_0 (wheelSubrow_join r625 625 683 688 b175 s175_0 s175_0L0 (wheelSubrow_join r625 683 685 688 b175 s175_0 s175_0L1 s175_0L2)) (wheelSubrow_join r625 688 752 950 b175 s175_0 (wheelSubrow_join r625 688 701 752 b175 s175_0 s175_0L3 s175_0L4) (wheelSubrow_join r625 752 896 950 b175 s175_0 s175_0L5 s175_0L6)))
private theorem s175_1L0 : PrimeHeightJob (wheelSubrow r625 625 685) b175 s175_1 :=
  wheelSquare_price _ _ _ 685 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 685 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_1L1 : PrimeHeightJob (wheelSubrow r625 685 687) b175 s175_1 :=
  wheelSquare_price _ _ _ 687 (2*(LegendreP2.Interval.expPoint 32 (685*(1/2-r625.tau*s175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 685 687 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_1L2 : PrimeHeightJob (wheelSubrow r625 687 690) b175 s175_1 :=
  wheelSquare_price _ _ _ 690 (2*(LegendreP2.Interval.expPoint 32 (687*(1/2-r625.tau*s175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 687 690 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_1L3 : PrimeHeightJob (wheelSubrow r625 690 703) b175 s175_1 :=
  wheelSquare_price _ _ _ 703 (2*(LegendreP2.Interval.expPoint 32 (690*(1/2-r625.tau*s175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 690 703 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_1L4 : PrimeHeightJob (wheelSubrow r625 703 754) b175 s175_1 :=
  wheelSquare_price _ _ _ 754 (2*(LegendreP2.Interval.expPoint 32 (703*(1/2-r625.tau*s175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 703 754 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_1L5 : PrimeHeightJob (wheelSubrow r625 754 899) b175 s175_1 :=
  wheelSquare_price _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (754*(1/2-r625.tau*s175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 754 899 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_1L6 : PrimeHeightJob (wheelSubrow r625 899 950) b175 s175_1 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 899 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_1Paid : PrimeHeightJob r625 b175 s175_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 690 950 b175 s175_1 (wheelSubrow_join r625 625 685 690 b175 s175_1 s175_1L0 (wheelSubrow_join r625 685 687 690 b175 s175_1 s175_1L1 s175_1L2)) (wheelSubrow_join r625 690 754 950 b175 s175_1 (wheelSubrow_join r625 690 703 754 b175 s175_1 s175_1L3 s175_1L4) (wheelSubrow_join r625 754 899 950 b175 s175_1 s175_1L5 s175_1L6)))
private theorem s175_2L0 : PrimeHeightJob (wheelSubrow r625 625 687) b175 s175_2 :=
  wheelSquare_price _ _ _ 687 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 687 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_2L1 : PrimeHeightJob (wheelSubrow r625 687 689) b175 s175_2 :=
  wheelSquare_price _ _ _ 689 (2*(LegendreP2.Interval.expPoint 32 (687*(1/2-r625.tau*s175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 687 689 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_2L2 : PrimeHeightJob (wheelSubrow r625 689 692) b175 s175_2 :=
  wheelSquare_price _ _ _ 692 (2*(LegendreP2.Interval.expPoint 32 (689*(1/2-r625.tau*s175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 689 692 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_2L3 : PrimeHeightJob (wheelSubrow r625 692 705) b175 s175_2 :=
  wheelSquare_price _ _ _ 705 (2*(LegendreP2.Interval.expPoint 32 (692*(1/2-r625.tau*s175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 692 705 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_2L4 : PrimeHeightJob (wheelSubrow r625 705 756) b175 s175_2 :=
  wheelSquare_price _ _ _ 756 (2*(LegendreP2.Interval.expPoint 32 (705*(1/2-r625.tau*s175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 705 756 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_2L5 : PrimeHeightJob (wheelSubrow r625 756 901) b175 s175_2 :=
  wheelSquare_price _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (756*(1/2-r625.tau*s175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 756 901 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_2L6 : PrimeHeightJob (wheelSubrow r625 901 950) b175 s175_2 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 901 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_2Paid : PrimeHeightJob r625 b175 s175_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 692 950 b175 s175_2 (wheelSubrow_join r625 625 687 692 b175 s175_2 s175_2L0 (wheelSubrow_join r625 687 689 692 b175 s175_2 s175_2L1 s175_2L2)) (wheelSubrow_join r625 692 756 950 b175 s175_2 (wheelSubrow_join r625 692 705 756 b175 s175_2 s175_2L3 s175_2L4) (wheelSubrow_join r625 756 901 950 b175 s175_2 s175_2L5 s175_2L6)))
private theorem s175_3L0 : PrimeHeightJob (wheelSubrow r625 625 689) b175 s175_3 :=
  wheelSquare_price _ _ _ 689 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 689 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_3L1 : PrimeHeightJob (wheelSubrow r625 689 691) b175 s175_3 :=
  wheelSquare_price _ _ _ 691 (2*(LegendreP2.Interval.expPoint 32 (689*(1/2-r625.tau*s175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 689 691 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_3L2 : PrimeHeightJob (wheelSubrow r625 691 694) b175 s175_3 :=
  wheelSquare_price _ _ _ 694 (2*(LegendreP2.Interval.expPoint 32 (691*(1/2-r625.tau*s175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 691 694 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_3L3 : PrimeHeightJob (wheelSubrow r625 694 707) b175 s175_3 :=
  wheelSquare_price _ _ _ 707 (2*(LegendreP2.Interval.expPoint 32 (694*(1/2-r625.tau*s175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 694 707 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_3L4 : PrimeHeightJob (wheelSubrow r625 707 758) b175 s175_3 :=
  wheelSquare_price _ _ _ 758 (2*(LegendreP2.Interval.expPoint 32 (707*(1/2-r625.tau*s175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 707 758 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_3L5 : PrimeHeightJob (wheelSubrow r625 758 903) b175 s175_3 :=
  wheelSquare_price _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (758*(1/2-r625.tau*s175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 758 903 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_3L6 : PrimeHeightJob (wheelSubrow r625 903 950) b175 s175_3 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 903 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_3Paid : PrimeHeightJob r625 b175 s175_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 694 950 b175 s175_3 (wheelSubrow_join r625 625 689 694 b175 s175_3 s175_3L0 (wheelSubrow_join r625 689 691 694 b175 s175_3 s175_3L1 s175_3L2)) (wheelSubrow_join r625 694 758 950 b175 s175_3 (wheelSubrow_join r625 694 707 758 b175 s175_3 s175_3L3 s175_3L4) (wheelSubrow_join r625 758 903 950 b175 s175_3 s175_3L5 s175_3L6)))
private theorem s175_4L0 : PrimeHeightJob (wheelSubrow r625 625 691) b175 s175_4 :=
  wheelSquare_price _ _ _ 691 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 691 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_4L1 : PrimeHeightJob (wheelSubrow r625 691 693) b175 s175_4 :=
  wheelSquare_price _ _ _ 693 (2*(LegendreP2.Interval.expPoint 32 (691*(1/2-r625.tau*s175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 691 693 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_4L2 : PrimeHeightJob (wheelSubrow r625 693 696) b175 s175_4 :=
  wheelSquare_price _ _ _ 696 (2*(LegendreP2.Interval.expPoint 32 (693*(1/2-r625.tau*s175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 693 696 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_4L3 : PrimeHeightJob (wheelSubrow r625 696 709) b175 s175_4 :=
  wheelSquare_price _ _ _ 709 (2*(LegendreP2.Interval.expPoint 32 (696*(1/2-r625.tau*s175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 696 709 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_4L4 : PrimeHeightJob (wheelSubrow r625 709 760) b175 s175_4 :=
  wheelSquare_price _ _ _ 760 (2*(LegendreP2.Interval.expPoint 32 (709*(1/2-r625.tau*s175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 709 760 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_4L5 : PrimeHeightJob (wheelSubrow r625 760 905) b175 s175_4 :=
  wheelSquare_price _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (760*(1/2-r625.tau*s175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 760 905 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_4L6 : PrimeHeightJob (wheelSubrow r625 905 950) b175 s175_4 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 905 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_4Paid : PrimeHeightJob r625 b175 s175_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 696 950 b175 s175_4 (wheelSubrow_join r625 625 691 696 b175 s175_4 s175_4L0 (wheelSubrow_join r625 691 693 696 b175 s175_4 s175_4L1 s175_4L2)) (wheelSubrow_join r625 696 760 950 b175 s175_4 (wheelSubrow_join r625 696 709 760 b175 s175_4 s175_4L3 s175_4L4) (wheelSubrow_join r625 760 905 950 b175 s175_4 s175_4L5 s175_4L6)))
private theorem s175_5L0 : PrimeHeightJob (wheelSubrow r625 625 693) b175 s175_5 :=
  wheelSquare_price _ _ _ 693 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 693 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_5L1 : PrimeHeightJob (wheelSubrow r625 693 695) b175 s175_5 :=
  wheelSquare_price _ _ _ 695 (2*(LegendreP2.Interval.expPoint 32 (693*(1/2-r625.tau*s175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 693 695 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_5L2 : PrimeHeightJob (wheelSubrow r625 695 698) b175 s175_5 :=
  wheelSquare_price _ _ _ 698 (2*(LegendreP2.Interval.expPoint 32 (695*(1/2-r625.tau*s175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 695 698 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_5L3 : PrimeHeightJob (wheelSubrow r625 698 711) b175 s175_5 :=
  wheelSquare_price _ _ _ 711 (2*(LegendreP2.Interval.expPoint 32 (698*(1/2-r625.tau*s175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 698 711 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_5L4 : PrimeHeightJob (wheelSubrow r625 711 762) b175 s175_5 :=
  wheelSquare_price _ _ _ 762 (2*(LegendreP2.Interval.expPoint 32 (711*(1/2-r625.tau*s175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 711 762 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_5L5 : PrimeHeightJob (wheelSubrow r625 762 908) b175 s175_5 :=
  wheelSquare_price _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (762*(1/2-r625.tau*s175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 762 908 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_5L6 : PrimeHeightJob (wheelSubrow r625 908 950) b175 s175_5 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 908 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_5Paid : PrimeHeightJob r625 b175 s175_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 698 950 b175 s175_5 (wheelSubrow_join r625 625 693 698 b175 s175_5 s175_5L0 (wheelSubrow_join r625 693 695 698 b175 s175_5 s175_5L1 s175_5L2)) (wheelSubrow_join r625 698 762 950 b175 s175_5 (wheelSubrow_join r625 698 711 762 b175 s175_5 s175_5L3 s175_5L4) (wheelSubrow_join r625 762 908 950 b175 s175_5 s175_5L5 s175_5L6)))
private theorem s175_6L0 : PrimeHeightJob (wheelSubrow r625 625 695) b175 s175_6 :=
  wheelSquare_price _ _ _ 695 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 695 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_6L1 : PrimeHeightJob (wheelSubrow r625 695 697) b175 s175_6 :=
  wheelSquare_price _ _ _ 697 (2*(LegendreP2.Interval.expPoint 32 (695*(1/2-r625.tau*s175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 695 697 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_6L2 : PrimeHeightJob (wheelSubrow r625 697 700) b175 s175_6 :=
  wheelSquare_price _ _ _ 700 (2*(LegendreP2.Interval.expPoint 32 (697*(1/2-r625.tau*s175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 697 700 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_6L3 : PrimeHeightJob (wheelSubrow r625 700 712) b175 s175_6 :=
  wheelSquare_price _ _ _ 712 (2*(LegendreP2.Interval.expPoint 32 (700*(1/2-r625.tau*s175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 700 712 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_6L4 : PrimeHeightJob (wheelSubrow r625 712 760) b175 s175_6 :=
  wheelSquare_price _ _ _ 760 (2*(LegendreP2.Interval.expPoint 32 (712*(1/2-r625.tau*s175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 712 760 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_6L5 : PrimeHeightJob (wheelSubrow r625 760 901) b175 s175_6 :=
  wheelSquare_price _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (760*(1/2-r625.tau*s175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 760 901 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_6L6 : PrimeHeightJob (wheelSubrow r625 901 950) b175 s175_6 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 901 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_6Paid : PrimeHeightJob r625 b175 s175_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 700 950 b175 s175_6 (wheelSubrow_join r625 625 695 700 b175 s175_6 s175_6L0 (wheelSubrow_join r625 695 697 700 b175 s175_6 s175_6L1 s175_6L2)) (wheelSubrow_join r625 700 760 950 b175 s175_6 (wheelSubrow_join r625 700 712 760 b175 s175_6 s175_6L3 s175_6L4) (wheelSubrow_join r625 760 901 950 b175 s175_6 s175_6L5 s175_6L6)))
private theorem s175_7L0 : PrimeHeightJob (wheelSubrow r625 625 696) b175 s175_7 :=
  wheelSquare_price _ _ _ 696 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 696 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_7L1 : PrimeHeightJob (wheelSubrow r625 696 699) b175 s175_7 :=
  wheelSquare_price _ _ _ 699 (2*(LegendreP2.Interval.expPoint 32 (696*(1/2-r625.tau*s175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 696 699 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_7L2 : PrimeHeightJob (wheelSubrow r625 699 702) b175 s175_7 :=
  wheelSquare_price _ _ _ 702 (2*(LegendreP2.Interval.expPoint 32 (699*(1/2-r625.tau*s175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 699 702 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_7L3 : PrimeHeightJob (wheelSubrow r625 702 714) b175 s175_7 :=
  wheelSquare_price _ _ _ 714 (2*(LegendreP2.Interval.expPoint 32 (702*(1/2-r625.tau*s175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 702 714 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_7L4 : PrimeHeightJob (wheelSubrow r625 714 762) b175 s175_7 :=
  wheelSquare_price _ _ _ 762 (2*(LegendreP2.Interval.expPoint 32 (714*(1/2-r625.tau*s175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 714 762 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_7L5 : PrimeHeightJob (wheelSubrow r625 762 903) b175 s175_7 :=
  wheelSquare_price _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (762*(1/2-r625.tau*s175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 762 903 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_7L6 : PrimeHeightJob (wheelSubrow r625 903 950) b175 s175_7 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 903 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_7Paid : PrimeHeightJob r625 b175 s175_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 702 950 b175 s175_7 (wheelSubrow_join r625 625 696 702 b175 s175_7 s175_7L0 (wheelSubrow_join r625 696 699 702 b175 s175_7 s175_7L1 s175_7L2)) (wheelSubrow_join r625 702 762 950 b175 s175_7 (wheelSubrow_join r625 702 714 762 b175 s175_7 s175_7L3 s175_7L4) (wheelSubrow_join r625 762 903 950 b175 s175_7 s175_7L5 s175_7L6)))
private theorem s175_8L0 : PrimeHeightJob (wheelSubrow r625 625 698) b175 s175_8 :=
  wheelSquare_price _ _ _ 698 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 698 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_8L1 : PrimeHeightJob (wheelSubrow r625 698 701) b175 s175_8 :=
  wheelSquare_price _ _ _ 701 (2*(LegendreP2.Interval.expPoint 32 (698*(1/2-r625.tau*s175_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 698 701 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_8L2 : PrimeHeightJob (wheelSubrow r625 701 703) b175 s175_8 :=
  wheelSquare_price _ _ _ 703 (2*(LegendreP2.Interval.expPoint 32 (701*(1/2-r625.tau*s175_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 701 703 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_8L3 : PrimeHeightJob (wheelSubrow r625 703 712) b175 s175_8 :=
  wheelSquare_price _ _ _ 712 (2*(LegendreP2.Interval.expPoint 32 (703*(1/2-r625.tau*s175_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 703 712 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_8L4 : PrimeHeightJob (wheelSubrow r625 712 748) b175 s175_8 :=
  wheelSquare_price _ _ _ 748 (2*(LegendreP2.Interval.expPoint 32 (712*(1/2-r625.tau*s175_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 712 748 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_8L5 : PrimeHeightJob (wheelSubrow r625 748 867) b175 s175_8 :=
  wheelSquare_price _ _ _ 867 (2*(LegendreP2.Interval.expPoint 32 (748*(1/2-r625.tau*s175_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 748 867 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_8L6 : PrimeHeightJob (wheelSubrow r625 867 950) b175 s175_8 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (867*(1/2-r625.tau*s175_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 867 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_8Paid : PrimeHeightJob r625 b175 s175_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 703 950 b175 s175_8 (wheelSubrow_join r625 625 698 703 b175 s175_8 s175_8L0 (wheelSubrow_join r625 698 701 703 b175 s175_8 s175_8L1 s175_8L2)) (wheelSubrow_join r625 703 748 950 b175 s175_8 (wheelSubrow_join r625 703 712 748 b175 s175_8 s175_8L3 s175_8L4) (wheelSubrow_join r625 748 867 950 b175 s175_8 s175_8L5 s175_8L6)))
private theorem s175_9L0 : PrimeHeightJob (wheelSubrow r625 625 700) b175 s175_9 :=
  wheelSquare_price _ _ _ 700 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 700 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_9L1 : PrimeHeightJob (wheelSubrow r625 700 703) b175 s175_9 :=
  wheelSquare_price _ _ _ 703 (2*(LegendreP2.Interval.expPoint 32 (700*(1/2-r625.tau*s175_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 700 703 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_9L2 : PrimeHeightJob (wheelSubrow r625 703 705) b175 s175_9 :=
  wheelSquare_price _ _ _ 705 (2*(LegendreP2.Interval.expPoint 32 (703*(1/2-r625.tau*s175_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 703 705 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_9L3 : PrimeHeightJob (wheelSubrow r625 705 714) b175 s175_9 :=
  wheelSquare_price _ _ _ 714 (2*(LegendreP2.Interval.expPoint 32 (705*(1/2-r625.tau*s175_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 705 714 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_9L4 : PrimeHeightJob (wheelSubrow r625 714 750) b175 s175_9 :=
  wheelSquare_price _ _ _ 750 (2*(LegendreP2.Interval.expPoint 32 (714*(1/2-r625.tau*s175_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 714 750 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_9L5 : PrimeHeightJob (wheelSubrow r625 750 869) b175 s175_9 :=
  wheelSquare_price _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (750*(1/2-r625.tau*s175_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 750 869 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_9L6 : PrimeHeightJob (wheelSubrow r625 869 950) b175 s175_9 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s175_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 869 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_9Paid : PrimeHeightJob r625 b175 s175_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 705 950 b175 s175_9 (wheelSubrow_join r625 625 700 705 b175 s175_9 s175_9L0 (wheelSubrow_join r625 700 703 705 b175 s175_9 s175_9L1 s175_9L2)) (wheelSubrow_join r625 705 750 950 b175 s175_9 (wheelSubrow_join r625 705 714 750 b175 s175_9 s175_9L3 s175_9L4) (wheelSubrow_join r625 750 869 950 b175 s175_9 s175_9L5 s175_9L6)))
private theorem s175_10L0 : PrimeHeightJob (wheelSubrow r625 625 702) b175 s175_10 :=
  wheelSquare_price _ _ _ 702 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 702 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_10L1 : PrimeHeightJob (wheelSubrow r625 702 705) b175 s175_10 :=
  wheelSquare_price _ _ _ 705 (2*(LegendreP2.Interval.expPoint 32 (702*(1/2-r625.tau*s175_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 702 705 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_10L2 : PrimeHeightJob (wheelSubrow r625 705 707) b175 s175_10 :=
  wheelSquare_price _ _ _ 707 (2*(LegendreP2.Interval.expPoint 32 (705*(1/2-r625.tau*s175_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 705 707 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_10L3 : PrimeHeightJob (wheelSubrow r625 707 715) b175 s175_10 :=
  wheelSquare_price _ _ _ 715 (2*(LegendreP2.Interval.expPoint 32 (707*(1/2-r625.tau*s175_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 707 715 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_10L4 : PrimeHeightJob (wheelSubrow r625 715 748) b175 s175_10 :=
  wheelSquare_price _ _ _ 748 (2*(LegendreP2.Interval.expPoint 32 (715*(1/2-r625.tau*s175_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 715 748 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_10L5 : PrimeHeightJob (wheelSubrow r625 748 860) b175 s175_10 :=
  wheelSquare_price _ _ _ 860 (2*(LegendreP2.Interval.expPoint 32 (748*(1/2-r625.tau*s175_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 748 860 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_10L6 : PrimeHeightJob (wheelSubrow r625 860 950) b175 s175_10 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (860*(1/2-r625.tau*s175_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 860 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_10Paid : PrimeHeightJob r625 b175 s175_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 707 950 b175 s175_10 (wheelSubrow_join r625 625 702 707 b175 s175_10 s175_10L0 (wheelSubrow_join r625 702 705 707 b175 s175_10 s175_10L1 s175_10L2)) (wheelSubrow_join r625 707 748 950 b175 s175_10 (wheelSubrow_join r625 707 715 748 b175 s175_10 s175_10L3 s175_10L4) (wheelSubrow_join r625 748 860 950 b175 s175_10 s175_10L5 s175_10L6)))
private theorem s175_11L0 : PrimeHeightJob (wheelSubrow r625 625 704) b175 s175_11 :=
  wheelSquare_price _ _ _ 704 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 704 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_11L1 : PrimeHeightJob (wheelSubrow r625 704 708) b175 s175_11 :=
  wheelSquare_price _ _ _ 708 (2*(LegendreP2.Interval.expPoint 32 (704*(1/2-r625.tau*s175_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 704 708 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_11L2 : PrimeHeightJob (wheelSubrow r625 708 713) b175 s175_11 :=
  wheelSquare_price _ _ _ 713 (2*(LegendreP2.Interval.expPoint 32 (708*(1/2-r625.tau*s175_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 708 713 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_11L3 : PrimeHeightJob (wheelSubrow r625 713 734) b175 s175_11 :=
  wheelSquare_price _ _ _ 734 (2*(LegendreP2.Interval.expPoint 32 (713*(1/2-r625.tau*s175_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 713 734 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_11L4 : PrimeHeightJob (wheelSubrow r625 734 813) b175 s175_11 :=
  wheelSquare_price _ _ _ 813 (2*(LegendreP2.Interval.expPoint 32 (734*(1/2-r625.tau*s175_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 734 813 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_11L5 : PrimeHeightJob (wheelSubrow r625 813 950) b175 s175_11 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (813*(1/2-r625.tau*s175_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 813 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_11Paid : PrimeHeightJob r625 b175 s175_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 713 950 b175 s175_11 (wheelSubrow_join r625 625 704 713 b175 s175_11 s175_11L0 (wheelSubrow_join r625 704 708 713 b175 s175_11 s175_11L1 s175_11L2)) (wheelSubrow_join r625 713 734 950 b175 s175_11 s175_11L3 (wheelSubrow_join r625 734 813 950 b175 s175_11 s175_11L4 s175_11L5)))
private theorem s175_12L0 : PrimeHeightJob (wheelSubrow r625 625 707) b175 s175_12 :=
  wheelSquare_price _ _ _ 707 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 707 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_12L1 : PrimeHeightJob (wheelSubrow r625 707 710) b175 s175_12 :=
  wheelSquare_price _ _ _ 710 (2*(LegendreP2.Interval.expPoint 32 (707*(1/2-r625.tau*s175_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 707 710 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_12L2 : PrimeHeightJob (wheelSubrow r625 710 715) b175 s175_12 :=
  wheelSquare_price _ _ _ 715 (2*(LegendreP2.Interval.expPoint 32 (710*(1/2-r625.tau*s175_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 710 715 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_12L3 : PrimeHeightJob (wheelSubrow r625 715 736) b175 s175_12 :=
  wheelSquare_price _ _ _ 736 (2*(LegendreP2.Interval.expPoint 32 (715*(1/2-r625.tau*s175_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 715 736 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_12L4 : PrimeHeightJob (wheelSubrow r625 736 815) b175 s175_12 :=
  wheelSquare_price _ _ _ 815 (2*(LegendreP2.Interval.expPoint 32 (736*(1/2-r625.tau*s175_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 736 815 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_12L5 : PrimeHeightJob (wheelSubrow r625 815 950) b175 s175_12 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (815*(1/2-r625.tau*s175_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 815 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_12Paid : PrimeHeightJob r625 b175 s175_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 715 950 b175 s175_12 (wheelSubrow_join r625 625 707 715 b175 s175_12 s175_12L0 (wheelSubrow_join r625 707 710 715 b175 s175_12 s175_12L1 s175_12L2)) (wheelSubrow_join r625 715 736 950 b175 s175_12 s175_12L3 (wheelSubrow_join r625 736 815 950 b175 s175_12 s175_12L4 s175_12L5)))
private theorem s175_13L0 : PrimeHeightJob (wheelSubrow r625 625 709) b175 s175_13 :=
  wheelSquare_price _ _ _ 709 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 709 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_13L1 : PrimeHeightJob (wheelSubrow r625 709 713) b175 s175_13 :=
  wheelSquare_price _ _ _ 713 (2*(LegendreP2.Interval.expPoint 32 (709*(1/2-r625.tau*s175_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 709 713 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_13L2 : PrimeHeightJob (wheelSubrow r625 713 722) b175 s175_13 :=
  wheelSquare_price _ _ _ 722 (2*(LegendreP2.Interval.expPoint 32 (713*(1/2-r625.tau*s175_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 713 722 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_13L3 : PrimeHeightJob (wheelSubrow r625 722 758) b175 s175_13 :=
  wheelSquare_price _ _ _ 758 (2*(LegendreP2.Interval.expPoint 32 (722*(1/2-r625.tau*s175_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 722 758 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_13L4 : PrimeHeightJob (wheelSubrow r625 758 878) b175 s175_13 :=
  wheelSquare_price _ _ _ 878 (2*(LegendreP2.Interval.expPoint 32 (758*(1/2-r625.tau*s175_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 758 878 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_13L5 : PrimeHeightJob (wheelSubrow r625 878 950) b175 s175_13 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (878*(1/2-r625.tau*s175_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 878 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_13Paid : PrimeHeightJob r625 b175 s175_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 722 950 b175 s175_13 (wheelSubrow_join r625 625 709 722 b175 s175_13 s175_13L0 (wheelSubrow_join r625 709 713 722 b175 s175_13 s175_13L1 s175_13L2)) (wheelSubrow_join r625 722 758 950 b175 s175_13 s175_13L3 (wheelSubrow_join r625 758 878 950 b175 s175_13 s175_13L4 s175_13L5)))
private theorem s175_14L0 : PrimeHeightJob (wheelSubrow r625 625 711) b175 s175_14 :=
  wheelSquare_price _ _ _ 711 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 711 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_14L1 : PrimeHeightJob (wheelSubrow r625 711 715) b175 s175_14 :=
  wheelSquare_price _ _ _ 715 (2*(LegendreP2.Interval.expPoint 32 (711*(1/2-r625.tau*s175_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 711 715 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_14L2 : PrimeHeightJob (wheelSubrow r625 715 723) b175 s175_14 :=
  wheelSquare_price _ _ _ 723 (2*(LegendreP2.Interval.expPoint 32 (715*(1/2-r625.tau*s175_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 715 723 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_14L3 : PrimeHeightJob (wheelSubrow r625 723 756) b175 s175_14 :=
  wheelSquare_price _ _ _ 756 (2*(LegendreP2.Interval.expPoint 32 (723*(1/2-r625.tau*s175_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 723 756 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_14L4 : PrimeHeightJob (wheelSubrow r625 756 869) b175 s175_14 :=
  wheelSquare_price _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (756*(1/2-r625.tau*s175_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 756 869 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_14L5 : PrimeHeightJob (wheelSubrow r625 869 950) b175 s175_14 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s175_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 869 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_14Paid : PrimeHeightJob r625 b175 s175_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 723 950 b175 s175_14 (wheelSubrow_join r625 625 711 723 b175 s175_14 s175_14L0 (wheelSubrow_join r625 711 715 723 b175 s175_14 s175_14L1 s175_14L2)) (wheelSubrow_join r625 723 756 950 b175 s175_14 s175_14L3 (wheelSubrow_join r625 756 869 950 b175 s175_14 s175_14L4 s175_14L5)))
private theorem s175_15L0 : PrimeHeightJob (wheelSubrow r625 625 713) b175 s175_15 :=
  wheelSquare_price _ _ _ 713 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 713 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_15L1 : PrimeHeightJob (wheelSubrow r625 713 717) b175 s175_15 :=
  wheelSquare_price _ _ _ 717 (2*(LegendreP2.Interval.expPoint 32 (713*(1/2-r625.tau*s175_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 713 717 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_15L2 : PrimeHeightJob (wheelSubrow r625 717 725) b175 s175_15 :=
  wheelSquare_price _ _ _ 725 (2*(LegendreP2.Interval.expPoint 32 (717*(1/2-r625.tau*s175_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 717 725 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_15L3 : PrimeHeightJob (wheelSubrow r625 725 758) b175 s175_15 :=
  wheelSquare_price _ _ _ 758 (2*(LegendreP2.Interval.expPoint 32 (725*(1/2-r625.tau*s175_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 725 758 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_15L4 : PrimeHeightJob (wheelSubrow r625 758 871) b175 s175_15 :=
  wheelSquare_price _ _ _ 871 (2*(LegendreP2.Interval.expPoint 32 (758*(1/2-r625.tau*s175_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 758 871 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_15L5 : PrimeHeightJob (wheelSubrow r625 871 950) b175 s175_15 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (871*(1/2-r625.tau*s175_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 871 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_15Paid : PrimeHeightJob r625 b175 s175_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 725 950 b175 s175_15 (wheelSubrow_join r625 625 713 725 b175 s175_15 s175_15L0 (wheelSubrow_join r625 713 717 725 b175 s175_15 s175_15L1 s175_15L2)) (wheelSubrow_join r625 725 758 950 b175 s175_15 s175_15L3 (wheelSubrow_join r625 758 871 950 b175 s175_15 s175_15L4 s175_15L5)))
private theorem s175_16L0 : PrimeHeightJob (wheelSubrow r625 625 715) b175 s175_16 :=
  wheelSquare_price _ _ _ 715 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 715 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_16L1 : PrimeHeightJob (wheelSubrow r625 715 719) b175 s175_16 :=
  wheelSquare_price _ _ _ 719 (2*(LegendreP2.Interval.expPoint 32 (715*(1/2-r625.tau*s175_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 715 719 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_16L2 : PrimeHeightJob (wheelSubrow r625 719 726) b175 s175_16 :=
  wheelSquare_price _ _ _ 726 (2*(LegendreP2.Interval.expPoint 32 (719*(1/2-r625.tau*s175_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 719 726 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_16L3 : PrimeHeightJob (wheelSubrow r625 726 755) b175 s175_16 :=
  wheelSquare_price _ _ _ 755 (2*(LegendreP2.Interval.expPoint 32 (726*(1/2-r625.tau*s175_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 726 755 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_16L4 : PrimeHeightJob (wheelSubrow r625 755 858) b175 s175_16 :=
  wheelSquare_price _ _ _ 858 (2*(LegendreP2.Interval.expPoint 32 (755*(1/2-r625.tau*s175_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 755 858 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_16L5 : PrimeHeightJob (wheelSubrow r625 858 950) b175 s175_16 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (858*(1/2-r625.tau*s175_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 858 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_16Paid : PrimeHeightJob r625 b175 s175_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 726 950 b175 s175_16 (wheelSubrow_join r625 625 715 726 b175 s175_16 s175_16L0 (wheelSubrow_join r625 715 719 726 b175 s175_16 s175_16L1 s175_16L2)) (wheelSubrow_join r625 726 755 950 b175 s175_16 s175_16L3 (wheelSubrow_join r625 755 858 950 b175 s175_16 s175_16L4 s175_16L5)))
private theorem s175_17L0 : PrimeHeightJob (wheelSubrow r625 625 717) b175 s175_17 :=
  wheelSquare_price _ _ _ 717 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 717 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_17L1 : PrimeHeightJob (wheelSubrow r625 717 721) b175 s175_17 :=
  wheelSquare_price _ _ _ 721 (2*(LegendreP2.Interval.expPoint 32 (717*(1/2-r625.tau*s175_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 717 721 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_17L2 : PrimeHeightJob (wheelSubrow r625 721 727) b175 s175_17 :=
  wheelSquare_price _ _ _ 727 (2*(LegendreP2.Interval.expPoint 32 (721*(1/2-r625.tau*s175_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 721 727 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_17L3 : PrimeHeightJob (wheelSubrow r625 727 752) b175 s175_17 :=
  wheelSquare_price _ _ _ 752 (2*(LegendreP2.Interval.expPoint 32 (727*(1/2-r625.tau*s175_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 727 752 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_17L4 : PrimeHeightJob (wheelSubrow r625 752 844) b175 s175_17 :=
  wheelSquare_price _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (752*(1/2-r625.tau*s175_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 752 844 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_17L5 : PrimeHeightJob (wheelSubrow r625 844 950) b175 s175_17 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s175_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 844 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_17Paid : PrimeHeightJob r625 b175 s175_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 727 950 b175 s175_17 (wheelSubrow_join r625 625 717 727 b175 s175_17 s175_17L0 (wheelSubrow_join r625 717 721 727 b175 s175_17 s175_17L1 s175_17L2)) (wheelSubrow_join r625 727 752 950 b175 s175_17 s175_17L3 (wheelSubrow_join r625 752 844 950 b175 s175_17 s175_17L4 s175_17L5)))
private theorem s175_18L0 : PrimeHeightJob (wheelSubrow r625 625 719) b175 s175_18 :=
  wheelSquare_price _ _ _ 719 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 719 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_18L1 : PrimeHeightJob (wheelSubrow r625 719 723) b175 s175_18 :=
  wheelSquare_price _ _ _ 723 (2*(LegendreP2.Interval.expPoint 32 (719*(1/2-r625.tau*s175_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 719 723 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_18L2 : PrimeHeightJob (wheelSubrow r625 723 729) b175 s175_18 :=
  wheelSquare_price _ _ _ 729 (2*(LegendreP2.Interval.expPoint 32 (723*(1/2-r625.tau*s175_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 723 729 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_18L3 : PrimeHeightJob (wheelSubrow r625 729 754) b175 s175_18 :=
  wheelSquare_price _ _ _ 754 (2*(LegendreP2.Interval.expPoint 32 (729*(1/2-r625.tau*s175_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 729 754 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_18L4 : PrimeHeightJob (wheelSubrow r625 754 845) b175 s175_18 :=
  wheelSquare_price _ _ _ 845 (2*(LegendreP2.Interval.expPoint 32 (754*(1/2-r625.tau*s175_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 754 845 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_18L5 : PrimeHeightJob (wheelSubrow r625 845 950) b175 s175_18 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (845*(1/2-r625.tau*s175_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 845 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_18Paid : PrimeHeightJob r625 b175 s175_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 729 950 b175 s175_18 (wheelSubrow_join r625 625 719 729 b175 s175_18 s175_18L0 (wheelSubrow_join r625 719 723 729 b175 s175_18 s175_18L1 s175_18L2)) (wheelSubrow_join r625 729 754 950 b175 s175_18 s175_18L3 (wheelSubrow_join r625 754 845 950 b175 s175_18 s175_18L4 s175_18L5)))
private theorem s175_19L0 : PrimeHeightJob (wheelSubrow r625 625 720) b175 s175_19 :=
  wheelSquare_price _ _ _ 720 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 720 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_19L1 : PrimeHeightJob (wheelSubrow r625 720 725) b175 s175_19 :=
  wheelSquare_price _ _ _ 725 (2*(LegendreP2.Interval.expPoint 32 (720*(1/2-r625.tau*s175_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 720 725 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_19L2 : PrimeHeightJob (wheelSubrow r625 725 730) b175 s175_19 :=
  wheelSquare_price _ _ _ 730 (2*(LegendreP2.Interval.expPoint 32 (725*(1/2-r625.tau*s175_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 725 730 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_19L3 : PrimeHeightJob (wheelSubrow r625 730 751) b175 s175_19 :=
  wheelSquare_price _ _ _ 751 (2*(LegendreP2.Interval.expPoint 32 (730*(1/2-r625.tau*s175_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 730 751 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_19L4 : PrimeHeightJob (wheelSubrow r625 751 830) b175 s175_19 :=
  wheelSquare_price _ _ _ 830 (2*(LegendreP2.Interval.expPoint 32 (751*(1/2-r625.tau*s175_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 751 830 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_19L5 : PrimeHeightJob (wheelSubrow r625 830 950) b175 s175_19 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (830*(1/2-r625.tau*s175_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 830 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_19Paid : PrimeHeightJob r625 b175 s175_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 730 950 b175 s175_19 (wheelSubrow_join r625 625 720 730 b175 s175_19 s175_19L0 (wheelSubrow_join r625 720 725 730 b175 s175_19 s175_19L1 s175_19L2)) (wheelSubrow_join r625 730 751 950 b175 s175_19 s175_19L3 (wheelSubrow_join r625 751 830 950 b175 s175_19 s175_19L4 s175_19L5)))
private theorem s175_20L0 : PrimeHeightJob (wheelSubrow r625 625 722) b175 s175_20 :=
  wheelSquare_price _ _ _ 722 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 722 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_20L1 : PrimeHeightJob (wheelSubrow r625 722 727) b175 s175_20 :=
  wheelSquare_price _ _ _ 727 (2*(LegendreP2.Interval.expPoint 32 (722*(1/2-r625.tau*s175_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 722 727 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_20L2 : PrimeHeightJob (wheelSubrow r625 727 731) b175 s175_20 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (727*(1/2-r625.tau*s175_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 727 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_20L3 : PrimeHeightJob (wheelSubrow r625 731 748) b175 s175_20 :=
  wheelSquare_price _ _ _ 748 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s175_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 748 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_20L4 : PrimeHeightJob (wheelSubrow r625 748 814) b175 s175_20 :=
  wheelSquare_price _ _ _ 814 (2*(LegendreP2.Interval.expPoint 32 (748*(1/2-r625.tau*s175_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 748 814 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_20L5 : PrimeHeightJob (wheelSubrow r625 814 950) b175 s175_20 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (814*(1/2-r625.tau*s175_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 814 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_20Paid : PrimeHeightJob r625 b175 s175_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 731 950 b175 s175_20 (wheelSubrow_join r625 625 722 731 b175 s175_20 s175_20L0 (wheelSubrow_join r625 722 727 731 b175 s175_20 s175_20L1 s175_20L2)) (wheelSubrow_join r625 731 748 950 b175 s175_20 s175_20L3 (wheelSubrow_join r625 748 814 950 b175 s175_20 s175_20L4 s175_20L5)))
private theorem s175_21L0 : PrimeHeightJob (wheelSubrow r625 625 724) b175 s175_21 :=
  wheelSquare_price _ _ _ 724 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 724 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_21L1 : PrimeHeightJob (wheelSubrow r625 724 729) b175 s175_21 :=
  wheelSquare_price _ _ _ 729 (2*(LegendreP2.Interval.expPoint 32 (724*(1/2-r625.tau*s175_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 724 729 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_21L2 : PrimeHeightJob (wheelSubrow r625 729 732) b175 s175_21 :=
  wheelSquare_price _ _ _ 732 (2*(LegendreP2.Interval.expPoint 32 (729*(1/2-r625.tau*s175_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 729 732 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_21L3 : PrimeHeightJob (wheelSubrow r625 732 745) b175 s175_21 :=
  wheelSquare_price _ _ _ 745 (2*(LegendreP2.Interval.expPoint 32 (732*(1/2-r625.tau*s175_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 732 745 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_21L4 : PrimeHeightJob (wheelSubrow r625 745 796) b175 s175_21 :=
  wheelSquare_price _ _ _ 796 (2*(LegendreP2.Interval.expPoint 32 (745*(1/2-r625.tau*s175_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 745 796 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_21L5 : PrimeHeightJob (wheelSubrow r625 796 945) b175 s175_21 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (796*(1/2-r625.tau*s175_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 796 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_21L6 : PrimeHeightJob (wheelSubrow r625 945 950) b175 s175_21 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s175_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_21Paid : PrimeHeightJob r625 b175 s175_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 732 950 b175 s175_21 (wheelSubrow_join r625 625 724 732 b175 s175_21 s175_21L0 (wheelSubrow_join r625 724 729 732 b175 s175_21 s175_21L1 s175_21L2)) (wheelSubrow_join r625 732 796 950 b175 s175_21 (wheelSubrow_join r625 732 745 796 b175 s175_21 s175_21L3 s175_21L4) (wheelSubrow_join r625 796 945 950 b175 s175_21 s175_21L5 s175_21L6)))
private theorem s175_22L0 : PrimeHeightJob (wheelSubrow r625 625 726) b175 s175_22 :=
  wheelSquare_price _ _ _ 726 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 726 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_22L1 : PrimeHeightJob (wheelSubrow r625 726 731) b175 s175_22 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (726*(1/2-r625.tau*s175_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 726 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_22L2 : PrimeHeightJob (wheelSubrow r625 731 733) b175 s175_22 :=
  wheelSquare_price _ _ _ 733 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s175_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 733 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_22L3 : PrimeHeightJob (wheelSubrow r625 733 741) b175 s175_22 :=
  wheelSquare_price _ _ _ 741 (2*(LegendreP2.Interval.expPoint 32 (733*(1/2-r625.tau*s175_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 733 741 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_22L4 : PrimeHeightJob (wheelSubrow r625 741 774) b175 s175_22 :=
  wheelSquare_price _ _ _ 774 (2*(LegendreP2.Interval.expPoint 32 (741*(1/2-r625.tau*s175_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 741 774 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_22L5 : PrimeHeightJob (wheelSubrow r625 774 887) b175 s175_22 :=
  wheelSquare_price _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (774*(1/2-r625.tau*s175_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 774 887 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_22L6 : PrimeHeightJob (wheelSubrow r625 887 950) b175 s175_22 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s175_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 887 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_22Paid : PrimeHeightJob r625 b175 s175_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 733 950 b175 s175_22 (wheelSubrow_join r625 625 726 733 b175 s175_22 s175_22L0 (wheelSubrow_join r625 726 731 733 b175 s175_22 s175_22L1 s175_22L2)) (wheelSubrow_join r625 733 774 950 b175 s175_22 (wheelSubrow_join r625 733 741 774 b175 s175_22 s175_22L3 s175_22L4) (wheelSubrow_join r625 774 887 950 b175 s175_22 s175_22L5 s175_22L6)))
private theorem s175_23L0 : PrimeHeightJob (wheelSubrow r625 625 729) b175 s175_23 :=
  wheelSquare_price _ _ _ 729 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 729 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_23L1 : PrimeHeightJob (wheelSubrow r625 729 734) b175 s175_23 :=
  wheelSquare_price _ _ _ 734 (2*(LegendreP2.Interval.expPoint 32 (729*(1/2-r625.tau*s175_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 729 734 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_23L2 : PrimeHeightJob (wheelSubrow r625 734 739) b175 s175_23 :=
  wheelSquare_price _ _ _ 739 (2*(LegendreP2.Interval.expPoint 32 (734*(1/2-r625.tau*s175_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 734 739 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_23L3 : PrimeHeightJob (wheelSubrow r625 739 760) b175 s175_23 :=
  wheelSquare_price _ _ _ 760 (2*(LegendreP2.Interval.expPoint 32 (739*(1/2-r625.tau*s175_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 739 760 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_23L4 : PrimeHeightJob (wheelSubrow r625 760 839) b175 s175_23 :=
  wheelSquare_price _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (760*(1/2-r625.tau*s175_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 760 839 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_23L5 : PrimeHeightJob (wheelSubrow r625 839 950) b175 s175_23 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s175_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 839 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_23Paid : PrimeHeightJob r625 b175 s175_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 739 950 b175 s175_23 (wheelSubrow_join r625 625 729 739 b175 s175_23 s175_23L0 (wheelSubrow_join r625 729 734 739 b175 s175_23 s175_23L1 s175_23L2)) (wheelSubrow_join r625 739 760 950 b175 s175_23 s175_23L3 (wheelSubrow_join r625 760 839 950 b175 s175_23 s175_23L4 s175_23L5)))
private theorem s175_24L0 : PrimeHeightJob (wheelSubrow r625 625 731) b175 s175_24 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_24L1 : PrimeHeightJob (wheelSubrow r625 731 737) b175 s175_24 :=
  wheelSquare_price _ _ _ 737 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s175_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 737 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_24L2 : PrimeHeightJob (wheelSubrow r625 737 745) b175 s175_24 :=
  wheelSquare_price _ _ _ 745 (2*(LegendreP2.Interval.expPoint 32 (737*(1/2-r625.tau*s175_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 737 745 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_24L3 : PrimeHeightJob (wheelSubrow r625 745 778) b175 s175_24 :=
  wheelSquare_price _ _ _ 778 (2*(LegendreP2.Interval.expPoint 32 (745*(1/2-r625.tau*s175_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 745 778 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_24L4 : PrimeHeightJob (wheelSubrow r625 778 892) b175 s175_24 :=
  wheelSquare_price _ _ _ 892 (2*(LegendreP2.Interval.expPoint 32 (778*(1/2-r625.tau*s175_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 778 892 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_24L5 : PrimeHeightJob (wheelSubrow r625 892 950) b175 s175_24 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (892*(1/2-r625.tau*s175_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 892 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_24Paid : PrimeHeightJob r625 b175 s175_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 745 950 b175 s175_24 (wheelSubrow_join r625 625 731 745 b175 s175_24 s175_24L0 (wheelSubrow_join r625 731 737 745 b175 s175_24 s175_24L1 s175_24L2)) (wheelSubrow_join r625 745 778 950 b175 s175_24 s175_24L3 (wheelSubrow_join r625 778 892 950 b175 s175_24 s175_24L4 s175_24L5)))
private theorem s175_25L0 : PrimeHeightJob (wheelSubrow r625 625 733) b175 s175_25 :=
  wheelSquare_price _ _ _ 733 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 733 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_25L1 : PrimeHeightJob (wheelSubrow r625 733 739) b175 s175_25 :=
  wheelSquare_price _ _ _ 739 (2*(LegendreP2.Interval.expPoint 32 (733*(1/2-r625.tau*s175_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 733 739 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_25L2 : PrimeHeightJob (wheelSubrow r625 739 746) b175 s175_25 :=
  wheelSquare_price _ _ _ 746 (2*(LegendreP2.Interval.expPoint 32 (739*(1/2-r625.tau*s175_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 739 746 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_25L3 : PrimeHeightJob (wheelSubrow r625 746 775) b175 s175_25 :=
  wheelSquare_price _ _ _ 775 (2*(LegendreP2.Interval.expPoint 32 (746*(1/2-r625.tau*s175_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 746 775 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_25L4 : PrimeHeightJob (wheelSubrow r625 775 879) b175 s175_25 :=
  wheelSquare_price _ _ _ 879 (2*(LegendreP2.Interval.expPoint 32 (775*(1/2-r625.tau*s175_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 775 879 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_25L5 : PrimeHeightJob (wheelSubrow r625 879 950) b175 s175_25 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (879*(1/2-r625.tau*s175_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 879 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_25Paid : PrimeHeightJob r625 b175 s175_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 746 950 b175 s175_25 (wheelSubrow_join r625 625 733 746 b175 s175_25 s175_25L0 (wheelSubrow_join r625 733 739 746 b175 s175_25 s175_25L1 s175_25L2)) (wheelSubrow_join r625 746 775 950 b175 s175_25 s175_25L3 (wheelSubrow_join r625 775 879 950 b175 s175_25 s175_25L4 s175_25L5)))
private theorem s175_26L0 : PrimeHeightJob (wheelSubrow r625 625 735) b175 s175_26 :=
  wheelSquare_price _ _ _ 735 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 735 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_26L1 : PrimeHeightJob (wheelSubrow r625 735 741) b175 s175_26 :=
  wheelSquare_price _ _ _ 741 (2*(LegendreP2.Interval.expPoint 32 (735*(1/2-r625.tau*s175_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 735 741 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_26L2 : PrimeHeightJob (wheelSubrow r625 741 747) b175 s175_26 :=
  wheelSquare_price _ _ _ 747 (2*(LegendreP2.Interval.expPoint 32 (741*(1/2-r625.tau*s175_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 741 747 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_26L3 : PrimeHeightJob (wheelSubrow r625 747 772) b175 s175_26 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (747*(1/2-r625.tau*s175_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 747 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_26L4 : PrimeHeightJob (wheelSubrow r625 772 864) b175 s175_26 :=
  wheelSquare_price _ _ _ 864 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s175_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 864 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_26L5 : PrimeHeightJob (wheelSubrow r625 864 950) b175 s175_26 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (864*(1/2-r625.tau*s175_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 864 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_26Paid : PrimeHeightJob r625 b175 s175_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 747 950 b175 s175_26 (wheelSubrow_join r625 625 735 747 b175 s175_26 s175_26L0 (wheelSubrow_join r625 735 741 747 b175 s175_26 s175_26L1 s175_26L2)) (wheelSubrow_join r625 747 772 950 b175 s175_26 s175_26L3 (wheelSubrow_join r625 772 864 950 b175 s175_26 s175_26L4 s175_26L5)))
private theorem s175_27L0 : PrimeHeightJob (wheelSubrow r625 625 737) b175 s175_27 :=
  wheelSquare_price _ _ _ 737 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 737 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_27L1 : PrimeHeightJob (wheelSubrow r625 737 743) b175 s175_27 :=
  wheelSquare_price _ _ _ 743 (2*(LegendreP2.Interval.expPoint 32 (737*(1/2-r625.tau*s175_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 737 743 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_27L2 : PrimeHeightJob (wheelSubrow r625 743 748) b175 s175_27 :=
  wheelSquare_price _ _ _ 748 (2*(LegendreP2.Interval.expPoint 32 (743*(1/2-r625.tau*s175_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 743 748 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_27L3 : PrimeHeightJob (wheelSubrow r625 748 769) b175 s175_27 :=
  wheelSquare_price _ _ _ 769 (2*(LegendreP2.Interval.expPoint 32 (748*(1/2-r625.tau*s175_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 748 769 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_27L4 : PrimeHeightJob (wheelSubrow r625 769 848) b175 s175_27 :=
  wheelSquare_price _ _ _ 848 (2*(LegendreP2.Interval.expPoint 32 (769*(1/2-r625.tau*s175_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 769 848 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_27L5 : PrimeHeightJob (wheelSubrow r625 848 950) b175 s175_27 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (848*(1/2-r625.tau*s175_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 848 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_27Paid : PrimeHeightJob r625 b175 s175_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 748 950 b175 s175_27 (wheelSubrow_join r625 625 737 748 b175 s175_27 s175_27L0 (wheelSubrow_join r625 737 743 748 b175 s175_27 s175_27L1 s175_27L2)) (wheelSubrow_join r625 748 769 950 b175 s175_27 s175_27L3 (wheelSubrow_join r625 769 848 950 b175 s175_27 s175_27L4 s175_27L5)))
private theorem s175_28L0 : PrimeHeightJob (wheelSubrow r625 625 738) b175 s175_28 :=
  wheelSquare_price _ _ _ 738 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 738 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_28L1 : PrimeHeightJob (wheelSubrow r625 738 745) b175 s175_28 :=
  wheelSquare_price _ _ _ 745 (2*(LegendreP2.Interval.expPoint 32 (738*(1/2-r625.tau*s175_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 738 745 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_28L2 : PrimeHeightJob (wheelSubrow r625 745 753) b175 s175_28 :=
  wheelSquare_price _ _ _ 753 (2*(LegendreP2.Interval.expPoint 32 (745*(1/2-r625.tau*s175_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 745 753 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_28L3 : PrimeHeightJob (wheelSubrow r625 753 786) b175 s175_28 :=
  wheelSquare_price _ _ _ 786 (2*(LegendreP2.Interval.expPoint 32 (753*(1/2-r625.tau*s175_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 753 786 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_28L4 : PrimeHeightJob (wheelSubrow r625 786 900) b175 s175_28 :=
  wheelSquare_price _ _ _ 900 (2*(LegendreP2.Interval.expPoint 32 (786*(1/2-r625.tau*s175_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 786 900 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_28L5 : PrimeHeightJob (wheelSubrow r625 900 950) b175 s175_28 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (900*(1/2-r625.tau*s175_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 900 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_28Paid : PrimeHeightJob r625 b175 s175_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 753 950 b175 s175_28 (wheelSubrow_join r625 625 738 753 b175 s175_28 s175_28L0 (wheelSubrow_join r625 738 745 753 b175 s175_28 s175_28L1 s175_28L2)) (wheelSubrow_join r625 753 786 950 b175 s175_28 s175_28L3 (wheelSubrow_join r625 786 900 950 b175 s175_28 s175_28L4 s175_28L5)))
private theorem s175_29L0 : PrimeHeightJob (wheelSubrow r625 625 738) b175 s175_29 :=
  wheelSquare_price _ _ _ 738 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 738 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_29L1 : PrimeHeightJob (wheelSubrow r625 738 745) b175 s175_29 :=
  wheelSquare_price _ _ _ 745 (2*(LegendreP2.Interval.expPoint 32 (738*(1/2-r625.tau*s175_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 738 745 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_29L2 : PrimeHeightJob (wheelSubrow r625 745 748) b175 s175_29 :=
  wheelSquare_price _ _ _ 748 (2*(LegendreP2.Interval.expPoint 32 (745*(1/2-r625.tau*s175_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 745 748 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_29L3 : PrimeHeightJob (wheelSubrow r625 748 761) b175 s175_29 :=
  wheelSquare_price _ _ _ 761 (2*(LegendreP2.Interval.expPoint 32 (748*(1/2-r625.tau*s175_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 748 761 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_29L4 : PrimeHeightJob (wheelSubrow r625 761 813) b175 s175_29 :=
  wheelSquare_price _ _ _ 813 (2*(LegendreP2.Interval.expPoint 32 (761*(1/2-r625.tau*s175_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 761 813 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_29L5 : PrimeHeightJob (wheelSubrow r625 813 950) b175 s175_29 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (813*(1/2-r625.tau*s175_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 813 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_29Paid : PrimeHeightJob r625 b175 s175_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 748 950 b175 s175_29 (wheelSubrow_join r625 625 738 748 b175 s175_29 s175_29L0 (wheelSubrow_join r625 738 745 748 b175 s175_29 s175_29L1 s175_29L2)) (wheelSubrow_join r625 748 761 950 b175 s175_29 s175_29L3 (wheelSubrow_join r625 761 813 950 b175 s175_29 s175_29L4 s175_29L5)))
private theorem s175_30L0 : PrimeHeightJob (wheelSubrow r625 625 740) b175 s175_30 :=
  wheelSquare_price _ _ _ 740 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 740 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_30L1 : PrimeHeightJob (wheelSubrow r625 740 747) b175 s175_30 :=
  wheelSquare_price _ _ _ 747 (2*(LegendreP2.Interval.expPoint 32 (740*(1/2-r625.tau*s175_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 740 747 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_30L2 : PrimeHeightJob (wheelSubrow r625 747 754) b175 s175_30 :=
  wheelSquare_price _ _ _ 754 (2*(LegendreP2.Interval.expPoint 32 (747*(1/2-r625.tau*s175_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 747 754 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_30L3 : PrimeHeightJob (wheelSubrow r625 754 783) b175 s175_30 :=
  wheelSquare_price _ _ _ 783 (2*(LegendreP2.Interval.expPoint 32 (754*(1/2-r625.tau*s175_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 754 783 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_30L4 : PrimeHeightJob (wheelSubrow r625 783 886) b175 s175_30 :=
  wheelSquare_price _ _ _ 886 (2*(LegendreP2.Interval.expPoint 32 (783*(1/2-r625.tau*s175_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 783 886 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_30L5 : PrimeHeightJob (wheelSubrow r625 886 950) b175 s175_30 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (886*(1/2-r625.tau*s175_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 886 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_30Paid : PrimeHeightJob r625 b175 s175_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 754 950 b175 s175_30 (wheelSubrow_join r625 625 740 754 b175 s175_30 s175_30L0 (wheelSubrow_join r625 740 747 754 b175 s175_30 s175_30L1 s175_30L2)) (wheelSubrow_join r625 754 783 950 b175 s175_30 s175_30L3 (wheelSubrow_join r625 783 886 950 b175 s175_30 s175_30L4 s175_30L5)))
private theorem s175_31L0 : PrimeHeightJob (wheelSubrow r625 625 740) b175 s175_31 :=
  wheelSquare_price _ _ _ 740 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s175_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 740 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_31L1 : PrimeHeightJob (wheelSubrow r625 740 747) b175 s175_31 :=
  wheelSquare_price _ _ _ 747 (2*(LegendreP2.Interval.expPoint 32 (740*(1/2-r625.tau*s175_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 740 747 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s175_31L2 : PrimeHeightJob (wheelSubrow r625 747 749) b175 s175_31 :=
  wheelSquare_price _ _ _ 749 (2*(LegendreP2.Interval.expPoint 32 (747*(1/2-r625.tau*s175_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 747 749 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_31L3 : PrimeHeightJob (wheelSubrow r625 749 758) b175 s175_31 :=
  wheelSquare_price _ _ _ 758 (2*(LegendreP2.Interval.expPoint 32 (749*(1/2-r625.tau*s175_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 749 758 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_31L4 : PrimeHeightJob (wheelSubrow r625 758 794) b175 s175_31 :=
  wheelSquare_price _ _ _ 794 (2*(LegendreP2.Interval.expPoint 32 (758*(1/2-r625.tau*s175_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 758 794 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_31L5 : PrimeHeightJob (wheelSubrow r625 794 915) b175 s175_31 :=
  wheelSquare_price _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (794*(1/2-r625.tau*s175_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 794 915 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s175_31L6 : PrimeHeightJob (wheelSubrow r625 915 950) b175 s175_31 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s175_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 915 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s175_31Paid : PrimeHeightJob r625 b175 s175_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 749 950 b175 s175_31 (wheelSubrow_join r625 625 740 749 b175 s175_31 s175_31L0 (wheelSubrow_join r625 740 747 749 b175 s175_31 s175_31L1 s175_31L2)) (wheelSubrow_join r625 749 794 950 b175 s175_31 (wheelSubrow_join r625 749 758 794 b175 s175_31 s175_31L3 s175_31L4) (wheelSubrow_join r625 794 915 950 b175 s175_31 s175_31L5 s175_31L6)))
theorem complete175 : (∀ e∈b175.block.steps, PrimeHeightJob r625 b175 e) ∧ OscillationJob r625 b175 := by
  constructor
  · intro e he
    change e∈[s175_0,s175_1,s175_2,s175_3,s175_4,s175_5,s175_6,s175_7,s175_8,s175_9,s175_10,s175_11,s175_12,s175_13,s175_14,s175_15,s175_16,s175_17,s175_18,s175_19,s175_20,s175_21,s175_22,s175_23,s175_24,s175_25,s175_26,s175_27,s175_28,s175_29,s175_30,s175_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s175_0Paid
    · exact s175_1Paid
    · exact s175_2Paid
    · exact s175_3Paid
    · exact s175_4Paid
    · exact s175_5Paid
    · exact s175_6Paid
    · exact s175_7Paid
    · exact s175_8Paid
    · exact s175_9Paid
    · exact s175_10Paid
    · exact s175_11Paid
    · exact s175_12Paid
    · exact s175_13Paid
    · exact s175_14Paid
    · exact s175_15Paid
    · exact s175_16Paid
    · exact s175_17Paid
    · exact s175_18Paid
    · exact s175_19Paid
    · exact s175_20Paid
    · exact s175_21Paid
    · exact s175_22Paid
    · exact s175_23Paid
    · exact s175_24Paid
    · exact s175_25Paid
    · exact s175_26Paid
    · exact s175_27Paid
    · exact s175_28Paid
    · exact s175_29Paid
    · exact s175_30Paid
    · exact s175_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b175.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete175
private theorem s176_0L0 : PrimeHeightJob (wheelSubrow r625 625 742) b176 s176_0 :=
  wheelSquare_price _ _ _ 742 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 742 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_0L1 : PrimeHeightJob (wheelSubrow r625 742 749) b176 s176_0 :=
  wheelSquare_price _ _ _ 749 (2*(LegendreP2.Interval.expPoint 32 (742*(1/2-r625.tau*s176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 742 749 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_0L2 : PrimeHeightJob (wheelSubrow r625 749 754) b176 s176_0 :=
  wheelSquare_price _ _ _ 754 (2*(LegendreP2.Interval.expPoint 32 (749*(1/2-r625.tau*s176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 749 754 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_0L3 : PrimeHeightJob (wheelSubrow r625 754 775) b176 s176_0 :=
  wheelSquare_price _ _ _ 775 (2*(LegendreP2.Interval.expPoint 32 (754*(1/2-r625.tau*s176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 754 775 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_0L4 : PrimeHeightJob (wheelSubrow r625 775 855) b176 s176_0 :=
  wheelSquare_price _ _ _ 855 (2*(LegendreP2.Interval.expPoint 32 (775*(1/2-r625.tau*s176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 775 855 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_0L5 : PrimeHeightJob (wheelSubrow r625 855 950) b176 s176_0 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (855*(1/2-r625.tau*s176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 855 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_0Paid : PrimeHeightJob r625 b176 s176_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 754 950 b176 s176_0 (wheelSubrow_join r625 625 742 754 b176 s176_0 s176_0L0 (wheelSubrow_join r625 742 749 754 b176 s176_0 s176_0L1 s176_0L2)) (wheelSubrow_join r625 754 775 950 b176 s176_0 s176_0L3 (wheelSubrow_join r625 775 855 950 b176 s176_0 s176_0L4 s176_0L5)))
private theorem s176_1L0 : PrimeHeightJob (wheelSubrow r625 625 743) b176 s176_1 :=
  wheelSquare_price _ _ _ 743 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 743 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_1L1 : PrimeHeightJob (wheelSubrow r625 743 751) b176 s176_1 :=
  wheelSquare_price _ _ _ 751 (2*(LegendreP2.Interval.expPoint 32 (743*(1/2-r625.tau*s176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 743 751 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_1L2 : PrimeHeightJob (wheelSubrow r625 751 760) b176 s176_1 :=
  wheelSquare_price _ _ _ 760 (2*(LegendreP2.Interval.expPoint 32 (751*(1/2-r625.tau*s176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 751 760 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_1L3 : PrimeHeightJob (wheelSubrow r625 760 796) b176 s176_1 :=
  wheelSquare_price _ _ _ 796 (2*(LegendreP2.Interval.expPoint 32 (760*(1/2-r625.tau*s176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 760 796 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_1L4 : PrimeHeightJob (wheelSubrow r625 796 918) b176 s176_1 :=
  wheelSquare_price _ _ _ 918 (2*(LegendreP2.Interval.expPoint 32 (796*(1/2-r625.tau*s176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 796 918 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_1L5 : PrimeHeightJob (wheelSubrow r625 918 950) b176 s176_1 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (918*(1/2-r625.tau*s176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 918 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_1Paid : PrimeHeightJob r625 b176 s176_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 760 950 b176 s176_1 (wheelSubrow_join r625 625 743 760 b176 s176_1 s176_1L0 (wheelSubrow_join r625 743 751 760 b176 s176_1 s176_1L1 s176_1L2)) (wheelSubrow_join r625 760 796 950 b176 s176_1 s176_1L3 (wheelSubrow_join r625 796 918 950 b176 s176_1 s176_1L4 s176_1L5)))
private theorem s176_2L0 : PrimeHeightJob (wheelSubrow r625 625 744) b176 s176_2 :=
  wheelSquare_price _ _ _ 744 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 744 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_2L1 : PrimeHeightJob (wheelSubrow r625 744 751) b176 s176_2 :=
  wheelSquare_price _ _ _ 751 (2*(LegendreP2.Interval.expPoint 32 (744*(1/2-r625.tau*s176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 744 751 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_2L2 : PrimeHeightJob (wheelSubrow r625 751 755) b176 s176_2 :=
  wheelSquare_price _ _ _ 755 (2*(LegendreP2.Interval.expPoint 32 (751*(1/2-r625.tau*s176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 751 755 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_2L3 : PrimeHeightJob (wheelSubrow r625 755 772) b176 s176_2 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (755*(1/2-r625.tau*s176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 755 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_2L4 : PrimeHeightJob (wheelSubrow r625 772 838) b176 s176_2 :=
  wheelSquare_price _ _ _ 838 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 838 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_2L5 : PrimeHeightJob (wheelSubrow r625 838 950) b176 s176_2 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (838*(1/2-r625.tau*s176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 838 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_2Paid : PrimeHeightJob r625 b176 s176_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 755 950 b176 s176_2 (wheelSubrow_join r625 625 744 755 b176 s176_2 s176_2L0 (wheelSubrow_join r625 744 751 755 b176 s176_2 s176_2L1 s176_2L2)) (wheelSubrow_join r625 755 772 950 b176 s176_2 s176_2L3 (wheelSubrow_join r625 772 838 950 b176 s176_2 s176_2L4 s176_2L5)))
private theorem s176_3L0 : PrimeHeightJob (wheelSubrow r625 625 745) b176 s176_3 :=
  wheelSquare_price _ _ _ 745 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 745 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_3L1 : PrimeHeightJob (wheelSubrow r625 745 753) b176 s176_3 :=
  wheelSquare_price _ _ _ 753 (2*(LegendreP2.Interval.expPoint 32 (745*(1/2-r625.tau*s176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 745 753 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_3L2 : PrimeHeightJob (wheelSubrow r625 753 760) b176 s176_3 :=
  wheelSquare_price _ _ _ 760 (2*(LegendreP2.Interval.expPoint 32 (753*(1/2-r625.tau*s176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 753 760 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_3L3 : PrimeHeightJob (wheelSubrow r625 760 789) b176 s176_3 :=
  wheelSquare_price _ _ _ 789 (2*(LegendreP2.Interval.expPoint 32 (760*(1/2-r625.tau*s176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 760 789 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_3L4 : PrimeHeightJob (wheelSubrow r625 789 893) b176 s176_3 :=
  wheelSquare_price _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (789*(1/2-r625.tau*s176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 789 893 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_3L5 : PrimeHeightJob (wheelSubrow r625 893 950) b176 s176_3 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 893 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_3Paid : PrimeHeightJob r625 b176 s176_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 760 950 b176 s176_3 (wheelSubrow_join r625 625 745 760 b176 s176_3 s176_3L0 (wheelSubrow_join r625 745 753 760 b176 s176_3 s176_3L1 s176_3L2)) (wheelSubrow_join r625 760 789 950 b176 s176_3 s176_3L3 (wheelSubrow_join r625 789 893 950 b176 s176_3 s176_3L4 s176_3L5)))
private theorem s176_4L0 : PrimeHeightJob (wheelSubrow r625 625 747) b176 s176_4 :=
  wheelSquare_price _ _ _ 747 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 747 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_4L1 : PrimeHeightJob (wheelSubrow r625 747 755) b176 s176_4 :=
  wheelSquare_price _ _ _ 755 (2*(LegendreP2.Interval.expPoint 32 (747*(1/2-r625.tau*s176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 747 755 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_4L2 : PrimeHeightJob (wheelSubrow r625 755 761) b176 s176_4 :=
  wheelSquare_price _ _ _ 761 (2*(LegendreP2.Interval.expPoint 32 (755*(1/2-r625.tau*s176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 755 761 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_4L3 : PrimeHeightJob (wheelSubrow r625 761 786) b176 s176_4 :=
  wheelSquare_price _ _ _ 786 (2*(LegendreP2.Interval.expPoint 32 (761*(1/2-r625.tau*s176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 761 786 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_4L4 : PrimeHeightJob (wheelSubrow r625 786 878) b176 s176_4 :=
  wheelSquare_price _ _ _ 878 (2*(LegendreP2.Interval.expPoint 32 (786*(1/2-r625.tau*s176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 786 878 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_4L5 : PrimeHeightJob (wheelSubrow r625 878 950) b176 s176_4 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (878*(1/2-r625.tau*s176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 878 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_4Paid : PrimeHeightJob r625 b176 s176_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 761 950 b176 s176_4 (wheelSubrow_join r625 625 747 761 b176 s176_4 s176_4L0 (wheelSubrow_join r625 747 755 761 b176 s176_4 s176_4L1 s176_4L2)) (wheelSubrow_join r625 761 786 950 b176 s176_4 s176_4L3 (wheelSubrow_join r625 786 878 950 b176 s176_4 s176_4L4 s176_4L5)))
private theorem s176_5L0 : PrimeHeightJob (wheelSubrow r625 625 749) b176 s176_5 :=
  wheelSquare_price _ _ _ 749 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 749 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_5L1 : PrimeHeightJob (wheelSubrow r625 749 757) b176 s176_5 :=
  wheelSquare_price _ _ _ 757 (2*(LegendreP2.Interval.expPoint 32 (749*(1/2-r625.tau*s176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 749 757 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_5L2 : PrimeHeightJob (wheelSubrow r625 757 761) b176 s176_5 :=
  wheelSquare_price _ _ _ 761 (2*(LegendreP2.Interval.expPoint 32 (757*(1/2-r625.tau*s176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 757 761 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_5L3 : PrimeHeightJob (wheelSubrow r625 761 778) b176 s176_5 :=
  wheelSquare_price _ _ _ 778 (2*(LegendreP2.Interval.expPoint 32 (761*(1/2-r625.tau*s176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 761 778 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_5L4 : PrimeHeightJob (wheelSubrow r625 778 844) b176 s176_5 :=
  wheelSquare_price _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (778*(1/2-r625.tau*s176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 778 844 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_5L5 : PrimeHeightJob (wheelSubrow r625 844 950) b176 s176_5 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 844 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_5Paid : PrimeHeightJob r625 b176 s176_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 761 950 b176 s176_5 (wheelSubrow_join r625 625 749 761 b176 s176_5 s176_5L0 (wheelSubrow_join r625 749 757 761 b176 s176_5 s176_5L1 s176_5L2)) (wheelSubrow_join r625 761 778 950 b176 s176_5 s176_5L3 (wheelSubrow_join r625 778 844 950 b176 s176_5 s176_5L4 s176_5L5)))
private theorem s176_6L0 : PrimeHeightJob (wheelSubrow r625 625 750) b176 s176_6 :=
  wheelSquare_price _ _ _ 750 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 750 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_6L1 : PrimeHeightJob (wheelSubrow r625 750 759) b176 s176_6 :=
  wheelSquare_price _ _ _ 759 (2*(LegendreP2.Interval.expPoint 32 (750*(1/2-r625.tau*s176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 750 759 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_6L2 : PrimeHeightJob (wheelSubrow r625 759 761) b176 s176_6 :=
  wheelSquare_price _ _ _ 761 (2*(LegendreP2.Interval.expPoint 32 (759*(1/2-r625.tau*s176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 759 761 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_6L3 : PrimeHeightJob (wheelSubrow r625 761 770) b176 s176_6 :=
  wheelSquare_price _ _ _ 770 (2*(LegendreP2.Interval.expPoint 32 (761*(1/2-r625.tau*s176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 761 770 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_6L4 : PrimeHeightJob (wheelSubrow r625 770 807) b176 s176_6 :=
  wheelSquare_price _ _ _ 807 (2*(LegendreP2.Interval.expPoint 32 (770*(1/2-r625.tau*s176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 770 807 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_6L5 : PrimeHeightJob (wheelSubrow r625 807 931) b176 s176_6 :=
  wheelSquare_price _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (807*(1/2-r625.tau*s176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 807 931 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_6L6 : PrimeHeightJob (wheelSubrow r625 931 950) b176 s176_6 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 931 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_6Paid : PrimeHeightJob r625 b176 s176_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 761 950 b176 s176_6 (wheelSubrow_join r625 625 750 761 b176 s176_6 s176_6L0 (wheelSubrow_join r625 750 759 761 b176 s176_6 s176_6L1 s176_6L2)) (wheelSubrow_join r625 761 807 950 b176 s176_6 (wheelSubrow_join r625 761 770 807 b176 s176_6 s176_6L3 s176_6L4) (wheelSubrow_join r625 807 931 950 b176 s176_6 s176_6L5 s176_6L6)))
private theorem s176_7L0 : PrimeHeightJob (wheelSubrow r625 625 754) b176 s176_7 :=
  wheelSquare_price _ _ _ 754 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 754 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_7L1 : PrimeHeightJob (wheelSubrow r625 754 763) b176 s176_7 :=
  wheelSquare_price _ _ _ 763 (2*(LegendreP2.Interval.expPoint 32 (754*(1/2-r625.tau*s176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 754 763 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_7L2 : PrimeHeightJob (wheelSubrow r625 763 772) b176 s176_7 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (763*(1/2-r625.tau*s176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 763 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_7L3 : PrimeHeightJob (wheelSubrow r625 772 808) b176 s176_7 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_7L4 : PrimeHeightJob (wheelSubrow r625 808 931) b176 s176_7 :=
  wheelSquare_price _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 931 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_7L5 : PrimeHeightJob (wheelSubrow r625 931 950) b176 s176_7 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 931 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_7Paid : PrimeHeightJob r625 b176 s176_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 772 950 b176 s176_7 (wheelSubrow_join r625 625 754 772 b176 s176_7 s176_7L0 (wheelSubrow_join r625 754 763 772 b176 s176_7 s176_7L1 s176_7L2)) (wheelSubrow_join r625 772 808 950 b176 s176_7 s176_7L3 (wheelSubrow_join r625 808 931 950 b176 s176_7 s176_7L4 s176_7L5)))
private theorem s176_8L0 : PrimeHeightJob (wheelSubrow r625 625 756) b176 s176_8 :=
  wheelSquare_price _ _ _ 756 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 756 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_8L1 : PrimeHeightJob (wheelSubrow r625 756 765) b176 s176_8 :=
  wheelSquare_price _ _ _ 765 (2*(LegendreP2.Interval.expPoint 32 (756*(1/2-r625.tau*s176_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 756 765 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_8L2 : PrimeHeightJob (wheelSubrow r625 765 772) b176 s176_8 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (765*(1/2-r625.tau*s176_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 765 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_8L3 : PrimeHeightJob (wheelSubrow r625 772 801) b176 s176_8 :=
  wheelSquare_price _ _ _ 801 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s176_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 801 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_8L4 : PrimeHeightJob (wheelSubrow r625 801 905) b176 s176_8 :=
  wheelSquare_price _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (801*(1/2-r625.tau*s176_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 801 905 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_8L5 : PrimeHeightJob (wheelSubrow r625 905 950) b176 s176_8 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s176_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 905 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_8Paid : PrimeHeightJob r625 b176 s176_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 772 950 b176 s176_8 (wheelSubrow_join r625 625 756 772 b176 s176_8 s176_8L0 (wheelSubrow_join r625 756 765 772 b176 s176_8 s176_8L1 s176_8L2)) (wheelSubrow_join r625 772 801 950 b176 s176_8 s176_8L3 (wheelSubrow_join r625 801 905 950 b176 s176_8 s176_8L4 s176_8L5)))
private theorem s176_9L0 : PrimeHeightJob (wheelSubrow r625 625 757) b176 s176_9 :=
  wheelSquare_price _ _ _ 757 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 757 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_9L1 : PrimeHeightJob (wheelSubrow r625 757 767) b176 s176_9 :=
  wheelSquare_price _ _ _ 767 (2*(LegendreP2.Interval.expPoint 32 (757*(1/2-r625.tau*s176_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 757 767 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_9L2 : PrimeHeightJob (wheelSubrow r625 767 772) b176 s176_9 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (767*(1/2-r625.tau*s176_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 767 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_9L3 : PrimeHeightJob (wheelSubrow r625 772 793) b176 s176_9 :=
  wheelSquare_price _ _ _ 793 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s176_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 793 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_9L4 : PrimeHeightJob (wheelSubrow r625 793 873) b176 s176_9 :=
  wheelSquare_price _ _ _ 873 (2*(LegendreP2.Interval.expPoint 32 (793*(1/2-r625.tau*s176_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 793 873 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_9L5 : PrimeHeightJob (wheelSubrow r625 873 950) b176 s176_9 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (873*(1/2-r625.tau*s176_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 873 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_9Paid : PrimeHeightJob r625 b176 s176_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 772 950 b176 s176_9 (wheelSubrow_join r625 625 757 772 b176 s176_9 s176_9L0 (wheelSubrow_join r625 757 767 772 b176 s176_9 s176_9L1 s176_9L2)) (wheelSubrow_join r625 772 793 950 b176 s176_9 s176_9L3 (wheelSubrow_join r625 793 873 950 b176 s176_9 s176_9L4 s176_9L5)))
private theorem s176_10L0 : PrimeHeightJob (wheelSubrow r625 625 759) b176 s176_10 :=
  wheelSquare_price _ _ _ 759 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 759 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_10L1 : PrimeHeightJob (wheelSubrow r625 759 769) b176 s176_10 :=
  wheelSquare_price _ _ _ 769 (2*(LegendreP2.Interval.expPoint 32 (759*(1/2-r625.tau*s176_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 759 769 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_10L2 : PrimeHeightJob (wheelSubrow r625 769 772) b176 s176_10 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (769*(1/2-r625.tau*s176_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 769 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_10L3 : PrimeHeightJob (wheelSubrow r625 772 785) b176 s176_10 :=
  wheelSquare_price _ _ _ 785 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s176_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 785 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_10L4 : PrimeHeightJob (wheelSubrow r625 785 837) b176 s176_10 :=
  wheelSquare_price _ _ _ 837 (2*(LegendreP2.Interval.expPoint 32 (785*(1/2-r625.tau*s176_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 785 837 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_10L5 : PrimeHeightJob (wheelSubrow r625 837 950) b176 s176_10 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (837*(1/2-r625.tau*s176_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 837 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_10Paid : PrimeHeightJob r625 b176 s176_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 772 950 b176 s176_10 (wheelSubrow_join r625 625 759 772 b176 s176_10 s176_10L0 (wheelSubrow_join r625 759 769 772 b176 s176_10 s176_10L1 s176_10L2)) (wheelSubrow_join r625 772 785 950 b176 s176_10 s176_10L3 (wheelSubrow_join r625 785 837 950 b176 s176_10 s176_10L4 s176_10L5)))
private theorem s176_11L0 : PrimeHeightJob (wheelSubrow r625 625 761) b176 s176_11 :=
  wheelSquare_price _ _ _ 761 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 761 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_11L1 : PrimeHeightJob (wheelSubrow r625 761 772) b176 s176_11 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (761*(1/2-r625.tau*s176_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 761 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_11L2 : PrimeHeightJob (wheelSubrow r625 772 777) b176 s176_11 :=
  wheelSquare_price _ _ _ 777 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s176_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 777 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_11L3 : PrimeHeightJob (wheelSubrow r625 777 798) b176 s176_11 :=
  wheelSquare_price _ _ _ 798 (2*(LegendreP2.Interval.expPoint 32 (777*(1/2-r625.tau*s176_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 777 798 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_11L4 : PrimeHeightJob (wheelSubrow r625 798 878) b176 s176_11 :=
  wheelSquare_price _ _ _ 878 (2*(LegendreP2.Interval.expPoint 32 (798*(1/2-r625.tau*s176_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 798 878 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_11L5 : PrimeHeightJob (wheelSubrow r625 878 950) b176 s176_11 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (878*(1/2-r625.tau*s176_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 878 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_11Paid : PrimeHeightJob r625 b176 s176_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 777 950 b176 s176_11 (wheelSubrow_join r625 625 761 777 b176 s176_11 s176_11L0 (wheelSubrow_join r625 761 772 777 b176 s176_11 s176_11L1 s176_11L2)) (wheelSubrow_join r625 777 798 950 b176 s176_11 s176_11L3 (wheelSubrow_join r625 798 878 950 b176 s176_11 s176_11L4 s176_11L5)))
private theorem s176_12L0 : PrimeHeightJob (wheelSubrow r625 625 764) b176 s176_12 :=
  wheelSquare_price _ _ _ 764 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 764 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_12L1 : PrimeHeightJob (wheelSubrow r625 764 775) b176 s176_12 :=
  wheelSquare_price _ _ _ 775 (2*(LegendreP2.Interval.expPoint 32 (764*(1/2-r625.tau*s176_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 764 775 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_12L2 : PrimeHeightJob (wheelSubrow r625 775 782) b176 s176_12 :=
  wheelSquare_price _ _ _ 782 (2*(LegendreP2.Interval.expPoint 32 (775*(1/2-r625.tau*s176_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 775 782 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_12L3 : PrimeHeightJob (wheelSubrow r625 782 811) b176 s176_12 :=
  wheelSquare_price _ _ _ 811 (2*(LegendreP2.Interval.expPoint 32 (782*(1/2-r625.tau*s176_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 782 811 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_12L4 : PrimeHeightJob (wheelSubrow r625 811 916) b176 s176_12 :=
  wheelSquare_price _ _ _ 916 (2*(LegendreP2.Interval.expPoint 32 (811*(1/2-r625.tau*s176_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 811 916 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_12L5 : PrimeHeightJob (wheelSubrow r625 916 950) b176 s176_12 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (916*(1/2-r625.tau*s176_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 916 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_12Paid : PrimeHeightJob r625 b176 s176_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 782 950 b176 s176_12 (wheelSubrow_join r625 625 764 782 b176 s176_12 s176_12L0 (wheelSubrow_join r625 764 775 782 b176 s176_12 s176_12L1 s176_12L2)) (wheelSubrow_join r625 782 811 950 b176 s176_12 s176_12L3 (wheelSubrow_join r625 811 916 950 b176 s176_12 s176_12L4 s176_12L5)))
private theorem s176_13L0 : PrimeHeightJob (wheelSubrow r625 625 766) b176 s176_13 :=
  wheelSquare_price _ _ _ 766 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 766 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_13L1 : PrimeHeightJob (wheelSubrow r625 766 777) b176 s176_13 :=
  wheelSquare_price _ _ _ 777 (2*(LegendreP2.Interval.expPoint 32 (766*(1/2-r625.tau*s176_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 766 777 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_13L2 : PrimeHeightJob (wheelSubrow r625 777 782) b176 s176_13 :=
  wheelSquare_price _ _ _ 782 (2*(LegendreP2.Interval.expPoint 32 (777*(1/2-r625.tau*s176_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 777 782 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_13L3 : PrimeHeightJob (wheelSubrow r625 782 803) b176 s176_13 :=
  wheelSquare_price _ _ _ 803 (2*(LegendreP2.Interval.expPoint 32 (782*(1/2-r625.tau*s176_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 782 803 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_13L4 : PrimeHeightJob (wheelSubrow r625 803 883) b176 s176_13 :=
  wheelSquare_price _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (803*(1/2-r625.tau*s176_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 803 883 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_13L5 : PrimeHeightJob (wheelSubrow r625 883 950) b176 s176_13 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s176_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 883 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_13Paid : PrimeHeightJob r625 b176 s176_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 782 950 b176 s176_13 (wheelSubrow_join r625 625 766 782 b176 s176_13 s176_13L0 (wheelSubrow_join r625 766 777 782 b176 s176_13 s176_13L1 s176_13L2)) (wheelSubrow_join r625 782 803 950 b176 s176_13 s176_13L3 (wheelSubrow_join r625 803 883 950 b176 s176_13 s176_13L4 s176_13L5)))
private theorem s176_14L0 : PrimeHeightJob (wheelSubrow r625 625 767) b176 s176_14 :=
  wheelSquare_price _ _ _ 767 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 767 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_14L1 : PrimeHeightJob (wheelSubrow r625 767 779) b176 s176_14 :=
  wheelSquare_price _ _ _ 779 (2*(LegendreP2.Interval.expPoint 32 (767*(1/2-r625.tau*s176_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 767 779 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_14L2 : PrimeHeightJob (wheelSubrow r625 779 782) b176 s176_14 :=
  wheelSquare_price _ _ _ 782 (2*(LegendreP2.Interval.expPoint 32 (779*(1/2-r625.tau*s176_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 779 782 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_14L3 : PrimeHeightJob (wheelSubrow r625 782 795) b176 s176_14 :=
  wheelSquare_price _ _ _ 795 (2*(LegendreP2.Interval.expPoint 32 (782*(1/2-r625.tau*s176_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 782 795 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_14L4 : PrimeHeightJob (wheelSubrow r625 795 847) b176 s176_14 :=
  wheelSquare_price _ _ _ 847 (2*(LegendreP2.Interval.expPoint 32 (795*(1/2-r625.tau*s176_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 795 847 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_14L5 : PrimeHeightJob (wheelSubrow r625 847 950) b176 s176_14 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (847*(1/2-r625.tau*s176_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 847 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_14Paid : PrimeHeightJob r625 b176 s176_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 782 950 b176 s176_14 (wheelSubrow_join r625 625 767 782 b176 s176_14 s176_14L0 (wheelSubrow_join r625 767 779 782 b176 s176_14 s176_14L1 s176_14L2)) (wheelSubrow_join r625 782 795 950 b176 s176_14 s176_14L3 (wheelSubrow_join r625 795 847 950 b176 s176_14 s176_14L4 s176_14L5)))
private theorem s176_15L0 : PrimeHeightJob (wheelSubrow r625 625 770) b176 s176_15 :=
  wheelSquare_price _ _ _ 770 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 770 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_15L1 : PrimeHeightJob (wheelSubrow r625 770 782) b176 s176_15 :=
  wheelSquare_price _ _ _ 782 (2*(LegendreP2.Interval.expPoint 32 (770*(1/2-r625.tau*s176_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 770 782 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_15L2 : PrimeHeightJob (wheelSubrow r625 782 787) b176 s176_15 :=
  wheelSquare_price _ _ _ 787 (2*(LegendreP2.Interval.expPoint 32 (782*(1/2-r625.tau*s176_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 782 787 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_15L3 : PrimeHeightJob (wheelSubrow r625 787 808) b176 s176_15 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (787*(1/2-r625.tau*s176_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 787 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_15L4 : PrimeHeightJob (wheelSubrow r625 808 888) b176 s176_15 :=
  wheelSquare_price _ _ _ 888 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s176_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 888 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_15L5 : PrimeHeightJob (wheelSubrow r625 888 950) b176 s176_15 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (888*(1/2-r625.tau*s176_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 888 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_15Paid : PrimeHeightJob r625 b176 s176_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 787 950 b176 s176_15 (wheelSubrow_join r625 625 770 787 b176 s176_15 s176_15L0 (wheelSubrow_join r625 770 782 787 b176 s176_15 s176_15L1 s176_15L2)) (wheelSubrow_join r625 787 808 950 b176 s176_15 s176_15L3 (wheelSubrow_join r625 808 888 950 b176 s176_15 s176_15L4 s176_15L5)))
private theorem s176_16L0 : PrimeHeightJob (wheelSubrow r625 625 772) b176 s176_16 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_16L1 : PrimeHeightJob (wheelSubrow r625 772 785) b176 s176_16 :=
  wheelSquare_price _ _ _ 785 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s176_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 785 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_16L2 : PrimeHeightJob (wheelSubrow r625 785 792) b176 s176_16 :=
  wheelSquare_price _ _ _ 792 (2*(LegendreP2.Interval.expPoint 32 (785*(1/2-r625.tau*s176_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 785 792 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_16L3 : PrimeHeightJob (wheelSubrow r625 792 821) b176 s176_16 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (792*(1/2-r625.tau*s176_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 792 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_16L4 : PrimeHeightJob (wheelSubrow r625 821 926) b176 s176_16 :=
  wheelSquare_price _ _ _ 926 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s176_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 926 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_16L5 : PrimeHeightJob (wheelSubrow r625 926 950) b176 s176_16 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (926*(1/2-r625.tau*s176_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 926 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_16Paid : PrimeHeightJob r625 b176 s176_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 792 950 b176 s176_16 (wheelSubrow_join r625 625 772 792 b176 s176_16 s176_16L0 (wheelSubrow_join r625 772 785 792 b176 s176_16 s176_16L1 s176_16L2)) (wheelSubrow_join r625 792 821 950 b176 s176_16 s176_16L3 (wheelSubrow_join r625 821 926 950 b176 s176_16 s176_16L4 s176_16L5)))
private theorem s176_17L0 : PrimeHeightJob (wheelSubrow r625 625 774) b176 s176_17 :=
  wheelSquare_price _ _ _ 774 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 774 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_17L1 : PrimeHeightJob (wheelSubrow r625 774 787) b176 s176_17 :=
  wheelSquare_price _ _ _ 787 (2*(LegendreP2.Interval.expPoint 32 (774*(1/2-r625.tau*s176_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 774 787 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_17L2 : PrimeHeightJob (wheelSubrow r625 787 791) b176 s176_17 :=
  wheelSquare_price _ _ _ 791 (2*(LegendreP2.Interval.expPoint 32 (787*(1/2-r625.tau*s176_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 787 791 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_17L3 : PrimeHeightJob (wheelSubrow r625 791 808) b176 s176_17 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (791*(1/2-r625.tau*s176_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 791 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_17L4 : PrimeHeightJob (wheelSubrow r625 808 874) b176 s176_17 :=
  wheelSquare_price _ _ _ 874 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s176_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 874 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_17L5 : PrimeHeightJob (wheelSubrow r625 874 950) b176 s176_17 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (874*(1/2-r625.tau*s176_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 874 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_17Paid : PrimeHeightJob r625 b176 s176_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 791 950 b176 s176_17 (wheelSubrow_join r625 625 774 791 b176 s176_17 s176_17L0 (wheelSubrow_join r625 774 787 791 b176 s176_17 s176_17L1 s176_17L2)) (wheelSubrow_join r625 791 808 950 b176 s176_17 s176_17L3 (wheelSubrow_join r625 808 874 950 b176 s176_17 s176_17L4 s176_17L5)))
private theorem s176_18L0 : PrimeHeightJob (wheelSubrow r625 625 775) b176 s176_18 :=
  wheelSquare_price _ _ _ 775 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 775 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_18L1 : PrimeHeightJob (wheelSubrow r625 775 789) b176 s176_18 :=
  wheelSquare_price _ _ _ 789 (2*(LegendreP2.Interval.expPoint 32 (775*(1/2-r625.tau*s176_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 775 789 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_18L2 : PrimeHeightJob (wheelSubrow r625 789 791) b176 s176_18 :=
  wheelSquare_price _ _ _ 791 (2*(LegendreP2.Interval.expPoint 32 (789*(1/2-r625.tau*s176_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 789 791 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_18L3 : PrimeHeightJob (wheelSubrow r625 791 800) b176 s176_18 :=
  wheelSquare_price _ _ _ 800 (2*(LegendreP2.Interval.expPoint 32 (791*(1/2-r625.tau*s176_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 791 800 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_18L4 : PrimeHeightJob (wheelSubrow r625 800 836) b176 s176_18 :=
  wheelSquare_price _ _ _ 836 (2*(LegendreP2.Interval.expPoint 32 (800*(1/2-r625.tau*s176_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 800 836 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_18L5 : PrimeHeightJob (wheelSubrow r625 836 950) b176 s176_18 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (836*(1/2-r625.tau*s176_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 836 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_18Paid : PrimeHeightJob r625 b176 s176_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 791 950 b176 s176_18 (wheelSubrow_join r625 625 775 791 b176 s176_18 s176_18L0 (wheelSubrow_join r625 775 789 791 b176 s176_18 s176_18L1 s176_18L2)) (wheelSubrow_join r625 791 800 950 b176 s176_18 s176_18L3 (wheelSubrow_join r625 800 836 950 b176 s176_18 s176_18L4 s176_18L5)))
private theorem s176_19L0 : PrimeHeightJob (wheelSubrow r625 625 778) b176 s176_19 :=
  wheelSquare_price _ _ _ 778 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 778 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_19L1 : PrimeHeightJob (wheelSubrow r625 778 793) b176 s176_19 :=
  wheelSquare_price _ _ _ 793 (2*(LegendreP2.Interval.expPoint 32 (778*(1/2-r625.tau*s176_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 778 793 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_19L2 : PrimeHeightJob (wheelSubrow r625 793 800) b176 s176_19 :=
  wheelSquare_price _ _ _ 800 (2*(LegendreP2.Interval.expPoint 32 (793*(1/2-r625.tau*s176_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 793 800 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_19L3 : PrimeHeightJob (wheelSubrow r625 800 829) b176 s176_19 :=
  wheelSquare_price _ _ _ 829 (2*(LegendreP2.Interval.expPoint 32 (800*(1/2-r625.tau*s176_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 800 829 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_19L4 : PrimeHeightJob (wheelSubrow r625 829 934) b176 s176_19 :=
  wheelSquare_price _ _ _ 934 (2*(LegendreP2.Interval.expPoint 32 (829*(1/2-r625.tau*s176_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 829 934 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_19L5 : PrimeHeightJob (wheelSubrow r625 934 950) b176 s176_19 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (934*(1/2-r625.tau*s176_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 934 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s176_19Paid : PrimeHeightJob r625 b176 s176_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 800 950 b176 s176_19 (wheelSubrow_join r625 625 778 800 b176 s176_19 s176_19L0 (wheelSubrow_join r625 778 793 800 b176 s176_19 s176_19L1 s176_19L2)) (wheelSubrow_join r625 800 829 950 b176 s176_19 s176_19L3 (wheelSubrow_join r625 829 934 950 b176 s176_19 s176_19L4 s176_19L5)))
private theorem s176_20L0 : PrimeHeightJob (wheelSubrow r625 625 780) b176 s176_20 :=
  wheelSquare_price _ _ _ 780 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 780 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_20L1 : PrimeHeightJob (wheelSubrow r625 780 795) b176 s176_20 :=
  wheelSquare_price _ _ _ 795 (2*(LegendreP2.Interval.expPoint 32 (780*(1/2-r625.tau*s176_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 780 795 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_20L2 : PrimeHeightJob (wheelSubrow r625 795 800) b176 s176_20 :=
  wheelSquare_price _ _ _ 800 (2*(LegendreP2.Interval.expPoint 32 (795*(1/2-r625.tau*s176_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 795 800 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_20L3 : PrimeHeightJob (wheelSubrow r625 800 821) b176 s176_20 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (800*(1/2-r625.tau*s176_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 800 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_20L4 : PrimeHeightJob (wheelSubrow r625 821 901) b176 s176_20 :=
  wheelSquare_price _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s176_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 901 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_20L5 : PrimeHeightJob (wheelSubrow r625 901 950) b176 s176_20 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s176_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 901 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_20Paid : PrimeHeightJob r625 b176 s176_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 800 950 b176 s176_20 (wheelSubrow_join r625 625 780 800 b176 s176_20 s176_20L0 (wheelSubrow_join r625 780 795 800 b176 s176_20 s176_20L1 s176_20L2)) (wheelSubrow_join r625 800 821 950 b176 s176_20 s176_20L3 (wheelSubrow_join r625 821 901 950 b176 s176_20 s176_20L4 s176_20L5)))
private theorem s176_21L0 : PrimeHeightJob (wheelSubrow r625 625 781) b176 s176_21 :=
  wheelSquare_price _ _ _ 781 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 781 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_21L1 : PrimeHeightJob (wheelSubrow r625 781 797) b176 s176_21 :=
  wheelSquare_price _ _ _ 797 (2*(LegendreP2.Interval.expPoint 32 (781*(1/2-r625.tau*s176_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 781 797 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_21L2 : PrimeHeightJob (wheelSubrow r625 797 799) b176 s176_21 :=
  wheelSquare_price _ _ _ 799 (2*(LegendreP2.Interval.expPoint 32 (797*(1/2-r625.tau*s176_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 797 799 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_21L3 : PrimeHeightJob (wheelSubrow r625 799 808) b176 s176_21 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (799*(1/2-r625.tau*s176_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 799 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_21L4 : PrimeHeightJob (wheelSubrow r625 808 844) b176 s176_21 :=
  wheelSquare_price _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s176_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 844 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_21L5 : PrimeHeightJob (wheelSubrow r625 844 950) b176 s176_21 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s176_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 844 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_21Paid : PrimeHeightJob r625 b176 s176_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 799 950 b176 s176_21 (wheelSubrow_join r625 625 781 799 b176 s176_21 s176_21L0 (wheelSubrow_join r625 781 797 799 b176 s176_21 s176_21L1 s176_21L2)) (wheelSubrow_join r625 799 808 950 b176 s176_21 s176_21L3 (wheelSubrow_join r625 808 844 950 b176 s176_21 s176_21L4 s176_21L5)))
private theorem s176_22L0 : PrimeHeightJob (wheelSubrow r625 625 785) b176 s176_22 :=
  wheelSquare_price _ _ _ 785 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 785 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_22L1 : PrimeHeightJob (wheelSubrow r625 785 801) b176 s176_22 :=
  wheelSquare_price _ _ _ 801 (2*(LegendreP2.Interval.expPoint 32 (785*(1/2-r625.tau*s176_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 785 801 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_22L2 : PrimeHeightJob (wheelSubrow r625 801 809) b176 s176_22 :=
  wheelSquare_price _ _ _ 809 (2*(LegendreP2.Interval.expPoint 32 (801*(1/2-r625.tau*s176_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 801 809 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_22L3 : PrimeHeightJob (wheelSubrow r625 809 842) b176 s176_22 :=
  wheelSquare_price _ _ _ 842 (2*(LegendreP2.Interval.expPoint 32 (809*(1/2-r625.tau*s176_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 809 842 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_22L4 : PrimeHeightJob (wheelSubrow r625 842 950) b176 s176_22 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (842*(1/2-r625.tau*s176_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 842 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_22Paid : PrimeHeightJob r625 b176 s176_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 801 950 b176 s176_22 (wheelSubrow_join r625 625 785 801 b176 s176_22 s176_22L0 s176_22L1) (wheelSubrow_join r625 801 809 950 b176 s176_22 s176_22L2 (wheelSubrow_join r625 809 842 950 b176 s176_22 s176_22L3 s176_22L4)))
private theorem s176_23L0 : PrimeHeightJob (wheelSubrow r625 625 786) b176 s176_23 :=
  wheelSquare_price _ _ _ 786 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 786 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_23L1 : PrimeHeightJob (wheelSubrow r625 786 803) b176 s176_23 :=
  wheelSquare_price _ _ _ 803 (2*(LegendreP2.Interval.expPoint 32 (786*(1/2-r625.tau*s176_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 786 803 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_23L2 : PrimeHeightJob (wheelSubrow r625 803 808) b176 s176_23 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (803*(1/2-r625.tau*s176_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 803 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_23L3 : PrimeHeightJob (wheelSubrow r625 808 829) b176 s176_23 :=
  wheelSquare_price _ _ _ 829 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s176_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 829 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_23L4 : PrimeHeightJob (wheelSubrow r625 829 909) b176 s176_23 :=
  wheelSquare_price _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (829*(1/2-r625.tau*s176_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 829 909 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_23L5 : PrimeHeightJob (wheelSubrow r625 909 950) b176 s176_23 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s176_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 909 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_23Paid : PrimeHeightJob r625 b176 s176_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 808 950 b176 s176_23 (wheelSubrow_join r625 625 786 808 b176 s176_23 s176_23L0 (wheelSubrow_join r625 786 803 808 b176 s176_23 s176_23L1 s176_23L2)) (wheelSubrow_join r625 808 829 950 b176 s176_23 s176_23L3 (wheelSubrow_join r625 829 909 950 b176 s176_23 s176_23L4 s176_23L5)))
private theorem s176_24L0 : PrimeHeightJob (wheelSubrow r625 625 788) b176 s176_24 :=
  wheelSquare_price _ _ _ 788 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 788 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_24L1 : PrimeHeightJob (wheelSubrow r625 788 805) b176 s176_24 :=
  wheelSquare_price _ _ _ 805 (2*(LegendreP2.Interval.expPoint 32 (788*(1/2-r625.tau*s176_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 788 805 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_24L2 : PrimeHeightJob (wheelSubrow r625 805 807) b176 s176_24 :=
  wheelSquare_price _ _ _ 807 (2*(LegendreP2.Interval.expPoint 32 (805*(1/2-r625.tau*s176_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 805 807 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_24L3 : PrimeHeightJob (wheelSubrow r625 807 816) b176 s176_24 :=
  wheelSquare_price _ _ _ 816 (2*(LegendreP2.Interval.expPoint 32 (807*(1/2-r625.tau*s176_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 807 816 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_24L4 : PrimeHeightJob (wheelSubrow r625 816 852) b176 s176_24 :=
  wheelSquare_price _ _ _ 852 (2*(LegendreP2.Interval.expPoint 32 (816*(1/2-r625.tau*s176_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 816 852 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_24L5 : PrimeHeightJob (wheelSubrow r625 852 950) b176 s176_24 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (852*(1/2-r625.tau*s176_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 852 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_24Paid : PrimeHeightJob r625 b176 s176_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 807 950 b176 s176_24 (wheelSubrow_join r625 625 788 807 b176 s176_24 s176_24L0 (wheelSubrow_join r625 788 805 807 b176 s176_24 s176_24L1 s176_24L2)) (wheelSubrow_join r625 807 816 950 b176 s176_24 s176_24L3 (wheelSubrow_join r625 816 852 950 b176 s176_24 s176_24L4 s176_24L5)))
private theorem s176_25L0 : PrimeHeightJob (wheelSubrow r625 625 790) b176 s176_25 :=
  wheelSquare_price _ _ _ 790 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 790 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_25L1 : PrimeHeightJob (wheelSubrow r625 790 809) b176 s176_25 :=
  wheelSquare_price _ _ _ 809 (2*(LegendreP2.Interval.expPoint 32 (790*(1/2-r625.tau*s176_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 790 809 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_25L2 : PrimeHeightJob (wheelSubrow r625 809 816) b176 s176_25 :=
  wheelSquare_price _ _ _ 816 (2*(LegendreP2.Interval.expPoint 32 (809*(1/2-r625.tau*s176_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 809 816 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_25L3 : PrimeHeightJob (wheelSubrow r625 816 845) b176 s176_25 :=
  wheelSquare_price _ _ _ 845 (2*(LegendreP2.Interval.expPoint 32 (816*(1/2-r625.tau*s176_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 816 845 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_25L4 : PrimeHeightJob (wheelSubrow r625 845 950) b176 s176_25 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (845*(1/2-r625.tau*s176_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 845 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_25Paid : PrimeHeightJob r625 b176 s176_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 809 950 b176 s176_25 (wheelSubrow_join r625 625 790 809 b176 s176_25 s176_25L0 s176_25L1) (wheelSubrow_join r625 809 816 950 b176 s176_25 s176_25L2 (wheelSubrow_join r625 816 845 950 b176 s176_25 s176_25L3 s176_25L4)))
private theorem s176_26L0 : PrimeHeightJob (wheelSubrow r625 625 792) b176 s176_26 :=
  wheelSquare_price _ _ _ 792 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 792 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_26L1 : PrimeHeightJob (wheelSubrow r625 792 811) b176 s176_26 :=
  wheelSquare_price _ _ _ 811 (2*(LegendreP2.Interval.expPoint 32 (792*(1/2-r625.tau*s176_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 792 811 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_26L2 : PrimeHeightJob (wheelSubrow r625 811 815) b176 s176_26 :=
  wheelSquare_price _ _ _ 815 (2*(LegendreP2.Interval.expPoint 32 (811*(1/2-r625.tau*s176_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 811 815 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_26L3 : PrimeHeightJob (wheelSubrow r625 815 832) b176 s176_26 :=
  wheelSquare_price _ _ _ 832 (2*(LegendreP2.Interval.expPoint 32 (815*(1/2-r625.tau*s176_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 815 832 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_26L4 : PrimeHeightJob (wheelSubrow r625 832 898) b176 s176_26 :=
  wheelSquare_price _ _ _ 898 (2*(LegendreP2.Interval.expPoint 32 (832*(1/2-r625.tau*s176_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 832 898 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_26L5 : PrimeHeightJob (wheelSubrow r625 898 950) b176 s176_26 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (898*(1/2-r625.tau*s176_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 898 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_26Paid : PrimeHeightJob r625 b176 s176_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 815 950 b176 s176_26 (wheelSubrow_join r625 625 792 815 b176 s176_26 s176_26L0 (wheelSubrow_join r625 792 811 815 b176 s176_26 s176_26L1 s176_26L2)) (wheelSubrow_join r625 815 832 950 b176 s176_26 s176_26L3 (wheelSubrow_join r625 832 898 950 b176 s176_26 s176_26L4 s176_26L5)))
private theorem s176_27L0 : PrimeHeightJob (wheelSubrow r625 625 794) b176 s176_27 :=
  wheelSquare_price _ _ _ 794 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 794 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_27L1 : PrimeHeightJob (wheelSubrow r625 794 814) b176 s176_27 :=
  wheelSquare_price _ _ _ 814 (2*(LegendreP2.Interval.expPoint 32 (794*(1/2-r625.tau*s176_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 794 814 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_27L2 : PrimeHeightJob (wheelSubrow r625 814 819) b176 s176_27 :=
  wheelSquare_price _ _ _ 819 (2*(LegendreP2.Interval.expPoint 32 (814*(1/2-r625.tau*s176_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 814 819 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_27L3 : PrimeHeightJob (wheelSubrow r625 819 840) b176 s176_27 :=
  wheelSquare_price _ _ _ 840 (2*(LegendreP2.Interval.expPoint 32 (819*(1/2-r625.tau*s176_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 819 840 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_27L4 : PrimeHeightJob (wheelSubrow r625 840 921) b176 s176_27 :=
  wheelSquare_price _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (840*(1/2-r625.tau*s176_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 840 921 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_27L5 : PrimeHeightJob (wheelSubrow r625 921 950) b176 s176_27 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s176_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 921 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_27Paid : PrimeHeightJob r625 b176 s176_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 819 950 b176 s176_27 (wheelSubrow_join r625 625 794 819 b176 s176_27 s176_27L0 (wheelSubrow_join r625 794 814 819 b176 s176_27 s176_27L1 s176_27L2)) (wheelSubrow_join r625 819 840 950 b176 s176_27 s176_27L3 (wheelSubrow_join r625 840 921 950 b176 s176_27 s176_27L4 s176_27L5)))
private theorem s176_28L0 : PrimeHeightJob (wheelSubrow r625 625 796) b176 s176_28 :=
  wheelSquare_price _ _ _ 796 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 796 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_28L1 : PrimeHeightJob (wheelSubrow r625 796 817) b176 s176_28 :=
  wheelSquare_price _ _ _ 817 (2*(LegendreP2.Interval.expPoint 32 (796*(1/2-r625.tau*s176_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 796 817 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_28L2 : PrimeHeightJob (wheelSubrow r625 817 823) b176 s176_28 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (817*(1/2-r625.tau*s176_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 817 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_28L3 : PrimeHeightJob (wheelSubrow r625 823 848) b176 s176_28 :=
  wheelSquare_price _ _ _ 848 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s176_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 848 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_28L4 : PrimeHeightJob (wheelSubrow r625 848 941) b176 s176_28 :=
  wheelSquare_price _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (848*(1/2-r625.tau*s176_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 848 941 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_28L5 : PrimeHeightJob (wheelSubrow r625 941 950) b176 s176_28 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s176_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_28Paid : PrimeHeightJob r625 b176 s176_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 823 950 b176 s176_28 (wheelSubrow_join r625 625 796 823 b176 s176_28 s176_28L0 (wheelSubrow_join r625 796 817 823 b176 s176_28 s176_28L1 s176_28L2)) (wheelSubrow_join r625 823 848 950 b176 s176_28 s176_28L3 (wheelSubrow_join r625 848 941 950 b176 s176_28 s176_28L4 s176_28L5)))
private theorem s176_29L0 : PrimeHeightJob (wheelSubrow r625 625 797) b176 s176_29 :=
  wheelSquare_price _ _ _ 797 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 797 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_29L1 : PrimeHeightJob (wheelSubrow r625 797 819) b176 s176_29 :=
  wheelSquare_price _ _ _ 819 (2*(LegendreP2.Interval.expPoint 32 (797*(1/2-r625.tau*s176_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 797 819 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_29L2 : PrimeHeightJob (wheelSubrow r625 819 821) b176 s176_29 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (819*(1/2-r625.tau*s176_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 819 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_29L3 : PrimeHeightJob (wheelSubrow r625 821 830) b176 s176_29 :=
  wheelSquare_price _ _ _ 830 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s176_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 830 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_29L4 : PrimeHeightJob (wheelSubrow r625 830 867) b176 s176_29 :=
  wheelSquare_price _ _ _ 867 (2*(LegendreP2.Interval.expPoint 32 (830*(1/2-r625.tau*s176_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 830 867 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_29L5 : PrimeHeightJob (wheelSubrow r625 867 950) b176 s176_29 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (867*(1/2-r625.tau*s176_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 867 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_29Paid : PrimeHeightJob r625 b176 s176_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 821 950 b176 s176_29 (wheelSubrow_join r625 625 797 821 b176 s176_29 s176_29L0 (wheelSubrow_join r625 797 819 821 b176 s176_29 s176_29L1 s176_29L2)) (wheelSubrow_join r625 821 830 950 b176 s176_29 s176_29L3 (wheelSubrow_join r625 830 867 950 b176 s176_29 s176_29L4 s176_29L5)))
private theorem s176_30L0 : PrimeHeightJob (wheelSubrow r625 625 800) b176 s176_30 :=
  wheelSquare_price _ _ _ 800 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 800 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_30L1 : PrimeHeightJob (wheelSubrow r625 800 823) b176 s176_30 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (800*(1/2-r625.tau*s176_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 800 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_30L2 : PrimeHeightJob (wheelSubrow r625 823 830) b176 s176_30 :=
  wheelSquare_price _ _ _ 830 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s176_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 830 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_30L3 : PrimeHeightJob (wheelSubrow r625 830 859) b176 s176_30 :=
  wheelSquare_price _ _ _ 859 (2*(LegendreP2.Interval.expPoint 32 (830*(1/2-r625.tau*s176_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 830 859 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_30L4 : PrimeHeightJob (wheelSubrow r625 859 950) b176 s176_30 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (859*(1/2-r625.tau*s176_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 859 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_30Paid : PrimeHeightJob r625 b176 s176_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 823 950 b176 s176_30 (wheelSubrow_join r625 625 800 823 b176 s176_30 s176_30L0 s176_30L1) (wheelSubrow_join r625 823 830 950 b176 s176_30 s176_30L2 (wheelSubrow_join r625 830 859 950 b176 s176_30 s176_30L3 s176_30L4)))
private theorem s176_31L0 : PrimeHeightJob (wheelSubrow r625 625 802) b176 s176_31 :=
  wheelSquare_price _ _ _ 802 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s176_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 802 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_31L1 : PrimeHeightJob (wheelSubrow r625 802 825) b176 s176_31 :=
  wheelSquare_price _ _ _ 825 (2*(LegendreP2.Interval.expPoint 32 (802*(1/2-r625.tau*s176_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 802 825 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s176_31L2 : PrimeHeightJob (wheelSubrow r625 825 829) b176 s176_31 :=
  wheelSquare_price _ _ _ 829 (2*(LegendreP2.Interval.expPoint 32 (825*(1/2-r625.tau*s176_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 825 829 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_31L3 : PrimeHeightJob (wheelSubrow r625 829 846) b176 s176_31 :=
  wheelSquare_price _ _ _ 846 (2*(LegendreP2.Interval.expPoint 32 (829*(1/2-r625.tau*s176_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 829 846 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_31L4 : PrimeHeightJob (wheelSubrow r625 846 912) b176 s176_31 :=
  wheelSquare_price _ _ _ 912 (2*(LegendreP2.Interval.expPoint 32 (846*(1/2-r625.tau*s176_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 846 912 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_31L5 : PrimeHeightJob (wheelSubrow r625 912 950) b176 s176_31 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (912*(1/2-r625.tau*s176_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 912 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s176_31Paid : PrimeHeightJob r625 b176 s176_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 829 950 b176 s176_31 (wheelSubrow_join r625 625 802 829 b176 s176_31 s176_31L0 (wheelSubrow_join r625 802 825 829 b176 s176_31 s176_31L1 s176_31L2)) (wheelSubrow_join r625 829 846 950 b176 s176_31 s176_31L3 (wheelSubrow_join r625 846 912 950 b176 s176_31 s176_31L4 s176_31L5)))
theorem complete176 : (∀ e∈b176.block.steps, PrimeHeightJob r625 b176 e) ∧ OscillationJob r625 b176 := by
  constructor
  · intro e he
    change e∈[s176_0,s176_1,s176_2,s176_3,s176_4,s176_5,s176_6,s176_7,s176_8,s176_9,s176_10,s176_11,s176_12,s176_13,s176_14,s176_15,s176_16,s176_17,s176_18,s176_19,s176_20,s176_21,s176_22,s176_23,s176_24,s176_25,s176_26,s176_27,s176_28,s176_29,s176_30,s176_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s176_0Paid
    · exact s176_1Paid
    · exact s176_2Paid
    · exact s176_3Paid
    · exact s176_4Paid
    · exact s176_5Paid
    · exact s176_6Paid
    · exact s176_7Paid
    · exact s176_8Paid
    · exact s176_9Paid
    · exact s176_10Paid
    · exact s176_11Paid
    · exact s176_12Paid
    · exact s176_13Paid
    · exact s176_14Paid
    · exact s176_15Paid
    · exact s176_16Paid
    · exact s176_17Paid
    · exact s176_18Paid
    · exact s176_19Paid
    · exact s176_20Paid
    · exact s176_21Paid
    · exact s176_22Paid
    · exact s176_23Paid
    · exact s176_24Paid
    · exact s176_25Paid
    · exact s176_26Paid
    · exact s176_27Paid
    · exact s176_28Paid
    · exact s176_29Paid
    · exact s176_30Paid
    · exact s176_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b176.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete176
private theorem s177_0L0 : PrimeHeightJob (wheelSubrow r625 625 805) b177 s177_0 :=
  wheelSquare_price _ _ _ 805 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 805 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_0L1 : PrimeHeightJob (wheelSubrow r625 805 829) b177 s177_0 :=
  wheelSquare_price _ _ _ 829 (2*(LegendreP2.Interval.expPoint 32 (805*(1/2-r625.tau*s177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 805 829 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_0L2 : PrimeHeightJob (wheelSubrow r625 829 838) b177 s177_0 :=
  wheelSquare_price _ _ _ 838 (2*(LegendreP2.Interval.expPoint 32 (829*(1/2-r625.tau*s177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 829 838 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_0L3 : PrimeHeightJob (wheelSubrow r625 838 875) b177 s177_0 :=
  wheelSquare_price _ _ _ 875 (2*(LegendreP2.Interval.expPoint 32 (838*(1/2-r625.tau*s177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 838 875 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_0L4 : PrimeHeightJob (wheelSubrow r625 875 950) b177 s177_0 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (875*(1/2-r625.tau*s177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 875 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_0Paid : PrimeHeightJob r625 b177 s177_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 829 950 b177 s177_0 (wheelSubrow_join r625 625 805 829 b177 s177_0 s177_0L0 s177_0L1) (wheelSubrow_join r625 829 838 950 b177 s177_0 s177_0L2 (wheelSubrow_join r625 838 875 950 b177 s177_0 s177_0L3 s177_0L4)))
private theorem s177_1L0 : PrimeHeightJob (wheelSubrow r625 625 806) b177 s177_1 :=
  wheelSquare_price _ _ _ 806 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 806 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_1L1 : PrimeHeightJob (wheelSubrow r625 806 831) b177 s177_1 :=
  wheelSquare_price _ _ _ 831 (2*(LegendreP2.Interval.expPoint 32 (806*(1/2-r625.tau*s177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 806 831 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_1L2 : PrimeHeightJob (wheelSubrow r625 831 836) b177 s177_1 :=
  wheelSquare_price _ _ _ 836 (2*(LegendreP2.Interval.expPoint 32 (831*(1/2-r625.tau*s177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 831 836 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_1L3 : PrimeHeightJob (wheelSubrow r625 836 857) b177 s177_1 :=
  wheelSquare_price _ _ _ 857 (2*(LegendreP2.Interval.expPoint 32 (836*(1/2-r625.tau*s177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 836 857 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_1L4 : PrimeHeightJob (wheelSubrow r625 857 937) b177 s177_1 :=
  wheelSquare_price _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (857*(1/2-r625.tau*s177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 857 937 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_1L5 : PrimeHeightJob (wheelSubrow r625 937 950) b177 s177_1 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_1Paid : PrimeHeightJob r625 b177 s177_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 836 950 b177 s177_1 (wheelSubrow_join r625 625 806 836 b177 s177_1 s177_1L0 (wheelSubrow_join r625 806 831 836 b177 s177_1 s177_1L1 s177_1L2)) (wheelSubrow_join r625 836 857 950 b177 s177_1 s177_1L3 (wheelSubrow_join r625 857 937 950 b177 s177_1 s177_1L4 s177_1L5)))
private theorem s177_2L0 : PrimeHeightJob (wheelSubrow r625 625 808) b177 s177_2 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_2L1 : PrimeHeightJob (wheelSubrow r625 808 834) b177 s177_2 :=
  wheelSquare_price _ _ _ 834 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 834 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_2L2 : PrimeHeightJob (wheelSubrow r625 834 839) b177 s177_2 :=
  wheelSquare_price _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (834*(1/2-r625.tau*s177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 834 839 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_2L3 : PrimeHeightJob (wheelSubrow r625 839 860) b177 s177_2 :=
  wheelSquare_price _ _ _ 860 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 839 860 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_2L4 : PrimeHeightJob (wheelSubrow r625 860 941) b177 s177_2 :=
  wheelSquare_price _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (860*(1/2-r625.tau*s177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 860 941 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_2L5 : PrimeHeightJob (wheelSubrow r625 941 950) b177 s177_2 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_2Paid : PrimeHeightJob r625 b177 s177_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 839 950 b177 s177_2 (wheelSubrow_join r625 625 808 839 b177 s177_2 s177_2L0 (wheelSubrow_join r625 808 834 839 b177 s177_2 s177_2L1 s177_2L2)) (wheelSubrow_join r625 839 860 950 b177 s177_2 s177_2L3 (wheelSubrow_join r625 860 941 950 b177 s177_2 s177_2L4 s177_2L5)))
private theorem s177_3L0 : PrimeHeightJob (wheelSubrow r625 625 810) b177 s177_3 :=
  wheelSquare_price _ _ _ 810 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 810 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_3L1 : PrimeHeightJob (wheelSubrow r625 810 837) b177 s177_3 :=
  wheelSquare_price _ _ _ 837 (2*(LegendreP2.Interval.expPoint 32 (810*(1/2-r625.tau*s177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 810 837 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_3L2 : PrimeHeightJob (wheelSubrow r625 837 843) b177 s177_3 :=
  wheelSquare_price _ _ _ 843 (2*(LegendreP2.Interval.expPoint 32 (837*(1/2-r625.tau*s177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 837 843 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_3L3 : PrimeHeightJob (wheelSubrow r625 843 868) b177 s177_3 :=
  wheelSquare_price _ _ _ 868 (2*(LegendreP2.Interval.expPoint 32 (843*(1/2-r625.tau*s177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 843 868 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_3L4 : PrimeHeightJob (wheelSubrow r625 868 950) b177 s177_3 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (868*(1/2-r625.tau*s177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 868 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_3Paid : PrimeHeightJob r625 b177 s177_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 837 950 b177 s177_3 (wheelSubrow_join r625 625 810 837 b177 s177_3 s177_3L0 s177_3L1) (wheelSubrow_join r625 837 843 950 b177 s177_3 s177_3L2 (wheelSubrow_join r625 843 868 950 b177 s177_3 s177_3L3 s177_3L4)))
private theorem s177_4L0 : PrimeHeightJob (wheelSubrow r625 625 811) b177 s177_4 :=
  wheelSquare_price _ _ _ 811 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 811 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_4L1 : PrimeHeightJob (wheelSubrow r625 811 839) b177 s177_4 :=
  wheelSquare_price _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (811*(1/2-r625.tau*s177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 811 839 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_4L2 : PrimeHeightJob (wheelSubrow r625 839 841) b177 s177_4 :=
  wheelSquare_price _ _ _ 841 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 839 841 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_4L3 : PrimeHeightJob (wheelSubrow r625 841 850) b177 s177_4 :=
  wheelSquare_price _ _ _ 850 (2*(LegendreP2.Interval.expPoint 32 (841*(1/2-r625.tau*s177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 841 850 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_4L4 : PrimeHeightJob (wheelSubrow r625 850 887) b177 s177_4 :=
  wheelSquare_price _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (850*(1/2-r625.tau*s177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 850 887 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_4L5 : PrimeHeightJob (wheelSubrow r625 887 950) b177 s177_4 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 887 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_4Paid : PrimeHeightJob r625 b177 s177_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 841 950 b177 s177_4 (wheelSubrow_join r625 625 811 841 b177 s177_4 s177_4L0 (wheelSubrow_join r625 811 839 841 b177 s177_4 s177_4L1 s177_4L2)) (wheelSubrow_join r625 841 850 950 b177 s177_4 s177_4L3 (wheelSubrow_join r625 850 887 950 b177 s177_4 s177_4L4 s177_4L5)))
private theorem s177_5L0 : PrimeHeightJob (wheelSubrow r625 625 814) b177 s177_5 :=
  wheelSquare_price _ _ _ 814 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 814 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_5L1 : PrimeHeightJob (wheelSubrow r625 814 843) b177 s177_5 :=
  wheelSquare_price _ _ _ 843 (2*(LegendreP2.Interval.expPoint 32 (814*(1/2-r625.tau*s177_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 814 843 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_5L2 : PrimeHeightJob (wheelSubrow r625 843 849) b177 s177_5 :=
  wheelSquare_price _ _ _ 849 (2*(LegendreP2.Interval.expPoint 32 (843*(1/2-r625.tau*s177_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 843 849 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_5L3 : PrimeHeightJob (wheelSubrow r625 849 874) b177 s177_5 :=
  wheelSquare_price _ _ _ 874 (2*(LegendreP2.Interval.expPoint 32 (849*(1/2-r625.tau*s177_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 849 874 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_5L4 : PrimeHeightJob (wheelSubrow r625 874 950) b177 s177_5 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (874*(1/2-r625.tau*s177_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 874 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_5Paid : PrimeHeightJob r625 b177 s177_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 843 950 b177 s177_5 (wheelSubrow_join r625 625 814 843 b177 s177_5 s177_5L0 s177_5L1) (wheelSubrow_join r625 843 849 950 b177 s177_5 s177_5L2 (wheelSubrow_join r625 849 874 950 b177 s177_5 s177_5L3 s177_5L4)))
private theorem s177_6L0 : PrimeHeightJob (wheelSubrow r625 625 815) b177 s177_6 :=
  wheelSquare_price _ _ _ 815 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 815 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_6L1 : PrimeHeightJob (wheelSubrow r625 815 845) b177 s177_6 :=
  wheelSquare_price _ _ _ 845 (2*(LegendreP2.Interval.expPoint 32 (815*(1/2-r625.tau*s177_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 815 845 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_6L2 : PrimeHeightJob (wheelSubrow r625 845 847) b177 s177_6 :=
  wheelSquare_price _ _ _ 847 (2*(LegendreP2.Interval.expPoint 32 (845*(1/2-r625.tau*s177_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 845 847 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_6L3 : PrimeHeightJob (wheelSubrow r625 847 856) b177 s177_6 :=
  wheelSquare_price _ _ _ 856 (2*(LegendreP2.Interval.expPoint 32 (847*(1/2-r625.tau*s177_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 847 856 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_6L4 : PrimeHeightJob (wheelSubrow r625 856 893) b177 s177_6 :=
  wheelSquare_price _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (856*(1/2-r625.tau*s177_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 856 893 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_6L5 : PrimeHeightJob (wheelSubrow r625 893 950) b177 s177_6 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s177_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 893 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_6Paid : PrimeHeightJob r625 b177 s177_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 847 950 b177 s177_6 (wheelSubrow_join r625 625 815 847 b177 s177_6 s177_6L0 (wheelSubrow_join r625 815 845 847 b177 s177_6 s177_6L1 s177_6L2)) (wheelSubrow_join r625 847 856 950 b177 s177_6 s177_6L3 (wheelSubrow_join r625 856 893 950 b177 s177_6 s177_6L4 s177_6L5)))
private theorem s177_7L0 : PrimeHeightJob (wheelSubrow r625 625 817) b177 s177_7 :=
  wheelSquare_price _ _ _ 817 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 817 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_7L1 : PrimeHeightJob (wheelSubrow r625 817 848) b177 s177_7 :=
  wheelSquare_price _ _ _ 848 (2*(LegendreP2.Interval.expPoint 32 (817*(1/2-r625.tau*s177_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 817 848 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_7L2 : PrimeHeightJob (wheelSubrow r625 848 851) b177 s177_7 :=
  wheelSquare_price _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (848*(1/2-r625.tau*s177_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 848 851 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_7L3 : PrimeHeightJob (wheelSubrow r625 851 863) b177 s177_7 :=
  wheelSquare_price _ _ _ 863 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s177_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 851 863 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_7L4 : PrimeHeightJob (wheelSubrow r625 863 912) b177 s177_7 :=
  wheelSquare_price _ _ _ 912 (2*(LegendreP2.Interval.expPoint 32 (863*(1/2-r625.tau*s177_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 863 912 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_7L5 : PrimeHeightJob (wheelSubrow r625 912 950) b177 s177_7 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (912*(1/2-r625.tau*s177_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 912 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_7Paid : PrimeHeightJob r625 b177 s177_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 851 950 b177 s177_7 (wheelSubrow_join r625 625 817 851 b177 s177_7 s177_7L0 (wheelSubrow_join r625 817 848 851 b177 s177_7 s177_7L1 s177_7L2)) (wheelSubrow_join r625 851 863 950 b177 s177_7 s177_7L3 (wheelSubrow_join r625 863 912 950 b177 s177_7 s177_7L4 s177_7L5)))
private theorem s177_8L0 : PrimeHeightJob (wheelSubrow r625 625 819) b177 s177_8 :=
  wheelSquare_price _ _ _ 819 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 819 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_8L1 : PrimeHeightJob (wheelSubrow r625 819 851) b177 s177_8 :=
  wheelSquare_price _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (819*(1/2-r625.tau*s177_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 819 851 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_8L2 : PrimeHeightJob (wheelSubrow r625 851 853) b177 s177_8 :=
  wheelSquare_price _ _ _ 853 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s177_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 851 853 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_8L3 : PrimeHeightJob (wheelSubrow r625 853 862) b177 s177_8 :=
  wheelSquare_price _ _ _ 862 (2*(LegendreP2.Interval.expPoint 32 (853*(1/2-r625.tau*s177_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 853 862 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_8L4 : PrimeHeightJob (wheelSubrow r625 862 899) b177 s177_8 :=
  wheelSquare_price _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (862*(1/2-r625.tau*s177_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 862 899 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_8L5 : PrimeHeightJob (wheelSubrow r625 899 950) b177 s177_8 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s177_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 899 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_8Paid : PrimeHeightJob r625 b177 s177_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 853 950 b177 s177_8 (wheelSubrow_join r625 625 819 853 b177 s177_8 s177_8L0 (wheelSubrow_join r625 819 851 853 b177 s177_8 s177_8L1 s177_8L2)) (wheelSubrow_join r625 853 862 950 b177 s177_8 s177_8L3 (wheelSubrow_join r625 862 899 950 b177 s177_8 s177_8L4 s177_8L5)))
private theorem s177_9L0 : PrimeHeightJob (wheelSubrow r625 625 821) b177 s177_9 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_9L1 : PrimeHeightJob (wheelSubrow r625 821 854) b177 s177_9 :=
  wheelSquare_price _ _ _ 854 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s177_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 854 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_9L2 : PrimeHeightJob (wheelSubrow r625 854 856) b177 s177_9 :=
  wheelSquare_price _ _ _ 856 (2*(LegendreP2.Interval.expPoint 32 (854*(1/2-r625.tau*s177_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 854 856 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_9L3 : PrimeHeightJob (wheelSubrow r625 856 865) b177 s177_9 :=
  wheelSquare_price _ _ _ 865 (2*(LegendreP2.Interval.expPoint 32 (856*(1/2-r625.tau*s177_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 856 865 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_9L4 : PrimeHeightJob (wheelSubrow r625 865 902) b177 s177_9 :=
  wheelSquare_price _ _ _ 902 (2*(LegendreP2.Interval.expPoint 32 (865*(1/2-r625.tau*s177_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 865 902 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_9L5 : PrimeHeightJob (wheelSubrow r625 902 950) b177 s177_9 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (902*(1/2-r625.tau*s177_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 902 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_9Paid : PrimeHeightJob r625 b177 s177_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 856 950 b177 s177_9 (wheelSubrow_join r625 625 821 856 b177 s177_9 s177_9L0 (wheelSubrow_join r625 821 854 856 b177 s177_9 s177_9L1 s177_9L2)) (wheelSubrow_join r625 856 865 950 b177 s177_9 s177_9L3 (wheelSubrow_join r625 865 902 950 b177 s177_9 s177_9L4 s177_9L5)))
private theorem s177_10L0 : PrimeHeightJob (wheelSubrow r625 625 822) b177 s177_10 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_10L1 : PrimeHeightJob (wheelSubrow r625 822 857) b177 s177_10 :=
  wheelSquare_price _ _ _ 857 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s177_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 857 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_10L2 : PrimeHeightJob (wheelSubrow r625 857 859) b177 s177_10 :=
  wheelSquare_price _ _ _ 859 (2*(LegendreP2.Interval.expPoint 32 (857*(1/2-r625.tau*s177_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 857 859 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_10L3 : PrimeHeightJob (wheelSubrow r625 859 868) b177 s177_10 :=
  wheelSquare_price _ _ _ 868 (2*(LegendreP2.Interval.expPoint 32 (859*(1/2-r625.tau*s177_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 859 868 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_10L4 : PrimeHeightJob (wheelSubrow r625 868 905) b177 s177_10 :=
  wheelSquare_price _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (868*(1/2-r625.tau*s177_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 868 905 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_10L5 : PrimeHeightJob (wheelSubrow r625 905 950) b177 s177_10 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s177_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 905 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_10Paid : PrimeHeightJob r625 b177 s177_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 859 950 b177 s177_10 (wheelSubrow_join r625 625 822 859 b177 s177_10 s177_10L0 (wheelSubrow_join r625 822 857 859 b177 s177_10 s177_10L1 s177_10L2)) (wheelSubrow_join r625 859 868 950 b177 s177_10 s177_10L3 (wheelSubrow_join r625 868 905 950 b177 s177_10 s177_10L4 s177_10L5)))
private theorem s177_11L0 : PrimeHeightJob (wheelSubrow r625 625 824) b177 s177_11 :=
  wheelSquare_price _ _ _ 824 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 824 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_11L1 : PrimeHeightJob (wheelSubrow r625 824 860) b177 s177_11 :=
  wheelSquare_price _ _ _ 860 (2*(LegendreP2.Interval.expPoint 32 (824*(1/2-r625.tau*s177_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 824 860 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_11L2 : PrimeHeightJob (wheelSubrow r625 860 862) b177 s177_11 :=
  wheelSquare_price _ _ _ 862 (2*(LegendreP2.Interval.expPoint 32 (860*(1/2-r625.tau*s177_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 860 862 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_11L3 : PrimeHeightJob (wheelSubrow r625 862 870) b177 s177_11 :=
  wheelSquare_price _ _ _ 870 (2*(LegendreP2.Interval.expPoint 32 (862*(1/2-r625.tau*s177_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 862 870 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_11L4 : PrimeHeightJob (wheelSubrow r625 870 903) b177 s177_11 :=
  wheelSquare_price _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (870*(1/2-r625.tau*s177_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 870 903 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_11L5 : PrimeHeightJob (wheelSubrow r625 903 950) b177 s177_11 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s177_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 903 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_11Paid : PrimeHeightJob r625 b177 s177_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 862 950 b177 s177_11 (wheelSubrow_join r625 625 824 862 b177 s177_11 s177_11L0 (wheelSubrow_join r625 824 860 862 b177 s177_11 s177_11L1 s177_11L2)) (wheelSubrow_join r625 862 870 950 b177 s177_11 s177_11L3 (wheelSubrow_join r625 870 903 950 b177 s177_11 s177_11L4 s177_11L5)))
private theorem s177_12L0 : PrimeHeightJob (wheelSubrow r625 625 826) b177 s177_12 :=
  wheelSquare_price _ _ _ 826 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 826 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_12L1 : PrimeHeightJob (wheelSubrow r625 826 864) b177 s177_12 :=
  wheelSquare_price _ _ _ 864 (2*(LegendreP2.Interval.expPoint 32 (826*(1/2-r625.tau*s177_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 826 864 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_12L2 : PrimeHeightJob (wheelSubrow r625 864 869) b177 s177_12 :=
  wheelSquare_price _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (864*(1/2-r625.tau*s177_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 864 869 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_12L3 : PrimeHeightJob (wheelSubrow r625 869 890) b177 s177_12 :=
  wheelSquare_price _ _ _ 890 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s177_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 869 890 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_12L4 : PrimeHeightJob (wheelSubrow r625 890 950) b177 s177_12 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (890*(1/2-r625.tau*s177_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 890 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_12Paid : PrimeHeightJob r625 b177 s177_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 864 950 b177 s177_12 (wheelSubrow_join r625 625 826 864 b177 s177_12 s177_12L0 s177_12L1) (wheelSubrow_join r625 864 869 950 b177 s177_12 s177_12L2 (wheelSubrow_join r625 869 890 950 b177 s177_12 s177_12L3 s177_12L4)))
private theorem s177_13L0 : PrimeHeightJob (wheelSubrow r625 625 827) b177 s177_13 :=
  wheelSquare_price _ _ _ 827 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 827 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_13L1 : PrimeHeightJob (wheelSubrow r625 827 866) b177 s177_13 :=
  wheelSquare_price _ _ _ 866 (2*(LegendreP2.Interval.expPoint 32 (827*(1/2-r625.tau*s177_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 827 866 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_13L2 : PrimeHeightJob (wheelSubrow r625 866 867) b177 s177_13 :=
  wheelSquare_price _ _ _ 867 (2*(LegendreP2.Interval.expPoint 32 (866*(1/2-r625.tau*s177_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 866 867 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_13L3 : PrimeHeightJob (wheelSubrow r625 867 871) b177 s177_13 :=
  wheelSquare_price _ _ _ 871 (2*(LegendreP2.Interval.expPoint 32 (867*(1/2-r625.tau*s177_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 867 871 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_13L4 : PrimeHeightJob (wheelSubrow r625 871 888) b177 s177_13 :=
  wheelSquare_price _ _ _ 888 (2*(LegendreP2.Interval.expPoint 32 (871*(1/2-r625.tau*s177_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 871 888 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_13L5 : PrimeHeightJob (wheelSubrow r625 888 950) b177 s177_13 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (888*(1/2-r625.tau*s177_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 888 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_13Paid : PrimeHeightJob r625 b177 s177_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 867 950 b177 s177_13 (wheelSubrow_join r625 625 827 867 b177 s177_13 s177_13L0 (wheelSubrow_join r625 827 866 867 b177 s177_13 s177_13L1 s177_13L2)) (wheelSubrow_join r625 867 871 950 b177 s177_13 s177_13L3 (wheelSubrow_join r625 871 888 950 b177 s177_13 s177_13L4 s177_13L5)))
private theorem s177_14L0 : PrimeHeightJob (wheelSubrow r625 625 830) b177 s177_14 :=
  wheelSquare_price _ _ _ 830 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 830 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_14L1 : PrimeHeightJob (wheelSubrow r625 830 870) b177 s177_14 :=
  wheelSquare_price _ _ _ 870 (2*(LegendreP2.Interval.expPoint 32 (830*(1/2-r625.tau*s177_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 830 870 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_14L2 : PrimeHeightJob (wheelSubrow r625 870 874) b177 s177_14 :=
  wheelSquare_price _ _ _ 874 (2*(LegendreP2.Interval.expPoint 32 (870*(1/2-r625.tau*s177_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 870 874 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_14L3 : PrimeHeightJob (wheelSubrow r625 874 891) b177 s177_14 :=
  wheelSquare_price _ _ _ 891 (2*(LegendreP2.Interval.expPoint 32 (874*(1/2-r625.tau*s177_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 874 891 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_14L4 : PrimeHeightJob (wheelSubrow r625 891 950) b177 s177_14 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (891*(1/2-r625.tau*s177_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 891 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_14Paid : PrimeHeightJob r625 b177 s177_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 870 950 b177 s177_14 (wheelSubrow_join r625 625 830 870 b177 s177_14 s177_14L0 s177_14L1) (wheelSubrow_join r625 870 874 950 b177 s177_14 s177_14L2 (wheelSubrow_join r625 874 891 950 b177 s177_14 s177_14L3 s177_14L4)))
private theorem s177_15L0 : PrimeHeightJob (wheelSubrow r625 625 830) b177 s177_15 :=
  wheelSquare_price _ _ _ 830 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 830 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_15L1 : PrimeHeightJob (wheelSubrow r625 830 872) b177 s177_15 :=
  wheelSquare_price _ _ _ 872 (2*(LegendreP2.Interval.expPoint 32 (830*(1/2-r625.tau*s177_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 830 872 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_15L2 : PrimeHeightJob (wheelSubrow r625 872 873) b177 s177_15 :=
  wheelSquare_price _ _ _ 873 (2*(LegendreP2.Interval.expPoint 32 (872*(1/2-r625.tau*s177_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 872 873 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_15L3 : PrimeHeightJob (wheelSubrow r625 873 875) b177 s177_15 :=
  wheelSquare_price _ _ _ 875 (2*(LegendreP2.Interval.expPoint 32 (873*(1/2-r625.tau*s177_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 873 875 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_15L4 : PrimeHeightJob (wheelSubrow r625 875 884) b177 s177_15 :=
  wheelSquare_price _ _ _ 884 (2*(LegendreP2.Interval.expPoint 32 (875*(1/2-r625.tau*s177_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 875 884 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_15L5 : PrimeHeightJob (wheelSubrow r625 884 921) b177 s177_15 :=
  wheelSquare_price _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (884*(1/2-r625.tau*s177_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 884 921 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_15L6 : PrimeHeightJob (wheelSubrow r625 921 950) b177 s177_15 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s177_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 921 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_15Paid : PrimeHeightJob r625 b177 s177_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 873 950 b177 s177_15 (wheelSubrow_join r625 625 830 873 b177 s177_15 s177_15L0 (wheelSubrow_join r625 830 872 873 b177 s177_15 s177_15L1 s177_15L2)) (wheelSubrow_join r625 873 884 950 b177 s177_15 (wheelSubrow_join r625 873 875 884 b177 s177_15 s177_15L3 s177_15L4) (wheelSubrow_join r625 884 921 950 b177 s177_15 s177_15L5 s177_15L6)))
private theorem s177_16L0 : PrimeHeightJob (wheelSubrow r625 625 832) b177 s177_16 :=
  wheelSquare_price _ _ _ 832 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 832 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_16L1 : PrimeHeightJob (wheelSubrow r625 832 876) b177 s177_16 :=
  wheelSquare_price _ _ _ 876 (2*(LegendreP2.Interval.expPoint 32 (832*(1/2-r625.tau*s177_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 832 876 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_16L2 : PrimeHeightJob (wheelSubrow r625 876 878) b177 s177_16 :=
  wheelSquare_price _ _ _ 878 (2*(LegendreP2.Interval.expPoint 32 (876*(1/2-r625.tau*s177_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 876 878 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_16L3 : PrimeHeightJob (wheelSubrow r625 878 887) b177 s177_16 :=
  wheelSquare_price _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (878*(1/2-r625.tau*s177_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 878 887 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_16L4 : PrimeHeightJob (wheelSubrow r625 887 924) b177 s177_16 :=
  wheelSquare_price _ _ _ 924 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s177_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 887 924 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_16L5 : PrimeHeightJob (wheelSubrow r625 924 950) b177 s177_16 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (924*(1/2-r625.tau*s177_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 924 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_16Paid : PrimeHeightJob r625 b177 s177_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 878 950 b177 s177_16 (wheelSubrow_join r625 625 832 878 b177 s177_16 s177_16L0 (wheelSubrow_join r625 832 876 878 b177 s177_16 s177_16L1 s177_16L2)) (wheelSubrow_join r625 878 887 950 b177 s177_16 s177_16L3 (wheelSubrow_join r625 887 924 950 b177 s177_16 s177_16L4 s177_16L5)))
private theorem s177_17L0 : PrimeHeightJob (wheelSubrow r625 625 834) b177 s177_17 :=
  wheelSquare_price _ _ _ 834 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 834 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_17L1 : PrimeHeightJob (wheelSubrow r625 834 880) b177 s177_17 :=
  wheelSquare_price _ _ _ 880 (2*(LegendreP2.Interval.expPoint 32 (834*(1/2-r625.tau*s177_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 834 880 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_17L2 : PrimeHeightJob (wheelSubrow r625 880 885) b177 s177_17 :=
  wheelSquare_price _ _ _ 885 (2*(LegendreP2.Interval.expPoint 32 (880*(1/2-r625.tau*s177_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 880 885 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_17L3 : PrimeHeightJob (wheelSubrow r625 885 906) b177 s177_17 :=
  wheelSquare_price _ _ _ 906 (2*(LegendreP2.Interval.expPoint 32 (885*(1/2-r625.tau*s177_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 885 906 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_17L4 : PrimeHeightJob (wheelSubrow r625 906 950) b177 s177_17 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (906*(1/2-r625.tau*s177_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 906 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_17Paid : PrimeHeightJob r625 b177 s177_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 880 950 b177 s177_17 (wheelSubrow_join r625 625 834 880 b177 s177_17 s177_17L0 s177_17L1) (wheelSubrow_join r625 880 885 950 b177 s177_17 s177_17L2 (wheelSubrow_join r625 885 906 950 b177 s177_17 s177_17L3 s177_17L4)))
private theorem s177_18L0 : PrimeHeightJob (wheelSubrow r625 625 835) b177 s177_18 :=
  wheelSquare_price _ _ _ 835 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 835 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_18L1 : PrimeHeightJob (wheelSubrow r625 835 882) b177 s177_18 :=
  wheelSquare_price _ _ _ 882 (2*(LegendreP2.Interval.expPoint 32 (835*(1/2-r625.tau*s177_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 835 882 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_18L2 : PrimeHeightJob (wheelSubrow r625 882 883) b177 s177_18 :=
  wheelSquare_price _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (882*(1/2-r625.tau*s177_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 882 883 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_18L3 : PrimeHeightJob (wheelSubrow r625 883 887) b177 s177_18 :=
  wheelSquare_price _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s177_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 883 887 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_18L4 : PrimeHeightJob (wheelSubrow r625 887 903) b177 s177_18 :=
  wheelSquare_price _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s177_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 887 903 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_18L5 : PrimeHeightJob (wheelSubrow r625 903 950) b177 s177_18 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s177_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 903 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_18Paid : PrimeHeightJob r625 b177 s177_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 883 950 b177 s177_18 (wheelSubrow_join r625 625 835 883 b177 s177_18 s177_18L0 (wheelSubrow_join r625 835 882 883 b177 s177_18 s177_18L1 s177_18L2)) (wheelSubrow_join r625 883 887 950 b177 s177_18 s177_18L3 (wheelSubrow_join r625 887 903 950 b177 s177_18 s177_18L4 s177_18L5)))
private theorem s177_19L0 : PrimeHeightJob (wheelSubrow r625 625 837) b177 s177_19 :=
  wheelSquare_price _ _ _ 837 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 837 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_19L1 : PrimeHeightJob (wheelSubrow r625 837 886) b177 s177_19 :=
  wheelSquare_price _ _ _ 886 (2*(LegendreP2.Interval.expPoint 32 (837*(1/2-r625.tau*s177_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 837 886 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_19L2 : PrimeHeightJob (wheelSubrow r625 886 889) b177 s177_19 :=
  wheelSquare_price _ _ _ 889 (2*(LegendreP2.Interval.expPoint 32 (886*(1/2-r625.tau*s177_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 886 889 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_19L3 : PrimeHeightJob (wheelSubrow r625 889 902) b177 s177_19 :=
  wheelSquare_price _ _ _ 902 (2*(LegendreP2.Interval.expPoint 32 (889*(1/2-r625.tau*s177_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 889 902 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_19L4 : PrimeHeightJob (wheelSubrow r625 902 950) b177 s177_19 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (902*(1/2-r625.tau*s177_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 902 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_19Paid : PrimeHeightJob r625 b177 s177_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 886 950 b177 s177_19 (wheelSubrow_join r625 625 837 886 b177 s177_19 s177_19L0 s177_19L1) (wheelSubrow_join r625 886 889 950 b177 s177_19 s177_19L2 (wheelSubrow_join r625 889 902 950 b177 s177_19 s177_19L3 s177_19L4)))
private theorem s177_20L0 : PrimeHeightJob (wheelSubrow r625 625 838) b177 s177_20 :=
  wheelSquare_price _ _ _ 838 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 838 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_20L1 : PrimeHeightJob (wheelSubrow r625 838 889) b177 s177_20 :=
  wheelSquare_price _ _ _ 889 (2*(LegendreP2.Interval.expPoint 32 (838*(1/2-r625.tau*s177_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 838 889 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_20L2 : PrimeHeightJob (wheelSubrow r625 889 891) b177 s177_20 :=
  wheelSquare_price _ _ _ 891 (2*(LegendreP2.Interval.expPoint 32 (889*(1/2-r625.tau*s177_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 889 891 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_20L3 : PrimeHeightJob (wheelSubrow r625 891 900) b177 s177_20 :=
  wheelSquare_price _ _ _ 900 (2*(LegendreP2.Interval.expPoint 32 (891*(1/2-r625.tau*s177_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 891 900 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_20L4 : PrimeHeightJob (wheelSubrow r625 900 937) b177 s177_20 :=
  wheelSquare_price _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (900*(1/2-r625.tau*s177_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 900 937 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_20L5 : PrimeHeightJob (wheelSubrow r625 937 950) b177 s177_20 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s177_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_20Paid : PrimeHeightJob r625 b177 s177_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 891 950 b177 s177_20 (wheelSubrow_join r625 625 838 891 b177 s177_20 s177_20L0 (wheelSubrow_join r625 838 889 891 b177 s177_20 s177_20L1 s177_20L2)) (wheelSubrow_join r625 891 900 950 b177 s177_20 s177_20L3 (wheelSubrow_join r625 900 937 950 b177 s177_20 s177_20L4 s177_20L5)))
private theorem s177_21L0 : PrimeHeightJob (wheelSubrow r625 625 839) b177 s177_21 :=
  wheelSquare_price _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 839 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_21L1 : PrimeHeightJob (wheelSubrow r625 839 892) b177 s177_21 :=
  wheelSquare_price _ _ _ 892 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s177_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 839 892 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_21L2 : PrimeHeightJob (wheelSubrow r625 892 893) b177 s177_21 :=
  wheelSquare_price _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (892*(1/2-r625.tau*s177_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 892 893 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_21L3 : PrimeHeightJob (wheelSubrow r625 893 897) b177 s177_21 :=
  wheelSquare_price _ _ _ 897 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s177_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 893 897 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_21L4 : PrimeHeightJob (wheelSubrow r625 897 914) b177 s177_21 :=
  wheelSquare_price _ _ _ 914 (2*(LegendreP2.Interval.expPoint 32 (897*(1/2-r625.tau*s177_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 897 914 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_21L5 : PrimeHeightJob (wheelSubrow r625 914 950) b177 s177_21 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (914*(1/2-r625.tau*s177_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 914 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_21Paid : PrimeHeightJob r625 b177 s177_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 893 950 b177 s177_21 (wheelSubrow_join r625 625 839 893 b177 s177_21 s177_21L0 (wheelSubrow_join r625 839 892 893 b177 s177_21 s177_21L1 s177_21L2)) (wheelSubrow_join r625 893 897 950 b177 s177_21 s177_21L3 (wheelSubrow_join r625 897 914 950 b177 s177_21 s177_21L4 s177_21L5)))
private theorem s177_22L0 : PrimeHeightJob (wheelSubrow r625 625 841) b177 s177_22 :=
  wheelSquare_price _ _ _ 841 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 841 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_22L1 : PrimeHeightJob (wheelSubrow r625 841 896) b177 s177_22 :=
  wheelSquare_price _ _ _ 896 (2*(LegendreP2.Interval.expPoint 32 (841*(1/2-r625.tau*s177_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 841 896 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_22L2 : PrimeHeightJob (wheelSubrow r625 896 899) b177 s177_22 :=
  wheelSquare_price _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (896*(1/2-r625.tau*s177_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 896 899 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_22L3 : PrimeHeightJob (wheelSubrow r625 899 912) b177 s177_22 :=
  wheelSquare_price _ _ _ 912 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s177_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 899 912 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_22L4 : PrimeHeightJob (wheelSubrow r625 912 950) b177 s177_22 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (912*(1/2-r625.tau*s177_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 912 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_22Paid : PrimeHeightJob r625 b177 s177_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 896 950 b177 s177_22 (wheelSubrow_join r625 625 841 896 b177 s177_22 s177_22L0 s177_22L1) (wheelSubrow_join r625 896 899 950 b177 s177_22 s177_22L2 (wheelSubrow_join r625 899 912 950 b177 s177_22 s177_22L3 s177_22L4)))
private theorem s177_23L0 : PrimeHeightJob (wheelSubrow r625 625 842) b177 s177_23 :=
  wheelSquare_price _ _ _ 842 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 842 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_23L1 : PrimeHeightJob (wheelSubrow r625 842 899) b177 s177_23 :=
  wheelSquare_price _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (842*(1/2-r625.tau*s177_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 842 899 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_23L2 : PrimeHeightJob (wheelSubrow r625 899 901) b177 s177_23 :=
  wheelSquare_price _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s177_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 899 901 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_23L3 : PrimeHeightJob (wheelSubrow r625 901 910) b177 s177_23 :=
  wheelSquare_price _ _ _ 910 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s177_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 901 910 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_23L4 : PrimeHeightJob (wheelSubrow r625 910 947) b177 s177_23 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (910*(1/2-r625.tau*s177_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 910 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_23L5 : PrimeHeightJob (wheelSubrow r625 947 950) b177 s177_23 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s177_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_23Paid : PrimeHeightJob r625 b177 s177_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 901 950 b177 s177_23 (wheelSubrow_join r625 625 842 901 b177 s177_23 s177_23L0 (wheelSubrow_join r625 842 899 901 b177 s177_23 s177_23L1 s177_23L2)) (wheelSubrow_join r625 901 910 950 b177 s177_23 s177_23L3 (wheelSubrow_join r625 910 947 950 b177 s177_23 s177_23L4 s177_23L5)))
private theorem s177_24L0 : PrimeHeightJob (wheelSubrow r625 625 843) b177 s177_24 :=
  wheelSquare_price _ _ _ 843 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 843 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_24L1 : PrimeHeightJob (wheelSubrow r625 843 902) b177 s177_24 :=
  wheelSquare_price _ _ _ 902 (2*(LegendreP2.Interval.expPoint 32 (843*(1/2-r625.tau*s177_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 843 902 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_24L2 : PrimeHeightJob (wheelSubrow r625 902 903) b177 s177_24 :=
  wheelSquare_price _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (902*(1/2-r625.tau*s177_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 902 903 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_24L3 : PrimeHeightJob (wheelSubrow r625 903 906) b177 s177_24 :=
  wheelSquare_price _ _ _ 906 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s177_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 903 906 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_24L4 : PrimeHeightJob (wheelSubrow r625 906 919) b177 s177_24 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (906*(1/2-r625.tau*s177_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 906 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_24L5 : PrimeHeightJob (wheelSubrow r625 919 950) b177 s177_24 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s177_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_24Paid : PrimeHeightJob r625 b177 s177_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 903 950 b177 s177_24 (wheelSubrow_join r625 625 843 903 b177 s177_24 s177_24L0 (wheelSubrow_join r625 843 902 903 b177 s177_24 s177_24L1 s177_24L2)) (wheelSubrow_join r625 903 906 950 b177 s177_24 s177_24L3 (wheelSubrow_join r625 906 919 950 b177 s177_24 s177_24L4 s177_24L5)))
private theorem s177_25L0 : PrimeHeightJob (wheelSubrow r625 625 845) b177 s177_25 :=
  wheelSquare_price _ _ _ 845 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 845 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_25L1 : PrimeHeightJob (wheelSubrow r625 845 906) b177 s177_25 :=
  wheelSquare_price _ _ _ 906 (2*(LegendreP2.Interval.expPoint 32 (845*(1/2-r625.tau*s177_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 845 906 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_25L2 : PrimeHeightJob (wheelSubrow r625 906 908) b177 s177_25 :=
  wheelSquare_price _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (906*(1/2-r625.tau*s177_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 906 908 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_25L3 : PrimeHeightJob (wheelSubrow r625 908 917) b177 s177_25 :=
  wheelSquare_price _ _ _ 917 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s177_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 908 917 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_25L4 : PrimeHeightJob (wheelSubrow r625 917 950) b177 s177_25 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (917*(1/2-r625.tau*s177_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 917 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_25Paid : PrimeHeightJob r625 b177 s177_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 906 950 b177 s177_25 (wheelSubrow_join r625 625 845 906 b177 s177_25 s177_25L0 s177_25L1) (wheelSubrow_join r625 906 908 950 b177 s177_25 s177_25L2 (wheelSubrow_join r625 908 917 950 b177 s177_25 s177_25L3 s177_25L4)))
private theorem s177_26L0 : PrimeHeightJob (wheelSubrow r625 625 846) b177 s177_26 :=
  wheelSquare_price _ _ _ 846 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 846 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_26L1 : PrimeHeightJob (wheelSubrow r625 846 909) b177 s177_26 :=
  wheelSquare_price _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (846*(1/2-r625.tau*s177_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 846 909 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_26L2 : PrimeHeightJob (wheelSubrow r625 909 911) b177 s177_26 :=
  wheelSquare_price _ _ _ 911 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s177_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 909 911 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_26L3 : PrimeHeightJob (wheelSubrow r625 911 919) b177 s177_26 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (911*(1/2-r625.tau*s177_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 911 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_26L4 : PrimeHeightJob (wheelSubrow r625 919 950) b177 s177_26 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s177_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_26Paid : PrimeHeightJob r625 b177 s177_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 909 950 b177 s177_26 (wheelSubrow_join r625 625 846 909 b177 s177_26 s177_26L0 s177_26L1) (wheelSubrow_join r625 909 911 950 b177 s177_26 s177_26L2 (wheelSubrow_join r625 911 919 950 b177 s177_26 s177_26L3 s177_26L4)))
private theorem s177_27L0 : PrimeHeightJob (wheelSubrow r625 625 846) b177 s177_27 :=
  wheelSquare_price _ _ _ 846 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 846 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_27L1 : PrimeHeightJob (wheelSubrow r625 846 912) b177 s177_27 :=
  wheelSquare_price _ _ _ 912 (2*(LegendreP2.Interval.expPoint 32 (846*(1/2-r625.tau*s177_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 846 912 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_27L2 : PrimeHeightJob (wheelSubrow r625 912 914) b177 s177_27 :=
  wheelSquare_price _ _ _ 914 (2*(LegendreP2.Interval.expPoint 32 (912*(1/2-r625.tau*s177_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 912 914 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_27L3 : PrimeHeightJob (wheelSubrow r625 914 919) b177 s177_27 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (914*(1/2-r625.tau*s177_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 914 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_27L4 : PrimeHeightJob (wheelSubrow r625 919 940) b177 s177_27 :=
  wheelSquare_price _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s177_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 940 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_27L5 : PrimeHeightJob (wheelSubrow r625 940 950) b177 s177_27 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s177_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 940 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_27Paid : PrimeHeightJob r625 b177 s177_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 914 950 b177 s177_27 (wheelSubrow_join r625 625 846 914 b177 s177_27 s177_27L0 (wheelSubrow_join r625 846 912 914 b177 s177_27 s177_27L1 s177_27L2)) (wheelSubrow_join r625 914 919 950 b177 s177_27 s177_27L3 (wheelSubrow_join r625 919 940 950 b177 s177_27 s177_27L4 s177_27L5)))
private theorem s177_28L0 : PrimeHeightJob (wheelSubrow r625 625 847) b177 s177_28 :=
  wheelSquare_price _ _ _ 847 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 847 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_28L1 : PrimeHeightJob (wheelSubrow r625 847 913) b177 s177_28 :=
  wheelSquare_price _ _ _ 913 (2*(LegendreP2.Interval.expPoint 32 (847*(1/2-r625.tau*s177_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 847 913 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_28L2 : PrimeHeightJob (wheelSubrow r625 913 915) b177 s177_28 :=
  wheelSquare_price _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (913*(1/2-r625.tau*s177_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 913 915 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_28L3 : PrimeHeightJob (wheelSubrow r625 915 918) b177 s177_28 :=
  wheelSquare_price _ _ _ 918 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s177_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 915 918 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_28L4 : PrimeHeightJob (wheelSubrow r625 918 930) b177 s177_28 :=
  wheelSquare_price _ _ _ 930 (2*(LegendreP2.Interval.expPoint 32 (918*(1/2-r625.tau*s177_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 918 930 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_28L5 : PrimeHeightJob (wheelSubrow r625 930 950) b177 s177_28 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (930*(1/2-r625.tau*s177_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 930 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_28Paid : PrimeHeightJob r625 b177 s177_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 915 950 b177 s177_28 (wheelSubrow_join r625 625 847 915 b177 s177_28 s177_28L0 (wheelSubrow_join r625 847 913 915 b177 s177_28 s177_28L1 s177_28L2)) (wheelSubrow_join r625 915 918 950 b177 s177_28 s177_28L3 (wheelSubrow_join r625 918 930 950 b177 s177_28 s177_28L4 s177_28L5)))
private theorem s177_29L0 : PrimeHeightJob (wheelSubrow r625 625 847) b177 s177_29 :=
  wheelSquare_price _ _ _ 847 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 847 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_29L1 : PrimeHeightJob (wheelSubrow r625 847 915) b177 s177_29 :=
  wheelSquare_price _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (847*(1/2-r625.tau*s177_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 847 915 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_29L2 : PrimeHeightJob (wheelSubrow r625 915 917) b177 s177_29 :=
  wheelSquare_price _ _ _ 917 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s177_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 915 917 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_29L3 : PrimeHeightJob (wheelSubrow r625 917 921) b177 s177_29 :=
  wheelSquare_price _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (917*(1/2-r625.tau*s177_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 917 921 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_29L4 : PrimeHeightJob (wheelSubrow r625 921 938) b177 s177_29 :=
  wheelSquare_price _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s177_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 921 938 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_29L5 : PrimeHeightJob (wheelSubrow r625 938 950) b177 s177_29 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s177_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 938 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_29Paid : PrimeHeightJob r625 b177 s177_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 917 950 b177 s177_29 (wheelSubrow_join r625 625 847 917 b177 s177_29 s177_29L0 (wheelSubrow_join r625 847 915 917 b177 s177_29 s177_29L1 s177_29L2)) (wheelSubrow_join r625 917 921 950 b177 s177_29 s177_29L3 (wheelSubrow_join r625 921 938 950 b177 s177_29 s177_29L4 s177_29L5)))
private theorem s177_30L0 : PrimeHeightJob (wheelSubrow r625 625 848) b177 s177_30 :=
  wheelSquare_price _ _ _ 848 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 848 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_30L1 : PrimeHeightJob (wheelSubrow r625 848 917) b177 s177_30 :=
  wheelSquare_price _ _ _ 917 (2*(LegendreP2.Interval.expPoint 32 (848*(1/2-r625.tau*s177_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 848 917 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_30L2 : PrimeHeightJob (wheelSubrow r625 917 919) b177 s177_30 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (917*(1/2-r625.tau*s177_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 917 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_30L3 : PrimeHeightJob (wheelSubrow r625 919 924) b177 s177_30 :=
  wheelSquare_price _ _ _ 924 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s177_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 924 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_30L4 : PrimeHeightJob (wheelSubrow r625 924 945) b177 s177_30 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (924*(1/2-r625.tau*s177_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 924 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_30L5 : PrimeHeightJob (wheelSubrow r625 945 950) b177 s177_30 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s177_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_30Paid : PrimeHeightJob r625 b177 s177_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 919 950 b177 s177_30 (wheelSubrow_join r625 625 848 919 b177 s177_30 s177_30L0 (wheelSubrow_join r625 848 917 919 b177 s177_30 s177_30L1 s177_30L2)) (wheelSubrow_join r625 919 924 950 b177 s177_30 s177_30L3 (wheelSubrow_join r625 924 945 950 b177 s177_30 s177_30L4 s177_30L5)))
private theorem s177_31L0 : PrimeHeightJob (wheelSubrow r625 625 849) b177 s177_31 :=
  wheelSquare_price _ _ _ 849 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s177_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 849 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_31L1 : PrimeHeightJob (wheelSubrow r625 849 919) b177 s177_31 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (849*(1/2-r625.tau*s177_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 849 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_31L2 : PrimeHeightJob (wheelSubrow r625 919 921) b177 s177_31 :=
  wheelSquare_price _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s177_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 921 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s177_31L3 : PrimeHeightJob (wheelSubrow r625 921 927) b177 s177_31 :=
  wheelSquare_price _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s177_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 921 927 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_31L4 : PrimeHeightJob (wheelSubrow r625 927 950) b177 s177_31 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s177_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 927 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s177_31Paid : PrimeHeightJob r625 b177 s177_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 919 950 b177 s177_31 (wheelSubrow_join r625 625 849 919 b177 s177_31 s177_31L0 s177_31L1) (wheelSubrow_join r625 919 921 950 b177 s177_31 s177_31L2 (wheelSubrow_join r625 921 927 950 b177 s177_31 s177_31L3 s177_31L4)))
theorem complete177 : (∀ e∈b177.block.steps, PrimeHeightJob r625 b177 e) ∧ OscillationJob r625 b177 := by
  constructor
  · intro e he
    change e∈[s177_0,s177_1,s177_2,s177_3,s177_4,s177_5,s177_6,s177_7,s177_8,s177_9,s177_10,s177_11,s177_12,s177_13,s177_14,s177_15,s177_16,s177_17,s177_18,s177_19,s177_20,s177_21,s177_22,s177_23,s177_24,s177_25,s177_26,s177_27,s177_28,s177_29,s177_30,s177_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s177_0Paid
    · exact s177_1Paid
    · exact s177_2Paid
    · exact s177_3Paid
    · exact s177_4Paid
    · exact s177_5Paid
    · exact s177_6Paid
    · exact s177_7Paid
    · exact s177_8Paid
    · exact s177_9Paid
    · exact s177_10Paid
    · exact s177_11Paid
    · exact s177_12Paid
    · exact s177_13Paid
    · exact s177_14Paid
    · exact s177_15Paid
    · exact s177_16Paid
    · exact s177_17Paid
    · exact s177_18Paid
    · exact s177_19Paid
    · exact s177_20Paid
    · exact s177_21Paid
    · exact s177_22Paid
    · exact s177_23Paid
    · exact s177_24Paid
    · exact s177_25Paid
    · exact s177_26Paid
    · exact s177_27Paid
    · exact s177_28Paid
    · exact s177_29Paid
    · exact s177_30Paid
    · exact s177_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b177.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete177
private theorem s178_0L0 : PrimeHeightJob (wheelSubrow r625 625 849) b178 s178_0 :=
  wheelSquare_price _ _ _ 849 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 849 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_0L1 : PrimeHeightJob (wheelSubrow r625 849 921) b178 s178_0 :=
  wheelSquare_price _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (849*(1/2-r625.tau*s178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 849 921 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_0L2 : PrimeHeightJob (wheelSubrow r625 921 923) b178 s178_0 :=
  wheelSquare_price _ _ _ 923 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 921 923 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_0L3 : PrimeHeightJob (wheelSubrow r625 923 930) b178 s178_0 :=
  wheelSquare_price _ _ _ 930 (2*(LegendreP2.Interval.expPoint 32 (923*(1/2-r625.tau*s178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 923 930 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_0L4 : PrimeHeightJob (wheelSubrow r625 930 950) b178 s178_0 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (930*(1/2-r625.tau*s178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 930 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_0Paid : PrimeHeightJob r625 b178 s178_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 921 950 b178 s178_0 (wheelSubrow_join r625 625 849 921 b178 s178_0 s178_0L0 s178_0L1) (wheelSubrow_join r625 921 923 950 b178 s178_0 s178_0L2 (wheelSubrow_join r625 923 930 950 b178 s178_0 s178_0L3 s178_0L4)))
private theorem s178_1L0 : PrimeHeightJob (wheelSubrow r625 625 850) b178 s178_1 :=
  wheelSquare_price _ _ _ 850 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 850 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_1L1 : PrimeHeightJob (wheelSubrow r625 850 923) b178 s178_1 :=
  wheelSquare_price _ _ _ 923 (2*(LegendreP2.Interval.expPoint 32 (850*(1/2-r625.tau*s178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 850 923 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_1L2 : PrimeHeightJob (wheelSubrow r625 923 925) b178 s178_1 :=
  wheelSquare_price _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (923*(1/2-r625.tau*s178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 923 925 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_1L3 : PrimeHeightJob (wheelSubrow r625 925 933) b178 s178_1 :=
  wheelSquare_price _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 925 933 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_1L4 : PrimeHeightJob (wheelSubrow r625 933 950) b178 s178_1 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 933 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_1Paid : PrimeHeightJob r625 b178 s178_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 923 950 b178 s178_1 (wheelSubrow_join r625 625 850 923 b178 s178_1 s178_1L0 s178_1L1) (wheelSubrow_join r625 923 925 950 b178 s178_1 s178_1L2 (wheelSubrow_join r625 925 933 950 b178 s178_1 s178_1L3 s178_1L4)))
private theorem s178_2L0 : PrimeHeightJob (wheelSubrow r625 625 851) b178 s178_2 :=
  wheelSquare_price _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 851 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_2L1 : PrimeHeightJob (wheelSubrow r625 851 925) b178 s178_2 :=
  wheelSquare_price _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 851 925 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_2L2 : PrimeHeightJob (wheelSubrow r625 925 927) b178 s178_2 :=
  wheelSquare_price _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 925 927 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_2L3 : PrimeHeightJob (wheelSubrow r625 927 935) b178 s178_2 :=
  wheelSquare_price _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 927 935 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_2L4 : PrimeHeightJob (wheelSubrow r625 935 950) b178 s178_2 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 935 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_2Paid : PrimeHeightJob r625 b178 s178_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 925 950 b178 s178_2 (wheelSubrow_join r625 625 851 925 b178 s178_2 s178_2L0 s178_2L1) (wheelSubrow_join r625 925 927 950 b178 s178_2 s178_2L2 (wheelSubrow_join r625 927 935 950 b178 s178_2 s178_2L3 s178_2L4)))
private theorem s178_3L0 : PrimeHeightJob (wheelSubrow r625 625 851) b178 s178_3 :=
  wheelSquare_price _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 851 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_3L1 : PrimeHeightJob (wheelSubrow r625 851 926) b178 s178_3 :=
  wheelSquare_price _ _ _ 926 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 851 926 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_3L2 : PrimeHeightJob (wheelSubrow r625 926 929) b178 s178_3 :=
  wheelSquare_price _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (926*(1/2-r625.tau*s178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 926 929 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_3L3 : PrimeHeightJob (wheelSubrow r625 929 938) b178 s178_3 :=
  wheelSquare_price _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 929 938 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_3L4 : PrimeHeightJob (wheelSubrow r625 938 950) b178 s178_3 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 938 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_3Paid : PrimeHeightJob r625 b178 s178_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 926 950 b178 s178_3 (wheelSubrow_join r625 625 851 926 b178 s178_3 s178_3L0 s178_3L1) (wheelSubrow_join r625 926 929 950 b178 s178_3 s178_3L2 (wheelSubrow_join r625 929 938 950 b178 s178_3 s178_3L3 s178_3L4)))
private theorem s178_4L0 : PrimeHeightJob (wheelSubrow r625 625 851) b178 s178_4 :=
  wheelSquare_price _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 851 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_4L1 : PrimeHeightJob (wheelSubrow r625 851 929) b178 s178_4 :=
  wheelSquare_price _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 851 929 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_4L2 : PrimeHeightJob (wheelSubrow r625 929 931) b178 s178_4 :=
  wheelSquare_price _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 929 931 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_4L3 : PrimeHeightJob (wheelSubrow r625 931 933) b178 s178_4 :=
  wheelSquare_price _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 931 933 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_4L4 : PrimeHeightJob (wheelSubrow r625 933 942) b178 s178_4 :=
  wheelSquare_price _ _ _ 942 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 933 942 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_4L5 : PrimeHeightJob (wheelSubrow r625 942 950) b178 s178_4 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (942*(1/2-r625.tau*s178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 942 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_4Paid : PrimeHeightJob r625 b178 s178_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 931 950 b178 s178_4 (wheelSubrow_join r625 625 851 931 b178 s178_4 s178_4L0 (wheelSubrow_join r625 851 929 931 b178 s178_4 s178_4L1 s178_4L2)) (wheelSubrow_join r625 931 933 950 b178 s178_4 s178_4L3 (wheelSubrow_join r625 933 942 950 b178 s178_4 s178_4L4 s178_4L5)))
private theorem s178_5L0 : PrimeHeightJob (wheelSubrow r625 625 852) b178 s178_5 :=
  wheelSquare_price _ _ _ 852 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 852 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_5L1 : PrimeHeightJob (wheelSubrow r625 852 933) b178 s178_5 :=
  wheelSquare_price _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (852*(1/2-r625.tau*s178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 852 933 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_5L2 : PrimeHeightJob (wheelSubrow r625 933 935) b178 s178_5 :=
  wheelSquare_price _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 933 935 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_5L3 : PrimeHeightJob (wheelSubrow r625 935 939) b178 s178_5 :=
  wheelSquare_price _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 935 939 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_5L4 : PrimeHeightJob (wheelSubrow r625 939 950) b178 s178_5 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 939 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_5Paid : PrimeHeightJob r625 b178 s178_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 933 950 b178 s178_5 (wheelSubrow_join r625 625 852 933 b178 s178_5 s178_5L0 s178_5L1) (wheelSubrow_join r625 933 935 950 b178 s178_5 s178_5L2 (wheelSubrow_join r625 935 939 950 b178 s178_5 s178_5L3 s178_5L4)))
private theorem s178_6L0 : PrimeHeightJob (wheelSubrow r625 625 852) b178 s178_6 :=
  wheelSquare_price _ _ _ 852 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 852 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_6L1 : PrimeHeightJob (wheelSubrow r625 852 936) b178 s178_6 :=
  wheelSquare_price _ _ _ 936 (2*(LegendreP2.Interval.expPoint 32 (852*(1/2-r625.tau*s178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 852 936 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_6L2 : PrimeHeightJob (wheelSubrow r625 936 939) b178 s178_6 :=
  wheelSquare_price _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (936*(1/2-r625.tau*s178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 936 939 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_6L3 : PrimeHeightJob (wheelSubrow r625 939 944) b178 s178_6 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 939 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_6L4 : PrimeHeightJob (wheelSubrow r625 944 950) b178 s178_6 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_6Paid : PrimeHeightJob r625 b178 s178_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 936 950 b178 s178_6 (wheelSubrow_join r625 625 852 936 b178 s178_6 s178_6L0 s178_6L1) (wheelSubrow_join r625 936 939 950 b178 s178_6 s178_6L2 (wheelSubrow_join r625 939 944 950 b178 s178_6 s178_6L3 s178_6L4)))
private theorem s178_7L0 : PrimeHeightJob (wheelSubrow r625 625 853) b178 s178_7 :=
  wheelSquare_price _ _ _ 853 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 853 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_7L1 : PrimeHeightJob (wheelSubrow r625 853 940) b178 s178_7 :=
  wheelSquare_price _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (853*(1/2-r625.tau*s178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 853 940 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_7L2 : PrimeHeightJob (wheelSubrow r625 940 943) b178 s178_7 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 940 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_7L3 : PrimeHeightJob (wheelSubrow r625 943 949) b178 s178_7 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 943 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_7L4 : PrimeHeightJob (wheelSubrow r625 949 950) b178 s178_7 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_7Paid : PrimeHeightJob r625 b178 s178_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 940 950 b178 s178_7 (wheelSubrow_join r625 625 853 940 b178 s178_7 s178_7L0 s178_7L1) (wheelSubrow_join r625 940 943 950 b178 s178_7 s178_7L2 (wheelSubrow_join r625 943 949 950 b178 s178_7 s178_7L3 s178_7L4)))
private theorem s178_8L0 : PrimeHeightJob (wheelSubrow r625 625 854) b178 s178_8 :=
  wheelSquare_price _ _ _ 854 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 854 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s178_8L1 : PrimeHeightJob (wheelSubrow r625 854 944) b178 s178_8 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (854*(1/2-r625.tau*s178_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 854 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_8L2 : PrimeHeightJob (wheelSubrow r625 944 947) b178 s178_8 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s178_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_8L3 : PrimeHeightJob (wheelSubrow r625 947 950) b178 s178_8 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s178_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s178_8Paid : PrimeHeightJob r625 b178 s178_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 944 950 b178 s178_8 (wheelSubrow_join r625 625 854 944 b178 s178_8 s178_8L0 s178_8L1) (wheelSubrow_join r625 944 947 950 b178 s178_8 s178_8L2 s178_8L3))
private theorem s178_9L0 : PrimeHeightJob (wheelSubrow r625 625 855) b178 s178_9 :=
  wheelSquare_price _ _ _ 855 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 855 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s178_9L1 : PrimeHeightJob (wheelSubrow r625 855 947) b178 s178_9 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (855*(1/2-r625.tau*s178_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 855 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_9L2 : PrimeHeightJob (wheelSubrow r625 947 950) b178 s178_9 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s178_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_9Paid : PrimeHeightJob r625 b178 s178_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 855 950 b178 s178_9 s178_9L0 (wheelSubrow_join r625 855 947 950 b178 s178_9 s178_9L1 s178_9L2))
private theorem s178_10L0 : PrimeHeightJob (wheelSubrow r625 625 852) b178 s178_10 :=
  wheelSquare_price _ _ _ 852 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 852 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s178_10L1 : PrimeHeightJob (wheelSubrow r625 852 947) b178 s178_10 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (852*(1/2-r625.tau*s178_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 852 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_10L2 : PrimeHeightJob (wheelSubrow r625 947 950) b178 s178_10 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s178_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_10Paid : PrimeHeightJob r625 b178 s178_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 852 950 b178 s178_10 s178_10L0 (wheelSubrow_join r625 852 947 950 b178 s178_10 s178_10L1 s178_10L2))
private theorem s178_11L0 : PrimeHeightJob (wheelSubrow r625 625 850) b178 s178_11 :=
  wheelSquare_price _ _ _ 850 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 850 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s178_11L1 : PrimeHeightJob (wheelSubrow r625 850 946) b178 s178_11 :=
  wheelSquare_price _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (850*(1/2-r625.tau*s178_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 850 946 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_11L2 : PrimeHeightJob (wheelSubrow r625 946 950) b178 s178_11 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s178_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_11Paid : PrimeHeightJob r625 b178 s178_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 850 950 b178 s178_11 s178_11L0 (wheelSubrow_join r625 850 946 950 b178 s178_11 s178_11L1 s178_11L2))
private theorem s178_12L0 : PrimeHeightJob (wheelSubrow r625 625 847) b178 s178_12 :=
  wheelSquare_price _ _ _ 847 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 847 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s178_12L1 : PrimeHeightJob (wheelSubrow r625 847 946) b178 s178_12 :=
  wheelSquare_price _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (847*(1/2-r625.tau*s178_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 847 946 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_12L2 : PrimeHeightJob (wheelSubrow r625 946 950) b178 s178_12 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s178_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_12Paid : PrimeHeightJob r625 b178 s178_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 847 950 b178 s178_12 s178_12L0 (wheelSubrow_join r625 847 946 950 b178 s178_12 s178_12L1 s178_12L2))
private theorem s178_13L0 : PrimeHeightJob (wheelSubrow r625 625 844) b178 s178_13 :=
  wheelSquare_price _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 844 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s178_13L1 : PrimeHeightJob (wheelSubrow r625 844 945) b178 s178_13 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s178_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 844 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_13L2 : PrimeHeightJob (wheelSubrow r625 945 950) b178 s178_13 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s178_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_13Paid : PrimeHeightJob r625 b178 s178_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 844 950 b178 s178_13 s178_13L0 (wheelSubrow_join r625 844 945 950 b178 s178_13 s178_13L1 s178_13L2))
private theorem s178_14L0 : PrimeHeightJob (wheelSubrow r625 625 841) b178 s178_14 :=
  wheelSquare_price _ _ _ 841 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 841 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s178_14L1 : PrimeHeightJob (wheelSubrow r625 841 945) b178 s178_14 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (841*(1/2-r625.tau*s178_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 841 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_14L2 : PrimeHeightJob (wheelSubrow r625 945 950) b178 s178_14 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s178_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_14Paid : PrimeHeightJob r625 b178 s178_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 841 950 b178 s178_14 s178_14L0 (wheelSubrow_join r625 841 945 950 b178 s178_14 s178_14L1 s178_14L2))
private theorem s178_15L0 : PrimeHeightJob (wheelSubrow r625 625 839) b178 s178_15 :=
  wheelSquare_price _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 839 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_15L1 : PrimeHeightJob (wheelSubrow r625 839 945) b178 s178_15 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s178_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 839 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_15L2 : PrimeHeightJob (wheelSubrow r625 945 950) b178 s178_15 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s178_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_15Paid : PrimeHeightJob r625 b178 s178_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 839 950 b178 s178_15 s178_15L0 (wheelSubrow_join r625 839 945 950 b178 s178_15 s178_15L1 s178_15L2))
private theorem s178_16L0 : PrimeHeightJob (wheelSubrow r625 625 837) b178 s178_16 :=
  wheelSquare_price _ _ _ 837 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 837 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_16L1 : PrimeHeightJob (wheelSubrow r625 837 944) b178 s178_16 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (837*(1/2-r625.tau*s178_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 837 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_16L2 : PrimeHeightJob (wheelSubrow r625 944 950) b178 s178_16 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s178_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_16Paid : PrimeHeightJob r625 b178 s178_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 837 950 b178 s178_16 s178_16L0 (wheelSubrow_join r625 837 944 950 b178 s178_16 s178_16L1 s178_16L2))
private theorem s178_17L0 : PrimeHeightJob (wheelSubrow r625 625 834) b178 s178_17 :=
  wheelSquare_price _ _ _ 834 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 834 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_17L1 : PrimeHeightJob (wheelSubrow r625 834 943) b178 s178_17 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (834*(1/2-r625.tau*s178_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 834 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_17L2 : PrimeHeightJob (wheelSubrow r625 943 950) b178 s178_17 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s178_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_17Paid : PrimeHeightJob r625 b178 s178_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 834 950 b178 s178_17 s178_17L0 (wheelSubrow_join r625 834 943 950 b178 s178_17 s178_17L1 s178_17L2))
private theorem s178_18L0 : PrimeHeightJob (wheelSubrow r625 625 832) b178 s178_18 :=
  wheelSquare_price _ _ _ 832 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 832 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_18L1 : PrimeHeightJob (wheelSubrow r625 832 943) b178 s178_18 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (832*(1/2-r625.tau*s178_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 832 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_18L2 : PrimeHeightJob (wheelSubrow r625 943 950) b178 s178_18 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s178_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_18Paid : PrimeHeightJob r625 b178 s178_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 832 950 b178 s178_18 s178_18L0 (wheelSubrow_join r625 832 943 950 b178 s178_18 s178_18L1 s178_18L2))
private theorem s178_19L0 : PrimeHeightJob (wheelSubrow r625 625 829) b178 s178_19 :=
  wheelSquare_price _ _ _ 829 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 829 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_19L1 : PrimeHeightJob (wheelSubrow r625 829 942) b178 s178_19 :=
  wheelSquare_price _ _ _ 942 (2*(LegendreP2.Interval.expPoint 32 (829*(1/2-r625.tau*s178_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 829 942 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_19L2 : PrimeHeightJob (wheelSubrow r625 942 950) b178 s178_19 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (942*(1/2-r625.tau*s178_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 942 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_19Paid : PrimeHeightJob r625 b178 s178_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 829 950 b178 s178_19 s178_19L0 (wheelSubrow_join r625 829 942 950 b178 s178_19 s178_19L1 s178_19L2))
private theorem s178_20L0 : PrimeHeightJob (wheelSubrow r625 625 826) b178 s178_20 :=
  wheelSquare_price _ _ _ 826 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 826 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_20L1 : PrimeHeightJob (wheelSubrow r625 826 941) b178 s178_20 :=
  wheelSquare_price _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (826*(1/2-r625.tau*s178_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 826 941 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_20L2 : PrimeHeightJob (wheelSubrow r625 941 950) b178 s178_20 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s178_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_20Paid : PrimeHeightJob r625 b178 s178_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 826 950 b178 s178_20 s178_20L0 (wheelSubrow_join r625 826 941 950 b178 s178_20 s178_20L1 s178_20L2))
private theorem s178_21L0 : PrimeHeightJob (wheelSubrow r625 625 824) b178 s178_21 :=
  wheelSquare_price _ _ _ 824 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 824 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_21L1 : PrimeHeightJob (wheelSubrow r625 824 941) b178 s178_21 :=
  wheelSquare_price _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (824*(1/2-r625.tau*s178_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 824 941 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_21L2 : PrimeHeightJob (wheelSubrow r625 941 950) b178 s178_21 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s178_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_21Paid : PrimeHeightJob r625 b178 s178_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 824 950 b178 s178_21 s178_21L0 (wheelSubrow_join r625 824 941 950 b178 s178_21 s178_21L1 s178_21L2))
private theorem s178_22L0 : PrimeHeightJob (wheelSubrow r625 625 821) b178 s178_22 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_22L1 : PrimeHeightJob (wheelSubrow r625 821 940) b178 s178_22 :=
  wheelSquare_price _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s178_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 940 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_22L2 : PrimeHeightJob (wheelSubrow r625 940 950) b178 s178_22 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s178_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 940 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_22Paid : PrimeHeightJob r625 b178 s178_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 821 950 b178 s178_22 s178_22L0 (wheelSubrow_join r625 821 940 950 b178 s178_22 s178_22L1 s178_22L2))
private theorem s178_23L0 : PrimeHeightJob (wheelSubrow r625 625 818) b178 s178_23 :=
  wheelSquare_price _ _ _ 818 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 818 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_23L1 : PrimeHeightJob (wheelSubrow r625 818 939) b178 s178_23 :=
  wheelSquare_price _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (818*(1/2-r625.tau*s178_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 818 939 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_23L2 : PrimeHeightJob (wheelSubrow r625 939 950) b178 s178_23 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s178_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 939 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_23Paid : PrimeHeightJob r625 b178 s178_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 818 950 b178 s178_23 s178_23L0 (wheelSubrow_join r625 818 939 950 b178 s178_23 s178_23L1 s178_23L2))
private theorem s178_24L0 : PrimeHeightJob (wheelSubrow r625 625 815) b178 s178_24 :=
  wheelSquare_price _ _ _ 815 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 815 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_24L1 : PrimeHeightJob (wheelSubrow r625 815 938) b178 s178_24 :=
  wheelSquare_price _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (815*(1/2-r625.tau*s178_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 815 938 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_24L2 : PrimeHeightJob (wheelSubrow r625 938 950) b178 s178_24 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s178_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 938 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_24Paid : PrimeHeightJob r625 b178 s178_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 815 950 b178 s178_24 s178_24L0 (wheelSubrow_join r625 815 938 950 b178 s178_24 s178_24L1 s178_24L2))
private theorem s178_25L0 : PrimeHeightJob (wheelSubrow r625 625 812) b178 s178_25 :=
  wheelSquare_price _ _ _ 812 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 812 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_25L1 : PrimeHeightJob (wheelSubrow r625 812 937) b178 s178_25 :=
  wheelSquare_price _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (812*(1/2-r625.tau*s178_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 812 937 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_25L2 : PrimeHeightJob (wheelSubrow r625 937 950) b178 s178_25 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s178_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_25Paid : PrimeHeightJob r625 b178 s178_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 812 950 b178 s178_25 s178_25L0 (wheelSubrow_join r625 812 937 950 b178 s178_25 s178_25L1 s178_25L2))
private theorem s178_26L0 : PrimeHeightJob (wheelSubrow r625 625 809) b178 s178_26 :=
  wheelSquare_price _ _ _ 809 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 809 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_26L1 : PrimeHeightJob (wheelSubrow r625 809 935) b178 s178_26 :=
  wheelSquare_price _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (809*(1/2-r625.tau*s178_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 809 935 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_26L2 : PrimeHeightJob (wheelSubrow r625 935 950) b178 s178_26 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s178_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 935 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_26Paid : PrimeHeightJob r625 b178 s178_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 809 950 b178 s178_26 s178_26L0 (wheelSubrow_join r625 809 935 950 b178 s178_26 s178_26L1 s178_26L2))
private theorem s178_27L0 : PrimeHeightJob (wheelSubrow r625 625 806) b178 s178_27 :=
  wheelSquare_price _ _ _ 806 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 806 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_27L1 : PrimeHeightJob (wheelSubrow r625 806 934) b178 s178_27 :=
  wheelSquare_price _ _ _ 934 (2*(LegendreP2.Interval.expPoint 32 (806*(1/2-r625.tau*s178_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 806 934 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_27L2 : PrimeHeightJob (wheelSubrow r625 934 950) b178 s178_27 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (934*(1/2-r625.tau*s178_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 934 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_27Paid : PrimeHeightJob r625 b178 s178_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 806 950 b178 s178_27 s178_27L0 (wheelSubrow_join r625 806 934 950 b178 s178_27 s178_27L1 s178_27L2))
private theorem s178_28L0 : PrimeHeightJob (wheelSubrow r625 625 802) b178 s178_28 :=
  wheelSquare_price _ _ _ 802 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 802 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_28L1 : PrimeHeightJob (wheelSubrow r625 802 932) b178 s178_28 :=
  wheelSquare_price _ _ _ 932 (2*(LegendreP2.Interval.expPoint 32 (802*(1/2-r625.tau*s178_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 802 932 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_28L2 : PrimeHeightJob (wheelSubrow r625 932 949) b178 s178_28 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (932*(1/2-r625.tau*s178_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 932 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_28L3 : PrimeHeightJob (wheelSubrow r625 949 950) b178 s178_28 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s178_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_28Paid : PrimeHeightJob r625 b178 s178_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 932 950 b178 s178_28 (wheelSubrow_join r625 625 802 932 b178 s178_28 s178_28L0 s178_28L1) (wheelSubrow_join r625 932 949 950 b178 s178_28 s178_28L2 s178_28L3))
private theorem s178_29L0 : PrimeHeightJob (wheelSubrow r625 625 799) b178 s178_29 :=
  wheelSquare_price _ _ _ 799 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 799 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_29L1 : PrimeHeightJob (wheelSubrow r625 799 931) b178 s178_29 :=
  wheelSquare_price _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (799*(1/2-r625.tau*s178_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 799 931 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_29L2 : PrimeHeightJob (wheelSubrow r625 931 949) b178 s178_29 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s178_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 931 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_29L3 : PrimeHeightJob (wheelSubrow r625 949 950) b178 s178_29 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s178_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_29Paid : PrimeHeightJob r625 b178 s178_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 931 950 b178 s178_29 (wheelSubrow_join r625 625 799 931 b178 s178_29 s178_29L0 s178_29L1) (wheelSubrow_join r625 931 949 950 b178 s178_29 s178_29L2 s178_29L3))
private theorem s178_30L0 : PrimeHeightJob (wheelSubrow r625 625 796) b178 s178_30 :=
  wheelSquare_price _ _ _ 796 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 796 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_30L1 : PrimeHeightJob (wheelSubrow r625 796 929) b178 s178_30 :=
  wheelSquare_price _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (796*(1/2-r625.tau*s178_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 796 929 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_30L2 : PrimeHeightJob (wheelSubrow r625 929 949) b178 s178_30 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s178_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 929 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_30L3 : PrimeHeightJob (wheelSubrow r625 949 950) b178 s178_30 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s178_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_30Paid : PrimeHeightJob r625 b178 s178_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 929 950 b178 s178_30 (wheelSubrow_join r625 625 796 929 b178 s178_30 s178_30L0 s178_30L1) (wheelSubrow_join r625 929 949 950 b178 s178_30 s178_30L2 s178_30L3))
private theorem s178_31L0 : PrimeHeightJob (wheelSubrow r625 625 792) b178 s178_31 :=
  wheelSquare_price _ _ _ 792 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s178_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 792 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s178_31L1 : PrimeHeightJob (wheelSubrow r625 792 927) b178 s178_31 :=
  wheelSquare_price _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (792*(1/2-r625.tau*s178_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 792 927 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_31L2 : PrimeHeightJob (wheelSubrow r625 927 949) b178 s178_31 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s178_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 927 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_31L3 : PrimeHeightJob (wheelSubrow r625 949 950) b178 s178_31 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s178_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s178_31Paid : PrimeHeightJob r625 b178 s178_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 927 950 b178 s178_31 (wheelSubrow_join r625 625 792 927 b178 s178_31 s178_31L0 s178_31L1) (wheelSubrow_join r625 927 949 950 b178 s178_31 s178_31L2 s178_31L3))
theorem complete178 : (∀ e∈b178.block.steps, PrimeHeightJob r625 b178 e) ∧ OscillationJob r625 b178 := by
  constructor
  · intro e he
    change e∈[s178_0,s178_1,s178_2,s178_3,s178_4,s178_5,s178_6,s178_7,s178_8,s178_9,s178_10,s178_11,s178_12,s178_13,s178_14,s178_15,s178_16,s178_17,s178_18,s178_19,s178_20,s178_21,s178_22,s178_23,s178_24,s178_25,s178_26,s178_27,s178_28,s178_29,s178_30,s178_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact s178_24Paid
    · exact s178_25Paid
    · exact s178_26Paid
    · exact s178_27Paid
    · exact s178_28Paid
    · exact s178_29Paid
    · exact s178_30Paid
    · exact s178_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b178.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete178
private theorem s179_0L0 : PrimeHeightJob (wheelSubrow r625 625 789) b179 s179_0 :=
  wheelSquare_price _ _ _ 789 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 789 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_0L1 : PrimeHeightJob (wheelSubrow r625 789 925) b179 s179_0 :=
  wheelSquare_price _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (789*(1/2-r625.tau*s179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 789 925 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_0L2 : PrimeHeightJob (wheelSubrow r625 925 949) b179 s179_0 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 925 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_0L3 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_0 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_0Paid : PrimeHeightJob r625 b179 s179_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 925 950 b179 s179_0 (wheelSubrow_join r625 625 789 925 b179 s179_0 s179_0L0 s179_0L1) (wheelSubrow_join r625 925 949 950 b179 s179_0 s179_0L2 s179_0L3))
private theorem s179_1L0 : PrimeHeightJob (wheelSubrow r625 625 785) b179 s179_1 :=
  wheelSquare_price _ _ _ 785 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 785 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_1L1 : PrimeHeightJob (wheelSubrow r625 785 922) b179 s179_1 :=
  wheelSquare_price _ _ _ 922 (2*(LegendreP2.Interval.expPoint 32 (785*(1/2-r625.tau*s179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 785 922 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_1L2 : PrimeHeightJob (wheelSubrow r625 922 948) b179 s179_1 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (922*(1/2-r625.tau*s179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 922 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_1L3 : PrimeHeightJob (wheelSubrow r625 948 950) b179 s179_1 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_1Paid : PrimeHeightJob r625 b179 s179_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 922 950 b179 s179_1 (wheelSubrow_join r625 625 785 922 b179 s179_1 s179_1L0 s179_1L1) (wheelSubrow_join r625 922 948 950 b179 s179_1 s179_1L2 s179_1L3))
private theorem s179_2L0 : PrimeHeightJob (wheelSubrow r625 625 781) b179 s179_2 :=
  wheelSquare_price _ _ _ 781 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 781 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_2L1 : PrimeHeightJob (wheelSubrow r625 781 919) b179 s179_2 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (781*(1/2-r625.tau*s179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 781 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_2L2 : PrimeHeightJob (wheelSubrow r625 919 948) b179 s179_2 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_2L3 : PrimeHeightJob (wheelSubrow r625 948 950) b179 s179_2 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_2Paid : PrimeHeightJob r625 b179 s179_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 919 950 b179 s179_2 (wheelSubrow_join r625 625 781 919 b179 s179_2 s179_2L0 s179_2L1) (wheelSubrow_join r625 919 948 950 b179 s179_2 s179_2L2 s179_2L3))
private theorem s179_3L0 : PrimeHeightJob (wheelSubrow r625 625 777) b179 s179_3 :=
  wheelSquare_price _ _ _ 777 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 777 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_3L1 : PrimeHeightJob (wheelSubrow r625 777 916) b179 s179_3 :=
  wheelSquare_price _ _ _ 916 (2*(LegendreP2.Interval.expPoint 32 (777*(1/2-r625.tau*s179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 777 916 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_3L2 : PrimeHeightJob (wheelSubrow r625 916 948) b179 s179_3 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (916*(1/2-r625.tau*s179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 916 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_3L3 : PrimeHeightJob (wheelSubrow r625 948 950) b179 s179_3 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_3Paid : PrimeHeightJob r625 b179 s179_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 916 950 b179 s179_3 (wheelSubrow_join r625 625 777 916 b179 s179_3 s179_3L0 s179_3L1) (wheelSubrow_join r625 916 948 950 b179 s179_3 s179_3L2 s179_3L3))
private theorem s179_4L0 : PrimeHeightJob (wheelSubrow r625 625 773) b179 s179_4 :=
  wheelSquare_price _ _ _ 773 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 773 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_4L1 : PrimeHeightJob (wheelSubrow r625 773 913) b179 s179_4 :=
  wheelSquare_price _ _ _ 913 (2*(LegendreP2.Interval.expPoint 32 (773*(1/2-r625.tau*s179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 773 913 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_4L2 : PrimeHeightJob (wheelSubrow r625 913 947) b179 s179_4 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (913*(1/2-r625.tau*s179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 913 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_4L3 : PrimeHeightJob (wheelSubrow r625 947 950) b179 s179_4 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_4Paid : PrimeHeightJob r625 b179 s179_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 913 950 b179 s179_4 (wheelSubrow_join r625 625 773 913 b179 s179_4 s179_4L0 s179_4L1) (wheelSubrow_join r625 913 947 950 b179 s179_4 s179_4L2 s179_4L3))
private theorem s179_5L0 : PrimeHeightJob (wheelSubrow r625 625 769) b179 s179_5 :=
  wheelSquare_price _ _ _ 769 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 769 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_5L1 : PrimeHeightJob (wheelSubrow r625 769 909) b179 s179_5 :=
  wheelSquare_price _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (769*(1/2-r625.tau*s179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 769 909 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_5L2 : PrimeHeightJob (wheelSubrow r625 909 947) b179 s179_5 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 909 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_5L3 : PrimeHeightJob (wheelSubrow r625 947 950) b179 s179_5 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_5Paid : PrimeHeightJob r625 b179 s179_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 909 950 b179 s179_5 (wheelSubrow_join r625 625 769 909 b179 s179_5 s179_5L0 s179_5L1) (wheelSubrow_join r625 909 947 950 b179 s179_5 s179_5L2 s179_5L3))
private theorem s179_6L0 : PrimeHeightJob (wheelSubrow r625 625 765) b179 s179_6 :=
  wheelSquare_price _ _ _ 765 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 765 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_6L1 : PrimeHeightJob (wheelSubrow r625 765 905) b179 s179_6 :=
  wheelSquare_price _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (765*(1/2-r625.tau*s179_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 765 905 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_6L2 : PrimeHeightJob (wheelSubrow r625 905 946) b179 s179_6 :=
  wheelSquare_price _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s179_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 905 946 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_6L3 : PrimeHeightJob (wheelSubrow r625 946 950) b179 s179_6 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s179_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_6Paid : PrimeHeightJob r625 b179 s179_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 905 950 b179 s179_6 (wheelSubrow_join r625 625 765 905 b179 s179_6 s179_6L0 s179_6L1) (wheelSubrow_join r625 905 946 950 b179 s179_6 s179_6L2 s179_6L3))
private theorem s179_7L0 : PrimeHeightJob (wheelSubrow r625 625 761) b179 s179_7 :=
  wheelSquare_price _ _ _ 761 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 761 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_7L1 : PrimeHeightJob (wheelSubrow r625 761 901) b179 s179_7 :=
  wheelSquare_price _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (761*(1/2-r625.tau*s179_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 761 901 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_7L2 : PrimeHeightJob (wheelSubrow r625 901 946) b179 s179_7 :=
  wheelSquare_price _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s179_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 901 946 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_7L3 : PrimeHeightJob (wheelSubrow r625 946 950) b179 s179_7 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s179_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_7Paid : PrimeHeightJob r625 b179 s179_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 901 950 b179 s179_7 (wheelSubrow_join r625 625 761 901 b179 s179_7 s179_7L0 s179_7L1) (wheelSubrow_join r625 901 946 950 b179 s179_7 s179_7L2 s179_7L3))
private theorem s179_8L0 : PrimeHeightJob (wheelSubrow r625 625 756) b179 s179_8 :=
  wheelSquare_price _ _ _ 756 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 756 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_8L1 : PrimeHeightJob (wheelSubrow r625 756 896) b179 s179_8 :=
  wheelSquare_price _ _ _ 896 (2*(LegendreP2.Interval.expPoint 32 (756*(1/2-r625.tau*s179_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 756 896 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_8L2 : PrimeHeightJob (wheelSubrow r625 896 945) b179 s179_8 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (896*(1/2-r625.tau*s179_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 896 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_8L3 : PrimeHeightJob (wheelSubrow r625 945 950) b179 s179_8 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s179_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_8Paid : PrimeHeightJob r625 b179 s179_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 896 950 b179 s179_8 (wheelSubrow_join r625 625 756 896 b179 s179_8 s179_8L0 s179_8L1) (wheelSubrow_join r625 896 945 950 b179 s179_8 s179_8L2 s179_8L3))
private theorem s179_9L0 : PrimeHeightJob (wheelSubrow r625 625 752) b179 s179_9 :=
  wheelSquare_price _ _ _ 752 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 752 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_9L1 : PrimeHeightJob (wheelSubrow r625 752 890) b179 s179_9 :=
  wheelSquare_price _ _ _ 890 (2*(LegendreP2.Interval.expPoint 32 (752*(1/2-r625.tau*s179_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 752 890 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_9L2 : PrimeHeightJob (wheelSubrow r625 890 944) b179 s179_9 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (890*(1/2-r625.tau*s179_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 890 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_9L3 : PrimeHeightJob (wheelSubrow r625 944 950) b179 s179_9 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s179_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_9Paid : PrimeHeightJob r625 b179 s179_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 890 950 b179 s179_9 (wheelSubrow_join r625 625 752 890 b179 s179_9 s179_9L0 s179_9L1) (wheelSubrow_join r625 890 944 950 b179 s179_9 s179_9L2 s179_9L3))
private theorem s179_10L0 : PrimeHeightJob (wheelSubrow r625 625 747) b179 s179_10 :=
  wheelSquare_price _ _ _ 747 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 747 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_10L1 : PrimeHeightJob (wheelSubrow r625 747 884) b179 s179_10 :=
  wheelSquare_price _ _ _ 884 (2*(LegendreP2.Interval.expPoint 32 (747*(1/2-r625.tau*s179_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 747 884 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_10L2 : PrimeHeightJob (wheelSubrow r625 884 942) b179 s179_10 :=
  wheelSquare_price _ _ _ 942 (2*(LegendreP2.Interval.expPoint 32 (884*(1/2-r625.tau*s179_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 884 942 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_10L3 : PrimeHeightJob (wheelSubrow r625 942 950) b179 s179_10 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (942*(1/2-r625.tau*s179_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 942 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_10Paid : PrimeHeightJob r625 b179 s179_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 884 950 b179 s179_10 (wheelSubrow_join r625 625 747 884 b179 s179_10 s179_10L0 s179_10L1) (wheelSubrow_join r625 884 942 950 b179 s179_10 s179_10L2 s179_10L3))
private theorem s179_11L0 : PrimeHeightJob (wheelSubrow r625 625 743) b179 s179_11 :=
  wheelSquare_price _ _ _ 743 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 743 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_11L1 : PrimeHeightJob (wheelSubrow r625 743 878) b179 s179_11 :=
  wheelSquare_price _ _ _ 878 (2*(LegendreP2.Interval.expPoint 32 (743*(1/2-r625.tau*s179_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 743 878 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_11L2 : PrimeHeightJob (wheelSubrow r625 878 941) b179 s179_11 :=
  wheelSquare_price _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (878*(1/2-r625.tau*s179_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 878 941 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_11L3 : PrimeHeightJob (wheelSubrow r625 941 949) b179 s179_11 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s179_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 941 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_11L4 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_11 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_11Paid : PrimeHeightJob r625 b179 s179_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 878 950 b179 s179_11 (wheelSubrow_join r625 625 743 878 b179 s179_11 s179_11L0 s179_11L1) (wheelSubrow_join r625 878 941 950 b179 s179_11 s179_11L2 (wheelSubrow_join r625 941 949 950 b179 s179_11 s179_11L3 s179_11L4)))
private theorem s179_12L0 : PrimeHeightJob (wheelSubrow r625 625 738) b179 s179_12 :=
  wheelSquare_price _ _ _ 738 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 738 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_12L1 : PrimeHeightJob (wheelSubrow r625 738 871) b179 s179_12 :=
  wheelSquare_price _ _ _ 871 (2*(LegendreP2.Interval.expPoint 32 (738*(1/2-r625.tau*s179_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 738 871 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_12L2 : PrimeHeightJob (wheelSubrow r625 871 939) b179 s179_12 :=
  wheelSquare_price _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (871*(1/2-r625.tau*s179_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 871 939 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_12L3 : PrimeHeightJob (wheelSubrow r625 939 949) b179 s179_12 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s179_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 939 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_12L4 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_12 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_12Paid : PrimeHeightJob r625 b179 s179_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 871 950 b179 s179_12 (wheelSubrow_join r625 625 738 871 b179 s179_12 s179_12L0 s179_12L1) (wheelSubrow_join r625 871 939 950 b179 s179_12 s179_12L2 (wheelSubrow_join r625 939 949 950 b179 s179_12 s179_12L3 s179_12L4)))
private theorem s179_13L0 : PrimeHeightJob (wheelSubrow r625 625 733) b179 s179_13 :=
  wheelSquare_price _ _ _ 733 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 733 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_13L1 : PrimeHeightJob (wheelSubrow r625 733 863) b179 s179_13 :=
  wheelSquare_price _ _ _ 863 (2*(LegendreP2.Interval.expPoint 32 (733*(1/2-r625.tau*s179_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 733 863 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s179_13L2 : PrimeHeightJob (wheelSubrow r625 863 936) b179 s179_13 :=
  wheelSquare_price _ _ _ 936 (2*(LegendreP2.Interval.expPoint 32 (863*(1/2-r625.tau*s179_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 863 936 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_13L3 : PrimeHeightJob (wheelSubrow r625 936 949) b179 s179_13 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (936*(1/2-r625.tau*s179_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 936 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_13L4 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_13 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_13Paid : PrimeHeightJob r625 b179 s179_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 863 950 b179 s179_13 (wheelSubrow_join r625 625 733 863 b179 s179_13 s179_13L0 s179_13L1) (wheelSubrow_join r625 863 936 950 b179 s179_13 s179_13L2 (wheelSubrow_join r625 936 949 950 b179 s179_13 s179_13L3 s179_13L4)))
private theorem s179_14L0 : PrimeHeightJob (wheelSubrow r625 625 730) b179 s179_14 :=
  wheelSquare_price _ _ _ 730 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 730 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_14L1 : PrimeHeightJob (wheelSubrow r625 730 858) b179 s179_14 :=
  wheelSquare_price _ _ _ 858 (2*(LegendreP2.Interval.expPoint 32 (730*(1/2-r625.tau*s179_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 730 858 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s179_14L2 : PrimeHeightJob (wheelSubrow r625 858 934) b179 s179_14 :=
  wheelSquare_price _ _ _ 934 (2*(LegendreP2.Interval.expPoint 32 (858*(1/2-r625.tau*s179_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 858 934 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_14L3 : PrimeHeightJob (wheelSubrow r625 934 949) b179 s179_14 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (934*(1/2-r625.tau*s179_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 934 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_14L4 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_14 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_14Paid : PrimeHeightJob r625 b179 s179_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 858 950 b179 s179_14 (wheelSubrow_join r625 625 730 858 b179 s179_14 s179_14L0 s179_14L1) (wheelSubrow_join r625 858 934 950 b179 s179_14 s179_14L2 (wheelSubrow_join r625 934 949 950 b179 s179_14 s179_14L3 s179_14L4)))
private theorem s179_15L0 : PrimeHeightJob (wheelSubrow r625 625 730) b179 s179_15 :=
  wheelSquare_price _ _ _ 730 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 730 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_15L1 : PrimeHeightJob (wheelSubrow r625 730 856) b179 s179_15 :=
  wheelSquare_price _ _ _ 856 (2*(LegendreP2.Interval.expPoint 32 (730*(1/2-r625.tau*s179_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 730 856 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s179_15L2 : PrimeHeightJob (wheelSubrow r625 856 933) b179 s179_15 :=
  wheelSquare_price _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (856*(1/2-r625.tau*s179_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 856 933 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_15L3 : PrimeHeightJob (wheelSubrow r625 933 948) b179 s179_15 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s179_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 933 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_15L4 : PrimeHeightJob (wheelSubrow r625 948 950) b179 s179_15 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s179_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_15Paid : PrimeHeightJob r625 b179 s179_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 856 950 b179 s179_15 (wheelSubrow_join r625 625 730 856 b179 s179_15 s179_15L0 s179_15L1) (wheelSubrow_join r625 856 933 950 b179 s179_15 s179_15L2 (wheelSubrow_join r625 933 948 950 b179 s179_15 s179_15L3 s179_15L4)))
private theorem s179_16L0 : PrimeHeightJob (wheelSubrow r625 625 730) b179 s179_16 :=
  wheelSquare_price _ _ _ 730 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 730 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_16L1 : PrimeHeightJob (wheelSubrow r625 730 853) b179 s179_16 :=
  wheelSquare_price _ _ _ 853 (2*(LegendreP2.Interval.expPoint 32 (730*(1/2-r625.tau*s179_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 730 853 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s179_16L2 : PrimeHeightJob (wheelSubrow r625 853 931) b179 s179_16 :=
  wheelSquare_price _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (853*(1/2-r625.tau*s179_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 853 931 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_16L3 : PrimeHeightJob (wheelSubrow r625 931 948) b179 s179_16 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s179_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 931 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_16L4 : PrimeHeightJob (wheelSubrow r625 948 950) b179 s179_16 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s179_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_16Paid : PrimeHeightJob r625 b179 s179_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 853 950 b179 s179_16 (wheelSubrow_join r625 625 730 853 b179 s179_16 s179_16L0 s179_16L1) (wheelSubrow_join r625 853 931 950 b179 s179_16 s179_16L2 (wheelSubrow_join r625 931 948 950 b179 s179_16 s179_16L3 s179_16L4)))
private theorem s179_17L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_17 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_17L1 : PrimeHeightJob (wheelSubrow r625 731 851) b179 s179_17 :=
  wheelSquare_price _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 851 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)
private theorem s179_17L2 : PrimeHeightJob (wheelSubrow r625 851 930) b179 s179_17 :=
  wheelSquare_price _ _ _ 930 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s179_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 851 930 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_17L3 : PrimeHeightJob (wheelSubrow r625 930 948) b179 s179_17 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (930*(1/2-r625.tau*s179_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 930 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_17L4 : PrimeHeightJob (wheelSubrow r625 948 950) b179 s179_17 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s179_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_17Paid : PrimeHeightJob r625 b179 s179_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 851 950 b179 s179_17 (wheelSubrow_join r625 625 731 851 b179 s179_17 s179_17L0 s179_17L1) (wheelSubrow_join r625 851 930 950 b179 s179_17 s179_17L2 (wheelSubrow_join r625 930 948 950 b179 s179_17 s179_17L3 s179_17L4)))
private theorem s179_18L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_18 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_18L1 : PrimeHeightJob (wheelSubrow r625 731 848) b179 s179_18 :=
  wheelSquare_price _ _ _ 848 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 848 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_18L2 : PrimeHeightJob (wheelSubrow r625 848 928) b179 s179_18 :=
  wheelSquare_price _ _ _ 928 (2*(LegendreP2.Interval.expPoint 32 (848*(1/2-r625.tau*s179_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 848 928 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_18L3 : PrimeHeightJob (wheelSubrow r625 928 947) b179 s179_18 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (928*(1/2-r625.tau*s179_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 928 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_18L4 : PrimeHeightJob (wheelSubrow r625 947 950) b179 s179_18 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s179_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_18Paid : PrimeHeightJob r625 b179 s179_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 848 950 b179 s179_18 (wheelSubrow_join r625 625 731 848 b179 s179_18 s179_18L0 s179_18L1) (wheelSubrow_join r625 848 928 950 b179 s179_18 s179_18L2 (wheelSubrow_join r625 928 947 950 b179 s179_18 s179_18L3 s179_18L4)))
private theorem s179_19L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_19 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_19L1 : PrimeHeightJob (wheelSubrow r625 731 846) b179 s179_19 :=
  wheelSquare_price _ _ _ 846 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 846 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_19L2 : PrimeHeightJob (wheelSubrow r625 846 926) b179 s179_19 :=
  wheelSquare_price _ _ _ 926 (2*(LegendreP2.Interval.expPoint 32 (846*(1/2-r625.tau*s179_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 846 926 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_19L3 : PrimeHeightJob (wheelSubrow r625 926 947) b179 s179_19 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (926*(1/2-r625.tau*s179_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 926 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_19L4 : PrimeHeightJob (wheelSubrow r625 947 950) b179 s179_19 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s179_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_19Paid : PrimeHeightJob r625 b179 s179_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 846 950 b179 s179_19 (wheelSubrow_join r625 625 731 846 b179 s179_19 s179_19L0 s179_19L1) (wheelSubrow_join r625 846 926 950 b179 s179_19 s179_19L2 (wheelSubrow_join r625 926 947 950 b179 s179_19 s179_19L3 s179_19L4)))
private theorem s179_20L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_20 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_20L1 : PrimeHeightJob (wheelSubrow r625 731 843) b179 s179_20 :=
  wheelSquare_price _ _ _ 843 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 843 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_20L2 : PrimeHeightJob (wheelSubrow r625 843 924) b179 s179_20 :=
  wheelSquare_price _ _ _ 924 (2*(LegendreP2.Interval.expPoint 32 (843*(1/2-r625.tau*s179_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 843 924 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_20L3 : PrimeHeightJob (wheelSubrow r625 924 946) b179 s179_20 :=
  wheelSquare_price _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (924*(1/2-r625.tau*s179_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 924 946 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_20L4 : PrimeHeightJob (wheelSubrow r625 946 950) b179 s179_20 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s179_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_20Paid : PrimeHeightJob r625 b179 s179_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 843 950 b179 s179_20 (wheelSubrow_join r625 625 731 843 b179 s179_20 s179_20L0 s179_20L1) (wheelSubrow_join r625 843 924 950 b179 s179_20 s179_20L2 (wheelSubrow_join r625 924 946 950 b179 s179_20 s179_20L3 s179_20L4)))
private theorem s179_21L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_21 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_21L1 : PrimeHeightJob (wheelSubrow r625 731 841) b179 s179_21 :=
  wheelSquare_price _ _ _ 841 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 841 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_21L2 : PrimeHeightJob (wheelSubrow r625 841 922) b179 s179_21 :=
  wheelSquare_price _ _ _ 922 (2*(LegendreP2.Interval.expPoint 32 (841*(1/2-r625.tau*s179_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 841 922 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_21L3 : PrimeHeightJob (wheelSubrow r625 922 946) b179 s179_21 :=
  wheelSquare_price _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (922*(1/2-r625.tau*s179_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 922 946 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_21L4 : PrimeHeightJob (wheelSubrow r625 946 950) b179 s179_21 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s179_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_21Paid : PrimeHeightJob r625 b179 s179_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 841 950 b179 s179_21 (wheelSubrow_join r625 625 731 841 b179 s179_21 s179_21L0 s179_21L1) (wheelSubrow_join r625 841 922 950 b179 s179_21 s179_21L2 (wheelSubrow_join r625 922 946 950 b179 s179_21 s179_21L3 s179_21L4)))
private theorem s179_22L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_22 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_22L1 : PrimeHeightJob (wheelSubrow r625 731 838) b179 s179_22 :=
  wheelSquare_price _ _ _ 838 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 838 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_22L2 : PrimeHeightJob (wheelSubrow r625 838 919) b179 s179_22 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (838*(1/2-r625.tau*s179_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 838 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_22L3 : PrimeHeightJob (wheelSubrow r625 919 945) b179 s179_22 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s179_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_22L4 : PrimeHeightJob (wheelSubrow r625 945 950) b179 s179_22 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s179_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_22Paid : PrimeHeightJob r625 b179 s179_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 838 950 b179 s179_22 (wheelSubrow_join r625 625 731 838 b179 s179_22 s179_22L0 s179_22L1) (wheelSubrow_join r625 838 919 950 b179 s179_22 s179_22L2 (wheelSubrow_join r625 919 945 950 b179 s179_22 s179_22L3 s179_22L4)))
private theorem s179_23L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_23 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_23L1 : PrimeHeightJob (wheelSubrow r625 731 835) b179 s179_23 :=
  wheelSquare_price _ _ _ 835 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 835 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_23L2 : PrimeHeightJob (wheelSubrow r625 835 916) b179 s179_23 :=
  wheelSquare_price _ _ _ 916 (2*(LegendreP2.Interval.expPoint 32 (835*(1/2-r625.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 835 916 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_23L3 : PrimeHeightJob (wheelSubrow r625 916 944) b179 s179_23 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (916*(1/2-r625.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 916 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_23L4 : PrimeHeightJob (wheelSubrow r625 944 949) b179 s179_23 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_23L5 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_23 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_23Paid : PrimeHeightJob r625 b179 s179_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 916 950 b179 s179_23 (wheelSubrow_join r625 625 731 916 b179 s179_23 s179_23L0 (wheelSubrow_join r625 731 835 916 b179 s179_23 s179_23L1 s179_23L2)) (wheelSubrow_join r625 916 944 950 b179 s179_23 s179_23L3 (wheelSubrow_join r625 944 949 950 b179 s179_23 s179_23L4 s179_23L5)))
private theorem s179_24L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_24 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_24L1 : PrimeHeightJob (wheelSubrow r625 731 835) b179 s179_24 :=
  wheelSquare_price _ _ _ 835 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 835 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_24L2 : PrimeHeightJob (wheelSubrow r625 835 916) b179 s179_24 :=
  wheelSquare_price _ _ _ 916 (2*(LegendreP2.Interval.expPoint 32 (835*(1/2-r625.tau*s179_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 835 916 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_24L3 : PrimeHeightJob (wheelSubrow r625 916 944) b179 s179_24 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (916*(1/2-r625.tau*s179_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 916 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_24L4 : PrimeHeightJob (wheelSubrow r625 944 949) b179 s179_24 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s179_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_24L5 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_24 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_24Paid : PrimeHeightJob r625 b179 s179_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 916 950 b179 s179_24 (wheelSubrow_join r625 625 731 916 b179 s179_24 s179_24L0 (wheelSubrow_join r625 731 835 916 b179 s179_24 s179_24L1 s179_24L2)) (wheelSubrow_join r625 916 944 950 b179 s179_24 s179_24L3 (wheelSubrow_join r625 944 949 950 b179 s179_24 s179_24L4 s179_24L5)))
private theorem s179_25L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_25 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_25L1 : PrimeHeightJob (wheelSubrow r625 731 834) b179 s179_25 :=
  wheelSquare_price _ _ _ 834 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 834 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_25L2 : PrimeHeightJob (wheelSubrow r625 834 915) b179 s179_25 :=
  wheelSquare_price _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (834*(1/2-r625.tau*s179_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 834 915 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_25L3 : PrimeHeightJob (wheelSubrow r625 915 944) b179 s179_25 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s179_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 915 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_25L4 : PrimeHeightJob (wheelSubrow r625 944 949) b179 s179_25 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s179_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_25L5 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_25 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_25Paid : PrimeHeightJob r625 b179 s179_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 915 950 b179 s179_25 (wheelSubrow_join r625 625 731 915 b179 s179_25 s179_25L0 (wheelSubrow_join r625 731 834 915 b179 s179_25 s179_25L1 s179_25L2)) (wheelSubrow_join r625 915 944 950 b179 s179_25 s179_25L3 (wheelSubrow_join r625 944 949 950 b179 s179_25 s179_25L4 s179_25L5)))
private theorem s179_26L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_26 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_26L1 : PrimeHeightJob (wheelSubrow r625 731 833) b179 s179_26 :=
  wheelSquare_price _ _ _ 833 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 833 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_26L2 : PrimeHeightJob (wheelSubrow r625 833 914) b179 s179_26 :=
  wheelSquare_price _ _ _ 914 (2*(LegendreP2.Interval.expPoint 32 (833*(1/2-r625.tau*s179_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 833 914 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_26L3 : PrimeHeightJob (wheelSubrow r625 914 943) b179 s179_26 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (914*(1/2-r625.tau*s179_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 914 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_26L4 : PrimeHeightJob (wheelSubrow r625 943 949) b179 s179_26 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s179_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 943 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_26L5 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_26 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_26Paid : PrimeHeightJob r625 b179 s179_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 914 950 b179 s179_26 (wheelSubrow_join r625 625 731 914 b179 s179_26 s179_26L0 (wheelSubrow_join r625 731 833 914 b179 s179_26 s179_26L1 s179_26L2)) (wheelSubrow_join r625 914 943 950 b179 s179_26 s179_26L3 (wheelSubrow_join r625 943 949 950 b179 s179_26 s179_26L4 s179_26L5)))
private theorem s179_27L0 : PrimeHeightJob (wheelSubrow r625 625 731) b179 s179_27 :=
  wheelSquare_price _ _ _ 731 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s179_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 731 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)
private theorem s179_27L1 : PrimeHeightJob (wheelSubrow r625 731 833) b179 s179_27 :=
  wheelSquare_price _ _ _ 833 (2*(LegendreP2.Interval.expPoint 32 (731*(1/2-r625.tau*s179_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 731 833 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)
private theorem s179_27L2 : PrimeHeightJob (wheelSubrow r625 833 914) b179 s179_27 :=
  wheelSquare_price _ _ _ 914 (2*(LegendreP2.Interval.expPoint 32 (833*(1/2-r625.tau*s179_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 833 914 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_27L3 : PrimeHeightJob (wheelSubrow r625 914 943) b179 s179_27 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (914*(1/2-r625.tau*s179_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 914 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_27L4 : PrimeHeightJob (wheelSubrow r625 943 949) b179 s179_27 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s179_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 943 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_27L5 : PrimeHeightJob (wheelSubrow r625 949 950) b179 s179_27 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s179_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s179_27Paid : PrimeHeightJob r625 b179 s179_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 914 950 b179 s179_27 (wheelSubrow_join r625 625 731 914 b179 s179_27 s179_27L0 (wheelSubrow_join r625 731 833 914 b179 s179_27 s179_27L1 s179_27L2)) (wheelSubrow_join r625 914 943 950 b179 s179_27 s179_27L3 (wheelSubrow_join r625 943 949 950 b179 s179_27 s179_27L4 s179_27L5)))
theorem complete179 : (∀ e∈b179.block.steps, PrimeHeightJob r625 b179 e) ∧ OscillationJob r625 b179 := by
  constructor
  · intro e he
    change e∈[s179_0,s179_1,s179_2,s179_3,s179_4,s179_5,s179_6,s179_7,s179_8,s179_9,s179_10,s179_11,s179_12,s179_13,s179_14,s179_15,s179_16,s179_17,s179_18,s179_19,s179_20,s179_21,s179_22,s179_23,s179_24,s179_25,s179_26,s179_27] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact s179_24Paid
    · exact s179_25Paid
    · exact s179_26Paid
    · exact s179_27Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b179.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete179
end Odd625
end
end K1Next
