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

private theorem s171_0L0 : PrimeHeightJob (wheelSubrow r625 625 808) b171 s171_0 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_0L1 : PrimeHeightJob (wheelSubrow r625 808 831) b171 s171_0 :=
  wheelSquare_price _ _ _ 831 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s171_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 831 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_0L2 : PrimeHeightJob (wheelSubrow r625 831 835) b171 s171_0 :=
  Parity.checkedMomentPrice _ _ _ 835 (2*(LegendreP2.Interval.expPoint 32 (831*(1/2-r625.tau*s171_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 831 835 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_0L3 : PrimeHeightJob (wheelSubrow r625 835 844) b171 s171_0 :=
  Parity.checkedMomentPrice _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (835*(1/2-r625.tau*s171_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 835 844 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_0L4 : PrimeHeightJob (wheelSubrow r625 844 862) b171 s171_0 :=
  Parity.checkedMomentPrice _ _ _ 862 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s171_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 844 862 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_0L5 : PrimeHeightJob (wheelSubrow r625 862 887) b171 s171_0 :=
  Parity.checkedMomentPrice _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (862*(1/2-r625.tau*s171_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 862 887 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_0L6 : PrimeHeightJob (wheelSubrow r625 887 909) b171 s171_0 :=
  Parity.checkedMomentPrice _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s171_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 887 909 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_0L7 : PrimeHeightJob (wheelSubrow r625 909 941) b171 s171_0 :=
  Parity.checkedMomentPrice _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s171_0.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 909 941 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_0L8 : PrimeHeightJob (wheelSubrow r625 941 950) b171 s171_0 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s171_0.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_0Paid : PrimeHeightJob r625 b171 s171_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 844 950 b171 s171_0 (wheelSubrow_join r625 625 831 844 b171 s171_0 (wheelSubrow_join r625 625 808 831 b171 s171_0 s171_0L0 s171_0L1) (wheelSubrow_join r625 831 835 844 b171 s171_0 s171_0L2 s171_0L3)) (wheelSubrow_join r625 844 887 950 b171 s171_0 (wheelSubrow_join r625 844 862 887 b171 s171_0 s171_0L4 s171_0L5) (wheelSubrow_join r625 887 909 950 b171 s171_0 s171_0L6 (wheelSubrow_join r625 909 941 950 b171 s171_0 s171_0L7 s171_0L8))))
private theorem s171_1L0 : PrimeHeightJob (wheelSubrow r625 625 809) b171 s171_1 :=
  wheelSquare_price _ _ _ 809 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 809 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_1L1 : PrimeHeightJob (wheelSubrow r625 809 833) b171 s171_1 :=
  wheelSquare_price _ _ _ 833 (2*(LegendreP2.Interval.expPoint 32 (809*(1/2-r625.tau*s171_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 809 833 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_1L2 : PrimeHeightJob (wheelSubrow r625 833 838) b171 s171_1 :=
  Parity.checkedMomentPrice _ _ _ 838 (2*(LegendreP2.Interval.expPoint 32 (833*(1/2-r625.tau*s171_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 833 838 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_1L3 : PrimeHeightJob (wheelSubrow r625 838 849) b171 s171_1 :=
  Parity.checkedMomentPrice _ _ _ 849 (2*(LegendreP2.Interval.expPoint 32 (838*(1/2-r625.tau*s171_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 838 849 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_1L4 : PrimeHeightJob (wheelSubrow r625 849 869) b171 s171_1 :=
  Parity.checkedMomentPrice _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (849*(1/2-r625.tau*s171_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 849 869 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_1L5 : PrimeHeightJob (wheelSubrow r625 869 895) b171 s171_1 :=
  Parity.checkedMomentPrice _ _ _ 895 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s171_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 869 895 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_1L6 : PrimeHeightJob (wheelSubrow r625 895 920) b171 s171_1 :=
  Parity.checkedMomentPrice _ _ _ 920 (2*(LegendreP2.Interval.expPoint 32 (895*(1/2-r625.tau*s171_1.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 895 920 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_1L7 : PrimeHeightJob (wheelSubrow r625 920 950) b171 s171_1 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (920*(1/2-r625.tau*s171_1.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 920 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_1Paid : PrimeHeightJob r625 b171 s171_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 849 950 b171 s171_1 (wheelSubrow_join r625 625 833 849 b171 s171_1 (wheelSubrow_join r625 625 809 833 b171 s171_1 s171_1L0 s171_1L1) (wheelSubrow_join r625 833 838 849 b171 s171_1 s171_1L2 s171_1L3)) (wheelSubrow_join r625 849 895 950 b171 s171_1 (wheelSubrow_join r625 849 869 895 b171 s171_1 s171_1L4 s171_1L5) (wheelSubrow_join r625 895 920 950 b171 s171_1 s171_1L6 s171_1L7)))
private theorem s171_2L0 : PrimeHeightJob (wheelSubrow r625 625 809) b171 s171_2 :=
  wheelSquare_price _ _ _ 809 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 809 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_2L1 : PrimeHeightJob (wheelSubrow r625 809 834) b171 s171_2 :=
  wheelSquare_price _ _ _ 834 (2*(LegendreP2.Interval.expPoint 32 (809*(1/2-r625.tau*s171_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 809 834 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_2L2 : PrimeHeightJob (wheelSubrow r625 834 837) b171 s171_2 :=
  Parity.checkedMomentPrice _ _ _ 837 (2*(LegendreP2.Interval.expPoint 32 (834*(1/2-r625.tau*s171_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 834 837 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_2L3 : PrimeHeightJob (wheelSubrow r625 837 844) b171 s171_2 :=
  Parity.checkedMomentPrice _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (837*(1/2-r625.tau*s171_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 837 844 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_2L4 : PrimeHeightJob (wheelSubrow r625 844 859) b171 s171_2 :=
  Parity.checkedMomentPrice _ _ _ 859 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s171_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 844 859 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_2L5 : PrimeHeightJob (wheelSubrow r625 859 883) b171 s171_2 :=
  Parity.checkedMomentPrice _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (859*(1/2-r625.tau*s171_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 859 883 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_2L6 : PrimeHeightJob (wheelSubrow r625 883 908) b171 s171_2 :=
  Parity.checkedMomentPrice _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s171_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 883 908 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_2L7 : PrimeHeightJob (wheelSubrow r625 908 939) b171 s171_2 :=
  Parity.checkedMomentPrice _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s171_2.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 908 939 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_2L8 : PrimeHeightJob (wheelSubrow r625 939 950) b171 s171_2 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s171_2.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 939 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_2Paid : PrimeHeightJob r625 b171 s171_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 844 950 b171 s171_2 (wheelSubrow_join r625 625 834 844 b171 s171_2 (wheelSubrow_join r625 625 809 834 b171 s171_2 s171_2L0 s171_2L1) (wheelSubrow_join r625 834 837 844 b171 s171_2 s171_2L2 s171_2L3)) (wheelSubrow_join r625 844 883 950 b171 s171_2 (wheelSubrow_join r625 844 859 883 b171 s171_2 s171_2L4 s171_2L5) (wheelSubrow_join r625 883 908 950 b171 s171_2 s171_2L6 (wheelSubrow_join r625 908 939 950 b171 s171_2 s171_2L7 s171_2L8))))
private theorem s171_3L0 : PrimeHeightJob (wheelSubrow r625 625 810) b171 s171_3 :=
  wheelSquare_price _ _ _ 810 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 810 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_3L1 : PrimeHeightJob (wheelSubrow r625 810 836) b171 s171_3 :=
  wheelSquare_price _ _ _ 836 (2*(LegendreP2.Interval.expPoint 32 (810*(1/2-r625.tau*s171_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 810 836 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_3L2 : PrimeHeightJob (wheelSubrow r625 836 839) b171 s171_3 :=
  Parity.checkedMomentPrice _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (836*(1/2-r625.tau*s171_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 836 839 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_3L3 : PrimeHeightJob (wheelSubrow r625 839 846) b171 s171_3 :=
  Parity.checkedMomentPrice _ _ _ 846 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s171_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 839 846 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_3L4 : PrimeHeightJob (wheelSubrow r625 846 860) b171 s171_3 :=
  Parity.checkedMomentPrice _ _ _ 860 (2*(LegendreP2.Interval.expPoint 32 (846*(1/2-r625.tau*s171_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 846 860 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_3L5 : PrimeHeightJob (wheelSubrow r625 860 883) b171 s171_3 :=
  Parity.checkedMomentPrice _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (860*(1/2-r625.tau*s171_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 860 883 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_3L6 : PrimeHeightJob (wheelSubrow r625 883 908) b171 s171_3 :=
  Parity.checkedMomentPrice _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s171_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 883 908 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_3L7 : PrimeHeightJob (wheelSubrow r625 908 938) b171 s171_3 :=
  Parity.checkedMomentPrice _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s171_3.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 908 938 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_3L8 : PrimeHeightJob (wheelSubrow r625 938 950) b171 s171_3 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s171_3.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 938 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_3Paid : PrimeHeightJob r625 b171 s171_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 846 950 b171 s171_3 (wheelSubrow_join r625 625 836 846 b171 s171_3 (wheelSubrow_join r625 625 810 836 b171 s171_3 s171_3L0 s171_3L1) (wheelSubrow_join r625 836 839 846 b171 s171_3 s171_3L2 s171_3L3)) (wheelSubrow_join r625 846 883 950 b171 s171_3 (wheelSubrow_join r625 846 860 883 b171 s171_3 s171_3L4 s171_3L5) (wheelSubrow_join r625 883 908 950 b171 s171_3 s171_3L6 (wheelSubrow_join r625 908 938 950 b171 s171_3 s171_3L7 s171_3L8))))
private theorem s171_4L0 : PrimeHeightJob (wheelSubrow r625 625 811) b171 s171_4 :=
  wheelSquare_price _ _ _ 811 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 811 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_4L1 : PrimeHeightJob (wheelSubrow r625 811 837) b171 s171_4 :=
  wheelSquare_price _ _ _ 837 (2*(LegendreP2.Interval.expPoint 32 (811*(1/2-r625.tau*s171_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 811 837 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_4L2 : PrimeHeightJob (wheelSubrow r625 837 839) b171 s171_4 :=
  Parity.checkedMomentPrice _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (837*(1/2-r625.tau*s171_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 837 839 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_4L3 : PrimeHeightJob (wheelSubrow r625 839 844) b171 s171_4 :=
  Parity.checkedMomentPrice _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s171_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 839 844 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_4L4 : PrimeHeightJob (wheelSubrow r625 844 854) b171 s171_4 :=
  Parity.checkedMomentPrice _ _ _ 854 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s171_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 844 854 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_4L5 : PrimeHeightJob (wheelSubrow r625 854 873) b171 s171_4 :=
  Parity.checkedMomentPrice _ _ _ 873 (2*(LegendreP2.Interval.expPoint 32 (854*(1/2-r625.tau*s171_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 854 873 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_4L6 : PrimeHeightJob (wheelSubrow r625 873 898) b171 s171_4 :=
  Parity.checkedMomentPrice _ _ _ 898 (2*(LegendreP2.Interval.expPoint 32 (873*(1/2-r625.tau*s171_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 873 898 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_4L7 : PrimeHeightJob (wheelSubrow r625 898 919) b171 s171_4 :=
  Parity.checkedMomentPrice _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (898*(1/2-r625.tau*s171_4.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 898 919 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_4L8 : PrimeHeightJob (wheelSubrow r625 919 950) b171 s171_4 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s171_4.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 919 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_4Paid : PrimeHeightJob r625 b171 s171_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 844 950 b171 s171_4 (wheelSubrow_join r625 625 837 844 b171 s171_4 (wheelSubrow_join r625 625 811 837 b171 s171_4 s171_4L0 s171_4L1) (wheelSubrow_join r625 837 839 844 b171 s171_4 s171_4L2 s171_4L3)) (wheelSubrow_join r625 844 873 950 b171 s171_4 (wheelSubrow_join r625 844 854 873 b171 s171_4 s171_4L4 s171_4L5) (wheelSubrow_join r625 873 898 950 b171 s171_4 s171_4L6 (wheelSubrow_join r625 898 919 950 b171 s171_4 s171_4L7 s171_4L8))))
private theorem s171_5L0 : PrimeHeightJob (wheelSubrow r625 625 811) b171 s171_5 :=
  wheelSquare_price _ _ _ 811 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 811 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_5L1 : PrimeHeightJob (wheelSubrow r625 811 839) b171 s171_5 :=
  wheelSquare_price _ _ _ 839 (2*(LegendreP2.Interval.expPoint 32 (811*(1/2-r625.tau*s171_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 811 839 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_5L2 : PrimeHeightJob (wheelSubrow r625 839 841) b171 s171_5 :=
  Parity.checkedMomentPrice _ _ _ 841 (2*(LegendreP2.Interval.expPoint 32 (839*(1/2-r625.tau*s171_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 839 841 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_5L3 : PrimeHeightJob (wheelSubrow r625 841 846) b171 s171_5 :=
  Parity.checkedMomentPrice _ _ _ 846 (2*(LegendreP2.Interval.expPoint 32 (841*(1/2-r625.tau*s171_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 841 846 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_5L4 : PrimeHeightJob (wheelSubrow r625 846 856) b171 s171_5 :=
  Parity.checkedMomentPrice _ _ _ 856 (2*(LegendreP2.Interval.expPoint 32 (846*(1/2-r625.tau*s171_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 846 856 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_5L5 : PrimeHeightJob (wheelSubrow r625 856 875) b171 s171_5 :=
  Parity.checkedMomentPrice _ _ _ 875 (2*(LegendreP2.Interval.expPoint 32 (856*(1/2-r625.tau*s171_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 856 875 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_5L6 : PrimeHeightJob (wheelSubrow r625 875 900) b171 s171_5 :=
  Parity.checkedMomentPrice _ _ _ 900 (2*(LegendreP2.Interval.expPoint 32 (875*(1/2-r625.tau*s171_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 875 900 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_5L7 : PrimeHeightJob (wheelSubrow r625 900 921) b171 s171_5 :=
  Parity.checkedMomentPrice _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (900*(1/2-r625.tau*s171_5.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 900 921 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_5L8 : PrimeHeightJob (wheelSubrow r625 921 950) b171 s171_5 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s171_5.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 921 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_5Paid : PrimeHeightJob r625 b171 s171_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 846 950 b171 s171_5 (wheelSubrow_join r625 625 839 846 b171 s171_5 (wheelSubrow_join r625 625 811 839 b171 s171_5 s171_5L0 s171_5L1) (wheelSubrow_join r625 839 841 846 b171 s171_5 s171_5L2 s171_5L3)) (wheelSubrow_join r625 846 875 950 b171 s171_5 (wheelSubrow_join r625 846 856 875 b171 s171_5 s171_5L4 s171_5L5) (wheelSubrow_join r625 875 900 950 b171 s171_5 s171_5L6 (wheelSubrow_join r625 900 921 950 b171 s171_5 s171_5L7 s171_5L8))))
private theorem s171_6L0 : PrimeHeightJob (wheelSubrow r625 625 812) b171 s171_6 :=
  wheelSquare_price _ _ _ 812 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 812 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_6L1 : PrimeHeightJob (wheelSubrow r625 812 841) b171 s171_6 :=
  wheelSquare_price _ _ _ 841 (2*(LegendreP2.Interval.expPoint 32 (812*(1/2-r625.tau*s171_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 812 841 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_6L2 : PrimeHeightJob (wheelSubrow r625 841 843) b171 s171_6 :=
  Parity.checkedMomentPrice _ _ _ 843 (2*(LegendreP2.Interval.expPoint 32 (841*(1/2-r625.tau*s171_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 841 843 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_6L3 : PrimeHeightJob (wheelSubrow r625 843 848) b171 s171_6 :=
  Parity.checkedMomentPrice _ _ _ 848 (2*(LegendreP2.Interval.expPoint 32 (843*(1/2-r625.tau*s171_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 843 848 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_6L4 : PrimeHeightJob (wheelSubrow r625 848 859) b171 s171_6 :=
  Parity.checkedMomentPrice _ _ _ 859 (2*(LegendreP2.Interval.expPoint 32 (848*(1/2-r625.tau*s171_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 848 859 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_6L5 : PrimeHeightJob (wheelSubrow r625 859 879) b171 s171_6 :=
  Parity.checkedMomentPrice _ _ _ 879 (2*(LegendreP2.Interval.expPoint 32 (859*(1/2-r625.tau*s171_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 859 879 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_6L6 : PrimeHeightJob (wheelSubrow r625 879 904) b171 s171_6 :=
  Parity.checkedMomentPrice _ _ _ 904 (2*(LegendreP2.Interval.expPoint 32 (879*(1/2-r625.tau*s171_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 879 904 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_6L7 : PrimeHeightJob (wheelSubrow r625 904 927) b171 s171_6 :=
  Parity.checkedMomentPrice _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (904*(1/2-r625.tau*s171_6.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 904 927 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_6L8 : PrimeHeightJob (wheelSubrow r625 927 950) b171 s171_6 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s171_6.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 927 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_6Paid : PrimeHeightJob r625 b171 s171_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 848 950 b171 s171_6 (wheelSubrow_join r625 625 841 848 b171 s171_6 (wheelSubrow_join r625 625 812 841 b171 s171_6 s171_6L0 s171_6L1) (wheelSubrow_join r625 841 843 848 b171 s171_6 s171_6L2 s171_6L3)) (wheelSubrow_join r625 848 879 950 b171 s171_6 (wheelSubrow_join r625 848 859 879 b171 s171_6 s171_6L4 s171_6L5) (wheelSubrow_join r625 879 904 950 b171 s171_6 s171_6L6 (wheelSubrow_join r625 904 927 950 b171 s171_6 s171_6L7 s171_6L8))))
private theorem s171_7L0 : PrimeHeightJob (wheelSubrow r625 625 813) b171 s171_7 :=
  wheelSquare_price _ _ _ 813 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 813 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_7L1 : PrimeHeightJob (wheelSubrow r625 813 843) b171 s171_7 :=
  wheelSquare_price _ _ _ 843 (2*(LegendreP2.Interval.expPoint 32 (813*(1/2-r625.tau*s171_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 813 843 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_7L2 : PrimeHeightJob (wheelSubrow r625 843 846) b171 s171_7 :=
  Parity.checkedMomentPrice _ _ _ 846 (2*(LegendreP2.Interval.expPoint 32 (843*(1/2-r625.tau*s171_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 843 846 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_7L3 : PrimeHeightJob (wheelSubrow r625 846 853) b171 s171_7 :=
  Parity.checkedMomentPrice _ _ _ 853 (2*(LegendreP2.Interval.expPoint 32 (846*(1/2-r625.tau*s171_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 846 853 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_7L4 : PrimeHeightJob (wheelSubrow r625 853 867) b171 s171_7 :=
  Parity.checkedMomentPrice _ _ _ 867 (2*(LegendreP2.Interval.expPoint 32 (853*(1/2-r625.tau*s171_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 853 867 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_7L5 : PrimeHeightJob (wheelSubrow r625 867 890) b171 s171_7 :=
  Parity.checkedMomentPrice _ _ _ 890 (2*(LegendreP2.Interval.expPoint 32 (867*(1/2-r625.tau*s171_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 867 890 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_7L6 : PrimeHeightJob (wheelSubrow r625 890 915) b171 s171_7 :=
  Parity.checkedMomentPrice _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (890*(1/2-r625.tau*s171_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 890 915 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_7L7 : PrimeHeightJob (wheelSubrow r625 915 944) b171 s171_7 :=
  Parity.checkedMomentPrice _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s171_7.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 915 944 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_7L8 : PrimeHeightJob (wheelSubrow r625 944 950) b171 s171_7 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s171_7.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_7Paid : PrimeHeightJob r625 b171 s171_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 853 950 b171 s171_7 (wheelSubrow_join r625 625 843 853 b171 s171_7 (wheelSubrow_join r625 625 813 843 b171 s171_7 s171_7L0 s171_7L1) (wheelSubrow_join r625 843 846 853 b171 s171_7 s171_7L2 s171_7L3)) (wheelSubrow_join r625 853 890 950 b171 s171_7 (wheelSubrow_join r625 853 867 890 b171 s171_7 s171_7L4 s171_7L5) (wheelSubrow_join r625 890 915 950 b171 s171_7 s171_7L6 (wheelSubrow_join r625 915 944 950 b171 s171_7 s171_7L7 s171_7L8))))
private theorem s171_8L0 : PrimeHeightJob (wheelSubrow r625 625 814) b171 s171_8 :=
  wheelSquare_price _ _ _ 814 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 814 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_8L1 : PrimeHeightJob (wheelSubrow r625 814 845) b171 s171_8 :=
  wheelSquare_price _ _ _ 845 (2*(LegendreP2.Interval.expPoint 32 (814*(1/2-r625.tau*s171_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 814 845 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_8L2 : PrimeHeightJob (wheelSubrow r625 845 848) b171 s171_8 :=
  Parity.checkedMomentPrice _ _ _ 848 (2*(LegendreP2.Interval.expPoint 32 (845*(1/2-r625.tau*s171_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 845 848 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_8L3 : PrimeHeightJob (wheelSubrow r625 848 855) b171 s171_8 :=
  Parity.checkedMomentPrice _ _ _ 855 (2*(LegendreP2.Interval.expPoint 32 (848*(1/2-r625.tau*s171_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 848 855 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_8L4 : PrimeHeightJob (wheelSubrow r625 855 869) b171 s171_8 :=
  Parity.checkedMomentPrice _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (855*(1/2-r625.tau*s171_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 855 869 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_8L5 : PrimeHeightJob (wheelSubrow r625 869 892) b171 s171_8 :=
  Parity.checkedMomentPrice _ _ _ 892 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s171_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 869 892 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_8L6 : PrimeHeightJob (wheelSubrow r625 892 917) b171 s171_8 :=
  Parity.checkedMomentPrice _ _ _ 917 (2*(LegendreP2.Interval.expPoint 32 (892*(1/2-r625.tau*s171_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 892 917 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_8L7 : PrimeHeightJob (wheelSubrow r625 917 947) b171 s171_8 :=
  Parity.checkedMomentPrice _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (917*(1/2-r625.tau*s171_8.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 917 947 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_8L8 : PrimeHeightJob (wheelSubrow r625 947 950) b171 s171_8 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s171_8.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_8Paid : PrimeHeightJob r625 b171 s171_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 855 950 b171 s171_8 (wheelSubrow_join r625 625 845 855 b171 s171_8 (wheelSubrow_join r625 625 814 845 b171 s171_8 s171_8L0 s171_8L1) (wheelSubrow_join r625 845 848 855 b171 s171_8 s171_8L2 s171_8L3)) (wheelSubrow_join r625 855 892 950 b171 s171_8 (wheelSubrow_join r625 855 869 892 b171 s171_8 s171_8L4 s171_8L5) (wheelSubrow_join r625 892 917 950 b171 s171_8 s171_8L6 (wheelSubrow_join r625 917 947 950 b171 s171_8 s171_8L7 s171_8L8))))
private theorem s171_9L0 : PrimeHeightJob (wheelSubrow r625 625 815) b171 s171_9 :=
  wheelSquare_price _ _ _ 815 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 815 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_9L1 : PrimeHeightJob (wheelSubrow r625 815 847) b171 s171_9 :=
  wheelSquare_price _ _ _ 847 (2*(LegendreP2.Interval.expPoint 32 (815*(1/2-r625.tau*s171_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 815 847 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_9L2 : PrimeHeightJob (wheelSubrow r625 847 851) b171 s171_9 :=
  Parity.checkedMomentPrice _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (847*(1/2-r625.tau*s171_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 847 851 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_9L3 : PrimeHeightJob (wheelSubrow r625 851 860) b171 s171_9 :=
  Parity.checkedMomentPrice _ _ _ 860 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s171_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 851 860 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_9L4 : PrimeHeightJob (wheelSubrow r625 860 877) b171 s171_9 :=
  Parity.checkedMomentPrice _ _ _ 877 (2*(LegendreP2.Interval.expPoint 32 (860*(1/2-r625.tau*s171_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 860 877 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_9L5 : PrimeHeightJob (wheelSubrow r625 877 902) b171 s171_9 :=
  Parity.checkedMomentPrice _ _ _ 902 (2*(LegendreP2.Interval.expPoint 32 (877*(1/2-r625.tau*s171_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 877 902 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_9L6 : PrimeHeightJob (wheelSubrow r625 902 925) b171 s171_9 :=
  Parity.checkedMomentPrice _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (902*(1/2-r625.tau*s171_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 902 925 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_9L7 : PrimeHeightJob (wheelSubrow r625 925 950) b171 s171_9 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s171_9.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 925 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_9Paid : PrimeHeightJob r625 b171 s171_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 860 950 b171 s171_9 (wheelSubrow_join r625 625 847 860 b171 s171_9 (wheelSubrow_join r625 625 815 847 b171 s171_9 s171_9L0 s171_9L1) (wheelSubrow_join r625 847 851 860 b171 s171_9 s171_9L2 s171_9L3)) (wheelSubrow_join r625 860 902 950 b171 s171_9 (wheelSubrow_join r625 860 877 902 b171 s171_9 s171_9L4 s171_9L5) (wheelSubrow_join r625 902 925 950 b171 s171_9 s171_9L6 s171_9L7)))
private theorem s171_10L0 : PrimeHeightJob (wheelSubrow r625 625 816) b171 s171_10 :=
  wheelSquare_price _ _ _ 816 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 816 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_10L1 : PrimeHeightJob (wheelSubrow r625 816 849) b171 s171_10 :=
  wheelSquare_price _ _ _ 849 (2*(LegendreP2.Interval.expPoint 32 (816*(1/2-r625.tau*s171_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 816 849 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_10L2 : PrimeHeightJob (wheelSubrow r625 849 853) b171 s171_10 :=
  Parity.checkedMomentPrice _ _ _ 853 (2*(LegendreP2.Interval.expPoint 32 (849*(1/2-r625.tau*s171_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 849 853 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_10L3 : PrimeHeightJob (wheelSubrow r625 853 862) b171 s171_10 :=
  Parity.checkedMomentPrice _ _ _ 862 (2*(LegendreP2.Interval.expPoint 32 (853*(1/2-r625.tau*s171_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 853 862 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_10L4 : PrimeHeightJob (wheelSubrow r625 862 879) b171 s171_10 :=
  Parity.checkedMomentPrice _ _ _ 879 (2*(LegendreP2.Interval.expPoint 32 (862*(1/2-r625.tau*s171_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 862 879 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_10L5 : PrimeHeightJob (wheelSubrow r625 879 905) b171 s171_10 :=
  Parity.checkedMomentPrice _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (879*(1/2-r625.tau*s171_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 879 905 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_10L6 : PrimeHeightJob (wheelSubrow r625 905 928) b171 s171_10 :=
  Parity.checkedMomentPrice _ _ _ 928 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s171_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 905 928 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_10L7 : PrimeHeightJob (wheelSubrow r625 928 950) b171 s171_10 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (928*(1/2-r625.tau*s171_10.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 928 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_10Paid : PrimeHeightJob r625 b171 s171_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 862 950 b171 s171_10 (wheelSubrow_join r625 625 849 862 b171 s171_10 (wheelSubrow_join r625 625 816 849 b171 s171_10 s171_10L0 s171_10L1) (wheelSubrow_join r625 849 853 862 b171 s171_10 s171_10L2 s171_10L3)) (wheelSubrow_join r625 862 905 950 b171 s171_10 (wheelSubrow_join r625 862 879 905 b171 s171_10 s171_10L4 s171_10L5) (wheelSubrow_join r625 905 928 950 b171 s171_10 s171_10L6 s171_10L7)))
private theorem s171_11L0 : PrimeHeightJob (wheelSubrow r625 625 816) b171 s171_11 :=
  wheelSquare_price _ _ _ 816 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 816 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_11L1 : PrimeHeightJob (wheelSubrow r625 816 851) b171 s171_11 :=
  wheelSquare_price _ _ _ 851 (2*(LegendreP2.Interval.expPoint 32 (816*(1/2-r625.tau*s171_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 816 851 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_11L2 : PrimeHeightJob (wheelSubrow r625 851 855) b171 s171_11 :=
  Parity.checkedMomentPrice _ _ _ 855 (2*(LegendreP2.Interval.expPoint 32 (851*(1/2-r625.tau*s171_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 851 855 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_11L3 : PrimeHeightJob (wheelSubrow r625 855 864) b171 s171_11 :=
  Parity.checkedMomentPrice _ _ _ 864 (2*(LegendreP2.Interval.expPoint 32 (855*(1/2-r625.tau*s171_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 855 864 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_11L4 : PrimeHeightJob (wheelSubrow r625 864 882) b171 s171_11 :=
  Parity.checkedMomentPrice _ _ _ 882 (2*(LegendreP2.Interval.expPoint 32 (864*(1/2-r625.tau*s171_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 864 882 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_11L5 : PrimeHeightJob (wheelSubrow r625 882 908) b171 s171_11 :=
  Parity.checkedMomentPrice _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (882*(1/2-r625.tau*s171_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 882 908 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_11L6 : PrimeHeightJob (wheelSubrow r625 908 931) b171 s171_11 :=
  Parity.checkedMomentPrice _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s171_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 908 931 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_11L7 : PrimeHeightJob (wheelSubrow r625 931 950) b171 s171_11 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s171_11.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 931 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_11Paid : PrimeHeightJob r625 b171 s171_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 864 950 b171 s171_11 (wheelSubrow_join r625 625 851 864 b171 s171_11 (wheelSubrow_join r625 625 816 851 b171 s171_11 s171_11L0 s171_11L1) (wheelSubrow_join r625 851 855 864 b171 s171_11 s171_11L2 s171_11L3)) (wheelSubrow_join r625 864 908 950 b171 s171_11 (wheelSubrow_join r625 864 882 908 b171 s171_11 s171_11L4 s171_11L5) (wheelSubrow_join r625 908 931 950 b171 s171_11 s171_11L6 s171_11L7)))
private theorem s171_12L0 : PrimeHeightJob (wheelSubrow r625 625 817) b171 s171_12 :=
  wheelSquare_price _ _ _ 817 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 817 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_12L1 : PrimeHeightJob (wheelSubrow r625 817 853) b171 s171_12 :=
  wheelSquare_price _ _ _ 853 (2*(LegendreP2.Interval.expPoint 32 (817*(1/2-r625.tau*s171_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 817 853 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_12L2 : PrimeHeightJob (wheelSubrow r625 853 858) b171 s171_12 :=
  Parity.checkedMomentPrice _ _ _ 858 (2*(LegendreP2.Interval.expPoint 32 (853*(1/2-r625.tau*s171_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 853 858 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_12L3 : PrimeHeightJob (wheelSubrow r625 858 869) b171 s171_12 :=
  Parity.checkedMomentPrice _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (858*(1/2-r625.tau*s171_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 858 869 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_12L4 : PrimeHeightJob (wheelSubrow r625 869 889) b171 s171_12 :=
  Parity.checkedMomentPrice _ _ _ 889 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s171_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 869 889 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_12L5 : PrimeHeightJob (wheelSubrow r625 889 916) b171 s171_12 :=
  Parity.checkedMomentPrice _ _ _ 916 (2*(LegendreP2.Interval.expPoint 32 (889*(1/2-r625.tau*s171_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 889 916 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_12L6 : PrimeHeightJob (wheelSubrow r625 916 941) b171 s171_12 :=
  Parity.checkedMomentPrice _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (916*(1/2-r625.tau*s171_12.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 916 941 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_12L7 : PrimeHeightJob (wheelSubrow r625 941 950) b171 s171_12 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s171_12.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_12Paid : PrimeHeightJob r625 b171 s171_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 869 950 b171 s171_12 (wheelSubrow_join r625 625 853 869 b171 s171_12 (wheelSubrow_join r625 625 817 853 b171 s171_12 s171_12L0 s171_12L1) (wheelSubrow_join r625 853 858 869 b171 s171_12 s171_12L2 s171_12L3)) (wheelSubrow_join r625 869 916 950 b171 s171_12 (wheelSubrow_join r625 869 889 916 b171 s171_12 s171_12L4 s171_12L5) (wheelSubrow_join r625 916 941 950 b171 s171_12 s171_12L6 s171_12L7)))
private theorem s171_13L0 : PrimeHeightJob (wheelSubrow r625 625 818) b171 s171_13 :=
  wheelSquare_price _ _ _ 818 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 818 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_13L1 : PrimeHeightJob (wheelSubrow r625 818 855) b171 s171_13 :=
  wheelSquare_price _ _ _ 855 (2*(LegendreP2.Interval.expPoint 32 (818*(1/2-r625.tau*s171_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 818 855 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_13L2 : PrimeHeightJob (wheelSubrow r625 855 860) b171 s171_13 :=
  Parity.checkedMomentPrice _ _ _ 860 (2*(LegendreP2.Interval.expPoint 32 (855*(1/2-r625.tau*s171_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 855 860 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_13L3 : PrimeHeightJob (wheelSubrow r625 860 871) b171 s171_13 :=
  Parity.checkedMomentPrice _ _ _ 871 (2*(LegendreP2.Interval.expPoint 32 (860*(1/2-r625.tau*s171_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 860 871 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_13L4 : PrimeHeightJob (wheelSubrow r625 871 891) b171 s171_13 :=
  Parity.checkedMomentPrice _ _ _ 891 (2*(LegendreP2.Interval.expPoint 32 (871*(1/2-r625.tau*s171_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 871 891 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_13L5 : PrimeHeightJob (wheelSubrow r625 891 918) b171 s171_13 :=
  Parity.checkedMomentPrice _ _ _ 918 (2*(LegendreP2.Interval.expPoint 32 (891*(1/2-r625.tau*s171_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 891 918 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_13L6 : PrimeHeightJob (wheelSubrow r625 918 943) b171 s171_13 :=
  Parity.checkedMomentPrice _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (918*(1/2-r625.tau*s171_13.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 918 943 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_13L7 : PrimeHeightJob (wheelSubrow r625 943 950) b171 s171_13 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s171_13.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_13Paid : PrimeHeightJob r625 b171 s171_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 871 950 b171 s171_13 (wheelSubrow_join r625 625 855 871 b171 s171_13 (wheelSubrow_join r625 625 818 855 b171 s171_13 s171_13L0 s171_13L1) (wheelSubrow_join r625 855 860 871 b171 s171_13 s171_13L2 s171_13L3)) (wheelSubrow_join r625 871 918 950 b171 s171_13 (wheelSubrow_join r625 871 891 918 b171 s171_13 s171_13L4 s171_13L5) (wheelSubrow_join r625 918 943 950 b171 s171_13 s171_13L6 s171_13L7)))
private theorem s171_14L0 : PrimeHeightJob (wheelSubrow r625 625 818) b171 s171_14 :=
  wheelSquare_price _ _ _ 818 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 818 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_14L1 : PrimeHeightJob (wheelSubrow r625 818 856) b171 s171_14 :=
  wheelSquare_price _ _ _ 856 (2*(LegendreP2.Interval.expPoint 32 (818*(1/2-r625.tau*s171_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 818 856 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_14L2 : PrimeHeightJob (wheelSubrow r625 856 859) b171 s171_14 :=
  Parity.checkedMomentPrice _ _ _ 859 (2*(LegendreP2.Interval.expPoint 32 (856*(1/2-r625.tau*s171_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 856 859 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_14L3 : PrimeHeightJob (wheelSubrow r625 859 866) b171 s171_14 :=
  Parity.checkedMomentPrice _ _ _ 866 (2*(LegendreP2.Interval.expPoint 32 (859*(1/2-r625.tau*s171_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 859 866 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_14L4 : PrimeHeightJob (wheelSubrow r625 866 881) b171 s171_14 :=
  Parity.checkedMomentPrice _ _ _ 881 (2*(LegendreP2.Interval.expPoint 32 (866*(1/2-r625.tau*s171_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 866 881 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_14L5 : PrimeHeightJob (wheelSubrow r625 881 905) b171 s171_14 :=
  Parity.checkedMomentPrice _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (881*(1/2-r625.tau*s171_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 881 905 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_14L6 : PrimeHeightJob (wheelSubrow r625 905 931) b171 s171_14 :=
  Parity.checkedMomentPrice _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s171_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 905 931 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_14L7 : PrimeHeightJob (wheelSubrow r625 931 950) b171 s171_14 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s171_14.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 931 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_14Paid : PrimeHeightJob r625 b171 s171_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 866 950 b171 s171_14 (wheelSubrow_join r625 625 856 866 b171 s171_14 (wheelSubrow_join r625 625 818 856 b171 s171_14 s171_14L0 s171_14L1) (wheelSubrow_join r625 856 859 866 b171 s171_14 s171_14L2 s171_14L3)) (wheelSubrow_join r625 866 905 950 b171 s171_14 (wheelSubrow_join r625 866 881 905 b171 s171_14 s171_14L4 s171_14L5) (wheelSubrow_join r625 905 931 950 b171 s171_14 s171_14L6 s171_14L7)))
private theorem s171_15L0 : PrimeHeightJob (wheelSubrow r625 625 818) b171 s171_15 :=
  wheelSquare_price _ _ _ 818 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 818 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_15L1 : PrimeHeightJob (wheelSubrow r625 818 858) b171 s171_15 :=
  wheelSquare_price _ _ _ 858 (2*(LegendreP2.Interval.expPoint 32 (818*(1/2-r625.tau*s171_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 818 858 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_15L2 : PrimeHeightJob (wheelSubrow r625 858 861) b171 s171_15 :=
  Parity.checkedMomentPrice _ _ _ 861 (2*(LegendreP2.Interval.expPoint 32 (858*(1/2-r625.tau*s171_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 858 861 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_15L3 : PrimeHeightJob (wheelSubrow r625 861 868) b171 s171_15 :=
  Parity.checkedMomentPrice _ _ _ 868 (2*(LegendreP2.Interval.expPoint 32 (861*(1/2-r625.tau*s171_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 861 868 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_15L4 : PrimeHeightJob (wheelSubrow r625 868 883) b171 s171_15 :=
  Parity.checkedMomentPrice _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (868*(1/2-r625.tau*s171_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 868 883 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_15L5 : PrimeHeightJob (wheelSubrow r625 883 907) b171 s171_15 :=
  Parity.checkedMomentPrice _ _ _ 907 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s171_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 883 907 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_15L6 : PrimeHeightJob (wheelSubrow r625 907 933) b171 s171_15 :=
  Parity.checkedMomentPrice _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (907*(1/2-r625.tau*s171_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 907 933 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_15L7 : PrimeHeightJob (wheelSubrow r625 933 950) b171 s171_15 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s171_15.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 933 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_15Paid : PrimeHeightJob r625 b171 s171_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 868 950 b171 s171_15 (wheelSubrow_join r625 625 858 868 b171 s171_15 (wheelSubrow_join r625 625 818 858 b171 s171_15 s171_15L0 s171_15L1) (wheelSubrow_join r625 858 861 868 b171 s171_15 s171_15L2 s171_15L3)) (wheelSubrow_join r625 868 907 950 b171 s171_15 (wheelSubrow_join r625 868 883 907 b171 s171_15 s171_15L4 s171_15L5) (wheelSubrow_join r625 907 933 950 b171 s171_15 s171_15L6 s171_15L7)))
private theorem s171_16L0 : PrimeHeightJob (wheelSubrow r625 625 819) b171 s171_16 :=
  wheelSquare_price _ _ _ 819 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 819 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_16L1 : PrimeHeightJob (wheelSubrow r625 819 860) b171 s171_16 :=
  wheelSquare_price _ _ _ 860 (2*(LegendreP2.Interval.expPoint 32 (819*(1/2-r625.tau*s171_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 819 860 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_16L2 : PrimeHeightJob (wheelSubrow r625 860 863) b171 s171_16 :=
  Parity.checkedMomentPrice _ _ _ 863 (2*(LegendreP2.Interval.expPoint 32 (860*(1/2-r625.tau*s171_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 860 863 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_16L3 : PrimeHeightJob (wheelSubrow r625 863 870) b171 s171_16 :=
  Parity.checkedMomentPrice _ _ _ 870 (2*(LegendreP2.Interval.expPoint 32 (863*(1/2-r625.tau*s171_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 863 870 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_16L4 : PrimeHeightJob (wheelSubrow r625 870 885) b171 s171_16 :=
  Parity.checkedMomentPrice _ _ _ 885 (2*(LegendreP2.Interval.expPoint 32 (870*(1/2-r625.tau*s171_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 870 885 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_16L5 : PrimeHeightJob (wheelSubrow r625 885 909) b171 s171_16 :=
  Parity.checkedMomentPrice _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (885*(1/2-r625.tau*s171_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 885 909 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_16L6 : PrimeHeightJob (wheelSubrow r625 909 934) b171 s171_16 :=
  Parity.checkedMomentPrice _ _ _ 934 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s171_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 909 934 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_16L7 : PrimeHeightJob (wheelSubrow r625 934 950) b171 s171_16 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (934*(1/2-r625.tau*s171_16.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 934 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_16Paid : PrimeHeightJob r625 b171 s171_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 870 950 b171 s171_16 (wheelSubrow_join r625 625 860 870 b171 s171_16 (wheelSubrow_join r625 625 819 860 b171 s171_16 s171_16L0 s171_16L1) (wheelSubrow_join r625 860 863 870 b171 s171_16 s171_16L2 s171_16L3)) (wheelSubrow_join r625 870 909 950 b171 s171_16 (wheelSubrow_join r625 870 885 909 b171 s171_16 s171_16L4 s171_16L5) (wheelSubrow_join r625 909 934 950 b171 s171_16 s171_16L6 s171_16L7)))
private theorem s171_17L0 : PrimeHeightJob (wheelSubrow r625 625 819) b171 s171_17 :=
  wheelSquare_price _ _ _ 819 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 819 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_17L1 : PrimeHeightJob (wheelSubrow r625 819 862) b171 s171_17 :=
  wheelSquare_price _ _ _ 862 (2*(LegendreP2.Interval.expPoint 32 (819*(1/2-r625.tau*s171_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 819 862 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_17L2 : PrimeHeightJob (wheelSubrow r625 862 865) b171 s171_17 :=
  Parity.checkedMomentPrice _ _ _ 865 (2*(LegendreP2.Interval.expPoint 32 (862*(1/2-r625.tau*s171_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 862 865 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_17L3 : PrimeHeightJob (wheelSubrow r625 865 872) b171 s171_17 :=
  Parity.checkedMomentPrice _ _ _ 872 (2*(LegendreP2.Interval.expPoint 32 (865*(1/2-r625.tau*s171_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 865 872 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_17L4 : PrimeHeightJob (wheelSubrow r625 872 886) b171 s171_17 :=
  Parity.checkedMomentPrice _ _ _ 886 (2*(LegendreP2.Interval.expPoint 32 (872*(1/2-r625.tau*s171_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 872 886 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_17L5 : PrimeHeightJob (wheelSubrow r625 886 909) b171 s171_17 :=
  Parity.checkedMomentPrice _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (886*(1/2-r625.tau*s171_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 886 909 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_17L6 : PrimeHeightJob (wheelSubrow r625 909 935) b171 s171_17 :=
  Parity.checkedMomentPrice _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s171_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 909 935 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_17L7 : PrimeHeightJob (wheelSubrow r625 935 950) b171 s171_17 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s171_17.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 935 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_17Paid : PrimeHeightJob r625 b171 s171_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 872 950 b171 s171_17 (wheelSubrow_join r625 625 862 872 b171 s171_17 (wheelSubrow_join r625 625 819 862 b171 s171_17 s171_17L0 s171_17L1) (wheelSubrow_join r625 862 865 872 b171 s171_17 s171_17L2 s171_17L3)) (wheelSubrow_join r625 872 909 950 b171 s171_17 (wheelSubrow_join r625 872 886 909 b171 s171_17 s171_17L4 s171_17L5) (wheelSubrow_join r625 909 935 950 b171 s171_17 s171_17L6 s171_17L7)))
private theorem s171_18L0 : PrimeHeightJob (wheelSubrow r625 625 819) b171 s171_18 :=
  wheelSquare_price _ _ _ 819 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 819 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_18L1 : PrimeHeightJob (wheelSubrow r625 819 863) b171 s171_18 :=
  wheelSquare_price _ _ _ 863 (2*(LegendreP2.Interval.expPoint 32 (819*(1/2-r625.tau*s171_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 819 863 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_18L2 : PrimeHeightJob (wheelSubrow r625 863 865) b171 s171_18 :=
  Parity.checkedMomentPrice _ _ _ 865 (2*(LegendreP2.Interval.expPoint 32 (863*(1/2-r625.tau*s171_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 863 865 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_18L3 : PrimeHeightJob (wheelSubrow r625 865 870) b171 s171_18 :=
  Parity.checkedMomentPrice _ _ _ 870 (2*(LegendreP2.Interval.expPoint 32 (865*(1/2-r625.tau*s171_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 865 870 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_18L4 : PrimeHeightJob (wheelSubrow r625 870 881) b171 s171_18 :=
  Parity.checkedMomentPrice _ _ _ 881 (2*(LegendreP2.Interval.expPoint 32 (870*(1/2-r625.tau*s171_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 870 881 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_18L5 : PrimeHeightJob (wheelSubrow r625 881 901) b171 s171_18 :=
  Parity.checkedMomentPrice _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (881*(1/2-r625.tau*s171_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 881 901 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_18L6 : PrimeHeightJob (wheelSubrow r625 901 927) b171 s171_18 :=
  Parity.checkedMomentPrice _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s171_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 901 927 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_18L7 : PrimeHeightJob (wheelSubrow r625 927 950) b171 s171_18 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s171_18.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 927 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_18Paid : PrimeHeightJob r625 b171 s171_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 870 950 b171 s171_18 (wheelSubrow_join r625 625 863 870 b171 s171_18 (wheelSubrow_join r625 625 819 863 b171 s171_18 s171_18L0 s171_18L1) (wheelSubrow_join r625 863 865 870 b171 s171_18 s171_18L2 s171_18L3)) (wheelSubrow_join r625 870 901 950 b171 s171_18 (wheelSubrow_join r625 870 881 901 b171 s171_18 s171_18L4 s171_18L5) (wheelSubrow_join r625 901 927 950 b171 s171_18 s171_18L6 s171_18L7)))
private theorem s171_19L0 : PrimeHeightJob (wheelSubrow r625 625 820) b171 s171_19 :=
  wheelSquare_price _ _ _ 820 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 820 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_19L1 : PrimeHeightJob (wheelSubrow r625 820 865) b171 s171_19 :=
  wheelSquare_price _ _ _ 865 (2*(LegendreP2.Interval.expPoint 32 (820*(1/2-r625.tau*s171_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 820 865 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_19L2 : PrimeHeightJob (wheelSubrow r625 865 867) b171 s171_19 :=
  Parity.checkedMomentPrice _ _ _ 867 (2*(LegendreP2.Interval.expPoint 32 (865*(1/2-r625.tau*s171_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 865 867 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_19L3 : PrimeHeightJob (wheelSubrow r625 867 872) b171 s171_19 :=
  Parity.checkedMomentPrice _ _ _ 872 (2*(LegendreP2.Interval.expPoint 32 (867*(1/2-r625.tau*s171_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 867 872 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_19L4 : PrimeHeightJob (wheelSubrow r625 872 883) b171 s171_19 :=
  Parity.checkedMomentPrice _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (872*(1/2-r625.tau*s171_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 872 883 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_19L5 : PrimeHeightJob (wheelSubrow r625 883 903) b171 s171_19 :=
  Parity.checkedMomentPrice _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s171_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 883 903 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_19L6 : PrimeHeightJob (wheelSubrow r625 903 929) b171 s171_19 :=
  Parity.checkedMomentPrice _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s171_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 903 929 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_19L7 : PrimeHeightJob (wheelSubrow r625 929 950) b171 s171_19 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s171_19.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 929 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_19Paid : PrimeHeightJob r625 b171 s171_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 872 950 b171 s171_19 (wheelSubrow_join r625 625 865 872 b171 s171_19 (wheelSubrow_join r625 625 820 865 b171 s171_19 s171_19L0 s171_19L1) (wheelSubrow_join r625 865 867 872 b171 s171_19 s171_19L2 s171_19L3)) (wheelSubrow_join r625 872 903 950 b171 s171_19 (wheelSubrow_join r625 872 883 903 b171 s171_19 s171_19L4 s171_19L5) (wheelSubrow_join r625 903 929 950 b171 s171_19 s171_19L6 s171_19L7)))
private theorem s171_20L0 : PrimeHeightJob (wheelSubrow r625 625 820) b171 s171_20 :=
  wheelSquare_price _ _ _ 820 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 820 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_20L1 : PrimeHeightJob (wheelSubrow r625 820 867) b171 s171_20 :=
  wheelSquare_price _ _ _ 867 (2*(LegendreP2.Interval.expPoint 32 (820*(1/2-r625.tau*s171_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 820 867 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_20L2 : PrimeHeightJob (wheelSubrow r625 867 869) b171 s171_20 :=
  Parity.checkedMomentPrice _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (867*(1/2-r625.tau*s171_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 867 869 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_20L3 : PrimeHeightJob (wheelSubrow r625 869 874) b171 s171_20 :=
  Parity.checkedMomentPrice _ _ _ 874 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s171_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 869 874 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_20L4 : PrimeHeightJob (wheelSubrow r625 874 885) b171 s171_20 :=
  Parity.checkedMomentPrice _ _ _ 885 (2*(LegendreP2.Interval.expPoint 32 (874*(1/2-r625.tau*s171_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 874 885 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_20L5 : PrimeHeightJob (wheelSubrow r625 885 905) b171 s171_20 :=
  Parity.checkedMomentPrice _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (885*(1/2-r625.tau*s171_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 885 905 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_20L6 : PrimeHeightJob (wheelSubrow r625 905 931) b171 s171_20 :=
  Parity.checkedMomentPrice _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s171_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 905 931 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_20L7 : PrimeHeightJob (wheelSubrow r625 931 950) b171 s171_20 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s171_20.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 931 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_20Paid : PrimeHeightJob r625 b171 s171_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 874 950 b171 s171_20 (wheelSubrow_join r625 625 867 874 b171 s171_20 (wheelSubrow_join r625 625 820 867 b171 s171_20 s171_20L0 s171_20L1) (wheelSubrow_join r625 867 869 874 b171 s171_20 s171_20L2 s171_20L3)) (wheelSubrow_join r625 874 905 950 b171 s171_20 (wheelSubrow_join r625 874 885 905 b171 s171_20 s171_20L4 s171_20L5) (wheelSubrow_join r625 905 931 950 b171 s171_20 s171_20L6 s171_20L7)))
private theorem s171_21L0 : PrimeHeightJob (wheelSubrow r625 625 820) b171 s171_21 :=
  wheelSquare_price _ _ _ 820 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 820 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_21L1 : PrimeHeightJob (wheelSubrow r625 820 869) b171 s171_21 :=
  wheelSquare_price _ _ _ 869 (2*(LegendreP2.Interval.expPoint 32 (820*(1/2-r625.tau*s171_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 820 869 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_21L2 : PrimeHeightJob (wheelSubrow r625 869 871) b171 s171_21 :=
  Parity.checkedMomentPrice _ _ _ 871 (2*(LegendreP2.Interval.expPoint 32 (869*(1/2-r625.tau*s171_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 869 871 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_21L3 : PrimeHeightJob (wheelSubrow r625 871 876) b171 s171_21 :=
  Parity.checkedMomentPrice _ _ _ 876 (2*(LegendreP2.Interval.expPoint 32 (871*(1/2-r625.tau*s171_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 871 876 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_21L4 : PrimeHeightJob (wheelSubrow r625 876 887) b171 s171_21 :=
  Parity.checkedMomentPrice _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (876*(1/2-r625.tau*s171_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 876 887 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_21L5 : PrimeHeightJob (wheelSubrow r625 887 907) b171 s171_21 :=
  Parity.checkedMomentPrice _ _ _ 907 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s171_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 887 907 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_21L6 : PrimeHeightJob (wheelSubrow r625 907 933) b171 s171_21 :=
  Parity.checkedMomentPrice _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (907*(1/2-r625.tau*s171_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 907 933 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_21L7 : PrimeHeightJob (wheelSubrow r625 933 950) b171 s171_21 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s171_21.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 933 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_21Paid : PrimeHeightJob r625 b171 s171_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 876 950 b171 s171_21 (wheelSubrow_join r625 625 869 876 b171 s171_21 (wheelSubrow_join r625 625 820 869 b171 s171_21 s171_21L0 s171_21L1) (wheelSubrow_join r625 869 871 876 b171 s171_21 s171_21L2 s171_21L3)) (wheelSubrow_join r625 876 907 950 b171 s171_21 (wheelSubrow_join r625 876 887 907 b171 s171_21 s171_21L4 s171_21L5) (wheelSubrow_join r625 907 933 950 b171 s171_21 s171_21L6 s171_21L7)))
private theorem s171_22L0 : PrimeHeightJob (wheelSubrow r625 625 820) b171 s171_22 :=
  wheelSquare_price _ _ _ 820 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 820 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_22L1 : PrimeHeightJob (wheelSubrow r625 820 871) b171 s171_22 :=
  wheelSquare_price _ _ _ 871 (2*(LegendreP2.Interval.expPoint 32 (820*(1/2-r625.tau*s171_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 820 871 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_22L2 : PrimeHeightJob (wheelSubrow r625 871 873) b171 s171_22 :=
  Parity.checkedMomentPrice _ _ _ 873 (2*(LegendreP2.Interval.expPoint 32 (871*(1/2-r625.tau*s171_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 871 873 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_22L3 : PrimeHeightJob (wheelSubrow r625 873 878) b171 s171_22 :=
  Parity.checkedMomentPrice _ _ _ 878 (2*(LegendreP2.Interval.expPoint 32 (873*(1/2-r625.tau*s171_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 873 878 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_22L4 : PrimeHeightJob (wheelSubrow r625 878 889) b171 s171_22 :=
  Parity.checkedMomentPrice _ _ _ 889 (2*(LegendreP2.Interval.expPoint 32 (878*(1/2-r625.tau*s171_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 878 889 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_22L5 : PrimeHeightJob (wheelSubrow r625 889 909) b171 s171_22 :=
  Parity.checkedMomentPrice _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (889*(1/2-r625.tau*s171_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 889 909 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_22L6 : PrimeHeightJob (wheelSubrow r625 909 935) b171 s171_22 :=
  Parity.checkedMomentPrice _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s171_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 909 935 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_22L7 : PrimeHeightJob (wheelSubrow r625 935 950) b171 s171_22 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s171_22.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 935 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_22Paid : PrimeHeightJob r625 b171 s171_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 878 950 b171 s171_22 (wheelSubrow_join r625 625 871 878 b171 s171_22 (wheelSubrow_join r625 625 820 871 b171 s171_22 s171_22L0 s171_22L1) (wheelSubrow_join r625 871 873 878 b171 s171_22 s171_22L2 s171_22L3)) (wheelSubrow_join r625 878 909 950 b171 s171_22 (wheelSubrow_join r625 878 889 909 b171 s171_22 s171_22L4 s171_22L5) (wheelSubrow_join r625 909 935 950 b171 s171_22 s171_22L6 s171_22L7)))
private theorem s171_23L0 : PrimeHeightJob (wheelSubrow r625 625 821) b171 s171_23 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_23L1 : PrimeHeightJob (wheelSubrow r625 821 873) b171 s171_23 :=
  wheelSquare_price _ _ _ 873 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s171_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 873 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_23L2 : PrimeHeightJob (wheelSubrow r625 873 875) b171 s171_23 :=
  Parity.checkedMomentPrice _ _ _ 875 (2*(LegendreP2.Interval.expPoint 32 (873*(1/2-r625.tau*s171_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 873 875 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_23L3 : PrimeHeightJob (wheelSubrow r625 875 880) b171 s171_23 :=
  Parity.checkedMomentPrice _ _ _ 880 (2*(LegendreP2.Interval.expPoint 32 (875*(1/2-r625.tau*s171_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 875 880 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_23L4 : PrimeHeightJob (wheelSubrow r625 880 891) b171 s171_23 :=
  Parity.checkedMomentPrice _ _ _ 891 (2*(LegendreP2.Interval.expPoint 32 (880*(1/2-r625.tau*s171_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 880 891 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_23L5 : PrimeHeightJob (wheelSubrow r625 891 911) b171 s171_23 :=
  Parity.checkedMomentPrice _ _ _ 911 (2*(LegendreP2.Interval.expPoint 32 (891*(1/2-r625.tau*s171_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 891 911 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_23L6 : PrimeHeightJob (wheelSubrow r625 911 937) b171 s171_23 :=
  Parity.checkedMomentPrice _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (911*(1/2-r625.tau*s171_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 911 937 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_23L7 : PrimeHeightJob (wheelSubrow r625 937 950) b171 s171_23 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s171_23.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_23Paid : PrimeHeightJob r625 b171 s171_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 880 950 b171 s171_23 (wheelSubrow_join r625 625 873 880 b171 s171_23 (wheelSubrow_join r625 625 821 873 b171 s171_23 s171_23L0 s171_23L1) (wheelSubrow_join r625 873 875 880 b171 s171_23 s171_23L2 s171_23L3)) (wheelSubrow_join r625 880 911 950 b171 s171_23 (wheelSubrow_join r625 880 891 911 b171 s171_23 s171_23L4 s171_23L5) (wheelSubrow_join r625 911 937 950 b171 s171_23 s171_23L6 s171_23L7)))
private theorem s171_24L0 : PrimeHeightJob (wheelSubrow r625 625 821) b171 s171_24 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_24L1 : PrimeHeightJob (wheelSubrow r625 821 875) b171 s171_24 :=
  wheelSquare_price _ _ _ 875 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s171_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 875 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_24L2 : PrimeHeightJob (wheelSubrow r625 875 877) b171 s171_24 :=
  Parity.checkedMomentPrice _ _ _ 877 (2*(LegendreP2.Interval.expPoint 32 (875*(1/2-r625.tau*s171_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 875 877 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_24L3 : PrimeHeightJob (wheelSubrow r625 877 882) b171 s171_24 :=
  Parity.checkedMomentPrice _ _ _ 882 (2*(LegendreP2.Interval.expPoint 32 (877*(1/2-r625.tau*s171_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 877 882 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_24L4 : PrimeHeightJob (wheelSubrow r625 882 893) b171 s171_24 :=
  Parity.checkedMomentPrice _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (882*(1/2-r625.tau*s171_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 882 893 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_24L5 : PrimeHeightJob (wheelSubrow r625 893 913) b171 s171_24 :=
  Parity.checkedMomentPrice _ _ _ 913 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s171_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 893 913 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_24L6 : PrimeHeightJob (wheelSubrow r625 913 939) b171 s171_24 :=
  Parity.checkedMomentPrice _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (913*(1/2-r625.tau*s171_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 913 939 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_24L7 : PrimeHeightJob (wheelSubrow r625 939 950) b171 s171_24 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s171_24.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 939 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_24Paid : PrimeHeightJob r625 b171 s171_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 882 950 b171 s171_24 (wheelSubrow_join r625 625 875 882 b171 s171_24 (wheelSubrow_join r625 625 821 875 b171 s171_24 s171_24L0 s171_24L1) (wheelSubrow_join r625 875 877 882 b171 s171_24 s171_24L2 s171_24L3)) (wheelSubrow_join r625 882 913 950 b171 s171_24 (wheelSubrow_join r625 882 893 913 b171 s171_24 s171_24L4 s171_24L5) (wheelSubrow_join r625 913 939 950 b171 s171_24 s171_24L6 s171_24L7)))
private theorem s171_25L0 : PrimeHeightJob (wheelSubrow r625 625 822) b171 s171_25 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_25L1 : PrimeHeightJob (wheelSubrow r625 822 877) b171 s171_25 :=
  wheelSquare_price _ _ _ 877 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s171_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 877 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_25L2 : PrimeHeightJob (wheelSubrow r625 877 879) b171 s171_25 :=
  Parity.checkedMomentPrice _ _ _ 879 (2*(LegendreP2.Interval.expPoint 32 (877*(1/2-r625.tau*s171_25.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 877 879 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_25L3 : PrimeHeightJob (wheelSubrow r625 879 884) b171 s171_25 :=
  Parity.checkedMomentPrice _ _ _ 884 (2*(LegendreP2.Interval.expPoint 32 (879*(1/2-r625.tau*s171_25.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 879 884 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_25L4 : PrimeHeightJob (wheelSubrow r625 884 895) b171 s171_25 :=
  Parity.checkedMomentPrice _ _ _ 895 (2*(LegendreP2.Interval.expPoint 32 (884*(1/2-r625.tau*s171_25.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 884 895 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_25L5 : PrimeHeightJob (wheelSubrow r625 895 915) b171 s171_25 :=
  Parity.checkedMomentPrice _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (895*(1/2-r625.tau*s171_25.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 895 915 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_25L6 : PrimeHeightJob (wheelSubrow r625 915 941) b171 s171_25 :=
  Parity.checkedMomentPrice _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s171_25.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 915 941 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_25L7 : PrimeHeightJob (wheelSubrow r625 941 950) b171 s171_25 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s171_25.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_25Paid : PrimeHeightJob r625 b171 s171_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 884 950 b171 s171_25 (wheelSubrow_join r625 625 877 884 b171 s171_25 (wheelSubrow_join r625 625 822 877 b171 s171_25 s171_25L0 s171_25L1) (wheelSubrow_join r625 877 879 884 b171 s171_25 s171_25L2 s171_25L3)) (wheelSubrow_join r625 884 915 950 b171 s171_25 (wheelSubrow_join r625 884 895 915 b171 s171_25 s171_25L4 s171_25L5) (wheelSubrow_join r625 915 941 950 b171 s171_25 s171_25L6 s171_25L7)))
private theorem s171_26L0 : PrimeHeightJob (wheelSubrow r625 625 822) b171 s171_26 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_26L1 : PrimeHeightJob (wheelSubrow r625 822 879) b171 s171_26 :=
  wheelSquare_price _ _ _ 879 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s171_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 879 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_26L2 : PrimeHeightJob (wheelSubrow r625 879 881) b171 s171_26 :=
  Parity.checkedMomentPrice _ _ _ 881 (2*(LegendreP2.Interval.expPoint 32 (879*(1/2-r625.tau*s171_26.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 879 881 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_26L3 : PrimeHeightJob (wheelSubrow r625 881 886) b171 s171_26 :=
  Parity.checkedMomentPrice _ _ _ 886 (2*(LegendreP2.Interval.expPoint 32 (881*(1/2-r625.tau*s171_26.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 881 886 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_26L4 : PrimeHeightJob (wheelSubrow r625 886 897) b171 s171_26 :=
  Parity.checkedMomentPrice _ _ _ 897 (2*(LegendreP2.Interval.expPoint 32 (886*(1/2-r625.tau*s171_26.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 886 897 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_26L5 : PrimeHeightJob (wheelSubrow r625 897 917) b171 s171_26 :=
  Parity.checkedMomentPrice _ _ _ 917 (2*(LegendreP2.Interval.expPoint 32 (897*(1/2-r625.tau*s171_26.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 897 917 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_26L6 : PrimeHeightJob (wheelSubrow r625 917 944) b171 s171_26 :=
  Parity.checkedMomentPrice _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (917*(1/2-r625.tau*s171_26.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 917 944 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_26L7 : PrimeHeightJob (wheelSubrow r625 944 950) b171 s171_26 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s171_26.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_26Paid : PrimeHeightJob r625 b171 s171_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 886 950 b171 s171_26 (wheelSubrow_join r625 625 879 886 b171 s171_26 (wheelSubrow_join r625 625 822 879 b171 s171_26 s171_26L0 s171_26L1) (wheelSubrow_join r625 879 881 886 b171 s171_26 s171_26L2 s171_26L3)) (wheelSubrow_join r625 886 917 950 b171 s171_26 (wheelSubrow_join r625 886 897 917 b171 s171_26 s171_26L4 s171_26L5) (wheelSubrow_join r625 917 944 950 b171 s171_26 s171_26L6 s171_26L7)))
private theorem s171_27L0 : PrimeHeightJob (wheelSubrow r625 625 822) b171 s171_27 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_27L1 : PrimeHeightJob (wheelSubrow r625 822 881) b171 s171_27 :=
  wheelSquare_price _ _ _ 881 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s171_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 881 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_27L2 : PrimeHeightJob (wheelSubrow r625 881 883) b171 s171_27 :=
  Parity.checkedMomentPrice _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (881*(1/2-r625.tau*s171_27.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 881 883 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_27L3 : PrimeHeightJob (wheelSubrow r625 883 888) b171 s171_27 :=
  Parity.checkedMomentPrice _ _ _ 888 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s171_27.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 883 888 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_27L4 : PrimeHeightJob (wheelSubrow r625 888 899) b171 s171_27 :=
  Parity.checkedMomentPrice _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (888*(1/2-r625.tau*s171_27.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 888 899 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_27L5 : PrimeHeightJob (wheelSubrow r625 899 919) b171 s171_27 :=
  Parity.checkedMomentPrice _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s171_27.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 899 919 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_27L6 : PrimeHeightJob (wheelSubrow r625 919 946) b171 s171_27 :=
  Parity.checkedMomentPrice _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s171_27.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 919 946 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_27L7 : PrimeHeightJob (wheelSubrow r625 946 950) b171 s171_27 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s171_27.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_27Paid : PrimeHeightJob r625 b171 s171_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 888 950 b171 s171_27 (wheelSubrow_join r625 625 881 888 b171 s171_27 (wheelSubrow_join r625 625 822 881 b171 s171_27 s171_27L0 s171_27L1) (wheelSubrow_join r625 881 883 888 b171 s171_27 s171_27L2 s171_27L3)) (wheelSubrow_join r625 888 919 950 b171 s171_27 (wheelSubrow_join r625 888 899 919 b171 s171_27 s171_27L4 s171_27L5) (wheelSubrow_join r625 919 946 950 b171 s171_27 s171_27L6 s171_27L7)))
private theorem s171_28L0 : PrimeHeightJob (wheelSubrow r625 625 823) b171 s171_28 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_28L1 : PrimeHeightJob (wheelSubrow r625 823 883) b171 s171_28 :=
  wheelSquare_price _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s171_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 883 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_28L2 : PrimeHeightJob (wheelSubrow r625 883 888) b171 s171_28 :=
  Parity.checkedMomentPrice _ _ _ 888 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s171_28.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 883 888 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_28L3 : PrimeHeightJob (wheelSubrow r625 888 899) b171 s171_28 :=
  Parity.checkedMomentPrice _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (888*(1/2-r625.tau*s171_28.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 888 899 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_28L4 : PrimeHeightJob (wheelSubrow r625 899 919) b171 s171_28 :=
  Parity.checkedMomentPrice _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s171_28.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 899 919 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_28L5 : PrimeHeightJob (wheelSubrow r625 919 947) b171 s171_28 :=
  Parity.checkedMomentPrice _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s171_28.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 919 947 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_28L6 : PrimeHeightJob (wheelSubrow r625 947 950) b171 s171_28 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s171_28.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_28Paid : PrimeHeightJob r625 b171 s171_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 888 950 b171 s171_28 (wheelSubrow_join r625 625 823 888 b171 s171_28 s171_28L0 (wheelSubrow_join r625 823 883 888 b171 s171_28 s171_28L1 s171_28L2)) (wheelSubrow_join r625 888 919 950 b171 s171_28 (wheelSubrow_join r625 888 899 919 b171 s171_28 s171_28L3 s171_28L4) (wheelSubrow_join r625 919 947 950 b171 s171_28 s171_28L5 s171_28L6)))
private theorem s171_29L0 : PrimeHeightJob (wheelSubrow r625 625 823) b171 s171_29 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_29L1 : PrimeHeightJob (wheelSubrow r625 823 883) b171 s171_29 :=
  wheelSquare_price _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s171_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 883 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_29L2 : PrimeHeightJob (wheelSubrow r625 883 885) b171 s171_29 :=
  Parity.checkedMomentPrice _ _ _ 885 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s171_29.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 883 885 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_29L3 : PrimeHeightJob (wheelSubrow r625 885 890) b171 s171_29 :=
  Parity.checkedMomentPrice _ _ _ 890 (2*(LegendreP2.Interval.expPoint 32 (885*(1/2-r625.tau*s171_29.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 885 890 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_29L4 : PrimeHeightJob (wheelSubrow r625 890 901) b171 s171_29 :=
  Parity.checkedMomentPrice _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (890*(1/2-r625.tau*s171_29.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 890 901 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_29L5 : PrimeHeightJob (wheelSubrow r625 901 921) b171 s171_29 :=
  Parity.checkedMomentPrice _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s171_29.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 901 921 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_29L6 : PrimeHeightJob (wheelSubrow r625 921 948) b171 s171_29 :=
  Parity.checkedMomentPrice _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s171_29.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 921 948 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_29L7 : PrimeHeightJob (wheelSubrow r625 948 950) b171 s171_29 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s171_29.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_29Paid : PrimeHeightJob r625 b171 s171_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 890 950 b171 s171_29 (wheelSubrow_join r625 625 883 890 b171 s171_29 (wheelSubrow_join r625 625 823 883 b171 s171_29 s171_29L0 s171_29L1) (wheelSubrow_join r625 883 885 890 b171 s171_29 s171_29L2 s171_29L3)) (wheelSubrow_join r625 890 921 950 b171 s171_29 (wheelSubrow_join r625 890 901 921 b171 s171_29 s171_29L4 s171_29L5) (wheelSubrow_join r625 921 948 950 b171 s171_29 s171_29L6 s171_29L7)))
private theorem s171_30L0 : PrimeHeightJob (wheelSubrow r625 625 824) b171 s171_30 :=
  wheelSquare_price _ _ _ 824 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 824 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_30L1 : PrimeHeightJob (wheelSubrow r625 824 885) b171 s171_30 :=
  wheelSquare_price _ _ _ 885 (2*(LegendreP2.Interval.expPoint 32 (824*(1/2-r625.tau*s171_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 824 885 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_30L2 : PrimeHeightJob (wheelSubrow r625 885 890) b171 s171_30 :=
  Parity.checkedMomentPrice _ _ _ 890 (2*(LegendreP2.Interval.expPoint 32 (885*(1/2-r625.tau*s171_30.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 885 890 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_30L3 : PrimeHeightJob (wheelSubrow r625 890 901) b171 s171_30 :=
  Parity.checkedMomentPrice _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (890*(1/2-r625.tau*s171_30.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 890 901 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_30L4 : PrimeHeightJob (wheelSubrow r625 901 921) b171 s171_30 :=
  Parity.checkedMomentPrice _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s171_30.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 901 921 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_30L5 : PrimeHeightJob (wheelSubrow r625 921 949) b171 s171_30 :=
  Parity.checkedMomentPrice _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s171_30.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 921 949 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_30L6 : PrimeHeightJob (wheelSubrow r625 949 950) b171 s171_30 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s171_30.hi))).lo) 16 (Parity.pointCoef 16) (Parity.dyadicMoment 16 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_30Paid : PrimeHeightJob r625 b171 s171_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 890 950 b171 s171_30 (wheelSubrow_join r625 625 824 890 b171 s171_30 s171_30L0 (wheelSubrow_join r625 824 885 890 b171 s171_30 s171_30L1 s171_30L2)) (wheelSubrow_join r625 890 921 950 b171 s171_30 (wheelSubrow_join r625 890 901 921 b171 s171_30 s171_30L3 s171_30L4) (wheelSubrow_join r625 921 949 950 b171 s171_30 s171_30L5 s171_30L6)))
private theorem s171_31L0 : PrimeHeightJob (wheelSubrow r625 625 823) b171 s171_31 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s171_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s171_31L1 : PrimeHeightJob (wheelSubrow r625 823 885) b171 s171_31 :=
  wheelSquare_price _ _ _ 885 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s171_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 885 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s171_31L2 : PrimeHeightJob (wheelSubrow r625 885 887) b171 s171_31 :=
  Parity.checkedMomentPrice _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (885*(1/2-r625.tau*s171_31.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 885 887 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_31L3 : PrimeHeightJob (wheelSubrow r625 887 892) b171 s171_31 :=
  Parity.checkedMomentPrice _ _ _ 892 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s171_31.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 887 892 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_31L4 : PrimeHeightJob (wheelSubrow r625 892 903) b171 s171_31 :=
  Parity.checkedMomentPrice _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (892*(1/2-r625.tau*s171_31.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 892 903 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_31L5 : PrimeHeightJob (wheelSubrow r625 903 923) b171 s171_31 :=
  Parity.checkedMomentPrice _ _ _ 923 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s171_31.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 903 923 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_31L6 : PrimeHeightJob (wheelSubrow r625 923 950) b171 s171_31 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (923*(1/2-r625.tau*s171_31.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 923 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s171_31Paid : PrimeHeightJob r625 b171 s171_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 887 950 b171 s171_31 (wheelSubrow_join r625 625 823 887 b171 s171_31 s171_31L0 (wheelSubrow_join r625 823 885 887 b171 s171_31 s171_31L1 s171_31L2)) (wheelSubrow_join r625 887 903 950 b171 s171_31 (wheelSubrow_join r625 887 892 903 b171 s171_31 s171_31L3 s171_31L4) (wheelSubrow_join r625 903 923 950 b171 s171_31 s171_31L5 s171_31L6)))
theorem complete171 : (∀ e∈b171.block.steps, PrimeHeightJob r625 b171 e) ∧ OscillationJob r625 b171 := by
  constructor
  · intro e he
    change e∈[s171_0,s171_1,s171_2,s171_3,s171_4,s171_5,s171_6,s171_7,s171_8,s171_9,s171_10,s171_11,s171_12,s171_13,s171_14,s171_15,s171_16,s171_17,s171_18,s171_19,s171_20,s171_21,s171_22,s171_23,s171_24,s171_25,s171_26,s171_27,s171_28,s171_29,s171_30,s171_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s171_0Paid
    · exact s171_1Paid
    · exact s171_2Paid
    · exact s171_3Paid
    · exact s171_4Paid
    · exact s171_5Paid
    · exact s171_6Paid
    · exact s171_7Paid
    · exact s171_8Paid
    · exact s171_9Paid
    · exact s171_10Paid
    · exact s171_11Paid
    · exact s171_12Paid
    · exact s171_13Paid
    · exact s171_14Paid
    · exact s171_15Paid
    · exact s171_16Paid
    · exact s171_17Paid
    · exact s171_18Paid
    · exact s171_19Paid
    · exact s171_20Paid
    · exact s171_21Paid
    · exact s171_22Paid
    · exact s171_23Paid
    · exact s171_24Paid
    · exact s171_25Paid
    · exact s171_26Paid
    · exact s171_27Paid
    · exact s171_28Paid
    · exact s171_29Paid
    · exact s171_30Paid
    · exact s171_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b171.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete171
private theorem s172_0L0 : PrimeHeightJob (wheelSubrow r625 625 824) b172 s172_0 :=
  wheelSquare_price _ _ _ 824 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 824 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_0L1 : PrimeHeightJob (wheelSubrow r625 824 887) b172 s172_0 :=
  wheelSquare_price _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (824*(1/2-r625.tau*s172_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 824 887 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_0L2 : PrimeHeightJob (wheelSubrow r625 887 892) b172 s172_0 :=
  Parity.checkedMomentPrice _ _ _ 892 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s172_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 887 892 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_0L3 : PrimeHeightJob (wheelSubrow r625 892 903) b172 s172_0 :=
  Parity.checkedMomentPrice _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (892*(1/2-r625.tau*s172_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 892 903 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_0L4 : PrimeHeightJob (wheelSubrow r625 903 923) b172 s172_0 :=
  Parity.checkedMomentPrice _ _ _ 923 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s172_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 903 923 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_0L5 : PrimeHeightJob (wheelSubrow r625 923 950) b172 s172_0 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (923*(1/2-r625.tau*s172_0.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 923 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_0Paid : PrimeHeightJob r625 b172 s172_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 892 950 b172 s172_0 (wheelSubrow_join r625 625 824 892 b172 s172_0 s172_0L0 (wheelSubrow_join r625 824 887 892 b172 s172_0 s172_0L1 s172_0L2)) (wheelSubrow_join r625 892 903 950 b172 s172_0 s172_0L3 (wheelSubrow_join r625 903 923 950 b172 s172_0 s172_0L4 s172_0L5)))
private theorem s172_1L0 : PrimeHeightJob (wheelSubrow r625 625 823) b172 s172_1 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_1L1 : PrimeHeightJob (wheelSubrow r625 823 887) b172 s172_1 :=
  wheelSquare_price _ _ _ 887 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s172_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 887 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_1L2 : PrimeHeightJob (wheelSubrow r625 887 889) b172 s172_1 :=
  Parity.checkedMomentPrice _ _ _ 889 (2*(LegendreP2.Interval.expPoint 32 (887*(1/2-r625.tau*s172_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 887 889 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_1L3 : PrimeHeightJob (wheelSubrow r625 889 894) b172 s172_1 :=
  Parity.checkedMomentPrice _ _ _ 894 (2*(LegendreP2.Interval.expPoint 32 (889*(1/2-r625.tau*s172_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 889 894 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_1L4 : PrimeHeightJob (wheelSubrow r625 894 905) b172 s172_1 :=
  Parity.checkedMomentPrice _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (894*(1/2-r625.tau*s172_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 894 905 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_1L5 : PrimeHeightJob (wheelSubrow r625 905 925) b172 s172_1 :=
  Parity.checkedMomentPrice _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s172_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 905 925 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_1L6 : PrimeHeightJob (wheelSubrow r625 925 950) b172 s172_1 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s172_1.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 925 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_1Paid : PrimeHeightJob r625 b172 s172_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 889 950 b172 s172_1 (wheelSubrow_join r625 625 823 889 b172 s172_1 s172_1L0 (wheelSubrow_join r625 823 887 889 b172 s172_1 s172_1L1 s172_1L2)) (wheelSubrow_join r625 889 905 950 b172 s172_1 (wheelSubrow_join r625 889 894 905 b172 s172_1 s172_1L3 s172_1L4) (wheelSubrow_join r625 905 925 950 b172 s172_1 s172_1L5 s172_1L6)))
private theorem s172_2L0 : PrimeHeightJob (wheelSubrow r625 625 824) b172 s172_2 :=
  wheelSquare_price _ _ _ 824 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 824 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_2L1 : PrimeHeightJob (wheelSubrow r625 824 889) b172 s172_2 :=
  wheelSquare_price _ _ _ 889 (2*(LegendreP2.Interval.expPoint 32 (824*(1/2-r625.tau*s172_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 824 889 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_2L2 : PrimeHeightJob (wheelSubrow r625 889 894) b172 s172_2 :=
  Parity.checkedMomentPrice _ _ _ 894 (2*(LegendreP2.Interval.expPoint 32 (889*(1/2-r625.tau*s172_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 889 894 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_2L3 : PrimeHeightJob (wheelSubrow r625 894 905) b172 s172_2 :=
  Parity.checkedMomentPrice _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (894*(1/2-r625.tau*s172_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 894 905 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_2L4 : PrimeHeightJob (wheelSubrow r625 905 925) b172 s172_2 :=
  Parity.checkedMomentPrice _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s172_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 905 925 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_2L5 : PrimeHeightJob (wheelSubrow r625 925 950) b172 s172_2 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s172_2.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 925 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_2Paid : PrimeHeightJob r625 b172 s172_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 894 950 b172 s172_2 (wheelSubrow_join r625 625 824 894 b172 s172_2 s172_2L0 (wheelSubrow_join r625 824 889 894 b172 s172_2 s172_2L1 s172_2L2)) (wheelSubrow_join r625 894 905 950 b172 s172_2 s172_2L3 (wheelSubrow_join r625 905 925 950 b172 s172_2 s172_2L4 s172_2L5)))
private theorem s172_3L0 : PrimeHeightJob (wheelSubrow r625 625 823) b172 s172_3 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_3L1 : PrimeHeightJob (wheelSubrow r625 823 889) b172 s172_3 :=
  wheelSquare_price _ _ _ 889 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s172_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 889 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_3L2 : PrimeHeightJob (wheelSubrow r625 889 891) b172 s172_3 :=
  Parity.checkedMomentPrice _ _ _ 891 (2*(LegendreP2.Interval.expPoint 32 (889*(1/2-r625.tau*s172_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 889 891 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_3L3 : PrimeHeightJob (wheelSubrow r625 891 896) b172 s172_3 :=
  Parity.checkedMomentPrice _ _ _ 896 (2*(LegendreP2.Interval.expPoint 32 (891*(1/2-r625.tau*s172_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 891 896 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_3L4 : PrimeHeightJob (wheelSubrow r625 896 907) b172 s172_3 :=
  Parity.checkedMomentPrice _ _ _ 907 (2*(LegendreP2.Interval.expPoint 32 (896*(1/2-r625.tau*s172_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 896 907 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_3L5 : PrimeHeightJob (wheelSubrow r625 907 927) b172 s172_3 :=
  Parity.checkedMomentPrice _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (907*(1/2-r625.tau*s172_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 907 927 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_3L6 : PrimeHeightJob (wheelSubrow r625 927 950) b172 s172_3 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s172_3.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 927 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_3Paid : PrimeHeightJob r625 b172 s172_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 891 950 b172 s172_3 (wheelSubrow_join r625 625 823 891 b172 s172_3 s172_3L0 (wheelSubrow_join r625 823 889 891 b172 s172_3 s172_3L1 s172_3L2)) (wheelSubrow_join r625 891 907 950 b172 s172_3 (wheelSubrow_join r625 891 896 907 b172 s172_3 s172_3L3 s172_3L4) (wheelSubrow_join r625 907 927 950 b172 s172_3 s172_3L5 s172_3L6)))
private theorem s172_4L0 : PrimeHeightJob (wheelSubrow r625 625 823) b172 s172_4 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_4L1 : PrimeHeightJob (wheelSubrow r625 823 891) b172 s172_4 :=
  wheelSquare_price _ _ _ 891 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s172_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 891 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_4L2 : PrimeHeightJob (wheelSubrow r625 891 893) b172 s172_4 :=
  Parity.checkedMomentPrice _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (891*(1/2-r625.tau*s172_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 891 893 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_4L3 : PrimeHeightJob (wheelSubrow r625 893 898) b172 s172_4 :=
  Parity.checkedMomentPrice _ _ _ 898 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s172_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 893 898 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_4L4 : PrimeHeightJob (wheelSubrow r625 898 909) b172 s172_4 :=
  Parity.checkedMomentPrice _ _ _ 909 (2*(LegendreP2.Interval.expPoint 32 (898*(1/2-r625.tau*s172_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 898 909 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_4L5 : PrimeHeightJob (wheelSubrow r625 909 929) b172 s172_4 :=
  Parity.checkedMomentPrice _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (909*(1/2-r625.tau*s172_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 909 929 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_4L6 : PrimeHeightJob (wheelSubrow r625 929 950) b172 s172_4 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s172_4.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 929 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_4Paid : PrimeHeightJob r625 b172 s172_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 893 950 b172 s172_4 (wheelSubrow_join r625 625 823 893 b172 s172_4 s172_4L0 (wheelSubrow_join r625 823 891 893 b172 s172_4 s172_4L1 s172_4L2)) (wheelSubrow_join r625 893 909 950 b172 s172_4 (wheelSubrow_join r625 893 898 909 b172 s172_4 s172_4L3 s172_4L4) (wheelSubrow_join r625 909 929 950 b172 s172_4 s172_4L5 s172_4L6)))
private theorem s172_5L0 : PrimeHeightJob (wheelSubrow r625 625 823) b172 s172_5 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_5L1 : PrimeHeightJob (wheelSubrow r625 823 893) b172 s172_5 :=
  wheelSquare_price _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s172_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 893 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_5L2 : PrimeHeightJob (wheelSubrow r625 893 895) b172 s172_5 :=
  Parity.checkedMomentPrice _ _ _ 895 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s172_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 893 895 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_5L3 : PrimeHeightJob (wheelSubrow r625 895 900) b172 s172_5 :=
  Parity.checkedMomentPrice _ _ _ 900 (2*(LegendreP2.Interval.expPoint 32 (895*(1/2-r625.tau*s172_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 895 900 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_5L4 : PrimeHeightJob (wheelSubrow r625 900 911) b172 s172_5 :=
  Parity.checkedMomentPrice _ _ _ 911 (2*(LegendreP2.Interval.expPoint 32 (900*(1/2-r625.tau*s172_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 900 911 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_5L5 : PrimeHeightJob (wheelSubrow r625 911 931) b172 s172_5 :=
  Parity.checkedMomentPrice _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (911*(1/2-r625.tau*s172_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 911 931 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_5L6 : PrimeHeightJob (wheelSubrow r625 931 950) b172 s172_5 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s172_5.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 931 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_5Paid : PrimeHeightJob r625 b172 s172_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 895 950 b172 s172_5 (wheelSubrow_join r625 625 823 895 b172 s172_5 s172_5L0 (wheelSubrow_join r625 823 893 895 b172 s172_5 s172_5L1 s172_5L2)) (wheelSubrow_join r625 895 911 950 b172 s172_5 (wheelSubrow_join r625 895 900 911 b172 s172_5 s172_5L3 s172_5L4) (wheelSubrow_join r625 911 931 950 b172 s172_5 s172_5L5 s172_5L6)))
private theorem s172_6L0 : PrimeHeightJob (wheelSubrow r625 625 823) b172 s172_6 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_6L1 : PrimeHeightJob (wheelSubrow r625 823 895) b172 s172_6 :=
  wheelSquare_price _ _ _ 895 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s172_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 895 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_6L2 : PrimeHeightJob (wheelSubrow r625 895 897) b172 s172_6 :=
  Parity.checkedMomentPrice _ _ _ 897 (2*(LegendreP2.Interval.expPoint 32 (895*(1/2-r625.tau*s172_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 895 897 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_6L3 : PrimeHeightJob (wheelSubrow r625 897 902) b172 s172_6 :=
  Parity.checkedMomentPrice _ _ _ 902 (2*(LegendreP2.Interval.expPoint 32 (897*(1/2-r625.tau*s172_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 897 902 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_6L4 : PrimeHeightJob (wheelSubrow r625 902 913) b172 s172_6 :=
  Parity.checkedMomentPrice _ _ _ 913 (2*(LegendreP2.Interval.expPoint 32 (902*(1/2-r625.tau*s172_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 902 913 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_6L5 : PrimeHeightJob (wheelSubrow r625 913 933) b172 s172_6 :=
  Parity.checkedMomentPrice _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (913*(1/2-r625.tau*s172_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 913 933 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_6L6 : PrimeHeightJob (wheelSubrow r625 933 950) b172 s172_6 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s172_6.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 933 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_6Paid : PrimeHeightJob r625 b172 s172_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 897 950 b172 s172_6 (wheelSubrow_join r625 625 823 897 b172 s172_6 s172_6L0 (wheelSubrow_join r625 823 895 897 b172 s172_6 s172_6L1 s172_6L2)) (wheelSubrow_join r625 897 913 950 b172 s172_6 (wheelSubrow_join r625 897 902 913 b172 s172_6 s172_6L3 s172_6L4) (wheelSubrow_join r625 913 933 950 b172 s172_6 s172_6L5 s172_6L6)))
private theorem s172_7L0 : PrimeHeightJob (wheelSubrow r625 625 823) b172 s172_7 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_7L1 : PrimeHeightJob (wheelSubrow r625 823 897) b172 s172_7 :=
  wheelSquare_price _ _ _ 897 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s172_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 897 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_7L2 : PrimeHeightJob (wheelSubrow r625 897 899) b172 s172_7 :=
  Parity.checkedMomentPrice _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (897*(1/2-r625.tau*s172_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 897 899 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_7L3 : PrimeHeightJob (wheelSubrow r625 899 904) b172 s172_7 :=
  Parity.checkedMomentPrice _ _ _ 904 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s172_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 899 904 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_7L4 : PrimeHeightJob (wheelSubrow r625 904 915) b172 s172_7 :=
  Parity.checkedMomentPrice _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (904*(1/2-r625.tau*s172_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 904 915 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_7L5 : PrimeHeightJob (wheelSubrow r625 915 935) b172 s172_7 :=
  Parity.checkedMomentPrice _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s172_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 915 935 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_7L6 : PrimeHeightJob (wheelSubrow r625 935 950) b172 s172_7 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s172_7.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 935 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_7Paid : PrimeHeightJob r625 b172 s172_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 899 950 b172 s172_7 (wheelSubrow_join r625 625 823 899 b172 s172_7 s172_7L0 (wheelSubrow_join r625 823 897 899 b172 s172_7 s172_7L1 s172_7L2)) (wheelSubrow_join r625 899 915 950 b172 s172_7 (wheelSubrow_join r625 899 904 915 b172 s172_7 s172_7L3 s172_7L4) (wheelSubrow_join r625 915 935 950 b172 s172_7 s172_7L5 s172_7L6)))
private theorem s172_8L0 : PrimeHeightJob (wheelSubrow r625 625 823) b172 s172_8 :=
  wheelSquare_price _ _ _ 823 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 823 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_8L1 : PrimeHeightJob (wheelSubrow r625 823 899) b172 s172_8 :=
  wheelSquare_price _ _ _ 899 (2*(LegendreP2.Interval.expPoint 32 (823*(1/2-r625.tau*s172_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 823 899 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_8L2 : PrimeHeightJob (wheelSubrow r625 899 901) b172 s172_8 :=
  Parity.checkedMomentPrice _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (899*(1/2-r625.tau*s172_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 899 901 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_8L3 : PrimeHeightJob (wheelSubrow r625 901 906) b172 s172_8 :=
  Parity.checkedMomentPrice _ _ _ 906 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s172_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 901 906 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_8L4 : PrimeHeightJob (wheelSubrow r625 906 917) b172 s172_8 :=
  Parity.checkedMomentPrice _ _ _ 917 (2*(LegendreP2.Interval.expPoint 32 (906*(1/2-r625.tau*s172_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 906 917 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_8L5 : PrimeHeightJob (wheelSubrow r625 917 937) b172 s172_8 :=
  Parity.checkedMomentPrice _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (917*(1/2-r625.tau*s172_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 917 937 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_8L6 : PrimeHeightJob (wheelSubrow r625 937 950) b172 s172_8 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s172_8.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_8Paid : PrimeHeightJob r625 b172 s172_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 901 950 b172 s172_8 (wheelSubrow_join r625 625 823 901 b172 s172_8 s172_8L0 (wheelSubrow_join r625 823 899 901 b172 s172_8 s172_8L1 s172_8L2)) (wheelSubrow_join r625 901 917 950 b172 s172_8 (wheelSubrow_join r625 901 906 917 b172 s172_8 s172_8L3 s172_8L4) (wheelSubrow_join r625 917 937 950 b172 s172_8 s172_8L5 s172_8L6)))
private theorem s172_9L0 : PrimeHeightJob (wheelSubrow r625 625 822) b172 s172_9 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_9L1 : PrimeHeightJob (wheelSubrow r625 822 901) b172 s172_9 :=
  wheelSquare_price _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s172_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 901 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_9L2 : PrimeHeightJob (wheelSubrow r625 901 903) b172 s172_9 :=
  Parity.checkedMomentPrice _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s172_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 901 903 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_9L3 : PrimeHeightJob (wheelSubrow r625 903 908) b172 s172_9 :=
  Parity.checkedMomentPrice _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s172_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 903 908 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_9L4 : PrimeHeightJob (wheelSubrow r625 908 919) b172 s172_9 :=
  Parity.checkedMomentPrice _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s172_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 908 919 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_9L5 : PrimeHeightJob (wheelSubrow r625 919 939) b172 s172_9 :=
  Parity.checkedMomentPrice _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s172_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 919 939 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_9L6 : PrimeHeightJob (wheelSubrow r625 939 950) b172 s172_9 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s172_9.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 939 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_9Paid : PrimeHeightJob r625 b172 s172_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 903 950 b172 s172_9 (wheelSubrow_join r625 625 822 903 b172 s172_9 s172_9L0 (wheelSubrow_join r625 822 901 903 b172 s172_9 s172_9L1 s172_9L2)) (wheelSubrow_join r625 903 919 950 b172 s172_9 (wheelSubrow_join r625 903 908 919 b172 s172_9 s172_9L3 s172_9L4) (wheelSubrow_join r625 919 939 950 b172 s172_9 s172_9L5 s172_9L6)))
private theorem s172_10L0 : PrimeHeightJob (wheelSubrow r625 625 822) b172 s172_10 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_10L1 : PrimeHeightJob (wheelSubrow r625 822 903) b172 s172_10 :=
  wheelSquare_price _ _ _ 903 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s172_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 903 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_10L2 : PrimeHeightJob (wheelSubrow r625 903 905) b172 s172_10 :=
  Parity.checkedMomentPrice _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (903*(1/2-r625.tau*s172_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 903 905 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_10L3 : PrimeHeightJob (wheelSubrow r625 905 910) b172 s172_10 :=
  Parity.checkedMomentPrice _ _ _ 910 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s172_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 905 910 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_10L4 : PrimeHeightJob (wheelSubrow r625 910 921) b172 s172_10 :=
  Parity.checkedMomentPrice _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (910*(1/2-r625.tau*s172_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 910 921 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_10L5 : PrimeHeightJob (wheelSubrow r625 921 941) b172 s172_10 :=
  Parity.checkedMomentPrice _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s172_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 921 941 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_10L6 : PrimeHeightJob (wheelSubrow r625 941 950) b172 s172_10 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s172_10.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_10Paid : PrimeHeightJob r625 b172 s172_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 905 950 b172 s172_10 (wheelSubrow_join r625 625 822 905 b172 s172_10 s172_10L0 (wheelSubrow_join r625 822 903 905 b172 s172_10 s172_10L1 s172_10L2)) (wheelSubrow_join r625 905 921 950 b172 s172_10 (wheelSubrow_join r625 905 910 921 b172 s172_10 s172_10L3 s172_10L4) (wheelSubrow_join r625 921 941 950 b172 s172_10 s172_10L5 s172_10L6)))
private theorem s172_11L0 : PrimeHeightJob (wheelSubrow r625 625 822) b172 s172_11 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_11L1 : PrimeHeightJob (wheelSubrow r625 822 905) b172 s172_11 :=
  wheelSquare_price _ _ _ 905 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s172_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 905 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_11L2 : PrimeHeightJob (wheelSubrow r625 905 907) b172 s172_11 :=
  Parity.checkedMomentPrice _ _ _ 907 (2*(LegendreP2.Interval.expPoint 32 (905*(1/2-r625.tau*s172_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 905 907 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_11L3 : PrimeHeightJob (wheelSubrow r625 907 912) b172 s172_11 :=
  Parity.checkedMomentPrice _ _ _ 912 (2*(LegendreP2.Interval.expPoint 32 (907*(1/2-r625.tau*s172_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 907 912 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_11L4 : PrimeHeightJob (wheelSubrow r625 912 923) b172 s172_11 :=
  Parity.checkedMomentPrice _ _ _ 923 (2*(LegendreP2.Interval.expPoint 32 (912*(1/2-r625.tau*s172_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 912 923 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_11L5 : PrimeHeightJob (wheelSubrow r625 923 943) b172 s172_11 :=
  Parity.checkedMomentPrice _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (923*(1/2-r625.tau*s172_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 923 943 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_11L6 : PrimeHeightJob (wheelSubrow r625 943 950) b172 s172_11 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s172_11.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_11Paid : PrimeHeightJob r625 b172 s172_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 907 950 b172 s172_11 (wheelSubrow_join r625 625 822 907 b172 s172_11 s172_11L0 (wheelSubrow_join r625 822 905 907 b172 s172_11 s172_11L1 s172_11L2)) (wheelSubrow_join r625 907 923 950 b172 s172_11 (wheelSubrow_join r625 907 912 923 b172 s172_11 s172_11L3 s172_11L4) (wheelSubrow_join r625 923 943 950 b172 s172_11 s172_11L5 s172_11L6)))
private theorem s172_12L0 : PrimeHeightJob (wheelSubrow r625 625 822) b172 s172_12 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_12L1 : PrimeHeightJob (wheelSubrow r625 822 908) b172 s172_12 :=
  wheelSquare_price _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s172_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 908 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_12L2 : PrimeHeightJob (wheelSubrow r625 908 911) b172 s172_12 :=
  Parity.checkedMomentPrice _ _ _ 911 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s172_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 908 911 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_12L3 : PrimeHeightJob (wheelSubrow r625 911 918) b172 s172_12 :=
  Parity.checkedMomentPrice _ _ _ 918 (2*(LegendreP2.Interval.expPoint 32 (911*(1/2-r625.tau*s172_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 911 918 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_12L4 : PrimeHeightJob (wheelSubrow r625 918 933) b172 s172_12 :=
  Parity.checkedMomentPrice _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (918*(1/2-r625.tau*s172_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 918 933 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_12L5 : PrimeHeightJob (wheelSubrow r625 933 950) b172 s172_12 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s172_12.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 933 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_12Paid : PrimeHeightJob r625 b172 s172_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 911 950 b172 s172_12 (wheelSubrow_join r625 625 822 911 b172 s172_12 s172_12L0 (wheelSubrow_join r625 822 908 911 b172 s172_12 s172_12L1 s172_12L2)) (wheelSubrow_join r625 911 918 950 b172 s172_12 s172_12L3 (wheelSubrow_join r625 918 933 950 b172 s172_12 s172_12L4 s172_12L5)))
private theorem s172_13L0 : PrimeHeightJob (wheelSubrow r625 625 821) b172 s172_13 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_13L1 : PrimeHeightJob (wheelSubrow r625 821 910) b172 s172_13 :=
  wheelSquare_price _ _ _ 910 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s172_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 910 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_13L2 : PrimeHeightJob (wheelSubrow r625 910 914) b172 s172_13 :=
  Parity.checkedMomentPrice _ _ _ 914 (2*(LegendreP2.Interval.expPoint 32 (910*(1/2-r625.tau*s172_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 910 914 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_13L3 : PrimeHeightJob (wheelSubrow r625 914 923) b172 s172_13 :=
  Parity.checkedMomentPrice _ _ _ 923 (2*(LegendreP2.Interval.expPoint 32 (914*(1/2-r625.tau*s172_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 914 923 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_13L4 : PrimeHeightJob (wheelSubrow r625 923 941) b172 s172_13 :=
  Parity.checkedMomentPrice _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (923*(1/2-r625.tau*s172_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 923 941 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_13L5 : PrimeHeightJob (wheelSubrow r625 941 950) b172 s172_13 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s172_13.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_13Paid : PrimeHeightJob r625 b172 s172_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 914 950 b172 s172_13 (wheelSubrow_join r625 625 821 914 b172 s172_13 s172_13L0 (wheelSubrow_join r625 821 910 914 b172 s172_13 s172_13L1 s172_13L2)) (wheelSubrow_join r625 914 923 950 b172 s172_13 s172_13L3 (wheelSubrow_join r625 923 941 950 b172 s172_13 s172_13L4 s172_13L5)))
private theorem s172_14L0 : PrimeHeightJob (wheelSubrow r625 625 821) b172 s172_14 :=
  wheelSquare_price _ _ _ 821 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 821 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_14L1 : PrimeHeightJob (wheelSubrow r625 821 912) b172 s172_14 :=
  wheelSquare_price _ _ _ 912 (2*(LegendreP2.Interval.expPoint 32 (821*(1/2-r625.tau*s172_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 821 912 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_14L2 : PrimeHeightJob (wheelSubrow r625 912 915) b172 s172_14 :=
  Parity.checkedMomentPrice _ _ _ 915 (2*(LegendreP2.Interval.expPoint 32 (912*(1/2-r625.tau*s172_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 912 915 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_14L3 : PrimeHeightJob (wheelSubrow r625 915 922) b172 s172_14 :=
  Parity.checkedMomentPrice _ _ _ 922 (2*(LegendreP2.Interval.expPoint 32 (915*(1/2-r625.tau*s172_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 915 922 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_14L4 : PrimeHeightJob (wheelSubrow r625 922 937) b172 s172_14 :=
  Parity.checkedMomentPrice _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (922*(1/2-r625.tau*s172_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 922 937 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_14L5 : PrimeHeightJob (wheelSubrow r625 937 950) b172 s172_14 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s172_14.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_14Paid : PrimeHeightJob r625 b172 s172_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 915 950 b172 s172_14 (wheelSubrow_join r625 625 821 915 b172 s172_14 s172_14L0 (wheelSubrow_join r625 821 912 915 b172 s172_14 s172_14L1 s172_14L2)) (wheelSubrow_join r625 915 922 950 b172 s172_14 s172_14L3 (wheelSubrow_join r625 922 937 950 b172 s172_14 s172_14L4 s172_14L5)))
private theorem s172_15L0 : PrimeHeightJob (wheelSubrow r625 625 820) b172 s172_15 :=
  wheelSquare_price _ _ _ 820 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 820 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_15L1 : PrimeHeightJob (wheelSubrow r625 820 914) b172 s172_15 :=
  wheelSquare_price _ _ _ 914 (2*(LegendreP2.Interval.expPoint 32 (820*(1/2-r625.tau*s172_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 820 914 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_15L2 : PrimeHeightJob (wheelSubrow r625 914 917) b172 s172_15 :=
  Parity.checkedMomentPrice _ _ _ 917 (2*(LegendreP2.Interval.expPoint 32 (914*(1/2-r625.tau*s172_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 914 917 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_15L3 : PrimeHeightJob (wheelSubrow r625 917 924) b172 s172_15 :=
  Parity.checkedMomentPrice _ _ _ 924 (2*(LegendreP2.Interval.expPoint 32 (917*(1/2-r625.tau*s172_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 917 924 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_15L4 : PrimeHeightJob (wheelSubrow r625 924 939) b172 s172_15 :=
  Parity.checkedMomentPrice _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (924*(1/2-r625.tau*s172_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 924 939 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_15L5 : PrimeHeightJob (wheelSubrow r625 939 950) b172 s172_15 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s172_15.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 939 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_15Paid : PrimeHeightJob r625 b172 s172_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 917 950 b172 s172_15 (wheelSubrow_join r625 625 820 917 b172 s172_15 s172_15L0 (wheelSubrow_join r625 820 914 917 b172 s172_15 s172_15L1 s172_15L2)) (wheelSubrow_join r625 917 924 950 b172 s172_15 s172_15L3 (wheelSubrow_join r625 924 939 950 b172 s172_15 s172_15L4 s172_15L5)))
private theorem s172_16L0 : PrimeHeightJob (wheelSubrow r625 625 819) b172 s172_16 :=
  wheelSquare_price _ _ _ 819 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 819 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_16L1 : PrimeHeightJob (wheelSubrow r625 819 916) b172 s172_16 :=
  wheelSquare_price _ _ _ 916 (2*(LegendreP2.Interval.expPoint 32 (819*(1/2-r625.tau*s172_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 819 916 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_16L2 : PrimeHeightJob (wheelSubrow r625 916 919) b172 s172_16 :=
  Parity.checkedMomentPrice _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (916*(1/2-r625.tau*s172_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 916 919 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_16L3 : PrimeHeightJob (wheelSubrow r625 919 926) b172 s172_16 :=
  Parity.checkedMomentPrice _ _ _ 926 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s172_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 919 926 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_16L4 : PrimeHeightJob (wheelSubrow r625 926 940) b172 s172_16 :=
  Parity.checkedMomentPrice _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (926*(1/2-r625.tau*s172_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 926 940 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_16L5 : PrimeHeightJob (wheelSubrow r625 940 950) b172 s172_16 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s172_16.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 940 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_16Paid : PrimeHeightJob r625 b172 s172_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 919 950 b172 s172_16 (wheelSubrow_join r625 625 819 919 b172 s172_16 s172_16L0 (wheelSubrow_join r625 819 916 919 b172 s172_16 s172_16L1 s172_16L2)) (wheelSubrow_join r625 919 926 950 b172 s172_16 s172_16L3 (wheelSubrow_join r625 926 940 950 b172 s172_16 s172_16L4 s172_16L5)))
private theorem s172_17L0 : PrimeHeightJob (wheelSubrow r625 625 818) b172 s172_17 :=
  wheelSquare_price _ _ _ 818 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 818 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_17L1 : PrimeHeightJob (wheelSubrow r625 818 918) b172 s172_17 :=
  wheelSquare_price _ _ _ 918 (2*(LegendreP2.Interval.expPoint 32 (818*(1/2-r625.tau*s172_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 818 918 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_17L2 : PrimeHeightJob (wheelSubrow r625 918 920) b172 s172_17 :=
  Parity.checkedMomentPrice _ _ _ 920 (2*(LegendreP2.Interval.expPoint 32 (918*(1/2-r625.tau*s172_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 918 920 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_17L3 : PrimeHeightJob (wheelSubrow r625 920 925) b172 s172_17 :=
  Parity.checkedMomentPrice _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (920*(1/2-r625.tau*s172_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 920 925 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_17L4 : PrimeHeightJob (wheelSubrow r625 925 936) b172 s172_17 :=
  Parity.checkedMomentPrice _ _ _ 936 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s172_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 925 936 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_17L5 : PrimeHeightJob (wheelSubrow r625 936 950) b172 s172_17 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (936*(1/2-r625.tau*s172_17.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 936 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_17Paid : PrimeHeightJob r625 b172 s172_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 920 950 b172 s172_17 (wheelSubrow_join r625 625 818 920 b172 s172_17 s172_17L0 (wheelSubrow_join r625 818 918 920 b172 s172_17 s172_17L1 s172_17L2)) (wheelSubrow_join r625 920 925 950 b172 s172_17 s172_17L3 (wheelSubrow_join r625 925 936 950 b172 s172_17 s172_17L4 s172_17L5)))
private theorem s172_18L0 : PrimeHeightJob (wheelSubrow r625 625 817) b172 s172_18 :=
  wheelSquare_price _ _ _ 817 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 817 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_18L1 : PrimeHeightJob (wheelSubrow r625 817 920) b172 s172_18 :=
  wheelSquare_price _ _ _ 920 (2*(LegendreP2.Interval.expPoint 32 (817*(1/2-r625.tau*s172_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 817 920 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_18L2 : PrimeHeightJob (wheelSubrow r625 920 922) b172 s172_18 :=
  Parity.checkedMomentPrice _ _ _ 922 (2*(LegendreP2.Interval.expPoint 32 (920*(1/2-r625.tau*s172_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 920 922 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_18L3 : PrimeHeightJob (wheelSubrow r625 922 927) b172 s172_18 :=
  Parity.checkedMomentPrice _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (922*(1/2-r625.tau*s172_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 922 927 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_18L4 : PrimeHeightJob (wheelSubrow r625 927 938) b172 s172_18 :=
  Parity.checkedMomentPrice _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s172_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 927 938 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_18L5 : PrimeHeightJob (wheelSubrow r625 938 950) b172 s172_18 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s172_18.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 938 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_18Paid : PrimeHeightJob r625 b172 s172_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 922 950 b172 s172_18 (wheelSubrow_join r625 625 817 922 b172 s172_18 s172_18L0 (wheelSubrow_join r625 817 920 922 b172 s172_18 s172_18L1 s172_18L2)) (wheelSubrow_join r625 922 927 950 b172 s172_18 s172_18L3 (wheelSubrow_join r625 927 938 950 b172 s172_18 s172_18L4 s172_18L5)))
private theorem s172_19L0 : PrimeHeightJob (wheelSubrow r625 625 816) b172 s172_19 :=
  wheelSquare_price _ _ _ 816 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 816 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_19L1 : PrimeHeightJob (wheelSubrow r625 816 922) b172 s172_19 :=
  wheelSquare_price _ _ _ 922 (2*(LegendreP2.Interval.expPoint 32 (816*(1/2-r625.tau*s172_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 816 922 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_19L2 : PrimeHeightJob (wheelSubrow r625 922 924) b172 s172_19 :=
  Parity.checkedMomentPrice _ _ _ 924 (2*(LegendreP2.Interval.expPoint 32 (922*(1/2-r625.tau*s172_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 922 924 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_19L3 : PrimeHeightJob (wheelSubrow r625 924 928) b172 s172_19 :=
  Parity.checkedMomentPrice _ _ _ 928 (2*(LegendreP2.Interval.expPoint 32 (924*(1/2-r625.tau*s172_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 924 928 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_19L4 : PrimeHeightJob (wheelSubrow r625 928 937) b172 s172_19 :=
  Parity.checkedMomentPrice _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (928*(1/2-r625.tau*s172_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 928 937 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_19L5 : PrimeHeightJob (wheelSubrow r625 937 950) b172 s172_19 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s172_19.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_19Paid : PrimeHeightJob r625 b172 s172_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 924 950 b172 s172_19 (wheelSubrow_join r625 625 816 924 b172 s172_19 s172_19L0 (wheelSubrow_join r625 816 922 924 b172 s172_19 s172_19L1 s172_19L2)) (wheelSubrow_join r625 924 928 950 b172 s172_19 s172_19L3 (wheelSubrow_join r625 928 937 950 b172 s172_19 s172_19L4 s172_19L5)))
private theorem s172_20L0 : PrimeHeightJob (wheelSubrow r625 625 814) b172 s172_20 :=
  wheelSquare_price _ _ _ 814 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 814 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_20L1 : PrimeHeightJob (wheelSubrow r625 814 924) b172 s172_20 :=
  wheelSquare_price _ _ _ 924 (2*(LegendreP2.Interval.expPoint 32 (814*(1/2-r625.tau*s172_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 814 924 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_20L2 : PrimeHeightJob (wheelSubrow r625 924 925) b172 s172_20 :=
  wheelSquare_price _ _ _ 925 (2*(LegendreP2.Interval.expPoint 32 (924*(1/2-r625.tau*s172_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 924 925 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_20L3 : PrimeHeightJob (wheelSubrow r625 925 927) b172 s172_20 :=
  Parity.checkedMomentPrice _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (925*(1/2-r625.tau*s172_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 925 927 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_20L4 : PrimeHeightJob (wheelSubrow r625 927 932) b172 s172_20 :=
  Parity.checkedMomentPrice _ _ _ 932 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s172_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 927 932 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_20L5 : PrimeHeightJob (wheelSubrow r625 932 943) b172 s172_20 :=
  Parity.checkedMomentPrice _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (932*(1/2-r625.tau*s172_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 932 943 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_20L6 : PrimeHeightJob (wheelSubrow r625 943 950) b172 s172_20 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s172_20.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_20Paid : PrimeHeightJob r625 b172 s172_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 925 950 b172 s172_20 (wheelSubrow_join r625 625 814 925 b172 s172_20 s172_20L0 (wheelSubrow_join r625 814 924 925 b172 s172_20 s172_20L1 s172_20L2)) (wheelSubrow_join r625 925 932 950 b172 s172_20 (wheelSubrow_join r625 925 927 932 b172 s172_20 s172_20L3 s172_20L4) (wheelSubrow_join r625 932 943 950 b172 s172_20 s172_20L5 s172_20L6)))
private theorem s172_21L0 : PrimeHeightJob (wheelSubrow r625 625 813) b172 s172_21 :=
  wheelSquare_price _ _ _ 813 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 813 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_21L1 : PrimeHeightJob (wheelSubrow r625 813 926) b172 s172_21 :=
  wheelSquare_price _ _ _ 926 (2*(LegendreP2.Interval.expPoint 32 (813*(1/2-r625.tau*s172_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 813 926 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_21L2 : PrimeHeightJob (wheelSubrow r625 926 927) b172 s172_21 :=
  wheelSquare_price _ _ _ 927 (2*(LegendreP2.Interval.expPoint 32 (926*(1/2-r625.tau*s172_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 926 927 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_21L3 : PrimeHeightJob (wheelSubrow r625 927 929) b172 s172_21 :=
  Parity.checkedMomentPrice _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (927*(1/2-r625.tau*s172_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 927 929 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_21L4 : PrimeHeightJob (wheelSubrow r625 929 934) b172 s172_21 :=
  Parity.checkedMomentPrice _ _ _ 934 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s172_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 929 934 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_21L5 : PrimeHeightJob (wheelSubrow r625 934 945) b172 s172_21 :=
  Parity.checkedMomentPrice _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (934*(1/2-r625.tau*s172_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 934 945 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_21L6 : PrimeHeightJob (wheelSubrow r625 945 950) b172 s172_21 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s172_21.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_21Paid : PrimeHeightJob r625 b172 s172_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 927 950 b172 s172_21 (wheelSubrow_join r625 625 813 927 b172 s172_21 s172_21L0 (wheelSubrow_join r625 813 926 927 b172 s172_21 s172_21L1 s172_21L2)) (wheelSubrow_join r625 927 934 950 b172 s172_21 (wheelSubrow_join r625 927 929 934 b172 s172_21 s172_21L3 s172_21L4) (wheelSubrow_join r625 934 945 950 b172 s172_21 s172_21L5 s172_21L6)))
private theorem s172_22L0 : PrimeHeightJob (wheelSubrow r625 625 812) b172 s172_22 :=
  wheelSquare_price _ _ _ 812 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 812 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_22L1 : PrimeHeightJob (wheelSubrow r625 812 928) b172 s172_22 :=
  wheelSquare_price _ _ _ 928 (2*(LegendreP2.Interval.expPoint 32 (812*(1/2-r625.tau*s172_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 812 928 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_22L2 : PrimeHeightJob (wheelSubrow r625 928 930) b172 s172_22 :=
  wheelSquare_price _ _ _ 930 (2*(LegendreP2.Interval.expPoint 32 (928*(1/2-r625.tau*s172_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 928 930 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_22L3 : PrimeHeightJob (wheelSubrow r625 930 933) b172 s172_22 :=
  Parity.checkedMomentPrice _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (930*(1/2-r625.tau*s172_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 930 933 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_22L4 : PrimeHeightJob (wheelSubrow r625 933 940) b172 s172_22 :=
  Parity.checkedMomentPrice _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s172_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 933 940 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_22L5 : PrimeHeightJob (wheelSubrow r625 940 950) b172 s172_22 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s172_22.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 940 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_22Paid : PrimeHeightJob r625 b172 s172_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 930 950 b172 s172_22 (wheelSubrow_join r625 625 812 930 b172 s172_22 s172_22L0 (wheelSubrow_join r625 812 928 930 b172 s172_22 s172_22L1 s172_22L2)) (wheelSubrow_join r625 930 933 950 b172 s172_22 s172_22L3 (wheelSubrow_join r625 933 940 950 b172 s172_22 s172_22L4 s172_22L5)))
private theorem s172_23L0 : PrimeHeightJob (wheelSubrow r625 625 811) b172 s172_23 :=
  wheelSquare_price _ _ _ 811 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 811 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_23L1 : PrimeHeightJob (wheelSubrow r625 811 930) b172 s172_23 :=
  wheelSquare_price _ _ _ 930 (2*(LegendreP2.Interval.expPoint 32 (811*(1/2-r625.tau*s172_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 811 930 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_23L2 : PrimeHeightJob (wheelSubrow r625 930 932) b172 s172_23 :=
  wheelSquare_price _ _ _ 932 (2*(LegendreP2.Interval.expPoint 32 (930*(1/2-r625.tau*s172_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 930 932 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_23L3 : PrimeHeightJob (wheelSubrow r625 932 936) b172 s172_23 :=
  Parity.checkedMomentPrice _ _ _ 936 (2*(LegendreP2.Interval.expPoint 32 (932*(1/2-r625.tau*s172_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 932 936 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_23L4 : PrimeHeightJob (wheelSubrow r625 936 945) b172 s172_23 :=
  Parity.checkedMomentPrice _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (936*(1/2-r625.tau*s172_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 936 945 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_23L5 : PrimeHeightJob (wheelSubrow r625 945 950) b172 s172_23 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s172_23.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_23Paid : PrimeHeightJob r625 b172 s172_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 932 950 b172 s172_23 (wheelSubrow_join r625 625 811 932 b172 s172_23 s172_23L0 (wheelSubrow_join r625 811 930 932 b172 s172_23 s172_23L1 s172_23L2)) (wheelSubrow_join r625 932 936 950 b172 s172_23 s172_23L3 (wheelSubrow_join r625 936 945 950 b172 s172_23 s172_23L4 s172_23L5)))
private theorem s172_24L0 : PrimeHeightJob (wheelSubrow r625 625 810) b172 s172_24 :=
  wheelSquare_price _ _ _ 810 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 810 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_24L1 : PrimeHeightJob (wheelSubrow r625 810 933) b172 s172_24 :=
  wheelSquare_price _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (810*(1/2-r625.tau*s172_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 810 933 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_24L2 : PrimeHeightJob (wheelSubrow r625 933 935) b172 s172_24 :=
  Parity.checkedMomentPrice _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s172_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 933 935 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_24L3 : PrimeHeightJob (wheelSubrow r625 935 940) b172 s172_24 :=
  Parity.checkedMomentPrice _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s172_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 935 940 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_24L4 : PrimeHeightJob (wheelSubrow r625 940 950) b172 s172_24 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s172_24.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 940 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_24Paid : PrimeHeightJob r625 b172 s172_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 933 950 b172 s172_24 (wheelSubrow_join r625 625 810 933 b172 s172_24 s172_24L0 s172_24L1) (wheelSubrow_join r625 933 935 950 b172 s172_24 s172_24L2 (wheelSubrow_join r625 935 940 950 b172 s172_24 s172_24L3 s172_24L4)))
private theorem s172_25L0 : PrimeHeightJob (wheelSubrow r625 625 808) b172 s172_25 :=
  wheelSquare_price _ _ _ 808 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 808 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_25L1 : PrimeHeightJob (wheelSubrow r625 808 935) b172 s172_25 :=
  wheelSquare_price _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (808*(1/2-r625.tau*s172_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 808 935 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_25L2 : PrimeHeightJob (wheelSubrow r625 935 937) b172 s172_25 :=
  wheelSquare_price _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s172_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 935 937 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_25L3 : PrimeHeightJob (wheelSubrow r625 937 941) b172 s172_25 :=
  Parity.checkedMomentPrice _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s172_25.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 937 941 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_25L4 : PrimeHeightJob (wheelSubrow r625 941 950) b172 s172_25 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s172_25.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_25Paid : PrimeHeightJob r625 b172 s172_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 935 950 b172 s172_25 (wheelSubrow_join r625 625 808 935 b172 s172_25 s172_25L0 s172_25L1) (wheelSubrow_join r625 935 937 950 b172 s172_25 s172_25L2 (wheelSubrow_join r625 937 941 950 b172 s172_25 s172_25L3 s172_25L4)))
private theorem s172_26L0 : PrimeHeightJob (wheelSubrow r625 625 806) b172 s172_26 :=
  wheelSquare_price _ _ _ 806 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 806 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_26L1 : PrimeHeightJob (wheelSubrow r625 806 937) b172 s172_26 :=
  wheelSquare_price _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (806*(1/2-r625.tau*s172_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 806 937 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_26L2 : PrimeHeightJob (wheelSubrow r625 937 939) b172 s172_26 :=
  wheelSquare_price _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s172_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 937 939 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_26L3 : PrimeHeightJob (wheelSubrow r625 939 943) b172 s172_26 :=
  Parity.checkedMomentPrice _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s172_26.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 939 943 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_26L4 : PrimeHeightJob (wheelSubrow r625 943 950) b172 s172_26 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s172_26.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_26Paid : PrimeHeightJob r625 b172 s172_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 937 950 b172 s172_26 (wheelSubrow_join r625 625 806 937 b172 s172_26 s172_26L0 s172_26L1) (wheelSubrow_join r625 937 939 950 b172 s172_26 s172_26L2 (wheelSubrow_join r625 939 943 950 b172 s172_26 s172_26L3 s172_26L4)))
private theorem s172_27L0 : PrimeHeightJob (wheelSubrow r625 625 804) b172 s172_27 :=
  wheelSquare_price _ _ _ 804 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 804 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_27L1 : PrimeHeightJob (wheelSubrow r625 804 938) b172 s172_27 :=
  wheelSquare_price _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (804*(1/2-r625.tau*s172_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 804 938 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_27L2 : PrimeHeightJob (wheelSubrow r625 938 941) b172 s172_27 :=
  wheelSquare_price _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s172_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 938 941 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_27L3 : PrimeHeightJob (wheelSubrow r625 941 944) b172 s172_27 :=
  Parity.checkedMomentPrice _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s172_27.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 941 944 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_27L4 : PrimeHeightJob (wheelSubrow r625 944 950) b172 s172_27 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s172_27.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_27Paid : PrimeHeightJob r625 b172 s172_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 938 950 b172 s172_27 (wheelSubrow_join r625 625 804 938 b172 s172_27 s172_27L0 s172_27L1) (wheelSubrow_join r625 938 941 950 b172 s172_27 s172_27L2 (wheelSubrow_join r625 941 944 950 b172 s172_27 s172_27L3 s172_27L4)))
private theorem s172_28L0 : PrimeHeightJob (wheelSubrow r625 625 802) b172 s172_28 :=
  wheelSquare_price _ _ _ 802 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 802 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_28L1 : PrimeHeightJob (wheelSubrow r625 802 940) b172 s172_28 :=
  wheelSquare_price _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (802*(1/2-r625.tau*s172_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 802 940 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_28L2 : PrimeHeightJob (wheelSubrow r625 940 943) b172 s172_28 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s172_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 940 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_28L3 : PrimeHeightJob (wheelSubrow r625 943 946) b172 s172_28 :=
  Parity.checkedMomentPrice _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s172_28.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 943 946 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_28L4 : PrimeHeightJob (wheelSubrow r625 946 950) b172 s172_28 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s172_28.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_28Paid : PrimeHeightJob r625 b172 s172_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 940 950 b172 s172_28 (wheelSubrow_join r625 625 802 940 b172 s172_28 s172_28L0 s172_28L1) (wheelSubrow_join r625 940 943 950 b172 s172_28 s172_28L2 (wheelSubrow_join r625 943 946 950 b172 s172_28 s172_28L3 s172_28L4)))
private theorem s172_29L0 : PrimeHeightJob (wheelSubrow r625 625 800) b172 s172_29 :=
  wheelSquare_price _ _ _ 800 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 800 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_29L1 : PrimeHeightJob (wheelSubrow r625 800 942) b172 s172_29 :=
  wheelSquare_price _ _ _ 942 (2*(LegendreP2.Interval.expPoint 32 (800*(1/2-r625.tau*s172_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 800 942 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_29L2 : PrimeHeightJob (wheelSubrow r625 942 945) b172 s172_29 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (942*(1/2-r625.tau*s172_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 942 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_29L3 : PrimeHeightJob (wheelSubrow r625 945 947) b172 s172_29 :=
  Parity.checkedMomentPrice _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s172_29.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 945 947 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_29L4 : PrimeHeightJob (wheelSubrow r625 947 950) b172 s172_29 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s172_29.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_29Paid : PrimeHeightJob r625 b172 s172_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 942 950 b172 s172_29 (wheelSubrow_join r625 625 800 942 b172 s172_29 s172_29L0 s172_29L1) (wheelSubrow_join r625 942 945 950 b172 s172_29 s172_29L2 (wheelSubrow_join r625 945 947 950 b172 s172_29 s172_29L3 s172_29L4)))
private theorem s172_30L0 : PrimeHeightJob (wheelSubrow r625 625 798) b172 s172_30 :=
  wheelSquare_price _ _ _ 798 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 798 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_30L1 : PrimeHeightJob (wheelSubrow r625 798 944) b172 s172_30 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (798*(1/2-r625.tau*s172_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 798 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_30L2 : PrimeHeightJob (wheelSubrow r625 944 948) b172 s172_30 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s172_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_30L3 : PrimeHeightJob (wheelSubrow r625 948 950) b172 s172_30 :=
  Parity.checkedMomentPrice _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s172_30.hi))).lo) 15 (Parity.pointCoef 15) (Parity.dyadicMoment 15 (by decide)) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) (by decide +kernel)
private theorem s172_30Paid : PrimeHeightJob r625 b172 s172_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 944 950 b172 s172_30 (wheelSubrow_join r625 625 798 944 b172 s172_30 s172_30L0 s172_30L1) (wheelSubrow_join r625 944 948 950 b172 s172_30 s172_30L2 s172_30L3))
private theorem s172_31L0 : PrimeHeightJob (wheelSubrow r625 625 796) b172 s172_31 :=
  wheelSquare_price _ _ _ 796 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s172_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 796 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s172_31L1 : PrimeHeightJob (wheelSubrow r625 796 946) b172 s172_31 :=
  wheelSquare_price _ _ _ 946 (2*(LegendreP2.Interval.expPoint 32 (796*(1/2-r625.tau*s172_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 796 946 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_31L2 : PrimeHeightJob (wheelSubrow r625 946 950) b172 s172_31 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (946*(1/2-r625.tau*s172_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 946 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s172_31Paid : PrimeHeightJob r625 b172 s172_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 796 950 b172 s172_31 s172_31L0 (wheelSubrow_join r625 796 946 950 b172 s172_31 s172_31L1 s172_31L2))
theorem complete172 : (∀ e∈b172.block.steps, PrimeHeightJob r625 b172 e) ∧ OscillationJob r625 b172 := by
  constructor
  · intro e he
    change e∈[s172_0,s172_1,s172_2,s172_3,s172_4,s172_5,s172_6,s172_7,s172_8,s172_9,s172_10,s172_11,s172_12,s172_13,s172_14,s172_15,s172_16,s172_17,s172_18,s172_19,s172_20,s172_21,s172_22,s172_23,s172_24,s172_25,s172_26,s172_27,s172_28,s172_29,s172_30,s172_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s172_0Paid
    · exact s172_1Paid
    · exact s172_2Paid
    · exact s172_3Paid
    · exact s172_4Paid
    · exact s172_5Paid
    · exact s172_6Paid
    · exact s172_7Paid
    · exact s172_8Paid
    · exact s172_9Paid
    · exact s172_10Paid
    · exact s172_11Paid
    · exact s172_12Paid
    · exact s172_13Paid
    · exact s172_14Paid
    · exact s172_15Paid
    · exact s172_16Paid
    · exact s172_17Paid
    · exact s172_18Paid
    · exact s172_19Paid
    · exact s172_20Paid
    · exact s172_21Paid
    · exact s172_22Paid
    · exact s172_23Paid
    · exact s172_24Paid
    · exact s172_25Paid
    · exact s172_26Paid
    · exact s172_27Paid
    · exact s172_28Paid
    · exact s172_29Paid
    · exact s172_30Paid
    · exact s172_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b172.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete172
private theorem s173_0L0 : PrimeHeightJob (wheelSubrow r625 625 792) b173 s173_0 :=
  wheelSquare_price _ _ _ 792 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 792 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_0L1 : PrimeHeightJob (wheelSubrow r625 792 945) b173 s173_0 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (792*(1/2-r625.tau*s173_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 792 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_0L2 : PrimeHeightJob (wheelSubrow r625 945 950) b173 s173_0 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s173_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_0Paid : PrimeHeightJob r625 b173 s173_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 792 950 b173 s173_0 s173_0L0 (wheelSubrow_join r625 792 945 950 b173 s173_0 s173_0L1 s173_0L2))
private theorem s173_1L0 : PrimeHeightJob (wheelSubrow r625 625 787) b173 s173_1 :=
  wheelSquare_price _ _ _ 787 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 787 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_1L1 : PrimeHeightJob (wheelSubrow r625 787 944) b173 s173_1 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (787*(1/2-r625.tau*s173_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 787 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_1L2 : PrimeHeightJob (wheelSubrow r625 944 950) b173 s173_1 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s173_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_1Paid : PrimeHeightJob r625 b173 s173_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 787 950 b173 s173_1 s173_1L0 (wheelSubrow_join r625 787 944 950 b173 s173_1 s173_1L1 s173_1L2))
private theorem s173_2L0 : PrimeHeightJob (wheelSubrow r625 625 783) b173 s173_2 :=
  wheelSquare_price _ _ _ 783 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 783 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_2L1 : PrimeHeightJob (wheelSubrow r625 783 944) b173 s173_2 :=
  wheelSquare_price _ _ _ 944 (2*(LegendreP2.Interval.expPoint 32 (783*(1/2-r625.tau*s173_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 783 944 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_2L2 : PrimeHeightJob (wheelSubrow r625 944 950) b173 s173_2 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (944*(1/2-r625.tau*s173_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 944 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_2Paid : PrimeHeightJob r625 b173 s173_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 783 950 b173 s173_2 s173_2L0 (wheelSubrow_join r625 783 944 950 b173 s173_2 s173_2L1 s173_2L2))
private theorem s173_3L0 : PrimeHeightJob (wheelSubrow r625 625 778) b173 s173_3 :=
  wheelSquare_price _ _ _ 778 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 778 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_3L1 : PrimeHeightJob (wheelSubrow r625 778 943) b173 s173_3 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (778*(1/2-r625.tau*s173_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 778 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_3L2 : PrimeHeightJob (wheelSubrow r625 943 950) b173 s173_3 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s173_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_3Paid : PrimeHeightJob r625 b173 s173_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 778 950 b173 s173_3 s173_3L0 (wheelSubrow_join r625 778 943 950 b173 s173_3 s173_3L1 s173_3L2))
private theorem s173_4L0 : PrimeHeightJob (wheelSubrow r625 625 773) b173 s173_4 :=
  wheelSquare_price _ _ _ 773 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 773 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_4L1 : PrimeHeightJob (wheelSubrow r625 773 941) b173 s173_4 :=
  wheelSquare_price _ _ _ 941 (2*(LegendreP2.Interval.expPoint 32 (773*(1/2-r625.tau*s173_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 773 941 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_4L2 : PrimeHeightJob (wheelSubrow r625 941 950) b173 s173_4 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (941*(1/2-r625.tau*s173_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 941 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_4Paid : PrimeHeightJob r625 b173 s173_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 773 950 b173 s173_4 s173_4L0 (wheelSubrow_join r625 773 941 950 b173 s173_4 s173_4L1 s173_4L2))
private theorem s173_5L0 : PrimeHeightJob (wheelSubrow r625 625 769) b173 s173_5 :=
  wheelSquare_price _ _ _ 769 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 769 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_5L1 : PrimeHeightJob (wheelSubrow r625 769 940) b173 s173_5 :=
  wheelSquare_price _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (769*(1/2-r625.tau*s173_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 769 940 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_5L2 : PrimeHeightJob (wheelSubrow r625 940 950) b173 s173_5 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s173_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 940 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_5Paid : PrimeHeightJob r625 b173 s173_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 769 950 b173 s173_5 s173_5L0 (wheelSubrow_join r625 769 940 950 b173 s173_5 s173_5L1 s173_5L2))
private theorem s173_6L0 : PrimeHeightJob (wheelSubrow r625 625 764) b173 s173_6 :=
  wheelSquare_price _ _ _ 764 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 764 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_6L1 : PrimeHeightJob (wheelSubrow r625 764 938) b173 s173_6 :=
  wheelSquare_price _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (764*(1/2-r625.tau*s173_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 764 938 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_6L2 : PrimeHeightJob (wheelSubrow r625 938 950) b173 s173_6 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s173_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 938 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_6Paid : PrimeHeightJob r625 b173 s173_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 764 950 b173 s173_6 s173_6L0 (wheelSubrow_join r625 764 938 950 b173 s173_6 s173_6L1 s173_6L2))
private theorem s173_7L0 : PrimeHeightJob (wheelSubrow r625 625 759) b173 s173_7 :=
  wheelSquare_price _ _ _ 759 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 759 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_7L1 : PrimeHeightJob (wheelSubrow r625 759 936) b173 s173_7 :=
  wheelSquare_price _ _ _ 936 (2*(LegendreP2.Interval.expPoint 32 (759*(1/2-r625.tau*s173_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 759 936 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_7L2 : PrimeHeightJob (wheelSubrow r625 936 950) b173 s173_7 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (936*(1/2-r625.tau*s173_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 936 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_7Paid : PrimeHeightJob r625 b173 s173_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 759 950 b173 s173_7 s173_7L0 (wheelSubrow_join r625 759 936 950 b173 s173_7 s173_7L1 s173_7L2))
private theorem s173_8L0 : PrimeHeightJob (wheelSubrow r625 625 754) b173 s173_8 :=
  wheelSquare_price _ _ _ 754 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 754 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_8L1 : PrimeHeightJob (wheelSubrow r625 754 934) b173 s173_8 :=
  wheelSquare_price _ _ _ 934 (2*(LegendreP2.Interval.expPoint 32 (754*(1/2-r625.tau*s173_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 754 934 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_8L2 : PrimeHeightJob (wheelSubrow r625 934 950) b173 s173_8 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (934*(1/2-r625.tau*s173_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 934 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_8Paid : PrimeHeightJob r625 b173 s173_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 754 950 b173 s173_8 s173_8L0 (wheelSubrow_join r625 754 934 950 b173 s173_8 s173_8L1 s173_8L2))
private theorem s173_9L0 : PrimeHeightJob (wheelSubrow r625 625 748) b173 s173_9 :=
  wheelSquare_price _ _ _ 748 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 748 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_9L1 : PrimeHeightJob (wheelSubrow r625 748 931) b173 s173_9 :=
  wheelSquare_price _ _ _ 931 (2*(LegendreP2.Interval.expPoint 32 (748*(1/2-r625.tau*s173_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 748 931 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_9L2 : PrimeHeightJob (wheelSubrow r625 931 950) b173 s173_9 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (931*(1/2-r625.tau*s173_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 931 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_9Paid : PrimeHeightJob r625 b173 s173_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 748 950 b173 s173_9 s173_9L0 (wheelSubrow_join r625 748 931 950 b173 s173_9 s173_9L1 s173_9L2))
private theorem s173_10L0 : PrimeHeightJob (wheelSubrow r625 625 743) b173 s173_10 :=
  wheelSquare_price _ _ _ 743 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 743 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_10L1 : PrimeHeightJob (wheelSubrow r625 743 928) b173 s173_10 :=
  wheelSquare_price _ _ _ 928 (2*(LegendreP2.Interval.expPoint 32 (743*(1/2-r625.tau*s173_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 743 928 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_10L2 : PrimeHeightJob (wheelSubrow r625 928 950) b173 s173_10 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (928*(1/2-r625.tau*s173_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 928 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_10Paid : PrimeHeightJob r625 b173 s173_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 743 950 b173 s173_10 s173_10L0 (wheelSubrow_join r625 743 928 950 b173 s173_10 s173_10L1 s173_10L2))
private theorem s173_11L0 : PrimeHeightJob (wheelSubrow r625 625 738) b173 s173_11 :=
  wheelSquare_price _ _ _ 738 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 738 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_11L1 : PrimeHeightJob (wheelSubrow r625 738 924) b173 s173_11 :=
  wheelSquare_price _ _ _ 924 (2*(LegendreP2.Interval.expPoint 32 (738*(1/2-r625.tau*s173_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 738 924 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_11L2 : PrimeHeightJob (wheelSubrow r625 924 950) b173 s173_11 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (924*(1/2-r625.tau*s173_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 924 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_11Paid : PrimeHeightJob r625 b173 s173_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 738 950 b173 s173_11 s173_11L0 (wheelSubrow_join r625 738 924 950 b173 s173_11 s173_11L1 s173_11L2))
private theorem s173_12L0 : PrimeHeightJob (wheelSubrow r625 625 732) b173 s173_12 :=
  wheelSquare_price _ _ _ 732 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 732 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_12L1 : PrimeHeightJob (wheelSubrow r625 732 920) b173 s173_12 :=
  wheelSquare_price _ _ _ 920 (2*(LegendreP2.Interval.expPoint 32 (732*(1/2-r625.tau*s173_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 732 920 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_12L2 : PrimeHeightJob (wheelSubrow r625 920 950) b173 s173_12 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (920*(1/2-r625.tau*s173_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 920 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_12Paid : PrimeHeightJob r625 b173 s173_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 732 950 b173 s173_12 s173_12L0 (wheelSubrow_join r625 732 920 950 b173 s173_12 s173_12L1 s173_12L2))
private theorem s173_13L0 : PrimeHeightJob (wheelSubrow r625 625 726) b173 s173_13 :=
  wheelSquare_price _ _ _ 726 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 726 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_13L1 : PrimeHeightJob (wheelSubrow r625 726 914) b173 s173_13 :=
  wheelSquare_price _ _ _ 914 (2*(LegendreP2.Interval.expPoint 32 (726*(1/2-r625.tau*s173_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 726 914 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_13L2 : PrimeHeightJob (wheelSubrow r625 914 950) b173 s173_13 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (914*(1/2-r625.tau*s173_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 914 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_13Paid : PrimeHeightJob r625 b173 s173_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 726 950 b173 s173_13 s173_13L0 (wheelSubrow_join r625 726 914 950 b173 s173_13 s173_13L1 s173_13L2))
private theorem s173_14L0 : PrimeHeightJob (wheelSubrow r625 625 721) b173 s173_14 :=
  wheelSquare_price _ _ _ 721 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 721 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_14L1 : PrimeHeightJob (wheelSubrow r625 721 908) b173 s173_14 :=
  wheelSquare_price _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (721*(1/2-r625.tau*s173_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 721 908 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_14L2 : PrimeHeightJob (wheelSubrow r625 908 950) b173 s173_14 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s173_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 908 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_14Paid : PrimeHeightJob r625 b173 s173_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 721 950 b173 s173_14 s173_14L0 (wheelSubrow_join r625 721 908 950 b173 s173_14 s173_14L1 s173_14L2))
private theorem s173_15L0 : PrimeHeightJob (wheelSubrow r625 625 715) b173 s173_15 :=
  wheelSquare_price _ _ _ 715 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 715 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_15L1 : PrimeHeightJob (wheelSubrow r625 715 901) b173 s173_15 :=
  wheelSquare_price _ _ _ 901 (2*(LegendreP2.Interval.expPoint 32 (715*(1/2-r625.tau*s173_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 715 901 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_15L2 : PrimeHeightJob (wheelSubrow r625 901 950) b173 s173_15 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (901*(1/2-r625.tau*s173_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 901 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_15Paid : PrimeHeightJob r625 b173 s173_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 715 950 b173 s173_15 s173_15L0 (wheelSubrow_join r625 715 901 950 b173 s173_15 s173_15L1 s173_15L2))
private theorem s173_16L0 : PrimeHeightJob (wheelSubrow r625 625 709) b173 s173_16 :=
  wheelSquare_price _ _ _ 709 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 709 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_16L1 : PrimeHeightJob (wheelSubrow r625 709 893) b173 s173_16 :=
  wheelSquare_price _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (709*(1/2-r625.tau*s173_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 709 893 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_16L2 : PrimeHeightJob (wheelSubrow r625 893 949) b173 s173_16 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s173_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 893 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_16L3 : PrimeHeightJob (wheelSubrow r625 949 950) b173 s173_16 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s173_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_16Paid : PrimeHeightJob r625 b173 s173_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 893 950 b173 s173_16 (wheelSubrow_join r625 625 709 893 b173 s173_16 s173_16L0 s173_16L1) (wheelSubrow_join r625 893 949 950 b173 s173_16 s173_16L2 s173_16L3))
private theorem s173_17L0 : PrimeHeightJob (wheelSubrow r625 625 703) b173 s173_17 :=
  wheelSquare_price _ _ _ 703 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 703 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_17L1 : PrimeHeightJob (wheelSubrow r625 703 885) b173 s173_17 :=
  wheelSquare_price _ _ _ 885 (2*(LegendreP2.Interval.expPoint 32 (703*(1/2-r625.tau*s173_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 703 885 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_17L2 : PrimeHeightJob (wheelSubrow r625 885 949) b173 s173_17 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (885*(1/2-r625.tau*s173_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 885 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_17L3 : PrimeHeightJob (wheelSubrow r625 949 950) b173 s173_17 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s173_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_17Paid : PrimeHeightJob r625 b173 s173_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 885 950 b173 s173_17 (wheelSubrow_join r625 625 703 885 b173 s173_17 s173_17L0 s173_17L1) (wheelSubrow_join r625 885 949 950 b173 s173_17 s173_17L2 s173_17L3))
private theorem s173_18L0 : PrimeHeightJob (wheelSubrow r625 625 696) b173 s173_18 :=
  wheelSquare_price _ _ _ 696 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 696 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_18L1 : PrimeHeightJob (wheelSubrow r625 696 874) b173 s173_18 :=
  wheelSquare_price _ _ _ 874 (2*(LegendreP2.Interval.expPoint 32 (696*(1/2-r625.tau*s173_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 696 874 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_18L2 : PrimeHeightJob (wheelSubrow r625 874 949) b173 s173_18 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (874*(1/2-r625.tau*s173_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 874 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_18L3 : PrimeHeightJob (wheelSubrow r625 949 950) b173 s173_18 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s173_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_18Paid : PrimeHeightJob r625 b173 s173_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 874 950 b173 s173_18 (wheelSubrow_join r625 625 696 874 b173 s173_18 s173_18L0 s173_18L1) (wheelSubrow_join r625 874 949 950 b173 s173_18 s173_18L2 s173_18L3))
private theorem s173_19L0 : PrimeHeightJob (wheelSubrow r625 625 690) b173 s173_19 :=
  wheelSquare_price _ _ _ 690 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 690 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_19L1 : PrimeHeightJob (wheelSubrow r625 690 863) b173 s173_19 :=
  wheelSquare_price _ _ _ 863 (2*(LegendreP2.Interval.expPoint 32 (690*(1/2-r625.tau*s173_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 690 863 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_19L2 : PrimeHeightJob (wheelSubrow r625 863 948) b173 s173_19 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (863*(1/2-r625.tau*s173_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 863 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_19L3 : PrimeHeightJob (wheelSubrow r625 948 950) b173 s173_19 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s173_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_19Paid : PrimeHeightJob r625 b173 s173_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 863 950 b173 s173_19 (wheelSubrow_join r625 625 690 863 b173 s173_19 s173_19L0 s173_19L1) (wheelSubrow_join r625 863 948 950 b173 s173_19 s173_19L2 s173_19L3))
private theorem s173_20L0 : PrimeHeightJob (wheelSubrow r625 625 684) b173 s173_20 :=
  wheelSquare_price _ _ _ 684 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 684 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_20L1 : PrimeHeightJob (wheelSubrow r625 684 850) b173 s173_20 :=
  wheelSquare_price _ _ _ 850 (2*(LegendreP2.Interval.expPoint 32 (684*(1/2-r625.tau*s173_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 684 850 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_20L2 : PrimeHeightJob (wheelSubrow r625 850 947) b173 s173_20 :=
  wheelSquare_price _ _ _ 947 (2*(LegendreP2.Interval.expPoint 32 (850*(1/2-r625.tau*s173_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 850 947 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_20L3 : PrimeHeightJob (wheelSubrow r625 947 950) b173 s173_20 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (947*(1/2-r625.tau*s173_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 947 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_20Paid : PrimeHeightJob r625 b173 s173_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 850 950 b173 s173_20 (wheelSubrow_join r625 625 684 850 b173 s173_20 s173_20L0 s173_20L1) (wheelSubrow_join r625 850 947 950 b173 s173_20 s173_20L2 s173_20L3))
private theorem s173_21L0 : PrimeHeightJob (wheelSubrow r625 625 677) b173 s173_21 :=
  wheelSquare_price _ _ _ 677 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 677 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_21L1 : PrimeHeightJob (wheelSubrow r625 677 834) b173 s173_21 :=
  wheelSquare_price _ _ _ 834 (2*(LegendreP2.Interval.expPoint 32 (677*(1/2-r625.tau*s173_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 677 834 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_21L2 : PrimeHeightJob (wheelSubrow r625 834 945) b173 s173_21 :=
  wheelSquare_price _ _ _ 945 (2*(LegendreP2.Interval.expPoint 32 (834*(1/2-r625.tau*s173_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 834 945 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_21L3 : PrimeHeightJob (wheelSubrow r625 945 950) b173 s173_21 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (945*(1/2-r625.tau*s173_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 945 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_21Paid : PrimeHeightJob r625 b173 s173_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 834 950 b173 s173_21 (wheelSubrow_join r625 625 677 834 b173 s173_21 s173_21L0 s173_21L1) (wheelSubrow_join r625 834 945 950 b173 s173_21 s173_21L2 s173_21L3))
private theorem s173_22L0 : PrimeHeightJob (wheelSubrow r625 625 671) b173 s173_22 :=
  wheelSquare_price _ _ _ 671 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 671 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_22L1 : PrimeHeightJob (wheelSubrow r625 671 817) b173 s173_22 :=
  wheelSquare_price _ _ _ 817 (2*(LegendreP2.Interval.expPoint 32 (671*(1/2-r625.tau*s173_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 671 817 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_22L2 : PrimeHeightJob (wheelSubrow r625 817 943) b173 s173_22 :=
  wheelSquare_price _ _ _ 943 (2*(LegendreP2.Interval.expPoint 32 (817*(1/2-r625.tau*s173_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 817 943 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_22L3 : PrimeHeightJob (wheelSubrow r625 943 950) b173 s173_22 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (943*(1/2-r625.tau*s173_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 943 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_22Paid : PrimeHeightJob r625 b173 s173_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 817 950 b173 s173_22 (wheelSubrow_join r625 625 671 817 b173 s173_22 s173_22L0 s173_22L1) (wheelSubrow_join r625 817 943 950 b173 s173_22 s173_22L2 s173_22L3))
private theorem s173_23L0 : PrimeHeightJob (wheelSubrow r625 625 664) b173 s173_23 :=
  wheelSquare_price _ _ _ 664 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 664 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_23L1 : PrimeHeightJob (wheelSubrow r625 664 796) b173 s173_23 :=
  wheelSquare_price _ _ _ 796 (2*(LegendreP2.Interval.expPoint 32 (664*(1/2-r625.tau*s173_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 664 796 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_23L2 : PrimeHeightJob (wheelSubrow r625 796 938) b173 s173_23 :=
  wheelSquare_price _ _ _ 938 (2*(LegendreP2.Interval.expPoint 32 (796*(1/2-r625.tau*s173_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 796 938 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_23L3 : PrimeHeightJob (wheelSubrow r625 938 950) b173 s173_23 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (938*(1/2-r625.tau*s173_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 938 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_23Paid : PrimeHeightJob r625 b173 s173_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 796 950 b173 s173_23 (wheelSubrow_join r625 625 664 796 b173 s173_23 s173_23L0 s173_23L1) (wheelSubrow_join r625 796 938 950 b173 s173_23 s173_23L2 s173_23L3))
private theorem s173_24L0 : PrimeHeightJob (wheelSubrow r625 625 657) b173 s173_24 :=
  wheelSquare_price _ _ _ 657 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 657 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_24L1 : PrimeHeightJob (wheelSubrow r625 657 772) b173 s173_24 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (657*(1/2-r625.tau*s173_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 657 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_24L2 : PrimeHeightJob (wheelSubrow r625 772 929) b173 s173_24 :=
  wheelSquare_price _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s173_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 929 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_24L3 : PrimeHeightJob (wheelSubrow r625 929 950) b173 s173_24 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s173_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 929 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_24Paid : PrimeHeightJob r625 b173 s173_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 772 950 b173 s173_24 (wheelSubrow_join r625 625 657 772 b173 s173_24 s173_24L0 s173_24L1) (wheelSubrow_join r625 772 929 950 b173 s173_24 s173_24L2 s173_24L3))
private theorem s173_25L0 : PrimeHeightJob (wheelSubrow r625 625 650) b173 s173_25 :=
  wheelSquare_price _ _ _ 650 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 650 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_25L1 : PrimeHeightJob (wheelSubrow r625 650 745) b173 s173_25 :=
  wheelSquare_price _ _ _ 745 (2*(LegendreP2.Interval.expPoint 32 (650*(1/2-r625.tau*s173_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 650 745 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_25L2 : PrimeHeightJob (wheelSubrow r625 745 911) b173 s173_25 :=
  wheelSquare_price _ _ _ 911 (2*(LegendreP2.Interval.expPoint 32 (745*(1/2-r625.tau*s173_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 745 911 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_25L3 : PrimeHeightJob (wheelSubrow r625 911 950) b173 s173_25 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (911*(1/2-r625.tau*s173_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 911 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_25Paid : PrimeHeightJob r625 b173 s173_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 745 950 b173 s173_25 (wheelSubrow_join r625 625 650 745 b173 s173_25 s173_25L0 s173_25L1) (wheelSubrow_join r625 745 911 950 b173 s173_25 s173_25L2 s173_25L3))
private theorem s173_26L0 : PrimeHeightJob (wheelSubrow r625 625 643) b173 s173_26 :=
  wheelSquare_price _ _ _ 643 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 643 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_26L1 : PrimeHeightJob (wheelSubrow r625 643 715) b173 s173_26 :=
  wheelSquare_price _ _ _ 715 (2*(LegendreP2.Interval.expPoint 32 (643*(1/2-r625.tau*s173_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 643 715 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_26L2 : PrimeHeightJob (wheelSubrow r625 715 880) b173 s173_26 :=
  wheelSquare_price _ _ _ 880 (2*(LegendreP2.Interval.expPoint 32 (715*(1/2-r625.tau*s173_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 715 880 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_26L3 : PrimeHeightJob (wheelSubrow r625 880 948) b173 s173_26 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (880*(1/2-r625.tau*s173_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 880 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_26L4 : PrimeHeightJob (wheelSubrow r625 948 950) b173 s173_26 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s173_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_26Paid : PrimeHeightJob r625 b173 s173_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 715 950 b173 s173_26 (wheelSubrow_join r625 625 643 715 b173 s173_26 s173_26L0 s173_26L1) (wheelSubrow_join r625 715 880 950 b173 s173_26 s173_26L2 (wheelSubrow_join r625 880 948 950 b173 s173_26 s173_26L3 s173_26L4)))
private theorem s173_27L0 : PrimeHeightJob (wheelSubrow r625 625 636) b173 s173_27 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s173_27L1 : PrimeHeightJob (wheelSubrow r625 636 682) b173 s173_27 :=
  wheelSquare_price _ _ _ 682 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s173_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 682 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_27L2 : PrimeHeightJob (wheelSubrow r625 682 822) b173 s173_27 :=
  wheelSquare_price _ _ _ 822 (2*(LegendreP2.Interval.expPoint 32 (682*(1/2-r625.tau*s173_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 682 822 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_27L3 : PrimeHeightJob (wheelSubrow r625 822 942) b173 s173_27 :=
  wheelSquare_price _ _ _ 942 (2*(LegendreP2.Interval.expPoint 32 (822*(1/2-r625.tau*s173_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 822 942 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_27L4 : PrimeHeightJob (wheelSubrow r625 942 950) b173 s173_27 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (942*(1/2-r625.tau*s173_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 942 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_27Paid : PrimeHeightJob r625 b173 s173_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 682 950 b173 s173_27 (wheelSubrow_join r625 625 636 682 b173 s173_27 s173_27L0 s173_27L1) (wheelSubrow_join r625 682 822 950 b173 s173_27 s173_27L2 (wheelSubrow_join r625 822 942 950 b173 s173_27 s173_27L3 s173_27L4)))
private theorem s173_28L0 : PrimeHeightJob (wheelSubrow r625 625 636) b173 s173_28 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s173_28L1 : PrimeHeightJob (wheelSubrow r625 636 679) b173 s173_28 :=
  wheelSquare_price _ _ _ 679 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s173_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 679 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_28L2 : PrimeHeightJob (wheelSubrow r625 679 814) b173 s173_28 :=
  wheelSquare_price _ _ _ 814 (2*(LegendreP2.Interval.expPoint 32 (679*(1/2-r625.tau*s173_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 679 814 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_28L3 : PrimeHeightJob (wheelSubrow r625 814 940) b173 s173_28 :=
  wheelSquare_price _ _ _ 940 (2*(LegendreP2.Interval.expPoint 32 (814*(1/2-r625.tau*s173_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 814 940 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_28L4 : PrimeHeightJob (wheelSubrow r625 940 950) b173 s173_28 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (940*(1/2-r625.tau*s173_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 940 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_28Paid : PrimeHeightJob r625 b173 s173_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 679 950 b173 s173_28 (wheelSubrow_join r625 625 636 679 b173 s173_28 s173_28L0 s173_28L1) (wheelSubrow_join r625 679 814 950 b173 s173_28 s173_28L2 (wheelSubrow_join r625 814 940 950 b173 s173_28 s173_28L3 s173_28L4)))
private theorem s173_29L0 : PrimeHeightJob (wheelSubrow r625 625 636) b173 s173_29 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s173_29L1 : PrimeHeightJob (wheelSubrow r625 636 675) b173 s173_29 :=
  wheelSquare_price _ _ _ 675 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s173_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 675 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_29L2 : PrimeHeightJob (wheelSubrow r625 675 802) b173 s173_29 :=
  wheelSquare_price _ _ _ 802 (2*(LegendreP2.Interval.expPoint 32 (675*(1/2-r625.tau*s173_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 675 802 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_29L3 : PrimeHeightJob (wheelSubrow r625 802 937) b173 s173_29 :=
  wheelSquare_price _ _ _ 937 (2*(LegendreP2.Interval.expPoint 32 (802*(1/2-r625.tau*s173_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 802 937 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_29L4 : PrimeHeightJob (wheelSubrow r625 937 950) b173 s173_29 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (937*(1/2-r625.tau*s173_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 937 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_29Paid : PrimeHeightJob r625 b173 s173_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 675 950 b173 s173_29 (wheelSubrow_join r625 625 636 675 b173 s173_29 s173_29L0 s173_29L1) (wheelSubrow_join r625 675 802 950 b173 s173_29 s173_29L2 (wheelSubrow_join r625 802 937 950 b173 s173_29 s173_29L3 s173_29L4)))
private theorem s173_30L0 : PrimeHeightJob (wheelSubrow r625 625 636) b173 s173_30 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s173_30L1 : PrimeHeightJob (wheelSubrow r625 636 672) b173 s173_30 :=
  wheelSquare_price _ _ _ 672 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s173_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 672 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_30L2 : PrimeHeightJob (wheelSubrow r625 672 792) b173 s173_30 :=
  wheelSquare_price _ _ _ 792 (2*(LegendreP2.Interval.expPoint 32 (672*(1/2-r625.tau*s173_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 672 792 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_30L3 : PrimeHeightJob (wheelSubrow r625 792 933) b173 s173_30 :=
  wheelSquare_price _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (792*(1/2-r625.tau*s173_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 792 933 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_30L4 : PrimeHeightJob (wheelSubrow r625 933 950) b173 s173_30 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s173_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 933 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_30Paid : PrimeHeightJob r625 b173 s173_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 672 950 b173 s173_30 (wheelSubrow_join r625 625 636 672 b173 s173_30 s173_30L0 s173_30L1) (wheelSubrow_join r625 672 792 950 b173 s173_30 s173_30L2 (wheelSubrow_join r625 792 933 950 b173 s173_30 s173_30L3 s173_30L4)))
private theorem s173_31L0 : PrimeHeightJob (wheelSubrow r625 625 636) b173 s173_31 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s173_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s173_31L1 : PrimeHeightJob (wheelSubrow r625 636 669) b173 s173_31 :=
  wheelSquare_price _ _ _ 669 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s173_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 669 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_31L2 : PrimeHeightJob (wheelSubrow r625 669 782) b173 s173_31 :=
  wheelSquare_price _ _ _ 782 (2*(LegendreP2.Interval.expPoint 32 (669*(1/2-r625.tau*s173_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 669 782 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s173_31L3 : PrimeHeightJob (wheelSubrow r625 782 929) b173 s173_31 :=
  wheelSquare_price _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (782*(1/2-r625.tau*s173_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 782 929 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_31L4 : PrimeHeightJob (wheelSubrow r625 929 950) b173 s173_31 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s173_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 929 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s173_31Paid : PrimeHeightJob r625 b173 s173_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 669 950 b173 s173_31 (wheelSubrow_join r625 625 636 669 b173 s173_31 s173_31L0 s173_31L1) (wheelSubrow_join r625 669 782 950 b173 s173_31 s173_31L2 (wheelSubrow_join r625 782 929 950 b173 s173_31 s173_31L3 s173_31L4)))
theorem complete173 : (∀ e∈b173.block.steps, PrimeHeightJob r625 b173 e) ∧ OscillationJob r625 b173 := by
  constructor
  · intro e he
    change e∈[s173_0,s173_1,s173_2,s173_3,s173_4,s173_5,s173_6,s173_7,s173_8,s173_9,s173_10,s173_11,s173_12,s173_13,s173_14,s173_15,s173_16,s173_17,s173_18,s173_19,s173_20,s173_21,s173_22,s173_23,s173_24,s173_25,s173_26,s173_27,s173_28,s173_29,s173_30,s173_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s173_0Paid
    · exact s173_1Paid
    · exact s173_2Paid
    · exact s173_3Paid
    · exact s173_4Paid
    · exact s173_5Paid
    · exact s173_6Paid
    · exact s173_7Paid
    · exact s173_8Paid
    · exact s173_9Paid
    · exact s173_10Paid
    · exact s173_11Paid
    · exact s173_12Paid
    · exact s173_13Paid
    · exact s173_14Paid
    · exact s173_15Paid
    · exact s173_16Paid
    · exact s173_17Paid
    · exact s173_18Paid
    · exact s173_19Paid
    · exact s173_20Paid
    · exact s173_21Paid
    · exact s173_22Paid
    · exact s173_23Paid
    · exact s173_24Paid
    · exact s173_25Paid
    · exact s173_26Paid
    · exact s173_27Paid
    · exact s173_28Paid
    · exact s173_29Paid
    · exact s173_30Paid
    · exact s173_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b173.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete173
private theorem s174_0L0 : PrimeHeightJob (wheelSubrow r625 625 636) b174 s174_0 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_0L1 : PrimeHeightJob (wheelSubrow r625 636 665) b174 s174_0 :=
  wheelSquare_price _ _ _ 665 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 665 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_0L2 : PrimeHeightJob (wheelSubrow r625 665 768) b174 s174_0 :=
  wheelSquare_price _ _ _ 768 (2*(LegendreP2.Interval.expPoint 32 (665*(1/2-r625.tau*s174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 665 768 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_0L3 : PrimeHeightJob (wheelSubrow r625 768 921) b174 s174_0 :=
  wheelSquare_price _ _ _ 921 (2*(LegendreP2.Interval.expPoint 32 (768*(1/2-r625.tau*s174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 768 921 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_0L4 : PrimeHeightJob (wheelSubrow r625 921 950) b174 s174_0 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (921*(1/2-r625.tau*s174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 921 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_0Paid : PrimeHeightJob r625 b174 s174_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 665 950 b174 s174_0 (wheelSubrow_join r625 625 636 665 b174 s174_0 s174_0L0 s174_0L1) (wheelSubrow_join r625 665 768 950 b174 s174_0 s174_0L2 (wheelSubrow_join r625 768 921 950 b174 s174_0 s174_0L3 s174_0L4)))
private theorem s174_1L0 : PrimeHeightJob (wheelSubrow r625 625 636) b174 s174_1 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_1L1 : PrimeHeightJob (wheelSubrow r625 636 662) b174 s174_1 :=
  wheelSquare_price _ _ _ 662 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 662 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_1L2 : PrimeHeightJob (wheelSubrow r625 662 756) b174 s174_1 :=
  wheelSquare_price _ _ _ 756 (2*(LegendreP2.Interval.expPoint 32 (662*(1/2-r625.tau*s174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 662 756 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_1L3 : PrimeHeightJob (wheelSubrow r625 756 912) b174 s174_1 :=
  wheelSquare_price _ _ _ 912 (2*(LegendreP2.Interval.expPoint 32 (756*(1/2-r625.tau*s174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 756 912 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_1L4 : PrimeHeightJob (wheelSubrow r625 912 949) b174 s174_1 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (912*(1/2-r625.tau*s174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 912 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_1L5 : PrimeHeightJob (wheelSubrow r625 949 950) b174 s174_1 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_1Paid : PrimeHeightJob r625 b174 s174_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 756 950 b174 s174_1 (wheelSubrow_join r625 625 636 756 b174 s174_1 s174_1L0 (wheelSubrow_join r625 636 662 756 b174 s174_1 s174_1L1 s174_1L2)) (wheelSubrow_join r625 756 912 950 b174 s174_1 s174_1L3 (wheelSubrow_join r625 912 949 950 b174 s174_1 s174_1L4 s174_1L5)))
private theorem s174_2L0 : PrimeHeightJob (wheelSubrow r625 625 636) b174 s174_2 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_2L1 : PrimeHeightJob (wheelSubrow r625 636 658) b174 s174_2 :=
  wheelSquare_price _ _ _ 658 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 658 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_2L2 : PrimeHeightJob (wheelSubrow r625 658 740) b174 s174_2 :=
  wheelSquare_price _ _ _ 740 (2*(LegendreP2.Interval.expPoint 32 (658*(1/2-r625.tau*s174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 658 740 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_2L3 : PrimeHeightJob (wheelSubrow r625 740 897) b174 s174_2 :=
  wheelSquare_price _ _ _ 897 (2*(LegendreP2.Interval.expPoint 32 (740*(1/2-r625.tau*s174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 740 897 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_2L4 : PrimeHeightJob (wheelSubrow r625 897 949) b174 s174_2 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (897*(1/2-r625.tau*s174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 897 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_2L5 : PrimeHeightJob (wheelSubrow r625 949 950) b174 s174_2 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_2Paid : PrimeHeightJob r625 b174 s174_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 740 950 b174 s174_2 (wheelSubrow_join r625 625 636 740 b174 s174_2 s174_2L0 (wheelSubrow_join r625 636 658 740 b174 s174_2 s174_2L1 s174_2L2)) (wheelSubrow_join r625 740 897 950 b174 s174_2 s174_2L3 (wheelSubrow_join r625 897 949 950 b174 s174_2 s174_2L4 s174_2L5)))
private theorem s174_3L0 : PrimeHeightJob (wheelSubrow r625 625 636) b174 s174_3 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_3L1 : PrimeHeightJob (wheelSubrow r625 636 655) b174 s174_3 :=
  wheelSquare_price _ _ _ 655 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 655 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_3L2 : PrimeHeightJob (wheelSubrow r625 655 727) b174 s174_3 :=
  wheelSquare_price _ _ _ 727 (2*(LegendreP2.Interval.expPoint 32 (655*(1/2-r625.tau*s174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 655 727 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_3L3 : PrimeHeightJob (wheelSubrow r625 727 883) b174 s174_3 :=
  wheelSquare_price _ _ _ 883 (2*(LegendreP2.Interval.expPoint 32 (727*(1/2-r625.tau*s174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 727 883 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_3L4 : PrimeHeightJob (wheelSubrow r625 883 948) b174 s174_3 :=
  wheelSquare_price _ _ _ 948 (2*(LegendreP2.Interval.expPoint 32 (883*(1/2-r625.tau*s174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 883 948 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_3L5 : PrimeHeightJob (wheelSubrow r625 948 950) b174 s174_3 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (948*(1/2-r625.tau*s174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 948 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_3Paid : PrimeHeightJob r625 b174 s174_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 727 950 b174 s174_3 (wheelSubrow_join r625 625 636 727 b174 s174_3 s174_3L0 (wheelSubrow_join r625 636 655 727 b174 s174_3 s174_3L1 s174_3L2)) (wheelSubrow_join r625 727 883 950 b174 s174_3 s174_3L3 (wheelSubrow_join r625 883 948 950 b174 s174_3 s174_3L4 s174_3L5)))
private theorem s174_4L0 : PrimeHeightJob (wheelSubrow r625 625 636) b174 s174_4 :=
  wheelSquare_price _ _ _ 636 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 636 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_4L1 : PrimeHeightJob (wheelSubrow r625 636 648) b174 s174_4 :=
  wheelSquare_price _ _ _ 648 (2*(LegendreP2.Interval.expPoint 32 (636*(1/2-r625.tau*s174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 636 648 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_4L2 : PrimeHeightJob (wheelSubrow r625 648 696) b174 s174_4 :=
  wheelSquare_price _ _ _ 696 (2*(LegendreP2.Interval.expPoint 32 (648*(1/2-r625.tau*s174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 648 696 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_4L3 : PrimeHeightJob (wheelSubrow r625 696 833) b174 s174_4 :=
  wheelSquare_price _ _ _ 833 (2*(LegendreP2.Interval.expPoint 32 (696*(1/2-r625.tau*s174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 696 833 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_4L4 : PrimeHeightJob (wheelSubrow r625 833 942) b174 s174_4 :=
  wheelSquare_price _ _ _ 942 (2*(LegendreP2.Interval.expPoint 32 (833*(1/2-r625.tau*s174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 833 942 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_4L5 : PrimeHeightJob (wheelSubrow r625 942 950) b174 s174_4 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (942*(1/2-r625.tau*s174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 942 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_4Paid : PrimeHeightJob r625 b174 s174_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 696 950 b174 s174_4 (wheelSubrow_join r625 625 636 696 b174 s174_4 s174_4L0 (wheelSubrow_join r625 636 648 696 b174 s174_4 s174_4L1 s174_4L2)) (wheelSubrow_join r625 696 833 950 b174 s174_4 s174_4L3 (wheelSubrow_join r625 833 942 950 b174 s174_4 s174_4L4 s174_4L5)))
private theorem s174_5L0 : PrimeHeightJob (wheelSubrow r625 625 637) b174 s174_5 :=
  wheelSquare_price _ _ _ 637 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 637 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_5L1 : PrimeHeightJob (wheelSubrow r625 637 645) b174 s174_5 :=
  wheelSquare_price _ _ _ 645 (2*(LegendreP2.Interval.expPoint 32 (637*(1/2-r625.tau*s174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 637 645 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_5L2 : PrimeHeightJob (wheelSubrow r625 645 678) b174 s174_5 :=
  wheelSquare_price _ _ _ 678 (2*(LegendreP2.Interval.expPoint 32 (645*(1/2-r625.tau*s174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 645 678 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_5L3 : PrimeHeightJob (wheelSubrow r625 678 787) b174 s174_5 :=
  wheelSquare_price _ _ _ 787 (2*(LegendreP2.Interval.expPoint 32 (678*(1/2-r625.tau*s174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 678 787 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_5L4 : PrimeHeightJob (wheelSubrow r625 787 929) b174 s174_5 :=
  wheelSquare_price _ _ _ 929 (2*(LegendreP2.Interval.expPoint 32 (787*(1/2-r625.tau*s174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 787 929 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_5L5 : PrimeHeightJob (wheelSubrow r625 929 950) b174 s174_5 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (929*(1/2-r625.tau*s174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 929 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_5Paid : PrimeHeightJob r625 b174 s174_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 678 950 b174 s174_5 (wheelSubrow_join r625 625 637 678 b174 s174_5 s174_5L0 (wheelSubrow_join r625 637 645 678 b174 s174_5 s174_5L1 s174_5L2)) (wheelSubrow_join r625 678 787 950 b174 s174_5 s174_5L3 (wheelSubrow_join r625 787 929 950 b174 s174_5 s174_5L4 s174_5L5)))
private theorem s174_6L0 : PrimeHeightJob (wheelSubrow r625 625 638) b174 s174_6 :=
  wheelSquare_price _ _ _ 638 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 638 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_6L1 : PrimeHeightJob (wheelSubrow r625 638 643) b174 s174_6 :=
  wheelSquare_price _ _ _ 643 (2*(LegendreP2.Interval.expPoint 32 (638*(1/2-r625.tau*s174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 638 643 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_6L2 : PrimeHeightJob (wheelSubrow r625 643 664) b174 s174_6 :=
  wheelSquare_price _ _ _ 664 (2*(LegendreP2.Interval.expPoint 32 (643*(1/2-r625.tau*s174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 643 664 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_6L3 : PrimeHeightJob (wheelSubrow r625 664 741) b174 s174_6 :=
  wheelSquare_price _ _ _ 741 (2*(LegendreP2.Interval.expPoint 32 (664*(1/2-r625.tau*s174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 664 741 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_6L4 : PrimeHeightJob (wheelSubrow r625 741 893) b174 s174_6 :=
  wheelSquare_price _ _ _ 893 (2*(LegendreP2.Interval.expPoint 32 (741*(1/2-r625.tau*s174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 741 893 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_6L5 : PrimeHeightJob (wheelSubrow r625 893 950) b174 s174_6 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (893*(1/2-r625.tau*s174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 893 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_6Paid : PrimeHeightJob r625 b174 s174_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 664 950 b174 s174_6 (wheelSubrow_join r625 625 638 664 b174 s174_6 s174_6L0 (wheelSubrow_join r625 638 643 664 b174 s174_6 s174_6L1 s174_6L2)) (wheelSubrow_join r625 664 741 950 b174 s174_6 s174_6L3 (wheelSubrow_join r625 741 893 950 b174 s174_6 s174_6L4 s174_6L5)))
private theorem s174_7L0 : PrimeHeightJob (wheelSubrow r625 625 639) b174 s174_7 :=
  wheelSquare_price _ _ _ 639 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 639 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_7L1 : PrimeHeightJob (wheelSubrow r625 639 641) b174 s174_7 :=
  wheelSquare_price _ _ _ 641 (2*(LegendreP2.Interval.expPoint 32 (639*(1/2-r625.tau*s174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 639 641 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_7L2 : PrimeHeightJob (wheelSubrow r625 641 650) b174 s174_7 :=
  wheelSquare_price _ _ _ 650 (2*(LegendreP2.Interval.expPoint 32 (641*(1/2-r625.tau*s174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 641 650 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_7L3 : PrimeHeightJob (wheelSubrow r625 650 686) b174 s174_7 :=
  wheelSquare_price _ _ _ 686 (2*(LegendreP2.Interval.expPoint 32 (650*(1/2-r625.tau*s174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 650 686 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_7L4 : PrimeHeightJob (wheelSubrow r625 686 801) b174 s174_7 :=
  wheelSquare_price _ _ _ 801 (2*(LegendreP2.Interval.expPoint 32 (686*(1/2-r625.tau*s174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 686 801 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_7L5 : PrimeHeightJob (wheelSubrow r625 801 936) b174 s174_7 :=
  wheelSquare_price _ _ _ 936 (2*(LegendreP2.Interval.expPoint 32 (801*(1/2-r625.tau*s174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 801 936 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_7L6 : PrimeHeightJob (wheelSubrow r625 936 950) b174 s174_7 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (936*(1/2-r625.tau*s174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 936 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_7Paid : PrimeHeightJob r625 b174 s174_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 650 950 b174 s174_7 (wheelSubrow_join r625 625 639 650 b174 s174_7 s174_7L0 (wheelSubrow_join r625 639 641 650 b174 s174_7 s174_7L1 s174_7L2)) (wheelSubrow_join r625 650 801 950 b174 s174_7 (wheelSubrow_join r625 650 686 801 b174 s174_7 s174_7L3 s174_7L4) (wheelSubrow_join r625 801 936 950 b174 s174_7 s174_7L5 s174_7L6)))
private theorem s174_8L0 : PrimeHeightJob (wheelSubrow r625 625 641) b174 s174_8 :=
  wheelSquare_price _ _ _ 641 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 641 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_8L1 : PrimeHeightJob (wheelSubrow r625 641 645) b174 s174_8 :=
  wheelSquare_price _ _ _ 645 (2*(LegendreP2.Interval.expPoint 32 (641*(1/2-r625.tau*s174_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 641 645 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_8L2 : PrimeHeightJob (wheelSubrow r625 645 661) b174 s174_8 :=
  wheelSquare_price _ _ _ 661 (2*(LegendreP2.Interval.expPoint 32 (645*(1/2-r625.tau*s174_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 645 661 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_8L3 : PrimeHeightJob (wheelSubrow r625 661 723) b174 s174_8 :=
  wheelSquare_price _ _ _ 723 (2*(LegendreP2.Interval.expPoint 32 (661*(1/2-r625.tau*s174_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 661 723 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_8L4 : PrimeHeightJob (wheelSubrow r625 723 872) b174 s174_8 :=
  wheelSquare_price _ _ _ 872 (2*(LegendreP2.Interval.expPoint 32 (723*(1/2-r625.tau*s174_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 723 872 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_8L5 : PrimeHeightJob (wheelSubrow r625 872 950) b174 s174_8 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (872*(1/2-r625.tau*s174_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 872 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_8Paid : PrimeHeightJob r625 b174 s174_8 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 661 950 b174 s174_8 (wheelSubrow_join r625 625 641 661 b174 s174_8 s174_8L0 (wheelSubrow_join r625 641 645 661 b174 s174_8 s174_8L1 s174_8L2)) (wheelSubrow_join r625 661 723 950 b174 s174_8 s174_8L3 (wheelSubrow_join r625 723 872 950 b174 s174_8 s174_8L4 s174_8L5)))
private theorem s174_9L0 : PrimeHeightJob (wheelSubrow r625 625 643) b174 s174_9 :=
  wheelSquare_price _ _ _ 643 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 643 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_9L1 : PrimeHeightJob (wheelSubrow r625 643 648) b174 s174_9 :=
  wheelSquare_price _ _ _ 648 (2*(LegendreP2.Interval.expPoint 32 (643*(1/2-r625.tau*s174_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 643 648 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_9L2 : PrimeHeightJob (wheelSubrow r625 648 669) b174 s174_9 :=
  wheelSquare_price _ _ _ 669 (2*(LegendreP2.Interval.expPoint 32 (648*(1/2-r625.tau*s174_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 648 669 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_9L3 : PrimeHeightJob (wheelSubrow r625 669 746) b174 s174_9 :=
  wheelSquare_price _ _ _ 746 (2*(LegendreP2.Interval.expPoint 32 (669*(1/2-r625.tau*s174_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 669 746 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_9L4 : PrimeHeightJob (wheelSubrow r625 746 900) b174 s174_9 :=
  wheelSquare_price _ _ _ 900 (2*(LegendreP2.Interval.expPoint 32 (746*(1/2-r625.tau*s174_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 746 900 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_9L5 : PrimeHeightJob (wheelSubrow r625 900 950) b174 s174_9 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (900*(1/2-r625.tau*s174_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 900 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_9Paid : PrimeHeightJob r625 b174 s174_9 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 669 950 b174 s174_9 (wheelSubrow_join r625 625 643 669 b174 s174_9 s174_9L0 (wheelSubrow_join r625 643 648 669 b174 s174_9 s174_9L1 s174_9L2)) (wheelSubrow_join r625 669 746 950 b174 s174_9 s174_9L3 (wheelSubrow_join r625 746 900 950 b174 s174_9 s174_9L4 s174_9L5)))
private theorem s174_10L0 : PrimeHeightJob (wheelSubrow r625 625 645) b174 s174_10 :=
  wheelSquare_price _ _ _ 645 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 645 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_10L1 : PrimeHeightJob (wheelSubrow r625 645 651) b174 s174_10 :=
  wheelSquare_price _ _ _ 651 (2*(LegendreP2.Interval.expPoint 32 (645*(1/2-r625.tau*s174_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 645 651 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_10L2 : PrimeHeightJob (wheelSubrow r625 651 676) b174 s174_10 :=
  wheelSquare_price _ _ _ 676 (2*(LegendreP2.Interval.expPoint 32 (651*(1/2-r625.tau*s174_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 651 676 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_10L3 : PrimeHeightJob (wheelSubrow r625 676 765) b174 s174_10 :=
  wheelSquare_price _ _ _ 765 (2*(LegendreP2.Interval.expPoint 32 (676*(1/2-r625.tau*s174_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 676 765 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_10L4 : PrimeHeightJob (wheelSubrow r625 765 919) b174 s174_10 :=
  wheelSquare_price _ _ _ 919 (2*(LegendreP2.Interval.expPoint 32 (765*(1/2-r625.tau*s174_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 765 919 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_10L5 : PrimeHeightJob (wheelSubrow r625 919 950) b174 s174_10 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (919*(1/2-r625.tau*s174_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 919 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_10Paid : PrimeHeightJob r625 b174 s174_10 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 676 950 b174 s174_10 (wheelSubrow_join r625 625 645 676 b174 s174_10 s174_10L0 (wheelSubrow_join r625 645 651 676 b174 s174_10 s174_10L1 s174_10L2)) (wheelSubrow_join r625 676 765 950 b174 s174_10 s174_10L3 (wheelSubrow_join r625 765 919 950 b174 s174_10 s174_10L4 s174_10L5)))
private theorem s174_11L0 : PrimeHeightJob (wheelSubrow r625 625 647) b174 s174_11 :=
  wheelSquare_price _ _ _ 647 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 647 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_11L1 : PrimeHeightJob (wheelSubrow r625 647 654) b174 s174_11 :=
  wheelSquare_price _ _ _ 654 (2*(LegendreP2.Interval.expPoint 32 (647*(1/2-r625.tau*s174_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 647 654 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_11L2 : PrimeHeightJob (wheelSubrow r625 654 683) b174 s174_11 :=
  wheelSquare_price _ _ _ 683 (2*(LegendreP2.Interval.expPoint 32 (654*(1/2-r625.tau*s174_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 654 683 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_11L3 : PrimeHeightJob (wheelSubrow r625 683 783) b174 s174_11 :=
  wheelSquare_price _ _ _ 783 (2*(LegendreP2.Interval.expPoint 32 (683*(1/2-r625.tau*s174_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 683 783 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_11L4 : PrimeHeightJob (wheelSubrow r625 783 934) b174 s174_11 :=
  wheelSquare_price _ _ _ 934 (2*(LegendreP2.Interval.expPoint 32 (783*(1/2-r625.tau*s174_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 783 934 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_11L5 : PrimeHeightJob (wheelSubrow r625 934 950) b174 s174_11 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (934*(1/2-r625.tau*s174_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 934 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_11Paid : PrimeHeightJob r625 b174 s174_11 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 683 950 b174 s174_11 (wheelSubrow_join r625 625 647 683 b174 s174_11 s174_11L0 (wheelSubrow_join r625 647 654 683 b174 s174_11 s174_11L1 s174_11L2)) (wheelSubrow_join r625 683 783 950 b174 s174_11 s174_11L3 (wheelSubrow_join r625 783 934 950 b174 s174_11 s174_11L4 s174_11L5)))
private theorem s174_12L0 : PrimeHeightJob (wheelSubrow r625 625 648) b174 s174_12 :=
  wheelSquare_price _ _ _ 648 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 648 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_12L1 : PrimeHeightJob (wheelSubrow r625 648 653) b174 s174_12 :=
  wheelSquare_price _ _ _ 653 (2*(LegendreP2.Interval.expPoint 32 (648*(1/2-r625.tau*s174_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 648 653 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_12L2 : PrimeHeightJob (wheelSubrow r625 653 674) b174 s174_12 :=
  wheelSquare_price _ _ _ 674 (2*(LegendreP2.Interval.expPoint 32 (653*(1/2-r625.tau*s174_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 653 674 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_12L3 : PrimeHeightJob (wheelSubrow r625 674 752) b174 s174_12 :=
  wheelSquare_price _ _ _ 752 (2*(LegendreP2.Interval.expPoint 32 (674*(1/2-r625.tau*s174_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 674 752 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_12L4 : PrimeHeightJob (wheelSubrow r625 752 908) b174 s174_12 :=
  wheelSquare_price _ _ _ 908 (2*(LegendreP2.Interval.expPoint 32 (752*(1/2-r625.tau*s174_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 752 908 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_12L5 : PrimeHeightJob (wheelSubrow r625 908 950) b174 s174_12 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (908*(1/2-r625.tau*s174_12.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 908 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_12Paid : PrimeHeightJob r625 b174 s174_12 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 674 950 b174 s174_12 (wheelSubrow_join r625 625 648 674 b174 s174_12 s174_12L0 (wheelSubrow_join r625 648 653 674 b174 s174_12 s174_12L1 s174_12L2)) (wheelSubrow_join r625 674 752 950 b174 s174_12 s174_12L3 (wheelSubrow_join r625 752 908 950 b174 s174_12 s174_12L4 s174_12L5)))
private theorem s174_13L0 : PrimeHeightJob (wheelSubrow r625 625 650) b174 s174_13 :=
  wheelSquare_price _ _ _ 650 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 650 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_13L1 : PrimeHeightJob (wheelSubrow r625 650 655) b174 s174_13 :=
  wheelSquare_price _ _ _ 655 (2*(LegendreP2.Interval.expPoint 32 (650*(1/2-r625.tau*s174_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 650 655 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_13L2 : PrimeHeightJob (wheelSubrow r625 655 676) b174 s174_13 :=
  wheelSquare_price _ _ _ 676 (2*(LegendreP2.Interval.expPoint 32 (655*(1/2-r625.tau*s174_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 655 676 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_13L3 : PrimeHeightJob (wheelSubrow r625 676 754) b174 s174_13 :=
  wheelSquare_price _ _ _ 754 (2*(LegendreP2.Interval.expPoint 32 (676*(1/2-r625.tau*s174_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 676 754 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_13L4 : PrimeHeightJob (wheelSubrow r625 754 910) b174 s174_13 :=
  wheelSquare_price _ _ _ 910 (2*(LegendreP2.Interval.expPoint 32 (754*(1/2-r625.tau*s174_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 754 910 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_13L5 : PrimeHeightJob (wheelSubrow r625 910 950) b174 s174_13 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (910*(1/2-r625.tau*s174_13.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 910 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_13Paid : PrimeHeightJob r625 b174 s174_13 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 676 950 b174 s174_13 (wheelSubrow_join r625 625 650 676 b174 s174_13 s174_13L0 (wheelSubrow_join r625 650 655 676 b174 s174_13 s174_13L1 s174_13L2)) (wheelSubrow_join r625 676 754 950 b174 s174_13 s174_13L3 (wheelSubrow_join r625 754 910 950 b174 s174_13 s174_13L4 s174_13L5)))
private theorem s174_14L0 : PrimeHeightJob (wheelSubrow r625 625 651) b174 s174_14 :=
  wheelSquare_price _ _ _ 651 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 651 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_14L1 : PrimeHeightJob (wheelSubrow r625 651 653) b174 s174_14 :=
  wheelSquare_price _ _ _ 653 (2*(LegendreP2.Interval.expPoint 32 (651*(1/2-r625.tau*s174_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 651 653 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_14L2 : PrimeHeightJob (wheelSubrow r625 653 661) b174 s174_14 :=
  wheelSquare_price _ _ _ 661 (2*(LegendreP2.Interval.expPoint 32 (653*(1/2-r625.tau*s174_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 653 661 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_14L3 : PrimeHeightJob (wheelSubrow r625 661 694) b174 s174_14 :=
  wheelSquare_price _ _ _ 694 (2*(LegendreP2.Interval.expPoint 32 (661*(1/2-r625.tau*s174_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 661 694 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_14L4 : PrimeHeightJob (wheelSubrow r625 694 804) b174 s174_14 :=
  wheelSquare_price _ _ _ 804 (2*(LegendreP2.Interval.expPoint 32 (694*(1/2-r625.tau*s174_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 694 804 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_14L5 : PrimeHeightJob (wheelSubrow r625 804 949) b174 s174_14 :=
  wheelSquare_price _ _ _ 949 (2*(LegendreP2.Interval.expPoint 32 (804*(1/2-r625.tau*s174_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 804 949 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_14L6 : PrimeHeightJob (wheelSubrow r625 949 950) b174 s174_14 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (949*(1/2-r625.tau*s174_14.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 949 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_14Paid : PrimeHeightJob r625 b174 s174_14 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 661 950 b174 s174_14 (wheelSubrow_join r625 625 651 661 b174 s174_14 s174_14L0 (wheelSubrow_join r625 651 653 661 b174 s174_14 s174_14L1 s174_14L2)) (wheelSubrow_join r625 661 804 950 b174 s174_14 (wheelSubrow_join r625 661 694 804 b174 s174_14 s174_14L3 s174_14L4) (wheelSubrow_join r625 804 949 950 b174 s174_14 s174_14L5 s174_14L6)))
private theorem s174_15L0 : PrimeHeightJob (wheelSubrow r625 625 652) b174 s174_15 :=
  wheelSquare_price _ _ _ 652 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 652 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_15L1 : PrimeHeightJob (wheelSubrow r625 652 653) b174 s174_15 :=
  wheelSquare_price _ _ _ 653 (2*(LegendreP2.Interval.expPoint 32 (652*(1/2-r625.tau*s174_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 652 653 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_15L2 : PrimeHeightJob (wheelSubrow r625 653 655) b174 s174_15 :=
  wheelSquare_price _ _ _ 655 (2*(LegendreP2.Interval.expPoint 32 (653*(1/2-r625.tau*s174_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 653 655 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_15L3 : PrimeHeightJob (wheelSubrow r625 655 664) b174 s174_15 :=
  wheelSquare_price _ _ _ 664 (2*(LegendreP2.Interval.expPoint 32 (655*(1/2-r625.tau*s174_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 655 664 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_15L4 : PrimeHeightJob (wheelSubrow r625 664 700) b174 s174_15 :=
  wheelSquare_price _ _ _ 700 (2*(LegendreP2.Interval.expPoint 32 (664*(1/2-r625.tau*s174_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 664 700 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_15L5 : PrimeHeightJob (wheelSubrow r625 700 816) b174 s174_15 :=
  wheelSquare_price _ _ _ 816 (2*(LegendreP2.Interval.expPoint 32 (700*(1/2-r625.tau*s174_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 700 816 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_15L6 : PrimeHeightJob (wheelSubrow r625 816 950) b174 s174_15 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (816*(1/2-r625.tau*s174_15.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 816 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_15Paid : PrimeHeightJob r625 b174 s174_15 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 655 950 b174 s174_15 (wheelSubrow_join r625 625 652 655 b174 s174_15 s174_15L0 (wheelSubrow_join r625 652 653 655 b174 s174_15 s174_15L1 s174_15L2)) (wheelSubrow_join r625 655 700 950 b174 s174_15 (wheelSubrow_join r625 655 664 700 b174 s174_15 s174_15L3 s174_15L4) (wheelSubrow_join r625 700 816 950 b174 s174_15 s174_15L5 s174_15L6)))
private theorem s174_16L0 : PrimeHeightJob (wheelSubrow r625 625 654) b174 s174_16 :=
  wheelSquare_price _ _ _ 654 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 654 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_16L1 : PrimeHeightJob (wheelSubrow r625 654 655) b174 s174_16 :=
  wheelSquare_price _ _ _ 655 (2*(LegendreP2.Interval.expPoint 32 (654*(1/2-r625.tau*s174_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 654 655 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_16L2 : PrimeHeightJob (wheelSubrow r625 655 658) b174 s174_16 :=
  wheelSquare_price _ _ _ 658 (2*(LegendreP2.Interval.expPoint 32 (655*(1/2-r625.tau*s174_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 655 658 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_16L3 : PrimeHeightJob (wheelSubrow r625 658 671) b174 s174_16 :=
  wheelSquare_price _ _ _ 671 (2*(LegendreP2.Interval.expPoint 32 (658*(1/2-r625.tau*s174_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 658 671 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_16L4 : PrimeHeightJob (wheelSubrow r625 671 722) b174 s174_16 :=
  wheelSquare_price _ _ _ 722 (2*(LegendreP2.Interval.expPoint 32 (671*(1/2-r625.tau*s174_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 671 722 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_16L5 : PrimeHeightJob (wheelSubrow r625 722 863) b174 s174_16 :=
  wheelSquare_price _ _ _ 863 (2*(LegendreP2.Interval.expPoint 32 (722*(1/2-r625.tau*s174_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 722 863 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_16L6 : PrimeHeightJob (wheelSubrow r625 863 950) b174 s174_16 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (863*(1/2-r625.tau*s174_16.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 863 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_16Paid : PrimeHeightJob r625 b174 s174_16 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 658 950 b174 s174_16 (wheelSubrow_join r625 625 654 658 b174 s174_16 s174_16L0 (wheelSubrow_join r625 654 655 658 b174 s174_16 s174_16L1 s174_16L2)) (wheelSubrow_join r625 658 722 950 b174 s174_16 (wheelSubrow_join r625 658 671 722 b174 s174_16 s174_16L3 s174_16L4) (wheelSubrow_join r625 722 863 950 b174 s174_16 s174_16L5 s174_16L6)))
private theorem s174_17L0 : PrimeHeightJob (wheelSubrow r625 625 656) b174 s174_17 :=
  wheelSquare_price _ _ _ 656 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 656 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_17L1 : PrimeHeightJob (wheelSubrow r625 656 657) b174 s174_17 :=
  wheelSquare_price _ _ _ 657 (2*(LegendreP2.Interval.expPoint 32 (656*(1/2-r625.tau*s174_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 656 657 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_17L2 : PrimeHeightJob (wheelSubrow r625 657 661) b174 s174_17 :=
  wheelSquare_price _ _ _ 661 (2*(LegendreP2.Interval.expPoint 32 (657*(1/2-r625.tau*s174_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 657 661 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_17L3 : PrimeHeightJob (wheelSubrow r625 661 678) b174 s174_17 :=
  wheelSquare_price _ _ _ 678 (2*(LegendreP2.Interval.expPoint 32 (661*(1/2-r625.tau*s174_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 661 678 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_17L4 : PrimeHeightJob (wheelSubrow r625 678 743) b174 s174_17 :=
  wheelSquare_price _ _ _ 743 (2*(LegendreP2.Interval.expPoint 32 (678*(1/2-r625.tau*s174_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 678 743 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_17L5 : PrimeHeightJob (wheelSubrow r625 743 896) b174 s174_17 :=
  wheelSquare_price _ _ _ 896 (2*(LegendreP2.Interval.expPoint 32 (743*(1/2-r625.tau*s174_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 743 896 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_17L6 : PrimeHeightJob (wheelSubrow r625 896 950) b174 s174_17 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (896*(1/2-r625.tau*s174_17.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 896 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_17Paid : PrimeHeightJob r625 b174 s174_17 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 661 950 b174 s174_17 (wheelSubrow_join r625 625 656 661 b174 s174_17 s174_17L0 (wheelSubrow_join r625 656 657 661 b174 s174_17 s174_17L1 s174_17L2)) (wheelSubrow_join r625 661 743 950 b174 s174_17 (wheelSubrow_join r625 661 678 743 b174 s174_17 s174_17L3 s174_17L4) (wheelSubrow_join r625 743 896 950 b174 s174_17 s174_17L5 s174_17L6)))
private theorem s174_18L0 : PrimeHeightJob (wheelSubrow r625 625 658) b174 s174_18 :=
  wheelSquare_price _ _ _ 658 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 658 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_18L1 : PrimeHeightJob (wheelSubrow r625 658 660) b174 s174_18 :=
  wheelSquare_price _ _ _ 660 (2*(LegendreP2.Interval.expPoint 32 (658*(1/2-r625.tau*s174_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 658 660 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_18L2 : PrimeHeightJob (wheelSubrow r625 660 668) b174 s174_18 :=
  wheelSquare_price _ _ _ 668 (2*(LegendreP2.Interval.expPoint 32 (660*(1/2-r625.tau*s174_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 660 668 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_18L3 : PrimeHeightJob (wheelSubrow r625 668 701) b174 s174_18 :=
  wheelSquare_price _ _ _ 701 (2*(LegendreP2.Interval.expPoint 32 (668*(1/2-r625.tau*s174_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 668 701 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_18L4 : PrimeHeightJob (wheelSubrow r625 701 811) b174 s174_18 :=
  wheelSquare_price _ _ _ 811 (2*(LegendreP2.Interval.expPoint 32 (701*(1/2-r625.tau*s174_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 701 811 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_18L5 : PrimeHeightJob (wheelSubrow r625 811 950) b174 s174_18 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (811*(1/2-r625.tau*s174_18.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 811 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_18Paid : PrimeHeightJob r625 b174 s174_18 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 668 950 b174 s174_18 (wheelSubrow_join r625 625 658 668 b174 s174_18 s174_18L0 (wheelSubrow_join r625 658 660 668 b174 s174_18 s174_18L1 s174_18L2)) (wheelSubrow_join r625 668 701 950 b174 s174_18 s174_18L3 (wheelSubrow_join r625 701 811 950 b174 s174_18 s174_18L4 s174_18L5)))
private theorem s174_19L0 : PrimeHeightJob (wheelSubrow r625 625 660) b174 s174_19 :=
  wheelSquare_price _ _ _ 660 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 660 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_19L1 : PrimeHeightJob (wheelSubrow r625 660 662) b174 s174_19 :=
  wheelSquare_price _ _ _ 662 (2*(LegendreP2.Interval.expPoint 32 (660*(1/2-r625.tau*s174_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 660 662 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_19L2 : PrimeHeightJob (wheelSubrow r625 662 671) b174 s174_19 :=
  wheelSquare_price _ _ _ 671 (2*(LegendreP2.Interval.expPoint 32 (662*(1/2-r625.tau*s174_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 662 671 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_19L3 : PrimeHeightJob (wheelSubrow r625 671 707) b174 s174_19 :=
  wheelSquare_price _ _ _ 707 (2*(LegendreP2.Interval.expPoint 32 (671*(1/2-r625.tau*s174_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 671 707 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_19L4 : PrimeHeightJob (wheelSubrow r625 707 824) b174 s174_19 :=
  wheelSquare_price _ _ _ 824 (2*(LegendreP2.Interval.expPoint 32 (707*(1/2-r625.tau*s174_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 707 824 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_19L5 : PrimeHeightJob (wheelSubrow r625 824 950) b174 s174_19 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (824*(1/2-r625.tau*s174_19.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 824 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_19Paid : PrimeHeightJob r625 b174 s174_19 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 671 950 b174 s174_19 (wheelSubrow_join r625 625 660 671 b174 s174_19 s174_19L0 (wheelSubrow_join r625 660 662 671 b174 s174_19 s174_19L1 s174_19L2)) (wheelSubrow_join r625 671 707 950 b174 s174_19 s174_19L3 (wheelSubrow_join r625 707 824 950 b174 s174_19 s174_19L4 s174_19L5)))
private theorem s174_20L0 : PrimeHeightJob (wheelSubrow r625 625 662) b174 s174_20 :=
  wheelSquare_price _ _ _ 662 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 662 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_20L1 : PrimeHeightJob (wheelSubrow r625 662 665) b174 s174_20 :=
  wheelSquare_price _ _ _ 665 (2*(LegendreP2.Interval.expPoint 32 (662*(1/2-r625.tau*s174_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 662 665 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_20L2 : PrimeHeightJob (wheelSubrow r625 665 678) b174 s174_20 :=
  wheelSquare_price _ _ _ 678 (2*(LegendreP2.Interval.expPoint 32 (665*(1/2-r625.tau*s174_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 665 678 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_20L3 : PrimeHeightJob (wheelSubrow r625 678 729) b174 s174_20 :=
  wheelSquare_price _ _ _ 729 (2*(LegendreP2.Interval.expPoint 32 (678*(1/2-r625.tau*s174_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 678 729 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_20L4 : PrimeHeightJob (wheelSubrow r625 729 872) b174 s174_20 :=
  wheelSquare_price _ _ _ 872 (2*(LegendreP2.Interval.expPoint 32 (729*(1/2-r625.tau*s174_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 729 872 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_20L5 : PrimeHeightJob (wheelSubrow r625 872 950) b174 s174_20 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (872*(1/2-r625.tau*s174_20.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 872 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_20Paid : PrimeHeightJob r625 b174 s174_20 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 678 950 b174 s174_20 (wheelSubrow_join r625 625 662 678 b174 s174_20 s174_20L0 (wheelSubrow_join r625 662 665 678 b174 s174_20 s174_20L1 s174_20L2)) (wheelSubrow_join r625 678 729 950 b174 s174_20 s174_20L3 (wheelSubrow_join r625 729 872 950 b174 s174_20 s174_20L4 s174_20L5)))
private theorem s174_21L0 : PrimeHeightJob (wheelSubrow r625 625 664) b174 s174_21 :=
  wheelSquare_price _ _ _ 664 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 664 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_21L1 : PrimeHeightJob (wheelSubrow r625 664 668) b174 s174_21 :=
  wheelSquare_price _ _ _ 668 (2*(LegendreP2.Interval.expPoint 32 (664*(1/2-r625.tau*s174_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 664 668 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_21L2 : PrimeHeightJob (wheelSubrow r625 668 685) b174 s174_21 :=
  wheelSquare_price _ _ _ 685 (2*(LegendreP2.Interval.expPoint 32 (668*(1/2-r625.tau*s174_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 668 685 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_21L3 : PrimeHeightJob (wheelSubrow r625 685 750) b174 s174_21 :=
  wheelSquare_price _ _ _ 750 (2*(LegendreP2.Interval.expPoint 32 (685*(1/2-r625.tau*s174_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 685 750 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_21L4 : PrimeHeightJob (wheelSubrow r625 750 906) b174 s174_21 :=
  wheelSquare_price _ _ _ 906 (2*(LegendreP2.Interval.expPoint 32 (750*(1/2-r625.tau*s174_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 750 906 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_21L5 : PrimeHeightJob (wheelSubrow r625 906 950) b174 s174_21 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (906*(1/2-r625.tau*s174_21.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 906 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_21Paid : PrimeHeightJob r625 b174 s174_21 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 685 950 b174 s174_21 (wheelSubrow_join r625 625 664 685 b174 s174_21 s174_21L0 (wheelSubrow_join r625 664 668 685 b174 s174_21 s174_21L1 s174_21L2)) (wheelSubrow_join r625 685 750 950 b174 s174_21 s174_21L3 (wheelSubrow_join r625 750 906 950 b174 s174_21 s174_21L4 s174_21L5)))
private theorem s174_22L0 : PrimeHeightJob (wheelSubrow r625 625 666) b174 s174_22 :=
  wheelSquare_price _ _ _ 666 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 666 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_22L1 : PrimeHeightJob (wheelSubrow r625 666 670) b174 s174_22 :=
  wheelSquare_price _ _ _ 670 (2*(LegendreP2.Interval.expPoint 32 (666*(1/2-r625.tau*s174_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 666 670 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_22L2 : PrimeHeightJob (wheelSubrow r625 670 687) b174 s174_22 :=
  wheelSquare_price _ _ _ 687 (2*(LegendreP2.Interval.expPoint 32 (670*(1/2-r625.tau*s174_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 670 687 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_22L3 : PrimeHeightJob (wheelSubrow r625 687 753) b174 s174_22 :=
  wheelSquare_price _ _ _ 753 (2*(LegendreP2.Interval.expPoint 32 (687*(1/2-r625.tau*s174_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 687 753 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_22L4 : PrimeHeightJob (wheelSubrow r625 753 910) b174 s174_22 :=
  wheelSquare_price _ _ _ 910 (2*(LegendreP2.Interval.expPoint 32 (753*(1/2-r625.tau*s174_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 753 910 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_22L5 : PrimeHeightJob (wheelSubrow r625 910 950) b174 s174_22 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (910*(1/2-r625.tau*s174_22.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 910 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_22Paid : PrimeHeightJob r625 b174 s174_22 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 687 950 b174 s174_22 (wheelSubrow_join r625 625 666 687 b174 s174_22 s174_22L0 (wheelSubrow_join r625 666 670 687 b174 s174_22 s174_22L1 s174_22L2)) (wheelSubrow_join r625 687 753 950 b174 s174_22 s174_22L3 (wheelSubrow_join r625 753 910 950 b174 s174_22 s174_22L4 s174_22L5)))
private theorem s174_23L0 : PrimeHeightJob (wheelSubrow r625 625 668) b174 s174_23 :=
  wheelSquare_price _ _ _ 668 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 668 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_23L1 : PrimeHeightJob (wheelSubrow r625 668 673) b174 s174_23 :=
  wheelSquare_price _ _ _ 673 (2*(LegendreP2.Interval.expPoint 32 (668*(1/2-r625.tau*s174_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 668 673 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_23L2 : PrimeHeightJob (wheelSubrow r625 673 694) b174 s174_23 :=
  wheelSquare_price _ _ _ 694 (2*(LegendreP2.Interval.expPoint 32 (673*(1/2-r625.tau*s174_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 673 694 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_23L3 : PrimeHeightJob (wheelSubrow r625 694 772) b174 s174_23 :=
  wheelSquare_price _ _ _ 772 (2*(LegendreP2.Interval.expPoint 32 (694*(1/2-r625.tau*s174_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 694 772 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_23L4 : PrimeHeightJob (wheelSubrow r625 772 933) b174 s174_23 :=
  wheelSquare_price _ _ _ 933 (2*(LegendreP2.Interval.expPoint 32 (772*(1/2-r625.tau*s174_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 772 933 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_23L5 : PrimeHeightJob (wheelSubrow r625 933 950) b174 s174_23 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (933*(1/2-r625.tau*s174_23.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 933 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_23Paid : PrimeHeightJob r625 b174 s174_23 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 694 950 b174 s174_23 (wheelSubrow_join r625 625 668 694 b174 s174_23 s174_23L0 (wheelSubrow_join r625 668 673 694 b174 s174_23 s174_23L1 s174_23L2)) (wheelSubrow_join r625 694 772 950 b174 s174_23 s174_23L3 (wheelSubrow_join r625 772 933 950 b174 s174_23 s174_23L4 s174_23L5)))
private theorem s174_24L0 : PrimeHeightJob (wheelSubrow r625 625 670) b174 s174_24 :=
  wheelSquare_price _ _ _ 670 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 670 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_24L1 : PrimeHeightJob (wheelSubrow r625 670 675) b174 s174_24 :=
  wheelSquare_price _ _ _ 675 (2*(LegendreP2.Interval.expPoint 32 (670*(1/2-r625.tau*s174_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 670 675 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_24L2 : PrimeHeightJob (wheelSubrow r625 675 696) b174 s174_24 :=
  wheelSquare_price _ _ _ 696 (2*(LegendreP2.Interval.expPoint 32 (675*(1/2-r625.tau*s174_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 675 696 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_24L3 : PrimeHeightJob (wheelSubrow r625 696 774) b174 s174_24 :=
  wheelSquare_price _ _ _ 774 (2*(LegendreP2.Interval.expPoint 32 (696*(1/2-r625.tau*s174_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 696 774 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_24L4 : PrimeHeightJob (wheelSubrow r625 774 935) b174 s174_24 :=
  wheelSquare_price _ _ _ 935 (2*(LegendreP2.Interval.expPoint 32 (774*(1/2-r625.tau*s174_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 774 935 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_24L5 : PrimeHeightJob (wheelSubrow r625 935 950) b174 s174_24 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (935*(1/2-r625.tau*s174_24.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 935 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_24Paid : PrimeHeightJob r625 b174 s174_24 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 696 950 b174 s174_24 (wheelSubrow_join r625 625 670 696 b174 s174_24 s174_24L0 (wheelSubrow_join r625 670 675 696 b174 s174_24 s174_24L1 s174_24L2)) (wheelSubrow_join r625 696 774 950 b174 s174_24 s174_24L3 (wheelSubrow_join r625 774 935 950 b174 s174_24 s174_24L4 s174_24L5)))
private theorem s174_25L0 : PrimeHeightJob (wheelSubrow r625 625 671) b174 s174_25 :=
  wheelSquare_price _ _ _ 671 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 671 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_25L1 : PrimeHeightJob (wheelSubrow r625 671 673) b174 s174_25 :=
  wheelSquare_price _ _ _ 673 (2*(LegendreP2.Interval.expPoint 32 (671*(1/2-r625.tau*s174_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 671 673 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_25L2 : PrimeHeightJob (wheelSubrow r625 673 681) b174 s174_25 :=
  wheelSquare_price _ _ _ 681 (2*(LegendreP2.Interval.expPoint 32 (673*(1/2-r625.tau*s174_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 673 681 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_25L3 : PrimeHeightJob (wheelSubrow r625 681 714) b174 s174_25 :=
  wheelSquare_price _ _ _ 714 (2*(LegendreP2.Interval.expPoint 32 (681*(1/2-r625.tau*s174_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 681 714 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_25L4 : PrimeHeightJob (wheelSubrow r625 714 825) b174 s174_25 :=
  wheelSquare_price _ _ _ 825 (2*(LegendreP2.Interval.expPoint 32 (714*(1/2-r625.tau*s174_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 714 825 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_25L5 : PrimeHeightJob (wheelSubrow r625 825 950) b174 s174_25 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (825*(1/2-r625.tau*s174_25.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 825 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_25Paid : PrimeHeightJob r625 b174 s174_25 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 681 950 b174 s174_25 (wheelSubrow_join r625 625 671 681 b174 s174_25 s174_25L0 (wheelSubrow_join r625 671 673 681 b174 s174_25 s174_25L1 s174_25L2)) (wheelSubrow_join r625 681 714 950 b174 s174_25 s174_25L3 (wheelSubrow_join r625 714 825 950 b174 s174_25 s174_25L4 s174_25L5)))
private theorem s174_26L0 : PrimeHeightJob (wheelSubrow r625 625 672) b174 s174_26 :=
  wheelSquare_price _ _ _ 672 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 672 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_26L1 : PrimeHeightJob (wheelSubrow r625 672 674) b174 s174_26 :=
  wheelSquare_price _ _ _ 674 (2*(LegendreP2.Interval.expPoint 32 (672*(1/2-r625.tau*s174_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 672 674 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_26L2 : PrimeHeightJob (wheelSubrow r625 674 679) b174 s174_26 :=
  wheelSquare_price _ _ _ 679 (2*(LegendreP2.Interval.expPoint 32 (674*(1/2-r625.tau*s174_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 674 679 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_26L3 : PrimeHeightJob (wheelSubrow r625 679 700) b174 s174_26 :=
  wheelSquare_price _ _ _ 700 (2*(LegendreP2.Interval.expPoint 32 (679*(1/2-r625.tau*s174_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 679 700 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_26L4 : PrimeHeightJob (wheelSubrow r625 700 778) b174 s174_26 :=
  wheelSquare_price _ _ _ 778 (2*(LegendreP2.Interval.expPoint 32 (700*(1/2-r625.tau*s174_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 700 778 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_26L5 : PrimeHeightJob (wheelSubrow r625 778 939) b174 s174_26 :=
  wheelSquare_price _ _ _ 939 (2*(LegendreP2.Interval.expPoint 32 (778*(1/2-r625.tau*s174_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 778 939 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_26L6 : PrimeHeightJob (wheelSubrow r625 939 950) b174 s174_26 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (939*(1/2-r625.tau*s174_26.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 939 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_26Paid : PrimeHeightJob r625 b174 s174_26 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 679 950 b174 s174_26 (wheelSubrow_join r625 625 672 679 b174 s174_26 s174_26L0 (wheelSubrow_join r625 672 674 679 b174 s174_26 s174_26L1 s174_26L2)) (wheelSubrow_join r625 679 778 950 b174 s174_26 (wheelSubrow_join r625 679 700 778 b174 s174_26 s174_26L3 s174_26L4) (wheelSubrow_join r625 778 939 950 b174 s174_26 s174_26L5 s174_26L6)))
private theorem s174_27L0 : PrimeHeightJob (wheelSubrow r625 625 674) b174 s174_27 :=
  wheelSquare_price _ _ _ 674 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 674 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_27L1 : PrimeHeightJob (wheelSubrow r625 674 675) b174 s174_27 :=
  wheelSquare_price _ _ _ 675 (2*(LegendreP2.Interval.expPoint 32 (674*(1/2-r625.tau*s174_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 674 675 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_27L2 : PrimeHeightJob (wheelSubrow r625 675 677) b174 s174_27 :=
  wheelSquare_price _ _ _ 677 (2*(LegendreP2.Interval.expPoint 32 (675*(1/2-r625.tau*s174_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 675 677 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_27L3 : PrimeHeightJob (wheelSubrow r625 677 685) b174 s174_27 :=
  wheelSquare_price _ _ _ 685 (2*(LegendreP2.Interval.expPoint 32 (677*(1/2-r625.tau*s174_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 677 685 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_27L4 : PrimeHeightJob (wheelSubrow r625 685 718) b174 s174_27 :=
  wheelSquare_price _ _ _ 718 (2*(LegendreP2.Interval.expPoint 32 (685*(1/2-r625.tau*s174_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 685 718 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_27L5 : PrimeHeightJob (wheelSubrow r625 718 829) b174 s174_27 :=
  wheelSquare_price _ _ _ 829 (2*(LegendreP2.Interval.expPoint 32 (718*(1/2-r625.tau*s174_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 718 829 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_27L6 : PrimeHeightJob (wheelSubrow r625 829 950) b174 s174_27 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (829*(1/2-r625.tau*s174_27.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 829 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_27Paid : PrimeHeightJob r625 b174 s174_27 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 677 950 b174 s174_27 (wheelSubrow_join r625 625 674 677 b174 s174_27 s174_27L0 (wheelSubrow_join r625 674 675 677 b174 s174_27 s174_27L1 s174_27L2)) (wheelSubrow_join r625 677 718 950 b174 s174_27 (wheelSubrow_join r625 677 685 718 b174 s174_27 s174_27L3 s174_27L4) (wheelSubrow_join r625 718 829 950 b174 s174_27 s174_27L5 s174_27L6)))
private theorem s174_28L0 : PrimeHeightJob (wheelSubrow r625 625 676) b174 s174_28 :=
  wheelSquare_price _ _ _ 676 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 676 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_28L1 : PrimeHeightJob (wheelSubrow r625 676 677) b174 s174_28 :=
  wheelSquare_price _ _ _ 677 (2*(LegendreP2.Interval.expPoint 32 (676*(1/2-r625.tau*s174_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 676 677 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_28L2 : PrimeHeightJob (wheelSubrow r625 677 679) b174 s174_28 :=
  wheelSquare_price _ _ _ 679 (2*(LegendreP2.Interval.expPoint 32 (677*(1/2-r625.tau*s174_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 677 679 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_28L3 : PrimeHeightJob (wheelSubrow r625 679 687) b174 s174_28 :=
  wheelSquare_price _ _ _ 687 (2*(LegendreP2.Interval.expPoint 32 (679*(1/2-r625.tau*s174_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 679 687 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_28L4 : PrimeHeightJob (wheelSubrow r625 687 720) b174 s174_28 :=
  wheelSquare_price _ _ _ 720 (2*(LegendreP2.Interval.expPoint 32 (687*(1/2-r625.tau*s174_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 687 720 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_28L5 : PrimeHeightJob (wheelSubrow r625 720 831) b174 s174_28 :=
  wheelSquare_price _ _ _ 831 (2*(LegendreP2.Interval.expPoint 32 (720*(1/2-r625.tau*s174_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 720 831 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_28L6 : PrimeHeightJob (wheelSubrow r625 831 950) b174 s174_28 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (831*(1/2-r625.tau*s174_28.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 831 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_28Paid : PrimeHeightJob r625 b174 s174_28 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 679 950 b174 s174_28 (wheelSubrow_join r625 625 676 679 b174 s174_28 s174_28L0 (wheelSubrow_join r625 676 677 679 b174 s174_28 s174_28L1 s174_28L2)) (wheelSubrow_join r625 679 720 950 b174 s174_28 (wheelSubrow_join r625 679 687 720 b174 s174_28 s174_28L3 s174_28L4) (wheelSubrow_join r625 720 831 950 b174 s174_28 s174_28L5 s174_28L6)))
private theorem s174_29L0 : PrimeHeightJob (wheelSubrow r625 625 677) b174 s174_29 :=
  wheelSquare_price _ _ _ 677 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 677 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_29L1 : PrimeHeightJob (wheelSubrow r625 677 679) b174 s174_29 :=
  wheelSquare_price _ _ _ 679 (2*(LegendreP2.Interval.expPoint 32 (677*(1/2-r625.tau*s174_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 677 679 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_29L2 : PrimeHeightJob (wheelSubrow r625 679 681) b174 s174_29 :=
  wheelSquare_price _ _ _ 681 (2*(LegendreP2.Interval.expPoint 32 (679*(1/2-r625.tau*s174_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 679 681 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_29L3 : PrimeHeightJob (wheelSubrow r625 681 690) b174 s174_29 :=
  wheelSquare_price _ _ _ 690 (2*(LegendreP2.Interval.expPoint 32 (681*(1/2-r625.tau*s174_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 681 690 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_29L4 : PrimeHeightJob (wheelSubrow r625 690 726) b174 s174_29 :=
  wheelSquare_price _ _ _ 726 (2*(LegendreP2.Interval.expPoint 32 (690*(1/2-r625.tau*s174_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 690 726 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_29L5 : PrimeHeightJob (wheelSubrow r625 726 844) b174 s174_29 :=
  wheelSquare_price _ _ _ 844 (2*(LegendreP2.Interval.expPoint 32 (726*(1/2-r625.tau*s174_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 726 844 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_29L6 : PrimeHeightJob (wheelSubrow r625 844 950) b174 s174_29 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (844*(1/2-r625.tau*s174_29.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 844 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_29Paid : PrimeHeightJob r625 b174 s174_29 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 681 950 b174 s174_29 (wheelSubrow_join r625 625 677 681 b174 s174_29 s174_29L0 (wheelSubrow_join r625 677 679 681 b174 s174_29 s174_29L1 s174_29L2)) (wheelSubrow_join r625 681 726 950 b174 s174_29 (wheelSubrow_join r625 681 690 726 b174 s174_29 s174_29L3 s174_29L4) (wheelSubrow_join r625 726 844 950 b174 s174_29 s174_29L5 s174_29L6)))
private theorem s174_30L0 : PrimeHeightJob (wheelSubrow r625 625 679) b174 s174_30 :=
  wheelSquare_price _ _ _ 679 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 679 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_30L1 : PrimeHeightJob (wheelSubrow r625 679 681) b174 s174_30 :=
  wheelSquare_price _ _ _ 681 (2*(LegendreP2.Interval.expPoint 32 (679*(1/2-r625.tau*s174_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 679 681 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_30L2 : PrimeHeightJob (wheelSubrow r625 681 684) b174 s174_30 :=
  wheelSquare_price _ _ _ 684 (2*(LegendreP2.Interval.expPoint 32 (681*(1/2-r625.tau*s174_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 681 684 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_30L3 : PrimeHeightJob (wheelSubrow r625 684 696) b174 s174_30 :=
  wheelSquare_price _ _ _ 696 (2*(LegendreP2.Interval.expPoint 32 (684*(1/2-r625.tau*s174_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 684 696 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_30L4 : PrimeHeightJob (wheelSubrow r625 696 744) b174 s174_30 :=
  wheelSquare_price _ _ _ 744 (2*(LegendreP2.Interval.expPoint 32 (696*(1/2-r625.tau*s174_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 696 744 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_30L5 : PrimeHeightJob (wheelSubrow r625 744 884) b174 s174_30 :=
  wheelSquare_price _ _ _ 884 (2*(LegendreP2.Interval.expPoint 32 (744*(1/2-r625.tau*s174_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 744 884 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_30L6 : PrimeHeightJob (wheelSubrow r625 884 950) b174 s174_30 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (884*(1/2-r625.tau*s174_30.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 884 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_30Paid : PrimeHeightJob r625 b174 s174_30 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 684 950 b174 s174_30 (wheelSubrow_join r625 625 679 684 b174 s174_30 s174_30L0 (wheelSubrow_join r625 679 681 684 b174 s174_30 s174_30L1 s174_30L2)) (wheelSubrow_join r625 684 744 950 b174 s174_30 (wheelSubrow_join r625 684 696 744 b174 s174_30 s174_30L3 s174_30L4) (wheelSubrow_join r625 744 884 950 b174 s174_30 s174_30L5 s174_30L6)))
private theorem s174_31L0 : PrimeHeightJob (wheelSubrow r625 625 681) b174 s174_31 :=
  wheelSquare_price _ _ _ 681 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s174_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 681 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_31L1 : PrimeHeightJob (wheelSubrow r625 681 683) b174 s174_31 :=
  wheelSquare_price _ _ _ 683 (2*(LegendreP2.Interval.expPoint 32 (681*(1/2-r625.tau*s174_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 681 683 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)
private theorem s174_31L2 : PrimeHeightJob (wheelSubrow r625 683 686) b174 s174_31 :=
  wheelSquare_price _ _ _ 686 (2*(LegendreP2.Interval.expPoint 32 (683*(1/2-r625.tau*s174_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 683 686 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_31L3 : PrimeHeightJob (wheelSubrow r625 686 698) b174 s174_31 :=
  wheelSquare_price _ _ _ 698 (2*(LegendreP2.Interval.expPoint 32 (686*(1/2-r625.tau*s174_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 686 698 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_31L4 : PrimeHeightJob (wheelSubrow r625 698 746) b174 s174_31 :=
  wheelSquare_price _ _ _ 746 (2*(LegendreP2.Interval.expPoint 32 (698*(1/2-r625.tau*s174_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 698 746 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_31L5 : PrimeHeightJob (wheelSubrow r625 746 886) b174 s174_31 :=
  wheelSquare_price _ _ _ 886 (2*(LegendreP2.Interval.expPoint 32 (746*(1/2-r625.tau*s174_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 746 886 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)
private theorem s174_31L6 : PrimeHeightJob (wheelSubrow r625 886 950) b174 s174_31 :=
  wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (886*(1/2-r625.tau*s174_31.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 886 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)
private theorem s174_31Paid : PrimeHeightJob r625 b174 s174_31 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 686 950 b174 s174_31 (wheelSubrow_join r625 625 681 686 b174 s174_31 s174_31L0 (wheelSubrow_join r625 681 683 686 b174 s174_31 s174_31L1 s174_31L2)) (wheelSubrow_join r625 686 746 950 b174 s174_31 (wheelSubrow_join r625 686 698 746 b174 s174_31 s174_31L3 s174_31L4) (wheelSubrow_join r625 746 886 950 b174 s174_31 s174_31L5 s174_31L6)))
theorem complete174 : (∀ e∈b174.block.steps, PrimeHeightJob r625 b174 e) ∧ OscillationJob r625 b174 := by
  constructor
  · intro e he
    change e∈[s174_0,s174_1,s174_2,s174_3,s174_4,s174_5,s174_6,s174_7,s174_8,s174_9,s174_10,s174_11,s174_12,s174_13,s174_14,s174_15,s174_16,s174_17,s174_18,s174_19,s174_20,s174_21,s174_22,s174_23,s174_24,s174_25,s174_26,s174_27,s174_28,s174_29,s174_30,s174_31] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s174_0Paid
    · exact s174_1Paid
    · exact s174_2Paid
    · exact s174_3Paid
    · exact s174_4Paid
    · exact s174_5Paid
    · exact s174_6Paid
    · exact s174_7Paid
    · exact s174_8Paid
    · exact s174_9Paid
    · exact s174_10Paid
    · exact s174_11Paid
    · exact s174_12Paid
    · exact s174_13Paid
    · exact s174_14Paid
    · exact s174_15Paid
    · exact s174_16Paid
    · exact s174_17Paid
    · exact s174_18Paid
    · exact s174_19Paid
    · exact s174_20Paid
    · exact s174_21Paid
    · exact s174_22Paid
    · exact s174_23Paid
    · exact s174_24Paid
    · exact s174_25Paid
    · exact s174_26Paid
    · exact s174_27Paid
    · exact s174_28Paid
    · exact s174_29Paid
    · exact s174_30Paid
    · exact s174_31Paid
  · intro n hn hc
    exact pointwiseOsc r625 n b174.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
#print axioms complete174
end Odd625
end
end K1Next
