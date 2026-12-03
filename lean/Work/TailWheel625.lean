import LegendreP2.Final.K1Rows
import LegendreP2.Proofs.H28.WheelSubrow
import LegendreP2.Proofs.H28.WheelBase468
import LegendreP2.Proofs.H28.WheelPeriod210_00
import LegendreP2.Proofs.H28.WheelPeriod30030_01
import TailPlan625
import LegendreP2.Proofs.H28.WheelSquare210B74
import LegendreP2.Proofs.H28.WheelSquare210B84
import LegendreP2.Proofs.H28.WheelSquare210B95
import LegendreP2.Proofs.H28.WheelSquare30030B1664
import LegendreP2.Proofs.H28.WheelSquare30030B1872
namespace K1Tail
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

abbrev r625 := G27.s5Row 7
theorem degree625 : r625.DegreeOK := (rowsGeometry k1RowsChecked r625 (by decide +kernel)).2
def s625_173_0 := job625_173.block.steps[0]'(by decide +kernel)
theorem s625_173_0Paid : PrimeHeightJob r625 job625_173 s625_173_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_173_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))))
def s625_173_1 := job625_173.block.steps[1]'(by decide +kernel)
theorem s625_173_1Paid : PrimeHeightJob r625 job625_173 s625_173_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_173_2 := job625_173.block.steps[2]'(by decide +kernel)
theorem s625_173_2Paid : PrimeHeightJob r625 job625_173 s625_173_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_173_3 := job625_173.block.steps[3]'(by decide +kernel)
theorem s625_173_3Paid : PrimeHeightJob r625 job625_173 s625_173_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_173_4 := job625_173.block.steps[4]'(by decide +kernel)
theorem s625_173_4Paid : PrimeHeightJob r625 job625_173 s625_173_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_173_5 := job625_173.block.steps[5]'(by decide +kernel)
theorem s625_173_5Paid : PrimeHeightJob r625 job625_173 s625_173_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSubrow_join r625 625 (5325/8:ℚ) (2825/4:ℚ) _ _ (wheelSquare_price _ _ _ (5325/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (5325/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5325/8:ℚ)*(1/2-r625.tau*s625_173_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5325/8:ℚ) (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_173_6 := job625_173.block.steps[6]'(by decide +kernel)
theorem s625_173_6Paid : PrimeHeightJob r625 job625_173 s625_173_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSubrow_join r625 625 (5325/8:ℚ) (2825/4:ℚ) _ _ (wheelSquare_price _ _ _ (5325/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (5325/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5325/8:ℚ)*(1/2-r625.tau*s625_173_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5325/8:ℚ) (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_173_7 := job625_173.block.steps[7]'(by decide +kernel)
theorem s625_173_7Paid : PrimeHeightJob r625 job625_173 s625_173_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSubrow_join r625 625 (5325/8:ℚ) (2825/4:ℚ) _ _ (wheelSquare_price _ _ _ (5325/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_173_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (5325/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5325/8:ℚ)*(1/2-r625.tau*s625_173_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5325/8:ℚ) (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_173_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_173_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_174_0 := job625_174.block.steps[0]'(by decide +kernel)
theorem s625_174_0Paid : PrimeHeightJob r625 job625_174 s625_174_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSubrow_join r625 625 (5325/8:ℚ) (2825/4:ℚ) _ _ (wheelSquare_price _ _ _ (5325/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (5325/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5325/8:ℚ)*(1/2-r625.tau*s625_174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5325/8:ℚ) (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_174_1 := job625_174.block.steps[1]'(by decide +kernel)
theorem s625_174_1Paid : PrimeHeightJob r625 job625_174 s625_174_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSubrow_join r625 625 (5325/8:ℚ) (2825/4:ℚ) _ _ (wheelSquare_price _ _ _ (5325/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (5325/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5325/8:ℚ)*(1/2-r625.tau*s625_174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5325/8:ℚ) (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_174_2 := job625_174.block.steps[2]'(by decide +kernel)
theorem s625_174_2Paid : PrimeHeightJob r625 job625_174 s625_174_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSubrow_join r625 625 (5325/8:ℚ) (2825/4:ℚ) _ _ (wheelSquare_price _ _ _ (5325/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (5325/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5325/8:ℚ)*(1/2-r625.tau*s625_174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5325/8:ℚ) (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_174_3 := job625_174.block.steps[3]'(by decide +kernel)
theorem s625_174_3Paid : PrimeHeightJob r625 job625_174 s625_174_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSubrow_join r625 625 (5325/8:ℚ) (2825/4:ℚ) _ _ (wheelSquare_price _ _ _ (5325/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (5325/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5325/8:ℚ)*(1/2-r625.tau*s625_174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5325/8:ℚ) (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_174_4 := job625_174.block.steps[4]'(by decide +kernel)
theorem s625_174_4Paid : PrimeHeightJob r625 job625_174 s625_174_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_174_5 := job625_174.block.steps[5]'(by decide +kernel)
theorem s625_174_5Paid : PrimeHeightJob r625 job625_174 s625_174_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel)))
def s625_174_6 := job625_174.block.steps[6]'(by decide +kernel)
theorem s625_174_6Paid : PrimeHeightJob r625 job625_174 s625_174_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_174_7 := job625_174.block.steps[7]'(by decide +kernel)
theorem s625_174_7Paid : PrimeHeightJob r625 job625_174 s625_174_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_174_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_0 := job625_175.block.steps[0]'(by decide +kernel)
theorem s625_175_0Paid : PrimeHeightJob r625 job625_175 s625_175_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_1 := job625_175.block.steps[1]'(by decide +kernel)
theorem s625_175_1Paid : PrimeHeightJob r625 job625_175 s625_175_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_2 := job625_175.block.steps[2]'(by decide +kernel)
theorem s625_175_2Paid : PrimeHeightJob r625 job625_175 s625_175_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (2825/4:ℚ) (5975/8:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (5975/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (5975/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5975/8:ℚ)*(1/2-r625.tau*s625_175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5975/8:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_3 := job625_175.block.steps[3]'(by decide +kernel)
theorem s625_175_3Paid : PrimeHeightJob r625 job625_175 s625_175_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (2825/4:ℚ) (5975/8:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (5975/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (5975/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5975/8:ℚ)*(1/2-r625.tau*s625_175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5975/8:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_4 := job625_175.block.steps[4]'(by decide +kernel)
theorem s625_175_4Paid : PrimeHeightJob r625 job625_175 s625_175_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (2825/4:ℚ) (5975/8:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (5975/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (5975/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((5975/8:ℚ)*(1/2-r625.tau*s625_175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (5975/8:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_5 := job625_175.block.steps[5]'(by decide +kernel)
theorem s625_175_5Paid : PrimeHeightJob r625 job625_175 s625_175_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSubrow_join r625 625 (2825/4:ℚ) (1575/2:ℚ) _ _ (wheelSquare_price _ _ _ (2825/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (2825/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((2825/4:ℚ)*(1/2-r625.tau*s625_175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (2825/4:ℚ) (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_6 := job625_175.block.steps[6]'(by decide +kernel)
theorem s625_175_6Paid : PrimeHeightJob r625 job625_175 s625_175_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_175_7 := job625_175.block.steps[7]'(by decide +kernel)
theorem s625_175_7Paid : PrimeHeightJob r625 job625_175 s625_175_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_175_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_176_0 := job625_176.block.steps[0]'(by decide +kernel)
theorem s625_176_0Paid : PrimeHeightJob r625 job625_176 s625_176_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_176_1 := job625_176.block.steps[1]'(by decide +kernel)
theorem s625_176_1Paid : PrimeHeightJob r625 job625_176 s625_176_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s625_176_2 := job625_176.block.steps[2]'(by decide +kernel)
theorem s625_176_2Paid : PrimeHeightJob r625 job625_176 s625_176_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_176_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_176_3 := job625_176.block.steps[3]'(by decide +kernel)
theorem s625_176_3Paid : PrimeHeightJob r625 job625_176 s625_176_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_176_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_176_4 := job625_176.block.steps[4]'(by decide +kernel)
theorem s625_176_4Paid : PrimeHeightJob r625 job625_176 s625_176_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSubrow_join r625 (1575/2:ℚ) (6625/8:ℚ) (3475/4:ℚ) _ _ (wheelSquare_price _ _ _ (6625/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (6625/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((6625/8:ℚ)*(1/2-r625.tau*s625_176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (6625/8:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_176_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_176_5 := job625_176.block.steps[5]'(by decide +kernel)
theorem s625_176_5Paid : PrimeHeightJob r625 job625_176 s625_176_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSubrow_join r625 (1575/2:ℚ) (6625/8:ℚ) (3475/4:ℚ) _ _ (wheelSquare_price _ _ _ (6625/8:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (6625/8:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((6625/8:ℚ)*(1/2-r625.tau*s625_176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (6625/8:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_176_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_176_6 := job625_176.block.steps[6]'(by decide +kernel)
theorem s625_176_6Paid : PrimeHeightJob r625 job625_176 s625_176_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_176_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_176_7 := job625_176.block.steps[7]'(by decide +kernel)
theorem s625_176_7Paid : PrimeHeightJob r625 job625_176 s625_176_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_176_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_177_0 := job625_177.block.steps[0]'(by decide +kernel)
theorem s625_177_0Paid : PrimeHeightJob r625 job625_177 s625_177_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_177_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_177_1 := job625_177.block.steps[1]'(by decide +kernel)
theorem s625_177_1Paid : PrimeHeightJob r625 job625_177 s625_177_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_177_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_177_2 := job625_177.block.steps[2]'(by decide +kernel)
theorem s625_177_2Paid : PrimeHeightJob r625 job625_177 s625_177_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_177_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s625_177_3 := job625_177.block.steps[3]'(by decide +kernel)
theorem s625_177_3Paid : PrimeHeightJob r625 job625_177 s625_177_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r625 (1575/2:ℚ) (3475/4:ℚ) 950 _ _ (wheelSquare_price _ _ _ (3475/4:ℚ) (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) (3475/4:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((3475/4:ℚ)*(1/2-r625.tau*s625_177_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (3475/4:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))))
def s625_177_4 := job625_177.block.steps[4]'(by decide +kernel)
theorem s625_177_4Paid : PrimeHeightJob r625 job625_177 s625_177_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_177_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_177_5 := job625_177.block.steps[5]'(by decide +kernel)
theorem s625_177_5Paid : PrimeHeightJob r625 job625_177 s625_177_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_177_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_177_6 := job625_177.block.steps[6]'(by decide +kernel)
theorem s625_177_6Paid : PrimeHeightJob r625 job625_177 s625_177_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s625_177_7 := job625_177.block.steps[7]'(by decide +kernel)
theorem s625_177_7Paid : PrimeHeightJob r625 job625_177 s625_177_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_177_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s625_178_0 := job625_178.block.steps[0]'(by decide +kernel)
theorem s625_178_0Paid : PrimeHeightJob r625 job625_178 s625_178_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_178_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_178_1 := job625_178.block.steps[1]'(by decide +kernel)
theorem s625_178_1Paid : PrimeHeightJob r625 job625_178 s625_178_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_178_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_178_2 := job625_178.block.steps[2]'(by decide +kernel)
theorem s625_178_2Paid : PrimeHeightJob r625 job625_178 s625_178_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_178_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_178_3 := job625_178.block.steps[3]'(by decide +kernel)
theorem s625_178_3Paid : PrimeHeightJob r625 job625_178 s625_178_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_178_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_178_4 := job625_178.block.steps[4]'(by decide +kernel)
theorem s625_178_4Paid : PrimeHeightJob r625 job625_178 s625_178_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_178_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_178_5 := job625_178.block.steps[5]'(by decide +kernel)
theorem s625_178_5Paid : PrimeHeightJob r625 job625_178 s625_178_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s625_178_6 := job625_178.block.steps[6]'(by decide +kernel)
theorem s625_178_6Paid : PrimeHeightJob r625 job625_178 s625_178_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s625_178_7 := job625_178.block.steps[7]'(by decide +kernel)
theorem s625_178_7Paid : PrimeHeightJob r625 job625_178 s625_178_7 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_178_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s625_179_0 := job625_179.block.steps[0]'(by decide +kernel)
theorem s625_179_0Paid : PrimeHeightJob r625 job625_179 s625_179_0 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_179_1 := job625_179.block.steps[1]'(by decide +kernel)
theorem s625_179_1Paid : PrimeHeightJob r625 job625_179 s625_179_1 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_179_2 := job625_179.block.steps[2]'(by decide +kernel)
theorem s625_179_2Paid : PrimeHeightJob r625 job625_179 s625_179_2 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_179_3 := job625_179.block.steps[3]'(by decide +kernel)
theorem s625_179_3Paid : PrimeHeightJob r625 job625_179 s625_179_3 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSubrow_join r625 625 (1575/2:ℚ) 950 _ _ (wheelSquare_price _ _ _ (1575/2:ℚ) (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 (1575/2:ℚ) (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel)) (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 ((1575/2:ℚ)*(1/2-r625.tau*s625_179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 (1575/2:ℚ) 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)))
def s625_179_4 := job625_179.block.steps[4]'(by decide +kernel)
theorem s625_179_4Paid : PrimeHeightJob r625 job625_179 s625_179_4 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s625_179_5 := job625_179.block.steps[5]'(by decide +kernel)
theorem s625_179_5Paid : PrimeHeightJob r625 job625_179 s625_179_5 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s625_179_6 := job625_179.block.steps[6]'(by decide +kernel)
theorem s625_179_6Paid : PrimeHeightJob r625 job625_179 s625_179_6 :=
  wheelSubrow_original r625 950 _ _ rfl (wheelSquare_price _ _ _ 950 (2*(LegendreP2.Interval.expPoint 32 (625*(1/2-r625.tau*s625_179_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r625 625 950 (by decide +kernel) degree625 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def complete625 : List ℕ := [173, 174, 175, 176, 177, 178, 179]
def prices625 : List (ℕ × ℕ) := [(173, 0), (173, 1), (173, 2), (173, 3), (173, 4), (173, 5), (173, 6), (173, 7), (174, 0), (174, 1), (174, 2), (174, 3), (174, 4), (174, 5), (174, 6), (174, 7), (175, 0), (175, 1), (175, 2), (175, 3), (175, 4), (175, 5), (175, 6), (175, 7), (176, 0), (176, 1), (176, 2), (176, 3), (176, 4), (176, 5), (176, 6), (176, 7), (177, 0), (177, 1), (177, 2), (177, 3), (177, 4), (177, 5), (177, 6), (177, 7), (178, 0), (178, 1), (178, 2), (178, 3), (178, 4), (178, 5), (178, 6), (178, 7), (179, 0), (179, 1), (179, 2), (179, 3), (179, 4), (179, 5), (179, 6)]
theorem block625_173 : (∀ e∈job625_173.block.steps, PrimeHeightJob r625 job625_173 e) ∧ OscillationJob r625 job625_173 := by
  constructor
  · intro e h
    change e ∈ [s625_173_0, s625_173_1, s625_173_2, s625_173_3, s625_173_4, s625_173_5, s625_173_6, s625_173_7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s625_173_0Paid
    · exact s625_173_1Paid
    · exact s625_173_2Paid
    · exact s625_173_3Paid
    · exact s625_173_4Paid
    · exact s625_173_5Paid
    · exact s625_173_6Paid
    · exact s625_173_7Paid
  · intro n hn hc
    exact pointwiseOsc r625 n job625_173.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
theorem block625_174 : (∀ e∈job625_174.block.steps, PrimeHeightJob r625 job625_174 e) ∧ OscillationJob r625 job625_174 := by
  constructor
  · intro e h
    change e ∈ [s625_174_0, s625_174_1, s625_174_2, s625_174_3, s625_174_4, s625_174_5, s625_174_6, s625_174_7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s625_174_0Paid
    · exact s625_174_1Paid
    · exact s625_174_2Paid
    · exact s625_174_3Paid
    · exact s625_174_4Paid
    · exact s625_174_5Paid
    · exact s625_174_6Paid
    · exact s625_174_7Paid
  · intro n hn hc
    exact pointwiseOsc r625 n job625_174.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
theorem block625_175 : (∀ e∈job625_175.block.steps, PrimeHeightJob r625 job625_175 e) ∧ OscillationJob r625 job625_175 := by
  constructor
  · intro e h
    change e ∈ [s625_175_0, s625_175_1, s625_175_2, s625_175_3, s625_175_4, s625_175_5, s625_175_6, s625_175_7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s625_175_0Paid
    · exact s625_175_1Paid
    · exact s625_175_2Paid
    · exact s625_175_3Paid
    · exact s625_175_4Paid
    · exact s625_175_5Paid
    · exact s625_175_6Paid
    · exact s625_175_7Paid
  · intro n hn hc
    exact pointwiseOsc r625 n job625_175.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
theorem block625_176 : (∀ e∈job625_176.block.steps, PrimeHeightJob r625 job625_176 e) ∧ OscillationJob r625 job625_176 := by
  constructor
  · intro e h
    change e ∈ [s625_176_0, s625_176_1, s625_176_2, s625_176_3, s625_176_4, s625_176_5, s625_176_6, s625_176_7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s625_176_0Paid
    · exact s625_176_1Paid
    · exact s625_176_2Paid
    · exact s625_176_3Paid
    · exact s625_176_4Paid
    · exact s625_176_5Paid
    · exact s625_176_6Paid
    · exact s625_176_7Paid
  · intro n hn hc
    exact pointwiseOsc r625 n job625_176.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
theorem block625_177 : (∀ e∈job625_177.block.steps, PrimeHeightJob r625 job625_177 e) ∧ OscillationJob r625 job625_177 := by
  constructor
  · intro e h
    change e ∈ [s625_177_0, s625_177_1, s625_177_2, s625_177_3, s625_177_4, s625_177_5, s625_177_6, s625_177_7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s625_177_0Paid
    · exact s625_177_1Paid
    · exact s625_177_2Paid
    · exact s625_177_3Paid
    · exact s625_177_4Paid
    · exact s625_177_5Paid
    · exact s625_177_6Paid
    · exact s625_177_7Paid
  · intro n hn hc
    exact pointwiseOsc r625 n job625_177.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
theorem block625_178 : (∀ e∈job625_178.block.steps, PrimeHeightJob r625 job625_178 e) ∧ OscillationJob r625 job625_178 := by
  constructor
  · intro e h
    change e ∈ [s625_178_0, s625_178_1, s625_178_2, s625_178_3, s625_178_4, s625_178_5, s625_178_6, s625_178_7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s625_178_0Paid
    · exact s625_178_1Paid
    · exact s625_178_2Paid
    · exact s625_178_3Paid
    · exact s625_178_4Paid
    · exact s625_178_5Paid
    · exact s625_178_6Paid
    · exact s625_178_7Paid
  · intro n hn hc
    exact pointwiseOsc r625 n job625_178.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
theorem block625_179 : (∀ e∈job625_179.block.steps, PrimeHeightJob r625 job625_179 e) ∧ OscillationJob r625 job625_179 := by
  constructor
  · intro e h
    change e ∈ [s625_179_0, s625_179_1, s625_179_2, s625_179_3, s625_179_4, s625_179_5, s625_179_6] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s625_179_0Paid
    · exact s625_179_1Paid
    · exact s625_179_2Paid
    · exact s625_179_3Paid
    · exact s625_179_4Paid
    · exact s625_179_5Paid
    · exact s625_179_6Paid
  · intro n hn hc
    exact pointwiseOsc r625 n job625_179.block (G21.band_geometry r625 n hn hc (by decide +kernel) degree625).2.2.le (by decide +kernel)
theorem frozen625 (j : ℕ) (h : j∈complete625) : ∃ b, plan625.jobs[j]?=some b ∧ (∀ e∈b.block.steps, PrimeHeightJob r625 b e) ∧ OscillationJob r625 b := by
  simp only [complete625,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨job625_173,rfl,block625_173⟩
  · exact ⟨job625_174,rfl,block625_174⟩
  · exact ⟨job625_175,rfl,block625_175⟩
  · exact ⟨job625_176,rfl,block625_176⟩
  · exact ⟨job625_177,rfl,block625_177⟩
  · exact ⟨job625_178,rfl,block625_178⟩
  · exact ⟨job625_179,rfl,block625_179⟩
theorem cell625 (j k : ℕ) (h : (j,k)∈prices625) : ∃ b e, plan625.jobs[j]?=some b ∧ b.block.steps[k]?=some e ∧ PrimeHeightJob r625 b e := by
  simp only [prices625,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨job625_173,s625_173_0,rfl,rfl,s625_173_0Paid⟩
  · exact ⟨job625_173,s625_173_1,rfl,rfl,s625_173_1Paid⟩
  · exact ⟨job625_173,s625_173_2,rfl,rfl,s625_173_2Paid⟩
  · exact ⟨job625_173,s625_173_3,rfl,rfl,s625_173_3Paid⟩
  · exact ⟨job625_173,s625_173_4,rfl,rfl,s625_173_4Paid⟩
  · exact ⟨job625_173,s625_173_5,rfl,rfl,s625_173_5Paid⟩
  · exact ⟨job625_173,s625_173_6,rfl,rfl,s625_173_6Paid⟩
  · exact ⟨job625_173,s625_173_7,rfl,rfl,s625_173_7Paid⟩
  · exact ⟨job625_174,s625_174_0,rfl,rfl,s625_174_0Paid⟩
  · exact ⟨job625_174,s625_174_1,rfl,rfl,s625_174_1Paid⟩
  · exact ⟨job625_174,s625_174_2,rfl,rfl,s625_174_2Paid⟩
  · exact ⟨job625_174,s625_174_3,rfl,rfl,s625_174_3Paid⟩
  · exact ⟨job625_174,s625_174_4,rfl,rfl,s625_174_4Paid⟩
  · exact ⟨job625_174,s625_174_5,rfl,rfl,s625_174_5Paid⟩
  · exact ⟨job625_174,s625_174_6,rfl,rfl,s625_174_6Paid⟩
  · exact ⟨job625_174,s625_174_7,rfl,rfl,s625_174_7Paid⟩
  · exact ⟨job625_175,s625_175_0,rfl,rfl,s625_175_0Paid⟩
  · exact ⟨job625_175,s625_175_1,rfl,rfl,s625_175_1Paid⟩
  · exact ⟨job625_175,s625_175_2,rfl,rfl,s625_175_2Paid⟩
  · exact ⟨job625_175,s625_175_3,rfl,rfl,s625_175_3Paid⟩
  · exact ⟨job625_175,s625_175_4,rfl,rfl,s625_175_4Paid⟩
  · exact ⟨job625_175,s625_175_5,rfl,rfl,s625_175_5Paid⟩
  · exact ⟨job625_175,s625_175_6,rfl,rfl,s625_175_6Paid⟩
  · exact ⟨job625_175,s625_175_7,rfl,rfl,s625_175_7Paid⟩
  · exact ⟨job625_176,s625_176_0,rfl,rfl,s625_176_0Paid⟩
  · exact ⟨job625_176,s625_176_1,rfl,rfl,s625_176_1Paid⟩
  · exact ⟨job625_176,s625_176_2,rfl,rfl,s625_176_2Paid⟩
  · exact ⟨job625_176,s625_176_3,rfl,rfl,s625_176_3Paid⟩
  · exact ⟨job625_176,s625_176_4,rfl,rfl,s625_176_4Paid⟩
  · exact ⟨job625_176,s625_176_5,rfl,rfl,s625_176_5Paid⟩
  · exact ⟨job625_176,s625_176_6,rfl,rfl,s625_176_6Paid⟩
  · exact ⟨job625_176,s625_176_7,rfl,rfl,s625_176_7Paid⟩
  · exact ⟨job625_177,s625_177_0,rfl,rfl,s625_177_0Paid⟩
  · exact ⟨job625_177,s625_177_1,rfl,rfl,s625_177_1Paid⟩
  · exact ⟨job625_177,s625_177_2,rfl,rfl,s625_177_2Paid⟩
  · exact ⟨job625_177,s625_177_3,rfl,rfl,s625_177_3Paid⟩
  · exact ⟨job625_177,s625_177_4,rfl,rfl,s625_177_4Paid⟩
  · exact ⟨job625_177,s625_177_5,rfl,rfl,s625_177_5Paid⟩
  · exact ⟨job625_177,s625_177_6,rfl,rfl,s625_177_6Paid⟩
  · exact ⟨job625_177,s625_177_7,rfl,rfl,s625_177_7Paid⟩
  · exact ⟨job625_178,s625_178_0,rfl,rfl,s625_178_0Paid⟩
  · exact ⟨job625_178,s625_178_1,rfl,rfl,s625_178_1Paid⟩
  · exact ⟨job625_178,s625_178_2,rfl,rfl,s625_178_2Paid⟩
  · exact ⟨job625_178,s625_178_3,rfl,rfl,s625_178_3Paid⟩
  · exact ⟨job625_178,s625_178_4,rfl,rfl,s625_178_4Paid⟩
  · exact ⟨job625_178,s625_178_5,rfl,rfl,s625_178_5Paid⟩
  · exact ⟨job625_178,s625_178_6,rfl,rfl,s625_178_6Paid⟩
  · exact ⟨job625_178,s625_178_7,rfl,rfl,s625_178_7Paid⟩
  · exact ⟨job625_179,s625_179_0,rfl,rfl,s625_179_0Paid⟩
  · exact ⟨job625_179,s625_179_1,rfl,rfl,s625_179_1Paid⟩
  · exact ⟨job625_179,s625_179_2,rfl,rfl,s625_179_2Paid⟩
  · exact ⟨job625_179,s625_179_3,rfl,rfl,s625_179_3Paid⟩
  · exact ⟨job625_179,s625_179_4,rfl,rfl,s625_179_4Paid⟩
  · exact ⟨job625_179,s625_179_5,rfl,rfl,s625_179_5Paid⟩
  · exact ⟨job625_179,s625_179_6,rfl,rfl,s625_179_6Paid⟩
#print axioms frozen625
#print axioms cell625
end K1Tail
