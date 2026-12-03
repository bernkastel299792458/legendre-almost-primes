import LegendreP2.Final.K1Rows
import LegendreP2.Proofs.H28.WheelSubrow
import LegendreP2.Proofs.H28.WheelBase468
import LegendreP2.Proofs.H28.WheelPeriod210_00
import LegendreP2.Proofs.H28.WheelPeriod30030_01
import TailPlan565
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

abbrev r565 := G27.s5Row 6
theorem degree565 : r565.DegreeOK := (rowsGeometry k1RowsChecked r565 (by decide +kernel)).2
def s565_179_0 := job565_179.block.steps[0]'(by decide +kernel)
theorem s565_179_0Paid : PrimeHeightJob r565 job565_179 s565_179_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_179_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_179_1 := job565_179.block.steps[1]'(by decide +kernel)
theorem s565_179_1Paid : PrimeHeightJob r565 job565_179 s565_179_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_179_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_179_2 := job565_179.block.steps[2]'(by decide +kernel)
theorem s565_179_2Paid : PrimeHeightJob r565 job565_179 s565_179_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_179_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_179_3 := job565_179.block.steps[3]'(by decide +kernel)
theorem s565_179_3Paid : PrimeHeightJob r565 job565_179 s565_179_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_179_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_179_4 := job565_179.block.steps[4]'(by decide +kernel)
theorem s565_179_4Paid : PrimeHeightJob r565 job565_179 s565_179_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_179_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_179_5 := job565_179.block.steps[5]'(by decide +kernel)
theorem s565_179_5Paid : PrimeHeightJob r565 job565_179 s565_179_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_179_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_180_0 := job565_180.block.steps[0]'(by decide +kernel)
theorem s565_180_0Paid : PrimeHeightJob r565 job565_180 s565_180_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_180_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_180_1 := job565_180.block.steps[1]'(by decide +kernel)
theorem s565_180_1Paid : PrimeHeightJob r565 job565_180 s565_180_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_180_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_180_2 := job565_180.block.steps[2]'(by decide +kernel)
theorem s565_180_2Paid : PrimeHeightJob r565 job565_180 s565_180_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_180_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_180_3 := job565_180.block.steps[3]'(by decide +kernel)
theorem s565_180_3Paid : PrimeHeightJob r565 job565_180 s565_180_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_180_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_180_4 := job565_180.block.steps[4]'(by decide +kernel)
theorem s565_180_4Paid : PrimeHeightJob r565 job565_180 s565_180_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_180_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_180_5 := job565_180.block.steps[5]'(by decide +kernel)
theorem s565_180_5Paid : PrimeHeightJob r565 job565_180 s565_180_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_180_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_181_0 := job565_181.block.steps[0]'(by decide +kernel)
theorem s565_181_0Paid : PrimeHeightJob r565 job565_181 s565_181_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_181_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_181_1 := job565_181.block.steps[1]'(by decide +kernel)
theorem s565_181_1Paid : PrimeHeightJob r565 job565_181 s565_181_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_181_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_181_2 := job565_181.block.steps[2]'(by decide +kernel)
theorem s565_181_2Paid : PrimeHeightJob r565 job565_181 s565_181_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_181_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_181_3 := job565_181.block.steps[3]'(by decide +kernel)
theorem s565_181_3Paid : PrimeHeightJob r565 job565_181 s565_181_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_181_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_181_4 := job565_181.block.steps[4]'(by decide +kernel)
theorem s565_181_4Paid : PrimeHeightJob r565 job565_181 s565_181_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_181_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_181_5 := job565_181.block.steps[5]'(by decide +kernel)
theorem s565_181_5Paid : PrimeHeightJob r565 job565_181 s565_181_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_181_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_181_6 := job565_181.block.steps[6]'(by decide +kernel)
theorem s565_181_6Paid : PrimeHeightJob r565 job565_181 s565_181_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_181_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_182_0 := job565_182.block.steps[0]'(by decide +kernel)
theorem s565_182_0Paid : PrimeHeightJob r565 job565_182 s565_182_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_182_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_182_1 := job565_182.block.steps[1]'(by decide +kernel)
theorem s565_182_1Paid : PrimeHeightJob r565 job565_182 s565_182_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_182_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_182_2 := job565_182.block.steps[2]'(by decide +kernel)
theorem s565_182_2Paid : PrimeHeightJob r565 job565_182 s565_182_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_182_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_182_3 := job565_182.block.steps[3]'(by decide +kernel)
theorem s565_182_3Paid : PrimeHeightJob r565 job565_182 s565_182_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_182_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_182_4 := job565_182.block.steps[4]'(by decide +kernel)
theorem s565_182_4Paid : PrimeHeightJob r565 job565_182 s565_182_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_182_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_182_5 := job565_182.block.steps[5]'(by decide +kernel)
theorem s565_182_5Paid : PrimeHeightJob r565 job565_182 s565_182_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_182_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_183_0 := job565_183.block.steps[0]'(by decide +kernel)
theorem s565_183_0Paid : PrimeHeightJob r565 job565_183 s565_183_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_183_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_183_1 := job565_183.block.steps[1]'(by decide +kernel)
theorem s565_183_1Paid : PrimeHeightJob r565 job565_183 s565_183_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_183_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1872.rates (by decide +kernel))
def s565_183_2 := job565_183.block.steps[2]'(by decide +kernel)
theorem s565_183_2Paid : PrimeHeightJob r565 job565_183 s565_183_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_183_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_183_3 := job565_183.block.steps[3]'(by decide +kernel)
theorem s565_183_3Paid : PrimeHeightJob r565 job565_183 s565_183_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_183_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_183_4 := job565_183.block.steps[4]'(by decide +kernel)
theorem s565_183_4Paid : PrimeHeightJob r565 job565_183 s565_183_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_183_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_183_5 := job565_183.block.steps[5]'(by decide +kernel)
theorem s565_183_5Paid : PrimeHeightJob r565 job565_183 s565_183_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_183_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_184_0 := job565_184.block.steps[0]'(by decide +kernel)
theorem s565_184_0Paid : PrimeHeightJob r565 job565_184 s565_184_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_184_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_184_1 := job565_184.block.steps[1]'(by decide +kernel)
theorem s565_184_1Paid : PrimeHeightJob r565 job565_184 s565_184_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_184_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_184_2 := job565_184.block.steps[2]'(by decide +kernel)
theorem s565_184_2Paid : PrimeHeightJob r565 job565_184 s565_184_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_184_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_184_3 := job565_184.block.steps[3]'(by decide +kernel)
theorem s565_184_3Paid : PrimeHeightJob r565 job565_184 s565_184_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_184_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_184_4 := job565_184.block.steps[4]'(by decide +kernel)
theorem s565_184_4Paid : PrimeHeightJob r565 job565_184 s565_184_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_184_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_184_5 := job565_184.block.steps[5]'(by decide +kernel)
theorem s565_184_5Paid : PrimeHeightJob r565 job565_184 s565_184_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_184_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_184_6 := job565_184.block.steps[6]'(by decide +kernel)
theorem s565_184_6Paid : PrimeHeightJob r565 job565_184 s565_184_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_184_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_185_0 := job565_185.block.steps[0]'(by decide +kernel)
theorem s565_185_0Paid : PrimeHeightJob r565 job565_185 s565_185_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_185_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_185_1 := job565_185.block.steps[1]'(by decide +kernel)
theorem s565_185_1Paid : PrimeHeightJob r565 job565_185 s565_185_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_185_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_185_2 := job565_185.block.steps[2]'(by decide +kernel)
theorem s565_185_2Paid : PrimeHeightJob r565 job565_185 s565_185_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_185_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_185_3 := job565_185.block.steps[3]'(by decide +kernel)
theorem s565_185_3Paid : PrimeHeightJob r565 job565_185 s565_185_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_185_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_185_4 := job565_185.block.steps[4]'(by decide +kernel)
theorem s565_185_4Paid : PrimeHeightJob r565 job565_185 s565_185_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_185_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_185_5 := job565_185.block.steps[5]'(by decide +kernel)
theorem s565_185_5Paid : PrimeHeightJob r565 job565_185 s565_185_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_185_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_186_0 := job565_186.block.steps[0]'(by decide +kernel)
theorem s565_186_0Paid : PrimeHeightJob r565 job565_186 s565_186_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_186_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_186_1 := job565_186.block.steps[1]'(by decide +kernel)
theorem s565_186_1Paid : PrimeHeightJob r565 job565_186 s565_186_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_186_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))
def s565_186_2 := job565_186.block.steps[2]'(by decide +kernel)
theorem s565_186_2Paid : PrimeHeightJob r565 job565_186 s565_186_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_186_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_186_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_186_3 := job565_186.block.steps[3]'(by decide +kernel)
theorem s565_186_3Paid : PrimeHeightJob r565 job565_186 s565_186_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_186_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_186_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_186_4 := job565_186.block.steps[4]'(by decide +kernel)
theorem s565_186_4Paid : PrimeHeightJob r565 job565_186 s565_186_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSubrow_join r565 565 580 595 _ _ (wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_186_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s565_186_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_186_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_186_5 := job565_186.block.steps[5]'(by decide +kernel)
theorem s565_186_5Paid : PrimeHeightJob r565 job565_186 s565_186_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSubrow_join r565 565 580 595 _ _ (wheelSquare_price _ _ _ 580 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_186_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 580 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (580*(1/2-r565.tau*s565_186_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 580 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_186_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_187_0 := job565_187.block.steps[0]'(by decide +kernel)
theorem s565_187_0Paid : PrimeHeightJob r565 job565_187 s565_187_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_187_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_187_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_187_1 := job565_187.block.steps[1]'(by decide +kernel)
theorem s565_187_1Paid : PrimeHeightJob r565 job565_187 s565_187_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_187_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_187_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_187_2 := job565_187.block.steps[2]'(by decide +kernel)
theorem s565_187_2Paid : PrimeHeightJob r565 job565_187 s565_187_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_187_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_187_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_187_3 := job565_187.block.steps[3]'(by decide +kernel)
theorem s565_187_3Paid : PrimeHeightJob r565 job565_187 s565_187_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_187_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_187_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)))
def s565_187_4 := job565_187.block.steps[4]'(by decide +kernel)
theorem s565_187_4Paid : PrimeHeightJob r565 job565_187 s565_187_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r565 595 610 625 _ _ (wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s565_187_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s565_187_5 := job565_187.block.steps[5]'(by decide +kernel)
theorem s565_187_5Paid : PrimeHeightJob r565 job565_187 s565_187_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_187_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r565 595 610 625 _ _ (wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_187_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s565_187_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s565_187_6 := job565_187.block.steps[6]'(by decide +kernel)
theorem s565_187_6Paid : PrimeHeightJob r565 job565_187 s565_187_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSubrow_join r565 565 595 625 _ _ (wheelSquare_price _ _ _ 595 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_187_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 595 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSubrow_join r565 595 610 625 _ _ (wheelSquare_price _ _ _ 610 (2*(LegendreP2.Interval.expPoint 32 (595*(1/2-r565.tau*s565_187_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 595 610 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel)) (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (610*(1/2-r565.tau*s565_187_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 610 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 WheelSquare30030B1664.rates (by decide +kernel))))
def s565_188_0 := job565_188.block.steps[0]'(by decide +kernel)
theorem s565_188_0Paid : PrimeHeightJob r565 job565_188 s565_188_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_188_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_188_1 := job565_188.block.steps[1]'(by decide +kernel)
theorem s565_188_1Paid : PrimeHeightJob r565 job565_188 s565_188_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_188_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_188_2 := job565_188.block.steps[2]'(by decide +kernel)
theorem s565_188_2Paid : PrimeHeightJob r565 job565_188 s565_188_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_188_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_188_3 := job565_188.block.steps[3]'(by decide +kernel)
theorem s565_188_3Paid : PrimeHeightJob r565 job565_188 s565_188_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_188_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_188_4 := job565_188.block.steps[4]'(by decide +kernel)
theorem s565_188_4Paid : PrimeHeightJob r565 job565_188 s565_188_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_188_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_188_5 := job565_188.block.steps[5]'(by decide +kernel)
theorem s565_188_5Paid : PrimeHeightJob r565 job565_188 s565_188_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_188_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_189_0 := job565_189.block.steps[0]'(by decide +kernel)
theorem s565_189_0Paid : PrimeHeightJob r565 job565_189 s565_189_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_189_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_189_1 := job565_189.block.steps[1]'(by decide +kernel)
theorem s565_189_1Paid : PrimeHeightJob r565 job565_189 s565_189_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_189_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_189_2 := job565_189.block.steps[2]'(by decide +kernel)
theorem s565_189_2Paid : PrimeHeightJob r565 job565_189 s565_189_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_189_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_189_3 := job565_189.block.steps[3]'(by decide +kernel)
theorem s565_189_3Paid : PrimeHeightJob r565 job565_189 s565_189_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_189_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_189_4 := job565_189.block.steps[4]'(by decide +kernel)
theorem s565_189_4Paid : PrimeHeightJob r565 job565_189 s565_189_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_189_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_189_5 := job565_189.block.steps[5]'(by decide +kernel)
theorem s565_189_5Paid : PrimeHeightJob r565 job565_189 s565_189_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_189_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_190_0 := job565_190.block.steps[0]'(by decide +kernel)
theorem s565_190_0Paid : PrimeHeightJob r565 job565_190 s565_190_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_190_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_190_1 := job565_190.block.steps[1]'(by decide +kernel)
theorem s565_190_1Paid : PrimeHeightJob r565 job565_190 s565_190_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_190_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_190_2 := job565_190.block.steps[2]'(by decide +kernel)
theorem s565_190_2Paid : PrimeHeightJob r565 job565_190 s565_190_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_190_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_190_3 := job565_190.block.steps[3]'(by decide +kernel)
theorem s565_190_3Paid : PrimeHeightJob r565 job565_190 s565_190_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_190_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_190_4 := job565_190.block.steps[4]'(by decide +kernel)
theorem s565_190_4Paid : PrimeHeightJob r565 job565_190 s565_190_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_190_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_190_5 := job565_190.block.steps[5]'(by decide +kernel)
theorem s565_190_5Paid : PrimeHeightJob r565 job565_190 s565_190_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_190_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_190_6 := job565_190.block.steps[6]'(by decide +kernel)
theorem s565_190_6Paid : PrimeHeightJob r565 job565_190 s565_190_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_190_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_191_0 := job565_191.block.steps[0]'(by decide +kernel)
theorem s565_191_0Paid : PrimeHeightJob r565 job565_191 s565_191_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_191_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_191_1 := job565_191.block.steps[1]'(by decide +kernel)
theorem s565_191_1Paid : PrimeHeightJob r565 job565_191 s565_191_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_191_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_191_2 := job565_191.block.steps[2]'(by decide +kernel)
theorem s565_191_2Paid : PrimeHeightJob r565 job565_191 s565_191_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_191_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_191_3 := job565_191.block.steps[3]'(by decide +kernel)
theorem s565_191_3Paid : PrimeHeightJob r565 job565_191 s565_191_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_191_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_191_4 := job565_191.block.steps[4]'(by decide +kernel)
theorem s565_191_4Paid : PrimeHeightJob r565 job565_191 s565_191_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_191_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_191_5 := job565_191.block.steps[5]'(by decide +kernel)
theorem s565_191_5Paid : PrimeHeightJob r565 job565_191 s565_191_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_191_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_192_0 := job565_192.block.steps[0]'(by decide +kernel)
theorem s565_192_0Paid : PrimeHeightJob r565 job565_192 s565_192_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_192_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_192_1 := job565_192.block.steps[1]'(by decide +kernel)
theorem s565_192_1Paid : PrimeHeightJob r565 job565_192 s565_192_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_192_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_192_2 := job565_192.block.steps[2]'(by decide +kernel)
theorem s565_192_2Paid : PrimeHeightJob r565 job565_192 s565_192_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_192_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_192_3 := job565_192.block.steps[3]'(by decide +kernel)
theorem s565_192_3Paid : PrimeHeightJob r565 job565_192 s565_192_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_192_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_192_4 := job565_192.block.steps[4]'(by decide +kernel)
theorem s565_192_4Paid : PrimeHeightJob r565 job565_192 s565_192_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_192_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_192_5 := job565_192.block.steps[5]'(by decide +kernel)
theorem s565_192_5Paid : PrimeHeightJob r565 job565_192 s565_192_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_192_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_193_0 := job565_193.block.steps[0]'(by decide +kernel)
theorem s565_193_0Paid : PrimeHeightJob r565 job565_193 s565_193_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_193_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_193_1 := job565_193.block.steps[1]'(by decide +kernel)
theorem s565_193_1Paid : PrimeHeightJob r565 job565_193 s565_193_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_193_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B95.rates (by decide +kernel))
def s565_193_2 := job565_193.block.steps[2]'(by decide +kernel)
theorem s565_193_2Paid : PrimeHeightJob r565 job565_193 s565_193_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_193_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel))
def s565_193_3 := job565_193.block.steps[3]'(by decide +kernel)
theorem s565_193_3Paid : PrimeHeightJob r565 job565_193 s565_193_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_193_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B84.rates (by decide +kernel))
def s565_193_4 := job565_193.block.steps[4]'(by decide +kernel)
theorem s565_193_4Paid : PrimeHeightJob r565 job565_193 s565_193_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_193_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_193_5 := job565_193.block.steps[5]'(by decide +kernel)
theorem s565_193_5Paid : PrimeHeightJob r565 job565_193 s565_193_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_193_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_194_0 := job565_194.block.steps[0]'(by decide +kernel)
theorem s565_194_0Paid : PrimeHeightJob r565 job565_194 s565_194_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_194_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_194_1 := job565_194.block.steps[1]'(by decide +kernel)
theorem s565_194_1Paid : PrimeHeightJob r565 job565_194 s565_194_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_194_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_194_2 := job565_194.block.steps[2]'(by decide +kernel)
theorem s565_194_2Paid : PrimeHeightJob r565 job565_194 s565_194_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_194_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_194_3 := job565_194.block.steps[3]'(by decide +kernel)
theorem s565_194_3Paid : PrimeHeightJob r565 job565_194 s565_194_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_194_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_194_4 := job565_194.block.steps[4]'(by decide +kernel)
theorem s565_194_4Paid : PrimeHeightJob r565 job565_194 s565_194_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_194_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_194_5 := job565_194.block.steps[5]'(by decide +kernel)
theorem s565_194_5Paid : PrimeHeightJob r565 job565_194 s565_194_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_194_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_195_0 := job565_195.block.steps[0]'(by decide +kernel)
theorem s565_195_0Paid : PrimeHeightJob r565 job565_195 s565_195_0 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_0.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_195_1 := job565_195.block.steps[1]'(by decide +kernel)
theorem s565_195_1Paid : PrimeHeightJob r565 job565_195 s565_195_1 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_1.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix210 WheelSquare210B74.rates (by decide +kernel))
def s565_195_2 := job565_195.block.steps[2]'(by decide +kernel)
theorem s565_195_2Paid : PrimeHeightJob r565 job565_195 s565_195_2 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_2.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_3 := job565_195.block.steps[3]'(by decide +kernel)
theorem s565_195_3Paid : PrimeHeightJob r565 job565_195 s565_195_3 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_3.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_4 := job565_195.block.steps[4]'(by decide +kernel)
theorem s565_195_4Paid : PrimeHeightJob r565 job565_195 s565_195_4 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_4.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_5 := job565_195.block.steps[5]'(by decide +kernel)
theorem s565_195_5Paid : PrimeHeightJob r565 job565_195 s565_195_5 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_5.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_6 := job565_195.block.steps[6]'(by decide +kernel)
theorem s565_195_6Paid : PrimeHeightJob r565 job565_195 s565_195_6 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_6.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_7 := job565_195.block.steps[7]'(by decide +kernel)
theorem s565_195_7Paid : PrimeHeightJob r565 job565_195 s565_195_7 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_7.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_8 := job565_195.block.steps[8]'(by decide +kernel)
theorem s565_195_8Paid : PrimeHeightJob r565 job565_195 s565_195_8 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_8.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_9 := job565_195.block.steps[9]'(by decide +kernel)
theorem s565_195_9Paid : PrimeHeightJob r565 job565_195 s565_195_9 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_9.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_10 := job565_195.block.steps[10]'(by decide +kernel)
theorem s565_195_10Paid : PrimeHeightJob r565 job565_195 s565_195_10 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_10.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def s565_195_11 := job565_195.block.steps[11]'(by decide +kernel)
theorem s565_195_11Paid : PrimeHeightJob r565 job565_195 s565_195_11 :=
  wheelSubrow_original r565 625 _ _ rfl (wheelSquare_price _ _ _ 625 (2*(LegendreP2.Interval.expPoint 32 (565*(1/2-r565.tau*s565_195_11.hi))).lo) _ _ _ _ _ _ _ _ _ rfl (by decide +kernel) (wheelSubrow_degree r565 565 625 (by decide +kernel) degree565 (by decide +kernel)) wheelPrefix30030 wheel468Rates30030 (by decide +kernel))
def complete565 : List ℕ := [179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195]
def prices565 : List (ℕ × ℕ) := [(179, 0), (179, 1), (179, 2), (179, 3), (179, 4), (179, 5), (180, 0), (180, 1), (180, 2), (180, 3), (180, 4), (180, 5), (181, 0), (181, 1), (181, 2), (181, 3), (181, 4), (181, 5), (181, 6), (182, 0), (182, 1), (182, 2), (182, 3), (182, 4), (182, 5), (183, 0), (183, 1), (183, 2), (183, 3), (183, 4), (183, 5), (184, 0), (184, 1), (184, 2), (184, 3), (184, 4), (184, 5), (184, 6), (185, 0), (185, 1), (185, 2), (185, 3), (185, 4), (185, 5), (186, 0), (186, 1), (186, 2), (186, 3), (186, 4), (186, 5), (187, 0), (187, 1), (187, 2), (187, 3), (187, 4), (187, 5), (187, 6), (188, 0), (188, 1), (188, 2), (188, 3), (188, 4), (188, 5), (189, 0), (189, 1), (189, 2), (189, 3), (189, 4), (189, 5), (190, 0), (190, 1), (190, 2), (190, 3), (190, 4), (190, 5), (190, 6), (191, 0), (191, 1), (191, 2), (191, 3), (191, 4), (191, 5), (192, 0), (192, 1), (192, 2), (192, 3), (192, 4), (192, 5), (193, 0), (193, 1), (193, 2), (193, 3), (193, 4), (193, 5), (194, 0), (194, 1), (194, 2), (194, 3), (194, 4), (194, 5), (195, 0), (195, 1), (195, 2), (195, 3), (195, 4), (195, 5), (195, 6), (195, 7), (195, 8), (195, 9), (195, 10), (195, 11)]
theorem block565_179 : (∀ e∈job565_179.block.steps, PrimeHeightJob r565 job565_179 e) ∧ OscillationJob r565 job565_179 := by
  constructor
  · intro e h
    change e ∈ [s565_179_0, s565_179_1, s565_179_2, s565_179_3, s565_179_4, s565_179_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_179_0Paid
    · exact s565_179_1Paid
    · exact s565_179_2Paid
    · exact s565_179_3Paid
    · exact s565_179_4Paid
    · exact s565_179_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_179.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_180 : (∀ e∈job565_180.block.steps, PrimeHeightJob r565 job565_180 e) ∧ OscillationJob r565 job565_180 := by
  constructor
  · intro e h
    change e ∈ [s565_180_0, s565_180_1, s565_180_2, s565_180_3, s565_180_4, s565_180_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_180_0Paid
    · exact s565_180_1Paid
    · exact s565_180_2Paid
    · exact s565_180_3Paid
    · exact s565_180_4Paid
    · exact s565_180_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_180.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_181 : (∀ e∈job565_181.block.steps, PrimeHeightJob r565 job565_181 e) ∧ OscillationJob r565 job565_181 := by
  constructor
  · intro e h
    change e ∈ [s565_181_0, s565_181_1, s565_181_2, s565_181_3, s565_181_4, s565_181_5, s565_181_6] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_181_0Paid
    · exact s565_181_1Paid
    · exact s565_181_2Paid
    · exact s565_181_3Paid
    · exact s565_181_4Paid
    · exact s565_181_5Paid
    · exact s565_181_6Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_181.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_182 : (∀ e∈job565_182.block.steps, PrimeHeightJob r565 job565_182 e) ∧ OscillationJob r565 job565_182 := by
  constructor
  · intro e h
    change e ∈ [s565_182_0, s565_182_1, s565_182_2, s565_182_3, s565_182_4, s565_182_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_182_0Paid
    · exact s565_182_1Paid
    · exact s565_182_2Paid
    · exact s565_182_3Paid
    · exact s565_182_4Paid
    · exact s565_182_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_182.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_183 : (∀ e∈job565_183.block.steps, PrimeHeightJob r565 job565_183 e) ∧ OscillationJob r565 job565_183 := by
  constructor
  · intro e h
    change e ∈ [s565_183_0, s565_183_1, s565_183_2, s565_183_3, s565_183_4, s565_183_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_183_0Paid
    · exact s565_183_1Paid
    · exact s565_183_2Paid
    · exact s565_183_3Paid
    · exact s565_183_4Paid
    · exact s565_183_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_183.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_184 : (∀ e∈job565_184.block.steps, PrimeHeightJob r565 job565_184 e) ∧ OscillationJob r565 job565_184 := by
  constructor
  · intro e h
    change e ∈ [s565_184_0, s565_184_1, s565_184_2, s565_184_3, s565_184_4, s565_184_5, s565_184_6] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_184_0Paid
    · exact s565_184_1Paid
    · exact s565_184_2Paid
    · exact s565_184_3Paid
    · exact s565_184_4Paid
    · exact s565_184_5Paid
    · exact s565_184_6Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_184.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_185 : (∀ e∈job565_185.block.steps, PrimeHeightJob r565 job565_185 e) ∧ OscillationJob r565 job565_185 := by
  constructor
  · intro e h
    change e ∈ [s565_185_0, s565_185_1, s565_185_2, s565_185_3, s565_185_4, s565_185_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_185_0Paid
    · exact s565_185_1Paid
    · exact s565_185_2Paid
    · exact s565_185_3Paid
    · exact s565_185_4Paid
    · exact s565_185_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_185.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_186 : (∀ e∈job565_186.block.steps, PrimeHeightJob r565 job565_186 e) ∧ OscillationJob r565 job565_186 := by
  constructor
  · intro e h
    change e ∈ [s565_186_0, s565_186_1, s565_186_2, s565_186_3, s565_186_4, s565_186_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_186_0Paid
    · exact s565_186_1Paid
    · exact s565_186_2Paid
    · exact s565_186_3Paid
    · exact s565_186_4Paid
    · exact s565_186_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_186.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_187 : (∀ e∈job565_187.block.steps, PrimeHeightJob r565 job565_187 e) ∧ OscillationJob r565 job565_187 := by
  constructor
  · intro e h
    change e ∈ [s565_187_0, s565_187_1, s565_187_2, s565_187_3, s565_187_4, s565_187_5, s565_187_6] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_187_0Paid
    · exact s565_187_1Paid
    · exact s565_187_2Paid
    · exact s565_187_3Paid
    · exact s565_187_4Paid
    · exact s565_187_5Paid
    · exact s565_187_6Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_187.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_188 : (∀ e∈job565_188.block.steps, PrimeHeightJob r565 job565_188 e) ∧ OscillationJob r565 job565_188 := by
  constructor
  · intro e h
    change e ∈ [s565_188_0, s565_188_1, s565_188_2, s565_188_3, s565_188_4, s565_188_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_188_0Paid
    · exact s565_188_1Paid
    · exact s565_188_2Paid
    · exact s565_188_3Paid
    · exact s565_188_4Paid
    · exact s565_188_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_188.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_189 : (∀ e∈job565_189.block.steps, PrimeHeightJob r565 job565_189 e) ∧ OscillationJob r565 job565_189 := by
  constructor
  · intro e h
    change e ∈ [s565_189_0, s565_189_1, s565_189_2, s565_189_3, s565_189_4, s565_189_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_189_0Paid
    · exact s565_189_1Paid
    · exact s565_189_2Paid
    · exact s565_189_3Paid
    · exact s565_189_4Paid
    · exact s565_189_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_189.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_190 : (∀ e∈job565_190.block.steps, PrimeHeightJob r565 job565_190 e) ∧ OscillationJob r565 job565_190 := by
  constructor
  · intro e h
    change e ∈ [s565_190_0, s565_190_1, s565_190_2, s565_190_3, s565_190_4, s565_190_5, s565_190_6] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_190_0Paid
    · exact s565_190_1Paid
    · exact s565_190_2Paid
    · exact s565_190_3Paid
    · exact s565_190_4Paid
    · exact s565_190_5Paid
    · exact s565_190_6Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_190.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_191 : (∀ e∈job565_191.block.steps, PrimeHeightJob r565 job565_191 e) ∧ OscillationJob r565 job565_191 := by
  constructor
  · intro e h
    change e ∈ [s565_191_0, s565_191_1, s565_191_2, s565_191_3, s565_191_4, s565_191_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_191_0Paid
    · exact s565_191_1Paid
    · exact s565_191_2Paid
    · exact s565_191_3Paid
    · exact s565_191_4Paid
    · exact s565_191_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_191.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_192 : (∀ e∈job565_192.block.steps, PrimeHeightJob r565 job565_192 e) ∧ OscillationJob r565 job565_192 := by
  constructor
  · intro e h
    change e ∈ [s565_192_0, s565_192_1, s565_192_2, s565_192_3, s565_192_4, s565_192_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_192_0Paid
    · exact s565_192_1Paid
    · exact s565_192_2Paid
    · exact s565_192_3Paid
    · exact s565_192_4Paid
    · exact s565_192_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_192.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_193 : (∀ e∈job565_193.block.steps, PrimeHeightJob r565 job565_193 e) ∧ OscillationJob r565 job565_193 := by
  constructor
  · intro e h
    change e ∈ [s565_193_0, s565_193_1, s565_193_2, s565_193_3, s565_193_4, s565_193_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_193_0Paid
    · exact s565_193_1Paid
    · exact s565_193_2Paid
    · exact s565_193_3Paid
    · exact s565_193_4Paid
    · exact s565_193_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_193.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_194 : (∀ e∈job565_194.block.steps, PrimeHeightJob r565 job565_194 e) ∧ OscillationJob r565 job565_194 := by
  constructor
  · intro e h
    change e ∈ [s565_194_0, s565_194_1, s565_194_2, s565_194_3, s565_194_4, s565_194_5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_194_0Paid
    · exact s565_194_1Paid
    · exact s565_194_2Paid
    · exact s565_194_3Paid
    · exact s565_194_4Paid
    · exact s565_194_5Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_194.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem block565_195 : (∀ e∈job565_195.block.steps, PrimeHeightJob r565 job565_195 e) ∧ OscillationJob r565 job565_195 := by
  constructor
  · intro e h
    change e ∈ [s565_195_0, s565_195_1, s565_195_2, s565_195_3, s565_195_4, s565_195_5, s565_195_6, s565_195_7, s565_195_8, s565_195_9, s565_195_10, s565_195_11] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s565_195_0Paid
    · exact s565_195_1Paid
    · exact s565_195_2Paid
    · exact s565_195_3Paid
    · exact s565_195_4Paid
    · exact s565_195_5Paid
    · exact s565_195_6Paid
    · exact s565_195_7Paid
    · exact s565_195_8Paid
    · exact s565_195_9Paid
    · exact s565_195_10Paid
    · exact s565_195_11Paid
  · intro n hn hc
    exact pointwiseOsc r565 n job565_195.block (G21.band_geometry r565 n hn hc (by decide +kernel) degree565).2.2.le (by decide +kernel)
theorem frozen565 (j : ℕ) (h : j∈complete565) : ∃ b, plan565.jobs[j]?=some b ∧ (∀ e∈b.block.steps, PrimeHeightJob r565 b e) ∧ OscillationJob r565 b := by
  simp only [complete565,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨job565_179,rfl,block565_179⟩
  · exact ⟨job565_180,rfl,block565_180⟩
  · exact ⟨job565_181,rfl,block565_181⟩
  · exact ⟨job565_182,rfl,block565_182⟩
  · exact ⟨job565_183,rfl,block565_183⟩
  · exact ⟨job565_184,rfl,block565_184⟩
  · exact ⟨job565_185,rfl,block565_185⟩
  · exact ⟨job565_186,rfl,block565_186⟩
  · exact ⟨job565_187,rfl,block565_187⟩
  · exact ⟨job565_188,rfl,block565_188⟩
  · exact ⟨job565_189,rfl,block565_189⟩
  · exact ⟨job565_190,rfl,block565_190⟩
  · exact ⟨job565_191,rfl,block565_191⟩
  · exact ⟨job565_192,rfl,block565_192⟩
  · exact ⟨job565_193,rfl,block565_193⟩
  · exact ⟨job565_194,rfl,block565_194⟩
  · exact ⟨job565_195,rfl,block565_195⟩
theorem cell565 (j k : ℕ) (h : (j,k)∈prices565) : ∃ b e, plan565.jobs[j]?=some b ∧ b.block.steps[k]?=some e ∧ PrimeHeightJob r565 b e := by
  simp only [prices565,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨job565_179,s565_179_0,rfl,rfl,s565_179_0Paid⟩
  · exact ⟨job565_179,s565_179_1,rfl,rfl,s565_179_1Paid⟩
  · exact ⟨job565_179,s565_179_2,rfl,rfl,s565_179_2Paid⟩
  · exact ⟨job565_179,s565_179_3,rfl,rfl,s565_179_3Paid⟩
  · exact ⟨job565_179,s565_179_4,rfl,rfl,s565_179_4Paid⟩
  · exact ⟨job565_179,s565_179_5,rfl,rfl,s565_179_5Paid⟩
  · exact ⟨job565_180,s565_180_0,rfl,rfl,s565_180_0Paid⟩
  · exact ⟨job565_180,s565_180_1,rfl,rfl,s565_180_1Paid⟩
  · exact ⟨job565_180,s565_180_2,rfl,rfl,s565_180_2Paid⟩
  · exact ⟨job565_180,s565_180_3,rfl,rfl,s565_180_3Paid⟩
  · exact ⟨job565_180,s565_180_4,rfl,rfl,s565_180_4Paid⟩
  · exact ⟨job565_180,s565_180_5,rfl,rfl,s565_180_5Paid⟩
  · exact ⟨job565_181,s565_181_0,rfl,rfl,s565_181_0Paid⟩
  · exact ⟨job565_181,s565_181_1,rfl,rfl,s565_181_1Paid⟩
  · exact ⟨job565_181,s565_181_2,rfl,rfl,s565_181_2Paid⟩
  · exact ⟨job565_181,s565_181_3,rfl,rfl,s565_181_3Paid⟩
  · exact ⟨job565_181,s565_181_4,rfl,rfl,s565_181_4Paid⟩
  · exact ⟨job565_181,s565_181_5,rfl,rfl,s565_181_5Paid⟩
  · exact ⟨job565_181,s565_181_6,rfl,rfl,s565_181_6Paid⟩
  · exact ⟨job565_182,s565_182_0,rfl,rfl,s565_182_0Paid⟩
  · exact ⟨job565_182,s565_182_1,rfl,rfl,s565_182_1Paid⟩
  · exact ⟨job565_182,s565_182_2,rfl,rfl,s565_182_2Paid⟩
  · exact ⟨job565_182,s565_182_3,rfl,rfl,s565_182_3Paid⟩
  · exact ⟨job565_182,s565_182_4,rfl,rfl,s565_182_4Paid⟩
  · exact ⟨job565_182,s565_182_5,rfl,rfl,s565_182_5Paid⟩
  · exact ⟨job565_183,s565_183_0,rfl,rfl,s565_183_0Paid⟩
  · exact ⟨job565_183,s565_183_1,rfl,rfl,s565_183_1Paid⟩
  · exact ⟨job565_183,s565_183_2,rfl,rfl,s565_183_2Paid⟩
  · exact ⟨job565_183,s565_183_3,rfl,rfl,s565_183_3Paid⟩
  · exact ⟨job565_183,s565_183_4,rfl,rfl,s565_183_4Paid⟩
  · exact ⟨job565_183,s565_183_5,rfl,rfl,s565_183_5Paid⟩
  · exact ⟨job565_184,s565_184_0,rfl,rfl,s565_184_0Paid⟩
  · exact ⟨job565_184,s565_184_1,rfl,rfl,s565_184_1Paid⟩
  · exact ⟨job565_184,s565_184_2,rfl,rfl,s565_184_2Paid⟩
  · exact ⟨job565_184,s565_184_3,rfl,rfl,s565_184_3Paid⟩
  · exact ⟨job565_184,s565_184_4,rfl,rfl,s565_184_4Paid⟩
  · exact ⟨job565_184,s565_184_5,rfl,rfl,s565_184_5Paid⟩
  · exact ⟨job565_184,s565_184_6,rfl,rfl,s565_184_6Paid⟩
  · exact ⟨job565_185,s565_185_0,rfl,rfl,s565_185_0Paid⟩
  · exact ⟨job565_185,s565_185_1,rfl,rfl,s565_185_1Paid⟩
  · exact ⟨job565_185,s565_185_2,rfl,rfl,s565_185_2Paid⟩
  · exact ⟨job565_185,s565_185_3,rfl,rfl,s565_185_3Paid⟩
  · exact ⟨job565_185,s565_185_4,rfl,rfl,s565_185_4Paid⟩
  · exact ⟨job565_185,s565_185_5,rfl,rfl,s565_185_5Paid⟩
  · exact ⟨job565_186,s565_186_0,rfl,rfl,s565_186_0Paid⟩
  · exact ⟨job565_186,s565_186_1,rfl,rfl,s565_186_1Paid⟩
  · exact ⟨job565_186,s565_186_2,rfl,rfl,s565_186_2Paid⟩
  · exact ⟨job565_186,s565_186_3,rfl,rfl,s565_186_3Paid⟩
  · exact ⟨job565_186,s565_186_4,rfl,rfl,s565_186_4Paid⟩
  · exact ⟨job565_186,s565_186_5,rfl,rfl,s565_186_5Paid⟩
  · exact ⟨job565_187,s565_187_0,rfl,rfl,s565_187_0Paid⟩
  · exact ⟨job565_187,s565_187_1,rfl,rfl,s565_187_1Paid⟩
  · exact ⟨job565_187,s565_187_2,rfl,rfl,s565_187_2Paid⟩
  · exact ⟨job565_187,s565_187_3,rfl,rfl,s565_187_3Paid⟩
  · exact ⟨job565_187,s565_187_4,rfl,rfl,s565_187_4Paid⟩
  · exact ⟨job565_187,s565_187_5,rfl,rfl,s565_187_5Paid⟩
  · exact ⟨job565_187,s565_187_6,rfl,rfl,s565_187_6Paid⟩
  · exact ⟨job565_188,s565_188_0,rfl,rfl,s565_188_0Paid⟩
  · exact ⟨job565_188,s565_188_1,rfl,rfl,s565_188_1Paid⟩
  · exact ⟨job565_188,s565_188_2,rfl,rfl,s565_188_2Paid⟩
  · exact ⟨job565_188,s565_188_3,rfl,rfl,s565_188_3Paid⟩
  · exact ⟨job565_188,s565_188_4,rfl,rfl,s565_188_4Paid⟩
  · exact ⟨job565_188,s565_188_5,rfl,rfl,s565_188_5Paid⟩
  · exact ⟨job565_189,s565_189_0,rfl,rfl,s565_189_0Paid⟩
  · exact ⟨job565_189,s565_189_1,rfl,rfl,s565_189_1Paid⟩
  · exact ⟨job565_189,s565_189_2,rfl,rfl,s565_189_2Paid⟩
  · exact ⟨job565_189,s565_189_3,rfl,rfl,s565_189_3Paid⟩
  · exact ⟨job565_189,s565_189_4,rfl,rfl,s565_189_4Paid⟩
  · exact ⟨job565_189,s565_189_5,rfl,rfl,s565_189_5Paid⟩
  · exact ⟨job565_190,s565_190_0,rfl,rfl,s565_190_0Paid⟩
  · exact ⟨job565_190,s565_190_1,rfl,rfl,s565_190_1Paid⟩
  · exact ⟨job565_190,s565_190_2,rfl,rfl,s565_190_2Paid⟩
  · exact ⟨job565_190,s565_190_3,rfl,rfl,s565_190_3Paid⟩
  · exact ⟨job565_190,s565_190_4,rfl,rfl,s565_190_4Paid⟩
  · exact ⟨job565_190,s565_190_5,rfl,rfl,s565_190_5Paid⟩
  · exact ⟨job565_190,s565_190_6,rfl,rfl,s565_190_6Paid⟩
  · exact ⟨job565_191,s565_191_0,rfl,rfl,s565_191_0Paid⟩
  · exact ⟨job565_191,s565_191_1,rfl,rfl,s565_191_1Paid⟩
  · exact ⟨job565_191,s565_191_2,rfl,rfl,s565_191_2Paid⟩
  · exact ⟨job565_191,s565_191_3,rfl,rfl,s565_191_3Paid⟩
  · exact ⟨job565_191,s565_191_4,rfl,rfl,s565_191_4Paid⟩
  · exact ⟨job565_191,s565_191_5,rfl,rfl,s565_191_5Paid⟩
  · exact ⟨job565_192,s565_192_0,rfl,rfl,s565_192_0Paid⟩
  · exact ⟨job565_192,s565_192_1,rfl,rfl,s565_192_1Paid⟩
  · exact ⟨job565_192,s565_192_2,rfl,rfl,s565_192_2Paid⟩
  · exact ⟨job565_192,s565_192_3,rfl,rfl,s565_192_3Paid⟩
  · exact ⟨job565_192,s565_192_4,rfl,rfl,s565_192_4Paid⟩
  · exact ⟨job565_192,s565_192_5,rfl,rfl,s565_192_5Paid⟩
  · exact ⟨job565_193,s565_193_0,rfl,rfl,s565_193_0Paid⟩
  · exact ⟨job565_193,s565_193_1,rfl,rfl,s565_193_1Paid⟩
  · exact ⟨job565_193,s565_193_2,rfl,rfl,s565_193_2Paid⟩
  · exact ⟨job565_193,s565_193_3,rfl,rfl,s565_193_3Paid⟩
  · exact ⟨job565_193,s565_193_4,rfl,rfl,s565_193_4Paid⟩
  · exact ⟨job565_193,s565_193_5,rfl,rfl,s565_193_5Paid⟩
  · exact ⟨job565_194,s565_194_0,rfl,rfl,s565_194_0Paid⟩
  · exact ⟨job565_194,s565_194_1,rfl,rfl,s565_194_1Paid⟩
  · exact ⟨job565_194,s565_194_2,rfl,rfl,s565_194_2Paid⟩
  · exact ⟨job565_194,s565_194_3,rfl,rfl,s565_194_3Paid⟩
  · exact ⟨job565_194,s565_194_4,rfl,rfl,s565_194_4Paid⟩
  · exact ⟨job565_194,s565_194_5,rfl,rfl,s565_194_5Paid⟩
  · exact ⟨job565_195,s565_195_0,rfl,rfl,s565_195_0Paid⟩
  · exact ⟨job565_195,s565_195_1,rfl,rfl,s565_195_1Paid⟩
  · exact ⟨job565_195,s565_195_2,rfl,rfl,s565_195_2Paid⟩
  · exact ⟨job565_195,s565_195_3,rfl,rfl,s565_195_3Paid⟩
  · exact ⟨job565_195,s565_195_4,rfl,rfl,s565_195_4Paid⟩
  · exact ⟨job565_195,s565_195_5,rfl,rfl,s565_195_5Paid⟩
  · exact ⟨job565_195,s565_195_6,rfl,rfl,s565_195_6Paid⟩
  · exact ⟨job565_195,s565_195_7,rfl,rfl,s565_195_7Paid⟩
  · exact ⟨job565_195,s565_195_8,rfl,rfl,s565_195_8Paid⟩
  · exact ⟨job565_195,s565_195_9,rfl,rfl,s565_195_9Paid⟩
  · exact ⟨job565_195,s565_195_10,rfl,rfl,s565_195_10Paid⟩
  · exact ⟨job565_195,s565_195_11,rfl,rfl,s565_195_11Paid⟩
#print axioms frozen565
#print axioms cell565
end K1Tail
