import LocalRow16Curve1Over1At187To190
import MovingCore
import SmoothPrices.S8Mid187B02
import SmoothPrices.S8Mid187Quick12To15
section
namespace ClosedCusp.Mid187PureAt564
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨2400000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (57306682500000000000000047/150048000000000000000000000) (86252014500000000000000071/225072000000000000000000000) 1861548264645000000 4076207000000 3391064129000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[141]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt564
namespace ClosedCusp.Mid187PureAt568
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨2250000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (86252014500000000000000071/225072000000000000000000000) (173088010500000000000000143/450144000000000000000000000) 1861247140996000000 4034949000000 3379603665000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[142]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt568
namespace ClosedCusp.Mid187PureAt572
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨2110000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (173088010500000000000000143/450144000000000000000000000) (1206055500000000000000001/3126000000000000000000000) 1860944729658000000 3994246000000 3368220404000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[143]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt572
namespace ClosedCusp.Mid187Index120To143
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow16Curve1Over1At187To190
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 120 ≤ i) (hi : i < 144) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid187PureAt480.atIndex pe
  · exact Mid187PureAt484.atIndex pe
  · exact Mid187PureAt488.atIndex pe
  · exact Mid187PureAt492.atIndex pe
  · exact Mid187PureAt496.atIndex pe
  · exact Mid187PureAt500.atIndex pe
  · exact Mid187PureAt504.atIndex pe
  · exact Mid187PureAt508.atIndex pe
  · exact Mid187PureAt512.atIndex pe
  · exact Mid187PureAt516.atIndex pe
  · exact Mid187PureAt520.atIndex pe
  · exact Mid187PureAt524.atIndex pe
  · exact Mid187PureAt528.atIndex pe
  · exact Mid187PureAt532.atIndex pe
  · exact Mid187PureAt536.atIndex pe
  · exact Mid187PureAt540.atIndex pe
  · exact Mid187PureAt544.atIndex pe
  · exact Mid187PureAt548.atIndex pe
  · exact Mid187PureAt552.atIndex pe
  · exact Mid187PureAt556.atIndex pe
  · exact Mid187PureAt560.atIndex pe
  · exact Mid187PureAt564.atIndex pe
  · exact Mid187PureAt568.atIndex pe
  · exact Mid187PureAt572.atIndex pe
end ClosedCusp.Mid187Index120To143
namespace ClosedCusp.Mid187PureAt576
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1980000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (1206055500000000000000001/3126000000000000000000000) (34851194700000000000000029/90028800000000000000000000) 1860641003593000000 3954089000000 3356913568000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[144]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt576
namespace ClosedCusp.Mid187PureAt580
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1860000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (34851194700000000000000029/90028800000000000000000000) (87419977500000000000000073/225072000000000000000000000) 1860335973053000000 3914468000000 3345682391000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[145]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt580
namespace ClosedCusp.Mid187PureAt584
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1750000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (87419977500000000000000073/225072000000000000000000000) (58474645500000000000000049/150048000000000000000000000) 1860029623309000000 3875375000000 3334526115000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[146]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt584
namespace ClosedCusp.Mid187PureAt588
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1640000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (58474645500000000000000049/150048000000000000000000000) (44001979500000000000000037/112536000000000000000000000) 1859721945785000000 3836800000000 3323443994000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[147]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt588
namespace ClosedCusp.Mid187PureAt592
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1540000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (44001979500000000000000037/112536000000000000000000000) (176591899500000000000000149/450144000000000000000000000) 1859412938120000000 3798736000000 3312435290000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[148]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt592
namespace ClosedCusp.Mid187PureAt596
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1450000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (176591899500000000000000149/450144000000000000000000000) (1181172540000000000000001/3000960000000000000000000) 1859102579021000000 3761174000000 3301499277000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[149]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt596
namespace ClosedCusp.Mid187PureAt600
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1360000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (1181172540000000000000001/3000960000000000000000000) (177759862500000000000000151/450144000000000000000000000) 1858790865966000000 3724105000000 3290635237000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[150]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt600
namespace ClosedCusp.Mid187PureAt604
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1270000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (177759862500000000000000151/450144000000000000000000000) (22292980500000000000000019/56268000000000000000000000) 1858477796401000000 3687522000000 3279842462000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[151]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt604
#print axioms ClosedCusp.Mid187PureAt604.paid
end
section
namespace ClosedCusp.Mid187PureAt608
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1200000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (22292980500000000000000019/56268000000000000000000000) (19880869500000000000000017/50016000000000000000000000) 1858163348729000000 3651417000000 3269120253000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[152]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt608
namespace ClosedCusp.Mid187PureAt612
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1120000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (19880869500000000000000017/50016000000000000000000000) (89755903500000000000000077/225072000000000000000000000) 1857847526582000000 3615781000000 3258467920000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[153]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt612
namespace ClosedCusp.Mid187PureAt616
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨1050000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (89755903500000000000000077/225072000000000000000000000) (36019157700000000000000031/90028800000000000000000000) 1857530308152000000 3580607000000 3247884782000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[154]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt616
namespace ClosedCusp.Mid187PureAt620
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨992000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (36019157700000000000000031/90028800000000000000000000) (15056647500000000000000013/37512000000000000000000000) 1857211703343000000 3545889000000 3237370167000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[155]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt620
namespace ClosedCusp.Mid187PureAt624
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨932000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (15056647500000000000000013/37512000000000000000000000) (181263751500000000000000157/450144000000000000000000000) 1856891683779000000 3511617000000 3226923413000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[156]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt624
namespace ClosedCusp.Mid187PureAt628
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨874000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (181263751500000000000000157/450144000000000000000000000) (90923866500000000000000079/225072000000000000000000000) 1856570240064000000 3477786000000 3216543863000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[157]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt628
namespace ClosedCusp.Mid187PureAt632
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨821000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (90923866500000000000000079/225072000000000000000000000) (60810571500000000000000053/150048000000000000000000000) 1856247381972000000 3444388000000 3206230871000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[158]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt632
namespace ClosedCusp.Mid187PureAt636
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨771000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (60810571500000000000000053/150048000000000000000000000) (1143848100000000000000001/2813400000000000000000000) 1855923080762000000 3411417000000 3195983801000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[159]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt636
namespace ClosedCusp.Mid187PureAt640
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨723000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (1143848100000000000000001/2813400000000000000000000) (183599677500000000000000161/450144000000000000000000000) 1855597333228000000 3378864000000 3185802020000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[160]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt640
namespace ClosedCusp.Mid187PureAt644
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨679000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (183599677500000000000000161/450144000000000000000000000) (3410808500000000000000003/8336000000000000000000000) 1855270129674000000 3346725000000 3175684908000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[161]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt644
namespace ClosedCusp.Mid187PureAt648
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨637000000000,4,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (3410808500000000000000003/8336000000000000000000000) (184767640500000000000000163/450144000000000000000000000) 1854938292569000000 3314992000000 3165631850000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[162]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt648
namespace ClosedCusp.Mid187PureAt652
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨598000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (184767640500000000000000163/450144000000000000000000000) (46337905500000000000000041/112536000000000000000000000) 1854608147603000000 3283659000000 3155642240000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[163]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt652
#print axioms ClosedCusp.Mid187PureAt652.paid
end
section
namespace ClosedCusp.Mid187PureAt656
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨562000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (46337905500000000000000041/112536000000000000000000000) (12395706900000000000000011/30009600000000000000000000) 1854276517005000000 3252719000000 3145715479000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[164]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt656
namespace ClosedCusp.Mid187PureAt660
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨527000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (12395706900000000000000011/30009600000000000000000000) (93259792500000000000000083/225072000000000000000000000) 1853943384214000000 3222167000000 3135850976000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[165]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt660
namespace ClosedCusp.Mid187PureAt664
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨495000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (93259792500000000000000083/225072000000000000000000000) (187103566500000000000000167/450144000000000000000000000) 1853608752098000000 3191997000000 3126048147000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[166]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt664
namespace ClosedCusp.Mid187PureAt668
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨465000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (187103566500000000000000167/450144000000000000000000000) (7820314500000000000000007/18756000000000000000000000) 1853272610465000000 3162202000000 3116306415000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[167]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt668
namespace ClosedCusp.Mid187Index144To167
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow16Curve1Over1At187To190
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 144 ≤ i) (hi : i < 168) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid187PureAt576.atIndex pe
  · exact Mid187PureAt580.atIndex pe
  · exact Mid187PureAt584.atIndex pe
  · exact Mid187PureAt588.atIndex pe
  · exact Mid187PureAt592.atIndex pe
  · exact Mid187PureAt596.atIndex pe
  · exact Mid187PureAt600.atIndex pe
  · exact Mid187PureAt604.atIndex pe
  · exact Mid187PureAt608.atIndex pe
  · exact Mid187PureAt612.atIndex pe
  · exact Mid187PureAt616.atIndex pe
  · exact Mid187PureAt620.atIndex pe
  · exact Mid187PureAt624.atIndex pe
  · exact Mid187PureAt628.atIndex pe
  · exact Mid187PureAt632.atIndex pe
  · exact Mid187PureAt636.atIndex pe
  · exact Mid187PureAt640.atIndex pe
  · exact Mid187PureAt644.atIndex pe
  · exact Mid187PureAt648.atIndex pe
  · exact Mid187PureAt652.atIndex pe
  · exact Mid187PureAt656.atIndex pe
  · exact Mid187PureAt660.atIndex pe
  · exact Mid187PureAt664.atIndex pe
  · exact Mid187PureAt668.atIndex pe
end ClosedCusp.Mid187Index144To167
namespace ClosedCusp.Mid187PureAt672
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨436000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (7820314500000000000000007/18756000000000000000000000) (188271529500000000000000169/450144000000000000000000000) 1852934929375000000 3132776000000 3106625211000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[168]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt672
namespace ClosedCusp.Mid187PureAt676
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨409000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (188271529500000000000000169/450144000000000000000000000) (18885551100000000000000017/45014400000000000000000000) 1852595718023000000 3103715000000 3097003972000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[169]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt676
namespace ClosedCusp.Mid187PureAt680
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨384000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (18885551100000000000000017/45014400000000000000000000) (21048832500000000000000019/50016000000000000000000000) 1852254965938000000 3075012000000 3087442144000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[170]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt680
namespace ClosedCusp.Mid187PureAt684
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨361000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (21048832500000000000000019/50016000000000000000000000) (47505868500000000000000043/112536000000000000000000000) 1851912649363000000 3046662000000 3077939177000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[171]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt684
namespace ClosedCusp.Mid187PureAt688
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨339000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (47505868500000000000000043/112536000000000000000000000) (190607455500000000000000173/450144000000000000000000000) 1851568764156000000 3018659000000 3068494530000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[172]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt688
namespace ClosedCusp.Mid187PureAt692
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨318000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (190607455500000000000000173/450144000000000000000000000) (31865239500000000000000029/75024000000000000000000000) 1851223299512000000 2990998000000 3059107667000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[173]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt692
namespace ClosedCusp.Mid187PureAt696
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨298000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (31865239500000000000000029/75024000000000000000000000) (7671016740000000000000007/18005760000000000000000000) 1850876251161000000 2963674000000 3049778060000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[174]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt696
namespace ClosedCusp.Mid187PureAt700
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨280000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (7671016740000000000000007/18005760000000000000000000) (12022462500000000000000011/28134000000000000000000000) 1850527601488000000 2936682000000 3040505187000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[175]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt700
namespace ClosedCusp.Mid187PureAt704
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨263000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (12022462500000000000000011/28134000000000000000000000) (64314460500000000000000059/150048000000000000000000000) 1850177339387000000 2910017000000 3031288531000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[176]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt704
namespace ClosedCusp.Mid187PureAt708
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨247000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (64314460500000000000000059/150048000000000000000000000) (96763681500000000000000089/225072000000000000000000000) 1849825453647000000 2883674000000 3022127584000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[177]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt708
#print axioms ClosedCusp.Mid187PureAt708.paid
end
section
namespace ClosedCusp.Mid187PureAt712
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨232000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (96763681500000000000000089/225072000000000000000000000) (194111344500000000000000179/450144000000000000000000000) 1849471932953000000 2857647000000 3013021840000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[178]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt712
namespace ClosedCusp.Mid187PureAt716
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨217000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (194111344500000000000000179/450144000000000000000000000) (1081640700000000000000001/2500800000000000000000000) 1849116765886000000 2831933000000 3003970804000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[179]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt716
namespace ClosedCusp.Mid187PureAt720
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨204000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (1081640700000000000000001/2500800000000000000000000) (195279307500000000000000181/450144000000000000000000000) 1848759940918000000 2806527000000 2994973982000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[180]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt720
namespace ClosedCusp.Mid187PureAt724
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨191000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (195279307500000000000000181/450144000000000000000000000) (97931644500000000000000091/225072000000000000000000000) 1848401446416000000 2781423000000 2986030891000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[181]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt724
namespace ClosedCusp.Mid187PureAt728
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨180000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (97931644500000000000000091/225072000000000000000000000) (65482423500000000000000061/150048000000000000000000000) 1848041277384000000 2756618000000 2977141049000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[182]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt728
namespace ClosedCusp.Mid187PureAt732
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨169000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (65482423500000000000000061/150048000000000000000000000) (24628906500000000000000023/56268000000000000000000000) 1847679415248000000 2732108000000 2968303983000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[183]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt732
namespace ClosedCusp.Mid187PureAt736
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨158000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (24628906500000000000000023/56268000000000000000000000) (39523046700000000000000037/90028800000000000000000000) 1847315841265000000 2707886000000 2959519223000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[184]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt736
namespace ClosedCusp.Mid187PureAt740
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨149000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (39523046700000000000000037/90028800000000000000000000) (33033202500000000000000031/75024000000000000000000000) 1846950556898000000 2683951000000 2950786308000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[185]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt740
namespace ClosedCusp.Mid187PureAt744
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨139000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (33033202500000000000000031/75024000000000000000000000) (198783196500000000000000187/450144000000000000000000000) 1846583549998000000 2660296000000 2942104779000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[186]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt744
namespace ClosedCusp.Mid187PureAt748
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨131000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (198783196500000000000000187/450144000000000000000000000) (49841794500000000000000047/112536000000000000000000000) 1846214787834000000 2636919000000 2933474185000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[187]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt748
namespace ClosedCusp.Mid187PureAt752
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨123000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (49841794500000000000000047/112536000000000000000000000) (7405598500000000000000007/16672000000000000000000000) 1845844285239000000 2613815000000 2924894077000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[188]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt752
namespace ClosedCusp.Mid187PureAt756
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨115000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (7405598500000000000000007/16672000000000000000000000) (20053514100000000000000019/45014400000000000000000000) 1845472002352000000 2590980000000 2916364015000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[189]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt756
namespace ClosedCusp.Mid187PureAt760
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨108000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (20053514100000000000000019/45014400000000000000000000) (201119122500000000000000191/450144000000000000000000000) 1845097953886000000 2568410000000 2907883562000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[190]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt760
namespace ClosedCusp.Mid187PureAt764
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨102000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (201119122500000000000000191/450144000000000000000000000) (1050537000000000000000001/2344500000000000000000000) 1844722113382000000 2546101000000 2899452286000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[191]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt764
namespace ClosedCusp.Mid187Index168To191
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow16Curve1Over1At187To190
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 168 ≤ i) (hi : i < 192) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid187PureAt672.atIndex pe
  · exact Mid187PureAt676.atIndex pe
  · exact Mid187PureAt680.atIndex pe
  · exact Mid187PureAt684.atIndex pe
  · exact Mid187PureAt688.atIndex pe
  · exact Mid187PureAt692.atIndex pe
  · exact Mid187PureAt696.atIndex pe
  · exact Mid187PureAt700.atIndex pe
  · exact Mid187PureAt704.atIndex pe
  · exact Mid187PureAt708.atIndex pe
  · exact Mid187PureAt712.atIndex pe
  · exact Mid187PureAt716.atIndex pe
  · exact Mid187PureAt720.atIndex pe
  · exact Mid187PureAt724.atIndex pe
  · exact Mid187PureAt728.atIndex pe
  · exact Mid187PureAt732.atIndex pe
  · exact Mid187PureAt736.atIndex pe
  · exact Mid187PureAt740.atIndex pe
  · exact Mid187PureAt744.atIndex pe
  · exact Mid187PureAt748.atIndex pe
  · exact Mid187PureAt752.atIndex pe
  · exact Mid187PureAt756.atIndex pe
  · exact Mid187PureAt760.atIndex pe
  · exact Mid187PureAt764.atIndex pe
end ClosedCusp.Mid187Index168To191
namespace ClosedCusp.Mid187PureAt768
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨95800000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (1050537000000000000000001/2344500000000000000000000) (202287085500000000000000193/450144000000000000000000000) 1844344461035000000 2524051000000 2891069761000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[192]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt768
#print axioms ClosedCusp.Mid187PureAt768.paid
end
section
namespace ClosedCusp.Mid187PureAt772
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨89900000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (202287085500000000000000193/450144000000000000000000000) (101435533500000000000000097/225072000000000000000000000) 1843964997592000000 2502254000000 2882735566000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[193]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt772
namespace ClosedCusp.Mid187PureAt776
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨84400000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (101435533500000000000000097/225072000000000000000000000) (13563669900000000000000013/30009600000000000000000000) 1843583709939000000 2480707000000 2874449283000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[194]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt776
namespace ClosedCusp.Mid187PureAt780
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨79200000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (13563669900000000000000013/30009600000000000000000000) (51009757500000000000000049/112536000000000000000000000) 1843200564011000000 2459407000000 2866210500000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[195]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt780
namespace ClosedCusp.Mid187PureAt784
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨74400000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (51009757500000000000000049/112536000000000000000000000) (204623011500000000000000197/450144000000000000000000000) 1842815574133000000 2438350000000 2858018811000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[196]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt784
namespace ClosedCusp.Mid187PureAt788
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨69800000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (204623011500000000000000197/450144000000000000000000000) (11400388500000000000000011/25008000000000000000000000) 1842428698959000000 2417533000000 2849873813000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[197]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt788
namespace ClosedCusp.Mid187PureAt792
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨65500000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (11400388500000000000000011/25008000000000000000000000) (205790974500000000000000199/450144000000000000000000000) 1842039952677000000 2396952000000 2841775107000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[198]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt792
namespace ClosedCusp.Mid187PureAt796
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨61500000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (205790974500000000000000199/450144000000000000000000000) (1031874780000000000000001/2250720000000000000000000) 1841649307560000000 2376604000000 2833722300000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[199]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt796
namespace ClosedCusp.Mid187PureAt800
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨57700000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (1031874780000000000000001/2250720000000000000000000) (68986312500000000000000067/150048000000000000000000000) 1841256749663000000 2356486000000 2825715003000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[200]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt800
namespace ClosedCusp.Mid187PureAt804
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨54200000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (68986312500000000000000067/150048000000000000000000000) (103771459500000000000000101/225072000000000000000000000) 1840862264904000000 2336594000000 2817752831000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[201]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt804
namespace ClosedCusp.Mid187PureAt808
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨50900000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (103771459500000000000000101/225072000000000000000000000) (208126900500000000000000203/450144000000000000000000000) 1840465839065000000 2316925000000 2809835404000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[202]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt808
namespace ClosedCusp.Mid187PureAt812
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨47800000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (208126900500000000000000203/450144000000000000000000000) (17392573500000000000000017/37512000000000000000000000) 1840067457783000000 2297477000000 2801962346000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[203]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt812
namespace ClosedCusp.Mid187PureAt816
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨44800000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (17392573500000000000000017/37512000000000000000000000) (41858972700000000000000041/90028800000000000000000000) 1839667113639000000 2278245000000 2794133284000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[204]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt816
namespace ClosedCusp.Mid187PureAt820
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨42100000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (41858972700000000000000041/90028800000000000000000000) (104939422500000000000000103/225072000000000000000000000) 1839264777837000000 2259228000000 2786347852000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[205]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt820
namespace ClosedCusp.Mid187PureAt824
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨39500000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (104939422500000000000000103/225072000000000000000000000) (23384758500000000000000023/50016000000000000000000000) 1838860449768000000 2240422000000 2778605685000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[206]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt824
namespace ClosedCusp.Mid187PureAt828
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨37100000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (23384758500000000000000023/50016000000000000000000000) (13190425500000000000000013/28134000000000000000000000) 1838454107408000000 2221824000000 2770906423000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[207]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt828
#print axioms ClosedCusp.Mid187PureAt828.paid
end
section
namespace ClosedCusp.Mid187PureAt832
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨34800000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (13190425500000000000000013/28134000000000000000000000) (211630789500000000000000209/450144000000000000000000000) 1838045728524000000 2203431000000 2763249712000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[208]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt832
namespace ClosedCusp.Mid187PureAt836
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨32700000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (211630789500000000000000209/450144000000000000000000000) (7073825700000000000000007/15004800000000000000000000) 1837635319317000000 2185241000000 2755635199000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[209]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt836
namespace ClosedCusp.Mid187PureAt840
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨30700000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (7073825700000000000000007/15004800000000000000000000) (212798752500000000000000211/450144000000000000000000000) 1837222850133000000 2167250000000 2748062536000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[210]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt840
namespace ClosedCusp.Mid187PureAt844
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨28800000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (212798752500000000000000211/450144000000000000000000000) (53345683500000000000000053/112536000000000000000000000) 1836808298230000000 2149456000000 2740531380000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[211]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt844
namespace ClosedCusp.Mid187PureAt848
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨27000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (53345683500000000000000053/112536000000000000000000000) (71322238500000000000000071/150048000000000000000000000) 1836391662279000000 2131857000000 2733041389000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[212]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt848
namespace ClosedCusp.Mid187PureAt852
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨25400000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (71322238500000000000000071/150048000000000000000000000) (107275348500000000000000107/225072000000000000000000000) 1835972919239000000 2114449000000 2725592228000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[213]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt852
namespace ClosedCusp.Mid187PureAt856
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨23800000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (107275348500000000000000107/225072000000000000000000000) (43026935700000000000000043/90028800000000000000000000) 1835552045840000000 2097230000000 2718183564000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[214]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt856
namespace ClosedCusp.Mid187PureAt860
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨22300000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (43026935700000000000000043/90028800000000000000000000) (998697500000000000000001/2084000000000000000000000) 1835129047634000000 2080197000000 2710815066000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[215]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt860
namespace ClosedCusp.Mid187Index192To215
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow16Curve1Over1At187To190
theorem paid (pe : LegendreInputs.PrimeEstimates) (i : ℕ)
    (lo : 192 ≤ i) (hi : i < 216) : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Mid187PureAt768.atIndex pe
  · exact Mid187PureAt772.atIndex pe
  · exact Mid187PureAt776.atIndex pe
  · exact Mid187PureAt780.atIndex pe
  · exact Mid187PureAt784.atIndex pe
  · exact Mid187PureAt788.atIndex pe
  · exact Mid187PureAt792.atIndex pe
  · exact Mid187PureAt796.atIndex pe
  · exact Mid187PureAt800.atIndex pe
  · exact Mid187PureAt804.atIndex pe
  · exact Mid187PureAt808.atIndex pe
  · exact Mid187PureAt812.atIndex pe
  · exact Mid187PureAt816.atIndex pe
  · exact Mid187PureAt820.atIndex pe
  · exact Mid187PureAt824.atIndex pe
  · exact Mid187PureAt828.atIndex pe
  · exact Mid187PureAt832.atIndex pe
  · exact Mid187PureAt836.atIndex pe
  · exact Mid187PureAt840.atIndex pe
  · exact Mid187PureAt844.atIndex pe
  · exact Mid187PureAt848.atIndex pe
  · exact Mid187PureAt852.atIndex pe
  · exact Mid187PureAt856.atIndex pe
  · exact Mid187PureAt860.atIndex pe
end ClosedCusp.Mid187Index192To215
namespace ClosedCusp.Mid187PureAt864
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨21000000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (998697500000000000000001/2084000000000000000000000) (216302641500000000000000217/450144000000000000000000000) 1834703886531000000 2063349000000 2703486410000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[216]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt864
namespace ClosedCusp.Mid187PureAt868
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨19700000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (216302641500000000000000217/450144000000000000000000000) (108443311500000000000000109/225072000000000000000000000) 1834276553263000000 2046682000000 2696197273000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[217]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt868
namespace ClosedCusp.Mid187PureAt872
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨18500000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (108443311500000000000000109/225072000000000000000000000) (72490201500000000000000073/150048000000000000000000000) 1833847045766000000 2030194000000 2688947336000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[218]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt872
namespace ClosedCusp.Mid187PureAt876
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨17300000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (72490201500000000000000073/150048000000000000000000000) (10902729300000000000000011/22507200000000000000000000) 1833415317960000000 2013882000000 2681736284000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[219]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt876
namespace ClosedCusp.Mid187PureAt880
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨16300000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (10902729300000000000000011/22507200000000000000000000) (218638567500000000000000221/450144000000000000000000000) 1832981374759000000 1997745000000 2674563805000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[220]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt880
namespace ClosedCusp.Mid187PureAt884
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨15300000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (218638567500000000000000221/450144000000000000000000000) (36537091500000000000000037/75024000000000000000000000) 1832545199000000000 1981780000000 2667429590000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[221]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt884
namespace ClosedCusp.Mid187PureAt888
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨14300000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (36537091500000000000000037/75024000000000000000000000) (219806530500000000000000223/450144000000000000000000000) 1832106758593000000 1965985000000 2660333334000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[222]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt888
namespace ClosedCusp.Mid187PureAt892
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨13500000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (219806530500000000000000223/450144000000000000000000000) (6887203500000000000000007/14067000000000000000000000) 1831666050709000000 1950357000000 2653274734000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[223]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt892
namespace ClosedCusp.Mid187PureAt896
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 ClosedCusp.MovingRadius
set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false
private def coupon : MovingRadius.Cert := ⟨12600000000,3,313,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (priorityStep (6887203500000000000000007/14067000000000000000000000) (982108860000000000000001/2000640000000000000000000) 1831223042826000000 1934894000000 2646253492000000) :=
  MovingRadius.job pe coupon _ _ _ 190 rfl rfl (by decide +kernel) LocalRow16Curve1Over1At187To190.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem atIndex (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob LocalRow16Curve1Over1At187To190.row LocalRow16Curve1Over1At187To190.job (LocalRow16Curve1Over1At187To190.steps[224]?.getD ⟨0,0,0,0,0⟩) := paid pe
end ClosedCusp.Mid187PureAt896
#print axioms ClosedCusp.Mid187PureAt896.paid
end
