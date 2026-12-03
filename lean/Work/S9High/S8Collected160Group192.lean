import S9High.FlexTree
import S8.S8RawGeometry
import S9High.S8Full160Data
import MovingMixedCell
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Collected160.Fee192
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨4010000000000,4,234,(-3/10)⟩,(99/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,3024464838,(109149999/5000000),(218300001/10000000),(19933001/12500000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell192=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell192 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee192
namespace ClosedCusp.S8Collected160.Fee200
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨3600000000000,4,234,(-3/10)⟩,(377/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,3731215914,(110199999/5000000),(220400001/10000000),(147327753/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell200=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell200 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee200
namespace ClosedCusp.S8Collected160.Fee208
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨3230000000000,4,234,(-3/10)⟩,(45/512),⟨233,233,0,0,0,(13592459/2000000)⟩,50,4649381328,(111299999/5000000),(222600001/10000000),(135343563/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell208=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell208 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee208
namespace ClosedCusp.S8Collected160.Fee216
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨3050000000000,4,234,(-1/4)⟩,(345/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,5793485884,(112399999/5000000),(224800001/10000000),(125444709/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell216=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell216 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee216
namespace ClosedCusp.S8Collected160.Fee224
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨2730000000000,4,234,(-1/4)⟩,(329/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,7147296426,(113449999/5000000),(226900001/10000000),(114833413/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell224=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell224 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee224
namespace ClosedCusp.S8Collected160.Fee232
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨2580000000000,4,234,(-1/5)⟩,(5/64),⟨233,233,0,0,0,(13592459/2000000)⟩,50,8906079763,(114549999/5000000),(229100001/10000000),(105809983/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell232=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell232 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee232
namespace ClosedCusp.S8Collected160.Fee240
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨2310000000000,4,234,(-1/5)⟩,(75/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,11097658754,(115649999/5000000),(231300001/10000000),(95840871/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell240=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell240 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee240
namespace ClosedCusp.S8Collected160.Fee248
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨2070000000000,4,234,(-1/5)⟩,(285/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,13828534337,(116749999/5000000),(233500001/10000000),(86392779/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell248=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell248 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee248
namespace ClosedCusp.S8Collected160.Fee256
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1960000000000,4,234,(-3/20)⟩,(139/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,17059959414,(117799999/5000000),(235600001/10000000),(39477387/50000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell256=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell256 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee256
namespace ClosedCusp.S8Collected160.Fee264
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1840000000000,4,234,(-1/10)⟩,(67/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,21258018450,(118899999/5000000),(237800001/10000000),(35805263/50000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell264=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell264 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee264
namespace ClosedCusp.S8Collected160.Fee272
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1650000000000,4,234,(-1/10)⟩,(63/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,26489122129,(119999999/5000000),(240000001/10000000),(635339/1000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell272=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell272 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee272
namespace ClosedCusp.S8Collected160.Fee280
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1480000000000,4,234,(-1/10)⟩,(15/256),⟨233,233,0,0,0,(13592459/2000000)⟩,50,32679048799,(121049999/5000000),(242100001/10000000),(56179259/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell280=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell280 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee280
namespace ClosedCusp.S8Collected160
open S8Full160
theorem paidfront192 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front192) : PrimeHeightJob row job s := by
  simp only [front192,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee192.paid pe
  rcases hs with rfl | hs
  · exact Fee200.paid pe
  rcases hs with rfl | hs
  · exact Fee208.paid pe
  rcases hs with rfl | hs
  · exact Fee216.paid pe
  rcases hs with rfl | hs
  · exact Fee224.paid pe
  rcases hs with rfl | hs
  · exact Fee232.paid pe
  rcases hs with rfl | hs
  · exact Fee240.paid pe
  rcases hs with rfl | hs
  · exact Fee248.paid pe
  rcases hs with rfl | hs
  · exact Fee256.paid pe
  rcases hs with rfl | hs
  · exact Fee264.paid pe
  rcases hs with rfl | hs
  · exact Fee272.paid pe
  subst s
  exact Fee280.paid pe

#print axioms paidfront192
end ClosedCusp.S8Collected160

open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Collected160.Fee288
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1330000000000,4,234,(-1/10)⟩,(227/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,40720602286,(122149999/5000000),(244300001/10000000),(49062809/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell288=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell288 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee288
namespace ClosedCusp.S8Collected160.Fee296
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1260000000000,4,234,(-1/20)⟩,(217/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,50740994964,(123249999/5000000),(246500001/10000000),(43346081/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell296=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell296 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee296
namespace ClosedCusp.S8Collected160.Fee304
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1130000000000,4,234,(-1/20)⟩,(103/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,62598052228,(124299999/5000000),(248600001/10000000),(37302411/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell304=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell304 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee304
namespace ClosedCusp.S8Collected160.Fee312
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨1010000000000,4,234,(-1/20)⟩,(195/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,78001976261,(125399999/5000000),(250800001/10000000),(15760671/50000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell312=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell312 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee312
namespace ClosedCusp.S8Collected160.Fee320
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨956000000000,4,234,(0)⟩,(95/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,97196447559,(126499999/5000000),(253000001/10000000),(26943631/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell320=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell320 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee320
namespace ClosedCusp.S8Collected160.Fee328
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨816000000000,4,234,(-1/20)⟩,(169/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,119909124859,(127549999/5000000),(255100001/10000000),(21472183/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell328=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell328 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee328
namespace ClosedCusp.S8Collected160.Fee336
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨770000000000,4,234,(0)⟩,(83/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,149415970272,(128649999/5000000),(257300001/10000000),(17657009/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell336=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell336 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee336
namespace ClosedCusp.S8Collected160.Fee344
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨691000000000,3,234,(0)⟩,(39/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,186183763734,(129749999/5000000),(259500001/10000000),(6798689/50000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell344=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell344 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee344
namespace ClosedCusp.S8Collected160.Fee352
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨620000000000,3,234,(0)⟩,(37/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,231999255603,(130849999/5000000),(261700001/10000000),(9972501/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell352=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell352 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee352
namespace ClosedCusp.S8Collected160.Fee360
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨556000000000,3,234,(0)⟩,(135/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,286212391563,(131899999/5000000),(263800001/10000000),(6868391/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell360=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell360 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee360
namespace ClosedCusp.S8Collected160.Fee368
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨524000000000,3,234,(1/20)⟩,(133/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,356642601133,(132999999/5000000),(266000001/10000000),(1118361/25000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell368=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell368 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee368
namespace ClosedCusp.S8Collected160.Fee376
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨470000000000,3,234,(1/20)⟩,(125/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,444404046408,(134099999/5000000),(268200001/10000000),(2046233/100000000)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell376=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell376 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee376
namespace ClosedCusp.S8Collected160
open S8Full160
theorem paidfront288 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front288) : PrimeHeightJob row job s := by
  simp only [front288,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee288.paid pe
  rcases hs with rfl | hs
  · exact Fee296.paid pe
  rcases hs with rfl | hs
  · exact Fee304.paid pe
  rcases hs with rfl | hs
  · exact Fee312.paid pe
  rcases hs with rfl | hs
  · exact Fee320.paid pe
  rcases hs with rfl | hs
  · exact Fee328.paid pe
  rcases hs with rfl | hs
  · exact Fee336.paid pe
  rcases hs with rfl | hs
  · exact Fee344.paid pe
  rcases hs with rfl | hs
  · exact Fee352.paid pe
  rcases hs with rfl | hs
  · exact Fee360.paid pe
  rcases hs with rfl | hs
  · exact Fee368.paid pe
  subst s
  exact Fee376.paid pe

#print axioms paidfront288
end ClosedCusp.S8Collected160

