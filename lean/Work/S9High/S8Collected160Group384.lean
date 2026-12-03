import S9High.FlexTree
import S8.S8RawGeometry
import S9High.S8Full160Data
import MovingCore
import MovingMixedCell
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Collected160.Fee384
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨422000000000,3,234,(1/20)⟩,(117/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell384=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell384 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee384
namespace ClosedCusp.S8Collected160.Fee392
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨378000000000,3,234,(1/20)⟩,(7/256),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell392=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell392 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee392
namespace ClosedCusp.S8Collected160.Fee400
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨340000000000,3,234,(1/20)⟩,(53/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell400=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell400 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee400
namespace ClosedCusp.S8Collected160.Fee408
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨305000000000,3,234,(1/20)⟩,(25/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell408=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell408 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee408
namespace ClosedCusp.S8Collected160.Fee416
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨273000000000,3,234,(1/20)⟩,(47/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell416=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell416 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee416
namespace ClosedCusp.S8Collected160.Fee424
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨245000000000,3,234,(1/20)⟩,(89/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell424=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell424 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee424
namespace ClosedCusp.S8Collected160.Fee432
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨220000000000,3,234,(1/20)⟩,(21/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell432=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell432 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee432
namespace ClosedCusp.S8Collected160.Fee440
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨197000000000,3,234,(1/20)⟩,(39/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell440=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell440 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee440
namespace ClosedCusp.S8Collected160.Fee448
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨177000000000,3,234,(1/20)⟩,(9/512),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell448=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell448 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee448
namespace ClosedCusp.S8Collected160.Fee456
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨159000000000,3,234,(1/20)⟩,(33/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell456=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell456 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee456
namespace ClosedCusp.S8Collected160.Fee464
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨142000000000,3,234,(1/20)⟩,(59/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell464=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell464 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee464
namespace ClosedCusp.S8Collected160.Fee472
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨128000000000,3,234,(1/20)⟩,(53/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell472=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell472 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee472
namespace ClosedCusp.S8Collected160
open S8Full160
theorem paidfront384 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front384) : PrimeHeightJob row job s := by
  simp only [front384,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee384.paid pe
  rcases hs with rfl | hs
  · exact Fee392.paid pe
  rcases hs with rfl | hs
  · exact Fee400.paid pe
  rcases hs with rfl | hs
  · exact Fee408.paid pe
  rcases hs with rfl | hs
  · exact Fee416.paid pe
  rcases hs with rfl | hs
  · exact Fee424.paid pe
  rcases hs with rfl | hs
  · exact Fee432.paid pe
  rcases hs with rfl | hs
  · exact Fee440.paid pe
  rcases hs with rfl | hs
  · exact Fee448.paid pe
  rcases hs with rfl | hs
  · exact Fee456.paid pe
  rcases hs with rfl | hs
  · exact Fee464.paid pe
  subst s
  exact Fee472.paid pe

#print axioms paidfront384
end ClosedCusp.S8Collected160

open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Collected160.Fee480
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨120000000000,3,234,(1/10)⟩,(53/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell480=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell480 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee480
namespace ClosedCusp.S8Collected160.Fee488
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨108000000000,3,234,(1/10)⟩,(47/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell488=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell488 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee488
namespace ClosedCusp.S8Collected160.Fee496
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨97200000000,3,234,(1/10)⟩,(41/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell496=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell496 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee496
namespace ClosedCusp.S8Collected160.Fee504
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨87200000000,3,234,(1/10)⟩,(39/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell504=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell504 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee504
namespace ClosedCusp.S8Collected160.Fee512
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨78300000000,3,234,(1/10)⟩,(37/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell512=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell512 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee512
namespace ClosedCusp.S8Collected160.Fee520
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨70200000000,3,234,(1/10)⟩,(35/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell520=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell520 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee520
namespace ClosedCusp.S8Collected160.Fee528
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨63000000000,3,234,(1/10)⟩,(17/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell528=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell528 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee528
namespace ClosedCusp.S8Collected160.Fee536
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨56500000000,3,234,(1/10)⟩,(1/128),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell536=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell536 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee536
namespace ClosedCusp.S8Collected160.Fee544
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨50700000000,3,234,(1/10)⟩,(15/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell544=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell544 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee544
namespace ClosedCusp.S8Collected160.Fee552
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨45500000000,3,234,(1/10)⟩,(7/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell552=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell552 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee552
namespace ClosedCusp.S8Collected160.Fee560
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨40800000000,3,234,(1/10)⟩,(13/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell560=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell560 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee560
namespace ClosedCusp.S8Collected160.Fee568
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨36600000000,3,234,(1/10)⟩,(3/512),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell568=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell568 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee568
namespace ClosedCusp.S8Collected160
open S8Full160
theorem paidfront480 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front480) : PrimeHeightJob row job s := by
  simp only [front480,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee480.paid pe
  rcases hs with rfl | hs
  · exact Fee488.paid pe
  rcases hs with rfl | hs
  · exact Fee496.paid pe
  rcases hs with rfl | hs
  · exact Fee504.paid pe
  rcases hs with rfl | hs
  · exact Fee512.paid pe
  rcases hs with rfl | hs
  · exact Fee520.paid pe
  rcases hs with rfl | hs
  · exact Fee528.paid pe
  rcases hs with rfl | hs
  · exact Fee536.paid pe
  rcases hs with rfl | hs
  · exact Fee544.paid pe
  rcases hs with rfl | hs
  · exact Fee552.paid pe
  rcases hs with rfl | hs
  · exact Fee560.paid pe
  subst s
  exact Fee568.paid pe

#print axioms paidfront480
end ClosedCusp.S8Collected160

open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Collected160.Fee576
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨32800000000,3,234,(1/10)⟩,(11/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell576=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell576 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee576
namespace ClosedCusp.S8Collected160.Fee584
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨29500000000,3,234,(1/10)⟩,(5/1024),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell584=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell584 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee584
namespace ClosedCusp.S8Collected160.Fee592
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨26400000000,3,234,(1/10)⟩,(9/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell592=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell592 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee592
namespace ClosedCusp.S8Collected160.Fee600
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨23700000000,3,234,(1/10)⟩,(1/256),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell600=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell600 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee600
namespace ClosedCusp.S8Collected160.Fee608
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨21300000000,3,234,(1/10)⟩,(7/2048),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell608=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell608 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee608
namespace ClosedCusp.S8Collected160.Fee616
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨19100000000,3,234,(1/10)⟩,(11/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell616=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell616 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee616
namespace ClosedCusp.S8Collected160.Fee624
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨17100000000,3,234,(1/10)⟩,(9/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell624=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell624 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee624
namespace ClosedCusp.S8Collected160.Fee632
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def witness : ClosedCusp.MovingMix.Tree := (.leaf ⟨⟨15300000000,3,234,(1/10)⟩,(7/4096),⟨233,233,0,0,0,(13592459/2000000)⟩,50,0,(0),(0),(0)⟩)
private theorem tested : ClosedCusp.MovingMix.verify witness (S8RowBasis.rowAt 7) 161 ClosedCusp.S8Full160.cell632=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell632 :=
  ClosedCusp.MovingMix.treeJob pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2 (by decide +kernel) (by decide +kernel) tested
end ClosedCusp.S8Collected160.Fee632
namespace ClosedCusp.S8Collected160.Fee640
private def witness : ClosedCusp.MovingRadius.Cert := ⟨12400000000,3,234,(0)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell640 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee640
namespace ClosedCusp.S8Collected160.Fee648
private def witness : ClosedCusp.MovingRadius.Cert := ⟨11600000000,3,234,(1/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell648 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee648
namespace ClosedCusp.S8Collected160.Fee656
private def witness : ClosedCusp.MovingRadius.Cert := ⟨10800000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell656 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee656
namespace ClosedCusp.S8Collected160.Fee664
private def witness : ClosedCusp.MovingRadius.Cert := ⟨9770000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell664 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee664
namespace ClosedCusp.S8Collected160
open S8Full160
theorem paidfront576 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front576) : PrimeHeightJob row job s := by
  simp only [front576,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee576.paid pe
  rcases hs with rfl | hs
  · exact Fee584.paid pe
  rcases hs with rfl | hs
  · exact Fee592.paid pe
  rcases hs with rfl | hs
  · exact Fee600.paid pe
  rcases hs with rfl | hs
  · exact Fee608.paid pe
  rcases hs with rfl | hs
  · exact Fee616.paid pe
  rcases hs with rfl | hs
  · exact Fee624.paid pe
  rcases hs with rfl | hs
  · exact Fee632.paid pe
  rcases hs with rfl | hs
  · exact Fee640.paid pe
  rcases hs with rfl | hs
  · exact Fee648.paid pe
  rcases hs with rfl | hs
  · exact Fee656.paid pe
  subst s
  exact Fee664.paid pe

#print axioms paidfront576
end ClosedCusp.S8Collected160

open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Collected160.Fee672
private def witness : ClosedCusp.MovingRadius.Cert := ⟨8770000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell672 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee672
namespace ClosedCusp.S8Collected160.Fee680
private def witness : ClosedCusp.MovingRadius.Cert := ⟨7870000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell680 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee680
namespace ClosedCusp.S8Collected160.Fee688
private def witness : ClosedCusp.MovingRadius.Cert := ⟨7060000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell688 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee688
namespace ClosedCusp.S8Collected160.Fee696
private def witness : ClosedCusp.MovingRadius.Cert := ⟨6330000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell696 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee696
namespace ClosedCusp.S8Collected160.Fee704
private def witness : ClosedCusp.MovingRadius.Cert := ⟨5680000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell704 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee704
namespace ClosedCusp.S8Collected160.Fee712
private def witness : ClosedCusp.MovingRadius.Cert := ⟨5100000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell712 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee712
namespace ClosedCusp.S8Collected160.Fee720
private def witness : ClosedCusp.MovingRadius.Cert := ⟨4570000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell720 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee720
namespace ClosedCusp.S8Collected160.Fee728
private def witness : ClosedCusp.MovingRadius.Cert := ⟨4100000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell728 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee728
namespace ClosedCusp.S8Collected160.Fee736
private def witness : ClosedCusp.MovingRadius.Cert := ⟨3680000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell736 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee736
namespace ClosedCusp.S8Collected160.Fee744
private def witness : ClosedCusp.MovingRadius.Cert := ⟨3300000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell744 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee744
namespace ClosedCusp.S8Collected160.Fee752
private def witness : ClosedCusp.MovingRadius.Cert := ⟨2960000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell752 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee752
namespace ClosedCusp.S8Collected160.Fee760
private def witness : ClosedCusp.MovingRadius.Cert := ⟨2660000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell760 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee760
namespace ClosedCusp.S8Collected160
open S8Full160
theorem paidfront672 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front672) : PrimeHeightJob row job s := by
  simp only [front672,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee672.paid pe
  rcases hs with rfl | hs
  · exact Fee680.paid pe
  rcases hs with rfl | hs
  · exact Fee688.paid pe
  rcases hs with rfl | hs
  · exact Fee696.paid pe
  rcases hs with rfl | hs
  · exact Fee704.paid pe
  rcases hs with rfl | hs
  · exact Fee712.paid pe
  rcases hs with rfl | hs
  · exact Fee720.paid pe
  rcases hs with rfl | hs
  · exact Fee728.paid pe
  rcases hs with rfl | hs
  · exact Fee736.paid pe
  rcases hs with rfl | hs
  · exact Fee744.paid pe
  rcases hs with rfl | hs
  · exact Fee752.paid pe
  subst s
  exact Fee760.paid pe

#print axioms paidfront672
end ClosedCusp.S8Collected160

open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Collected160.Fee768
private def witness : ClosedCusp.MovingRadius.Cert := ⟨2380000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell768 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee768
namespace ClosedCusp.S8Collected160.Fee776
private def witness : ClosedCusp.MovingRadius.Cert := ⟨2140000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell776 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee776
namespace ClosedCusp.S8Collected160.Fee784
private def witness : ClosedCusp.MovingRadius.Cert := ⟨1920000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell784 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee784
namespace ClosedCusp.S8Collected160.Fee792
private def witness : ClosedCusp.MovingRadius.Cert := ⟨1720000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell792 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee792
namespace ClosedCusp.S8Collected160.Fee800
private def witness : ClosedCusp.MovingRadius.Cert := ⟨1540000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell800 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee800
namespace ClosedCusp.S8Collected160.Fee808
private def witness : ClosedCusp.MovingRadius.Cert := ⟨1380000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell808 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee808
namespace ClosedCusp.S8Collected160.Fee816
private def witness : ClosedCusp.MovingRadius.Cert := ⟨1240000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell816 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee816
namespace ClosedCusp.S8Collected160.Fee824
private def witness : ClosedCusp.MovingRadius.Cert := ⟨1110000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell824 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee824
namespace ClosedCusp.S8Collected160.Fee832
private def witness : ClosedCusp.MovingRadius.Cert := ⟨1000000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell832 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee832
namespace ClosedCusp.S8Collected160.Fee840
private def witness : ClosedCusp.MovingRadius.Cert := ⟨899000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell840 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee840
namespace ClosedCusp.S8Collected160.Fee848
private def witness : ClosedCusp.MovingRadius.Cert := ⟨807000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell848 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee848
namespace ClosedCusp.S8Collected160.Fee856
private def witness : ClosedCusp.MovingRadius.Cert := ⟨724000000,3,234,(2/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 7) (S8RowBasis.point (S8RowBasis.rowAt 7)) ClosedCusp.S8Full160.cell856 :=
  ClosedCusp.MovingRadius.job pe witness _ _ _ 161 rfl rfl
    (S8RowBasis.geometry 7).1 (S8RowBasis.geometry 7).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Collected160.Fee856
namespace ClosedCusp.S8Collected160
open S8Full160
theorem paidfront768 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front768) : PrimeHeightJob row job s := by
  simp only [front768,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee768.paid pe
  rcases hs with rfl | hs
  · exact Fee776.paid pe
  rcases hs with rfl | hs
  · exact Fee784.paid pe
  rcases hs with rfl | hs
  · exact Fee792.paid pe
  rcases hs with rfl | hs
  · exact Fee800.paid pe
  rcases hs with rfl | hs
  · exact Fee808.paid pe
  rcases hs with rfl | hs
  · exact Fee816.paid pe
  rcases hs with rfl | hs
  · exact Fee824.paid pe
  rcases hs with rfl | hs
  · exact Fee832.paid pe
  rcases hs with rfl | hs
  · exact Fee840.paid pe
  rcases hs with rfl | hs
  · exact Fee848.paid pe
  subst s
  exact Fee856.paid pe

#print axioms paidfront768
end ClosedCusp.S8Collected160

