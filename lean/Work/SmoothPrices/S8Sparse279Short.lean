import SmoothPrices.S8SparseWheel
import S8.RealRows.ActualS8Row279
namespace K1Next.SmoothPrices.Sparse279
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 WheelTables
abbrev r := ActualS8Row279.row
def J150K2caps : List (ℕ×ℕ) := [(66,16),(70,17),(71,18),(72,18),(73,18),(74,18),(75,18),(76,18),(77,19),(78,19),(79,19),(80,19),(81,20)]
def J150K2s : AbelStep := {ActualS8Row279.job150.block.steps[2]'(by decide +kernel) with height:=(15696105119148723/31250000000000000)}
theorem J150K2 : PrimeHeightJob r ActualS8Row279.job150 J150K2s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J150K2caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J150K2
def J151K0caps : List (ℕ×ℕ) := [(60,15),(63,16),(64,16),(65,16),(66,16),(67,17),(68,17),(69,17),(70,17),(71,18),(72,18),(73,18)]
def J151K0s : AbelStep := {ActualS8Row279.job151.block.steps[0]'(by decide +kernel) with height:=(483370565559559951/1000000000000000000)}
theorem J151K0 : PrimeHeightJob r ActualS8Row279.job151 J151K0s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J151K0caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J151K0
def J151K1caps : List (ℕ×ℕ) := [(56,14),(59,15),(60,15),(61,16),(62,16),(63,16),(64,16),(65,16),(66,16),(67,17)]
def J151K1s : AbelStep := {ActualS8Row279.job151.block.steps[1]'(by decide +kernel) with height:=(237795266042166667/500000000000000000)}
theorem J151K1 : PrimeHeightJob r ActualS8Row279.job151 J151K1s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J151K1caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J151K1
def J152K0caps : List (ℕ×ℕ) := [(50,13),(52,14),(53,14),(54,14),(55,14),(56,14),(57,15),(58,15),(59,15)]
def J152K0s : AbelStep := {ActualS8Row279.job152.block.steps[0]'(by decide +kernel) with height:=(56446583470487011/125000000000000000)}
theorem J152K0 : PrimeHeightJob r ActualS8Row279.job152 J152K0s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J152K0caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J152K0
def J152K1caps : List (ℕ×ℕ) := [(48,12),(50,13),(51,14),(52,14),(54,14),(56,14)]
def J152K1s : AbelStep := {ActualS8Row279.job152.block.steps[1]'(by decide +kernel) with height:=(223861971667166667/500000000000000000)}
theorem J152K1 : PrimeHeightJob r ActualS8Row279.job152 J152K1s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J152K1caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J152K1
def J152K2caps : List (ℕ×ℕ) := [(46,12),(48,12),(49,13),(50,13),(51,14)]
def J152K2s : AbelStep := {ActualS8Row279.job152.block.steps[2]'(by decide +kernel) with height:=(210653776667166667/500000000000000000)}
theorem J152K2 : PrimeHeightJob r ActualS8Row279.job152 J152K2s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J152K2caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J152K2
def J153K0caps : List (ℕ×ℕ) := [(42,11),(43,12),(44,12),(45,12),(46,12),(47,12),(48,12)]
def J153K0s : AbelStep := {ActualS8Row279.job153.block.steps[0]'(by decide +kernel) with height:=(404525552654808003/1000000000000000000)}
theorem J153K0 : PrimeHeightJob r ActualS8Row279.job153 J153K0s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J153K0caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J153K0
def J153K1caps : List (ℕ×ℕ) := [(41,11),(42,11),(43,12),(44,12),(45,12),(46,12)]
def J153K1s : AbelStep := {ActualS8Row279.job153.block.steps[1]'(by decide +kernel) with height:=(202935824860181741/500000000000000000)}
theorem J153K1 : PrimeHeightJob r ActualS8Row279.job153 J153K1s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J153K1caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J153K1
def J153K2caps : List (ℕ×ℕ) := [(36,10),(38,11),(39,11),(40,11),(41,11),(42,11)]
def J153K2s : AbelStep := {ActualS8Row279.job153.block.steps[2]'(by decide +kernel) with height:=(393526003241740741/1000000000000000000)}
theorem J153K2 : PrimeHeightJob r ActualS8Row279.job153 J153K2s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J153K2caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J153K2
def J154K1caps : List (ℕ×ℕ) := [(32,9),(34,10),(35,10),(36,10),(37,11),(38,11)]
def J154K1s : AbelStep := {ActualS8Row279.job154.block.steps[1]'(by decide +kernel) with height:=(186638998843092593/500000000000000000)}
theorem J154K1 : PrimeHeightJob r ActualS8Row279.job154 J154K1s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J154K1caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J154K1
def J154K2caps : List (ℕ×ℕ) := [(32,9),(33,10),(34,10),(35,10)]
def J154K2s : AbelStep := {ActualS8Row279.job154.block.steps[2]'(by decide +kernel) with height:=(352279010417666667/1000000000000000000)}
theorem J154K2 : PrimeHeightJob r ActualS8Row279.job154 J154K2s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J154K2caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J154K2
def J155K1caps : List (ℕ×ℕ) := [(26,7),(29,8),(30,8),(31,9),(32,9)]
def J155K1s : AbelStep := {ActualS8Row279.job155.block.steps[1]'(by decide +kernel) with height:=(309884575001000001/1000000000000000000)}
theorem J155K1 : PrimeHeightJob r ActualS8Row279.job155 J155K1s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J155K1caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J155K1
def J155K2caps : List (ℕ×ℕ) := [(26,7),(27,8),(28,8),(29,8)]
def J155K2s : AbelStep := {ActualS8Row279.job155.block.steps[2]'(by decide +kernel) with height:=(144400666667166667/500000000000000000)}
theorem J155K2 : PrimeHeightJob r ActualS8Row279.job155 J155K2s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J155K2caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J155K2
def J156K0caps : List (ℕ×ℕ) := [(24,7),(25,7),(26,7)]
def J156K0s : AbelStep := {ActualS8Row279.job156.block.steps[0]'(by decide +kernel) with height:=(130873710711398223/500000000000000000)}
theorem J156K0 : PrimeHeightJob r ActualS8Row279.job156 J156K0s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J156K0caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J156K0
def J156K1caps : List (ℕ×ℕ) := [(20,6),(22,7),(23,7),(24,7)]
def J156K1s : AbelStep := {ActualS8Row279.job156.block.steps[1]'(by decide +kernel) with height:=(51058124486743241/200000000000000000)}
theorem J156K1 : PrimeHeightJob r ActualS8Row279.job156 J156K1s :=
  RowWheel.cap_paid (SparseWheel.capTable p113 J156K1caps (by decide +kernel)) r
    (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms J156K1
end
end K1Next.SmoothPrices.Sparse279
