import S8.BucketReceipts.C1137B168

-- S8.BucketReceipts.C1137
section
namespace ClosedCusp.BucketReceipts.C1137
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxHeartbeats 0
set_option maxRecDepth 250000
set_option Elab.async false
open BucketGram
private theorem below : ∀ q∈C1137B168.ps, q<1137 := by
  have h : C1137B168.ps.all (fun q=>decide (q<1137))=true := by decide +kernel
  exact fun q hq=>of_decide_eq_true (List.all_eq_true.mp h q hq)
theorem fee14 : ((254367283/25000000:ℚ):ℝ) ≤ gram (gramSupport (16384:ℝ) 1137) := by
  apply quote (i:=112) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee14
theorem fee16 : ((1085455917/100000000:ℚ):ℝ) ≤ gram (gramSupport (65536:ℝ) 1137) := by
  apply quote (i:=128) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee16
theorem fee18 : ((1138150909/100000000:ℚ):ℝ) ≤ gram (gramSupport (262144:ℝ) 1137) := by
  apply quote (i:=144) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee18
theorem fee20 : ((588580173/50000000:ℚ):ℝ) ≤ gram (gramSupport (1048576:ℝ) 1137) := by
  apply quote (i:=160) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee20
theorem fee22 : ((1204277289/100000000:ℚ):ℝ) ≤ gram (gramSupport (4194304:ℝ) 1137) := by
  apply quote (i:=176) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee22
theorem fee24 : ((1223012017/100000000:ℚ):ℝ) ≤ gram (gramSupport (16777216:ℝ) 1137) := by
  apply quote (i:=192) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee24
theorem fee26 : ((1235904791/100000000:ℚ):ℝ) ≤ gram (gramSupport (67108864:ℝ) 1137) := by
  apply quote (i:=208) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee26
theorem fee28 : ((622280367/50000000:ℚ):ℝ) ≤ gram (gramSupport (268435456:ℝ) 1137) := by
  apply quote (i:=224) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee28
theorem fee30 : ((312549813/25000000:ℚ):ℝ) ≤ gram (gramSupport (1073741824:ℝ) 1137) := by
  apply quote (i:=240) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee30
theorem fee32 : ((50152071/4000000:ℚ):ℝ) ≤ gram (gramSupport (4294967296:ℝ) 1137) := by
  apply quote (i:=256) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee32
theorem fee34 : ((1256088881/100000000:ℚ):ℝ) ≤ gram (gramSupport (17179869184:ℝ) 1137) := by
  apply quote (i:=272) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee34
theorem fee36 : ((628760023/50000000:ℚ):ℝ) ≤ gram (gramSupport (68719476736:ℝ) 1137) := by
  apply quote (i:=288) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee36
theorem fee38 : ((314599657/25000000:ℚ):ℝ) ≤ gram (gramSupport (274877906944:ℝ) 1137) := by
  apply quote (i:=304) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee38
theorem fee40 : ((629464639/50000000:ℚ):ℝ) ≤ gram (gramSupport (1099511627776:ℝ) 1137) := by
  apply quote (i:=320) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee40
theorem fee42 : ((314811647/25000000:ℚ):ℝ) ≤ gram (gramSupport (4398046511104:ℝ) 1137) := by
  apply quote (i:=336) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee42
theorem fee44 : ((1259434437/100000000:ℚ):ℝ) ≤ gram (gramSupport (17592186044416:ℝ) 1137) := by
  apply quote (i:=352) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee44
theorem fee46 : ((629772073/50000000:ℚ):ℝ) ≤ gram (gramSupport (70368744177664:ℝ) 1137) := by
  apply quote (i:=368) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee46
theorem fee48 : ((1259607391/100000000:ℚ):ℝ) ≤ gram (gramSupport (281474976710656:ℝ) 1137) := by
  apply quote (i:=384) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee48
theorem fee50 : ((1259643479/100000000:ℚ):ℝ) ≤ gram (gramSupport (1125899906842624:ℝ) 1137) := by
  apply quote (i:=400) C1137B168.valid C1137B168.prime C1137B168.sorted below
  · decide
  · decide +kernel
  · decide +kernel
#print axioms fee50
end ClosedCusp.BucketReceipts.C1137
end
