import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData1

import MaskLegacyTotientClass14

import MaskLegacyTotientClass42

import MaskLegacyTotientClass70

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 14) : s=1 ∨ s=3 ∨ s=5 ∨ s=15 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 14 → t=1 ∨ t=3 ∨ t=5 ∨ t=15) s member cop
theorem meanAxis14Bin0 : AxisReceipt 14 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin0 37223049899 14 2 (by norm_num) (by decide +kernel) axisClass14Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin0
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin0
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin0
theorem meanAxis14Bin1 : AxisReceipt 14 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin1 77309411328 14 4 (by norm_num) (by decide +kernel) axisClass14Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin1
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin1
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin1
theorem meanAxis14Bin2 : AxisReceipt 14 8 (105226698752/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin2 105226698752 14 8 (by norm_num) (by decide +kernel) axisClass14Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin2
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 8 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin2
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 8 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin2
theorem meanAxis14Bin3 : AxisReceipt 14 16 (145573144313/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin3 145573144313 14 16 (by norm_num) (by decide +kernel) axisClass14Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin3
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 16 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin3
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 16 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin3
theorem meanAxis14Bin4 : AxisReceipt 14 32 (180326154192/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin4 180326154192 14 32 (by norm_num) (by decide +kernel) axisClass14Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin4
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 32 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin4
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 32 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin4
theorem meanAxis14Bin5 : AxisReceipt 14 64 (235508164946/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin5 235508164946 14 64 (by norm_num) (by decide +kernel) axisClass14Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin5
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 64 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin5
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 64 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin5
theorem meanAxis14Bin6 : AxisReceipt 14 128 (290738943129/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin6 290738943129 14 128 (by norm_num) (by decide +kernel) axisClass14Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin6
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 128 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin6
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 128 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin6
theorem meanAxis14Bin7 : AxisReceipt 14 256 (357625435632/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin7 357625435632 14 256 (by norm_num) (by decide +kernel) axisClass14Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin7
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 256 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin7
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 256 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin7
theorem meanAxis14Bin8 : AxisReceipt 14 512 (423436895019/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin8 423436895019 14 512 (by norm_num) (by decide +kernel) axisClass14Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin8
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 512 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin8
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 512 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin8
theorem meanAxis14Bin9 : AxisReceipt 14 1024 (498591066717/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin9 498591066717 14 1024 (by norm_num) (by decide +kernel) axisClass14Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin9
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 1024 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin9
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 1024 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin9
theorem meanAxis14Bin10 : AxisReceipt 14 2048 (579139928561/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin10 579139928561 14 2048 (by norm_num) (by decide +kernel) axisClass14Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin10
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2048 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin10
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2048 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin10
theorem meanAxis14Bin11 : AxisReceipt 14 4096 (666447622348/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin11 666447622348 14 4096 (by norm_num) (by decide +kernel) axisClass14Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap14Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin11
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4096 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin11
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4096 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis14Bin11
end LegendreP2.Proofs.H28
