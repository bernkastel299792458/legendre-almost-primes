import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData3

import MaskLegacyTotientClass105

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 105) : s=1 ∨ s=2 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 105 → t=1 ∨ t=2) s member cop
theorem meanAxis105Bin0 : AxisReceipt 105 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin0 85899345920 105 2 (by norm_num) (by decide +kernel) axisClass105Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin0
theorem meanAxis105Bin1 : AxisReceipt 105 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin1 137438953472 105 4 (by norm_num) (by decide +kernel) axisClass105Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin1
theorem meanAxis105Bin2 : AxisReceipt 105 8 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin2 137438953472 105 8 (by norm_num) (by decide +kernel) axisClass105Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin2
theorem meanAxis105Bin3 : AxisReceipt 105 16 (178121838137/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin3 178121838137 105 16 (by norm_num) (by decide +kernel) axisClass105Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin3
theorem meanAxis105Bin4 : AxisReceipt 105 32 (253831833834/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin4 253831833834 105 32 (by norm_num) (by decide +kernel) axisClass105Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin4
theorem meanAxis105Bin5 : AxisReceipt 105 64 (321713457881/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin5 321713457881 105 64 (by norm_num) (by decide +kernel) axisClass105Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin5
theorem meanAxis105Bin6 : AxisReceipt 105 128 (386460864714/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin6 386460864714 105 128 (by norm_num) (by decide +kernel) axisClass105Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin6
theorem meanAxis105Bin7 : AxisReceipt 105 256 (462380596246/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin7 462380596246 105 256 (by norm_num) (by decide +kernel) axisClass105Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin7
theorem meanAxis105Bin8 : AxisReceipt 105 512 (544580696474/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin8 544580696474 105 512 (by norm_num) (by decide +kernel) axisClass105Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin8
theorem meanAxis105Bin9 : AxisReceipt 105 1024 (634685599888/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin9 634685599888 105 1024 (by norm_num) (by decide +kernel) axisClass105Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin9
theorem meanAxis105Bin10 : AxisReceipt 105 2048 (732404088007/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin10 732404088007 105 2048 (by norm_num) (by decide +kernel) axisClass105Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin10
theorem meanAxis105Bin11 : AxisReceipt 105 4096 (836144718976/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin11 836144718976 105 4096 (by norm_num) (by decide +kernel) axisClass105Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap105Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis105Bin11
end LegendreP2.Proofs.H28
