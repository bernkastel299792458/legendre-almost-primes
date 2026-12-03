import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData3

import MaskLegacyTotientClass70

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 70) : s=1 ∨ s=3 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 70 → t=1 ∨ t=3) s member cop
theorem meanAxis70Bin0 : AxisReceipt 70 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin0 37223049899 70 2 (by norm_num) (by decide +kernel) axisClass70Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin0
theorem meanAxis70Bin1 : AxisReceipt 70 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin1 77309411328 70 4 (by norm_num) (by decide +kernel) axisClass70Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin1
theorem meanAxis70Bin2 : AxisReceipt 70 8 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin2 77309411328 70 8 (by norm_num) (by decide +kernel) axisClass70Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin2
theorem meanAxis70Bin3 : AxisReceipt 70 16 (97362136415/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin3 97362136415 70 16 (by norm_num) (by decide +kernel) axisClass70Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin3
theorem meanAxis70Bin4 : AxisReceipt 70 32 (126122179482/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin4 126122179482 70 32 (by norm_num) (by decide +kernel) axisClass70Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin4
theorem meanAxis70Bin5 : AxisReceipt 70 64 (169041292177/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin5 169041292177 70 64 (by norm_num) (by decide +kernel) axisClass70Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin5
theorem meanAxis70Bin6 : AxisReceipt 70 128 (205768978212/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin6 205768978212 70 128 (by norm_num) (by decide +kernel) axisClass70Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin6
theorem meanAxis70Bin7 : AxisReceipt 70 256 (248982133757/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin7 248982133757 70 256 (by norm_num) (by decide +kernel) axisClass70Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin7
theorem meanAxis70Bin8 : AxisReceipt 70 512 (292292571883/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin8 292292571883 70 512 (by norm_num) (by decide +kernel) axisClass70Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin8
theorem meanAxis70Bin9 : AxisReceipt 70 1024 (342378978900/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin9 342378978900 70 1024 (by norm_num) (by decide +kernel) axisClass70Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin9
theorem meanAxis70Bin10 : AxisReceipt 70 2048 (396138772444/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin10 396138772444 70 2048 (by norm_num) (by decide +kernel) axisClass70Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin10
theorem meanAxis70Bin11 : AxisReceipt 70 4096 (453614486613/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin11 453614486613 70 4096 (by norm_num) (by decide +kernel) axisClass70Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap70Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis70Bin11
end LegendreP2.Proofs.H28
