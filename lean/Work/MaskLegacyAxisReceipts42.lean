import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData3

import MaskLegacyTotientClass42

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 42) : s=1 ∨ s=5 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 42 → t=1 ∨ t=5) s member cop
theorem meanAxis42Bin0 : AxisReceipt 42 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin0 34359738368 42 2 (by norm_num) (by decide +kernel) axisClass42Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin0
theorem meanAxis42Bin1 : AxisReceipt 42 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin1 34359738368 42 4 (by norm_num) (by decide +kernel) axisClass42Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin1
theorem meanAxis42Bin2 : AxisReceipt 42 8 (53687091200/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin2 53687091200 42 8 (by norm_num) (by decide +kernel) axisClass42Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin2
theorem meanAxis42Bin3 : AxisReceipt 42 16 (70590173603/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin3 70590173603 42 16 (by norm_num) (by decide +kernel) axisClass42Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin3
theorem meanAxis42Bin4 : AxisReceipt 42 32 (95354905462/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin4 95354905462 42 32 (by norm_num) (by decide +kernel) axisClass42Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin4
theorem meanAxis42Bin5 : AxisReceipt 42 64 (116626460682/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin5 116626460682 42 64 (by norm_num) (by decide +kernel) axisClass42Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin5
theorem meanAxis42Bin6 : AxisReceipt 42 128 (144333616237/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin6 144333616237 42 128 (by norm_num) (by decide +kernel) axisClass42Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin6
theorem meanAxis42Bin7 : AxisReceipt 42 256 (174349479716/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin7 174349479716 42 256 (by norm_num) (by decide +kernel) axisClass42Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin7
theorem meanAxis42Bin8 : AxisReceipt 42 512 (205532627561/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin8 205532627561 42 512 (by norm_num) (by decide +kernel) axisClass42Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin8
theorem meanAxis42Bin9 : AxisReceipt 42 1024 (240072682056/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin9 240072682056 42 1024 (by norm_num) (by decide +kernel) axisClass42Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin9
theorem meanAxis42Bin10 : AxisReceipt 42 2048 (277711197257/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin10 277711197257 42 2048 (by norm_num) (by decide +kernel) axisClass42Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin10
theorem meanAxis42Bin11 : AxisReceipt 42 4096 (317566840406/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin11 317566840406 42 4096 (by norm_num) (by decide +kernel) axisClass42Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap42Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis42Bin11
end LegendreP2.Proofs.H28
