import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData2

import MaskLegacyTotientClass30

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 30) : s=1 ∨ s=7 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 30 → t=1 ∨ t=7) s member cop
theorem meanAxis30Bin0 : AxisReceipt 30 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin0 34359738368 30 2 (by norm_num) (by decide +kernel) axisClass30Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin0
theorem meanAxis30Bin1 : AxisReceipt 30 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin1 34359738368 30 4 (by norm_num) (by decide +kernel) axisClass30Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin1
theorem meanAxis30Bin2 : AxisReceipt 30 8 (46767421668/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin2 46767421668 30 8 (by norm_num) (by decide +kernel) axisClass30Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin2
theorem meanAxis30Bin3 : AxisReceipt 30 16 (62620623176/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin3 62620623176 30 16 (by norm_num) (by decide +kernel) axisClass30Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin3
theorem meanAxis30Bin4 : AxisReceipt 30 32 (86053584632/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin4 86053584632 30 32 (by norm_num) (by decide +kernel) axisClass30Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin4
theorem meanAxis30Bin5 : AxisReceipt 30 64 (103314086287/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin5 103314086287 30 64 (by norm_num) (by decide +kernel) axisClass30Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin5
theorem meanAxis30Bin6 : AxisReceipt 30 128 (126727009109/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin6 126727009109 30 128 (by norm_num) (by decide +kernel) axisClass30Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin6
theorem meanAxis30Bin7 : AxisReceipt 30 256 (152977970176/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin7 152977970176 30 256 (by norm_num) (by decide +kernel) axisClass30Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin7
theorem meanAxis30Bin8 : AxisReceipt 30 512 (181343880465/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin8 181343880465 30 512 (by norm_num) (by decide +kernel) axisClass30Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin8
theorem meanAxis30Bin9 : AxisReceipt 30 1024 (211162239300/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin9 211162239300 30 1024 (by norm_num) (by decide +kernel) axisClass30Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin9
theorem meanAxis30Bin10 : AxisReceipt 30 2048 (243965689327/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin10 243965689327 30 2048 (by norm_num) (by decide +kernel) axisClass30Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin10
theorem meanAxis30Bin11 : AxisReceipt 30 4096 (278799890999/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin11 278799890999 30 4096 (by norm_num) (by decide +kernel) axisClass30Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl
  · have h := coprimeCap30Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis30Bin11
end LegendreP2.Proofs.H28
