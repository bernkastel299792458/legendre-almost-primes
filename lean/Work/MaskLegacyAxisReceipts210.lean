import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData3

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 210) : s=1 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 210 → t=1) s member cop
theorem meanAxis210Bin0 : AxisReceipt 210 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin0 34359738368 210 2 (by norm_num) (by decide +kernel) axisClass210Bin0_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin0
theorem meanAxis210Bin1 : AxisReceipt 210 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin1 34359738368 210 4 (by norm_num) (by decide +kernel) axisClass210Bin1_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin1
theorem meanAxis210Bin2 : AxisReceipt 210 8 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin2 34359738368 210 8 (by norm_num) (by decide +kernel) axisClass210Bin2_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin2
theorem meanAxis210Bin3 : AxisReceipt 210 16 (48113178087/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin3 48113178087 210 16 (by norm_num) (by decide +kernel) axisClass210Bin3_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin3
theorem meanAxis210Bin4 : AxisReceipt 210 32 (68882598738/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin4 68882598738 210 32 (by norm_num) (by decide +kernel) axisClass210Bin4_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin4
theorem meanAxis210Bin5 : AxisReceipt 210 64 (84408331637/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin5 84408331637 210 64 (by norm_num) (by decide +kernel) axisClass210Bin5_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin5
theorem meanAxis210Bin6 : AxisReceipt 210 128 (100805385537/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin6 100805385537 210 128 (by norm_num) (by decide +kernel) axisClass210Bin6_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin6
theorem meanAxis210Bin7 : AxisReceipt 210 256 (120673901059/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin7 120673901059 210 256 (by norm_num) (by decide +kernel) axisClass210Bin7_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin7
theorem meanAxis210Bin8 : AxisReceipt 210 512 (141439575898/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin8 141439575898 210 512 (by norm_num) (by decide +kernel) axisClass210Bin8_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin8
theorem meanAxis210Bin9 : AxisReceipt 210 1024 (164561139453/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin9 164561139453 210 1024 (by norm_num) (by decide +kernel) axisClass210Bin9_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin9
theorem meanAxis210Bin10 : AxisReceipt 210 2048 (189426717980/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin10 189426717980 210 2048 (by norm_num) (by decide +kernel) axisClass210Bin10_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin10
theorem meanAxis210Bin11 : AxisReceipt 210 4096 (215714963056/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin11 215714963056 210 4096 (by norm_num) (by decide +kernel) axisClass210Bin11_bound
  intro s member cop
  rcases support s member cop with rfl
  · have h := coprimeCap210Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis210Bin11
end LegendreP2.Proofs.H28
