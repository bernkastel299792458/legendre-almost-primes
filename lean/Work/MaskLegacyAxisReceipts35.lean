import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData2

import MaskLegacyTotientClass35

import MaskLegacyTotientClass70

import MaskLegacyTotientClass105

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 35) : s=1 ∨ s=2 ∨ s=3 ∨ s=6 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 35 → t=1 ∨ t=2 ∨ t=3 ∨ t=6) s member cop
theorem meanAxis35Bin0 : AxisReceipt 35 2 (93057624747/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin0 93057624747 35 2 (by norm_num) (by decide +kernel) axisClass35Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin0
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin0
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin0
theorem meanAxis35Bin1 : AxisReceipt 35 4 (277741218475/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin1 277741218475 35 4 (by norm_num) (by decide +kernel) axisClass35Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin1
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin1
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin1
theorem meanAxis35Bin2 : AxisReceipt 35 8 (309237645312/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin2 309237645312 35 8 (by norm_num) (by decide +kernel) axisClass35Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin2
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 8 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin2
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 8 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin2
theorem meanAxis35Bin3 : AxisReceipt 35 16 (368818386080/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin3 368818386080 35 16 (by norm_num) (by decide +kernel) axisClass35Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin3
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 16 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin3
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 16 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin3
theorem meanAxis35Bin4 : AxisReceipt 35 32 (490632977468/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin4 490632977468 35 32 (by norm_num) (by decide +kernel) axisClass35Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin4
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 32 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin4
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 32 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin4
theorem meanAxis35Bin5 : AxisReceipt 35 64 (650463542391/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin5 650463542391 35 64 (by norm_num) (by decide +kernel) axisClass35Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin5
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 64 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin5
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 64 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin5
theorem meanAxis35Bin6 : AxisReceipt 35 128 (800906020049/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin6 800906020049 35 128 (by norm_num) (by decide +kernel) axisClass35Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin6
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 128 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin6
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 128 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin6
theorem meanAxis35Bin7 : AxisReceipt 35 256 (966006830310/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin7 966006830310 35 256 (by norm_num) (by decide +kernel) axisClass35Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin7
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 256 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin7
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 256 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin7
theorem meanAxis35Bin8 : AxisReceipt 35 512 (1142547037133/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin8 1142547037133 35 512 (by norm_num) (by decide +kernel) axisClass35Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin8
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 512 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin8
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 512 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin8
theorem meanAxis35Bin9 : AxisReceipt 35 1024 (1337304846365/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin9 1337304846365 35 1024 (by norm_num) (by decide +kernel) axisClass35Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin9
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 1024 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin9
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 1024 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin9
theorem meanAxis35Bin10 : AxisReceipt 35 2048 (1550203075876/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin10 1550203075876 35 2048 (by norm_num) (by decide +kernel) axisClass35Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin10
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2048 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin10
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2048 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin10
theorem meanAxis35Bin11 : AxisReceipt 35 4096 (1777745009846/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin11 1777745009846 35 4096 (by norm_num) (by decide +kernel) axisClass35Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap35Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin11
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4096 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin11
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4096 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis35Bin11
end LegendreP2.Proofs.H28
