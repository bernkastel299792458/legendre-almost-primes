import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData2

import MaskLegacyTotientClass15

import MaskLegacyTotientClass30

import MaskLegacyTotientClass105

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 15) : s=1 ∨ s=2 ∨ s=7 ∨ s=14 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 15 → t=1 ∨ t=2 ∨ t=7 ∨ t=14) s member cop
theorem meanAxis15Bin0 : AxisReceipt 15 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin0 85899345920 15 2 (by norm_num) (by decide +kernel) axisClass15Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin0
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin0
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin0
theorem meanAxis15Bin1 : AxisReceipt 15 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin1 137438953472 15 4 (by norm_num) (by decide +kernel) axisClass15Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin1
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin1
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin1
theorem meanAxis15Bin2 : AxisReceipt 15 8 (174184784783/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin2 174184784783 15 8 (by norm_num) (by decide +kernel) axisClass15Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin2
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 8 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin2
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 8 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin2
theorem meanAxis15Bin3 : AxisReceipt 15 16 (234051856703/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin3 234051856703 15 16 (by norm_num) (by decide +kernel) axisClass15Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin3
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 16 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin3
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 16 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin3
theorem meanAxis15Bin4 : AxisReceipt 15 32 (319852236606/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin4 319852236606 15 32 (by norm_num) (by decide +kernel) axisClass15Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin4
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 32 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin4
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 32 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin4
theorem meanAxis15Bin5 : AxisReceipt 15 64 (395601707725/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin5 395601707725 15 64 (by norm_num) (by decide +kernel) axisClass15Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin5
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 64 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin5
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 64 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin5
theorem meanAxis15Bin6 : AxisReceipt 15 128 (482897837821/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin6 482897837821 15 128 (by norm_num) (by decide +kernel) axisClass15Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin6
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 128 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin6
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 128 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin6
theorem meanAxis15Bin7 : AxisReceipt 15 256 (585043628919/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin7 585043628919 15 256 (by norm_num) (by decide +kernel) axisClass15Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin7
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 256 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin7
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 256 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin7
theorem meanAxis15Bin8 : AxisReceipt 15 512 (696406840469/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin8 696406840469 15 512 (by norm_num) (by decide +kernel) axisClass15Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin8
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 512 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin8
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 512 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin8
theorem meanAxis15Bin9 : AxisReceipt 15 1024 (814263460003/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin9 814263460003 15 1024 (by norm_num) (by decide +kernel) axisClass15Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin9
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 1024 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin9
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 1024 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin9
theorem meanAxis15Bin10 : AxisReceipt 15 2048 (942467458588/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin10 942467458588 15 2048 (by norm_num) (by decide +kernel) axisClass15Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin10
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2048 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin10
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2048 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin10
theorem meanAxis15Bin11 : AxisReceipt 15 4096 (1079784427198/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin11 1079784427198 15 4096 (by norm_num) (by decide +kernel) axisClass15Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap15Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin11
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4096 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin11
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4096 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis15Bin11
end LegendreP2.Proofs.H28
