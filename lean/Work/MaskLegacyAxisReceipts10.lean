import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData1

import MaskLegacyTotientClass10

import MaskLegacyTotientClass30

import MaskLegacyTotientClass70

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 10) : s=1 ∨ s=3 ∨ s=7 ∨ s=21 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 10 → t=1 ∨ t=3 ∨ t=7 ∨ t=21) s member cop
theorem meanAxis10Bin0 : AxisReceipt 10 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin0 37223049899 10 2 (by norm_num) (by decide +kernel) axisClass10Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin0
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin0
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin0
theorem meanAxis10Bin1 : AxisReceipt 10 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin1 77309411328 10 4 (by norm_num) (by decide +kernel) axisClass10Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin1
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin1
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin1
theorem meanAxis10Bin2 : AxisReceipt 10 8 (95443717689/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin2 95443717689 10 8 (by norm_num) (by decide +kernel) axisClass10Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin2
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 8 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin2
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 8 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin2
theorem meanAxis10Bin3 : AxisReceipt 10 16 (117596204565/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin3 117596204565 10 16 (by norm_num) (by decide +kernel) axisClass10Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin3
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 16 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin3
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 16 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin3
theorem meanAxis10Bin4 : AxisReceipt 10 32 (161184420798/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin4 161184420798 10 32 (by norm_num) (by decide +kernel) axisClass10Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin4
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 32 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin4
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 32 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin4
theorem meanAxis10Bin5 : AxisReceipt 10 64 (209294597468/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin5 209294597468 10 64 (by norm_num) (by decide +kernel) axisClass10Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin5
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 64 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin5
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 64 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin5
theorem meanAxis10Bin6 : AxisReceipt 10 128 (257610426682/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin6 257610426682 10 128 (by norm_num) (by decide +kernel) axisClass10Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin6
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 128 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin6
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 128 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin6
theorem meanAxis10Bin7 : AxisReceipt 10 256 (313281181546/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin7 313281181546 10 256 (by norm_num) (by decide +kernel) axisClass10Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin7
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 256 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin7
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 256 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin7
theorem meanAxis10Bin8 : AxisReceipt 10 512 (373572685211/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin8 373572685211 10 512 (by norm_num) (by decide +kernel) axisClass10Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin8
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 512 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin8
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 512 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin8
theorem meanAxis10Bin9 : AxisReceipt 10 1024 (438752894117/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin9 438752894117 10 1024 (by norm_num) (by decide +kernel) axisClass10Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin9
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 1024 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin9
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 1024 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin9
theorem meanAxis10Bin10 : AxisReceipt 10 2048 (509361457967/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin10 509361457967 10 2048 (by norm_num) (by decide +kernel) axisClass10Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin10
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2048 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin10
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2048 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin10
theorem meanAxis10Bin11 : AxisReceipt 10 4096 (585255056475/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin11 585255056475 10 4096 (by norm_num) (by decide +kernel) axisClass10Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap10Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin11
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4096 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin11
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4096 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis10Bin11
end LegendreP2.Proofs.H28
