import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData0

import MaskLegacyTotientClass2

import MaskLegacyTotientClass6

import MaskLegacyTotientClass10

import MaskLegacyTotientClass14

import MaskLegacyTotientClass30

import MaskLegacyTotientClass42

import MaskLegacyTotientClass70

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 2) : s=1 ∨ s=3 ∨ s=5 ∨ s=7 ∨ s=15 ∨ s=21 ∨ s=35 ∨ s=105 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 2 → t=1 ∨ t=3 ∨ t=5 ∨ t=7 ∨ t=15 ∨ t=21 ∨ t=35 ∨ t=105) s member cop
theorem meanAxis2Bin0 : AxisReceipt 2 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin0 37223049899 2 2 (by norm_num) (by decide +kernel) axisClass2Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin0
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin0
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin0
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin0
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 2 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin0
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 2 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin0
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 2 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin0
theorem meanAxis2Bin1 : AxisReceipt 2 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin1 77309411328 2 4 (by norm_num) (by decide +kernel) axisClass2Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin1
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin1
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin1
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin1
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 4 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin1
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 4 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin1
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 4 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin1
theorem meanAxis2Bin2 : AxisReceipt 2 8 (126224316644/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin2 126224316644 2 8 (by norm_num) (by decide +kernel) axisClass2Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin2
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 8 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin2
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 8 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin2
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 8 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin2
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 8 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin2
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 8 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin2
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 8 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin2
theorem meanAxis2Bin3 : AxisReceipt 2 16 (170102179759/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin3 170102179759 2 16 (by norm_num) (by decide +kernel) axisClass2Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin3
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 16 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin3
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 16 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin3
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 16 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin3
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 16 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin3
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 16 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin3
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 16 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin3
theorem meanAxis2Bin4 : AxisReceipt 2 32 (221830846452/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin4 221830846452 2 32 (by norm_num) (by decide +kernel) axisClass2Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin4
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 32 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin4
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 32 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin4
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 32 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin4
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 32 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin4
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 32 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin4
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 32 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin4
theorem meanAxis2Bin5 : AxisReceipt 2 64 (290905193003/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin5 290905193003 2 64 (by norm_num) (by decide +kernel) axisClass2Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin5
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 64 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin5
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 64 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin5
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 64 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin5
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 64 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin5
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 64 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin5
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 64 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin5
theorem meanAxis2Bin6 : AxisReceipt 2 128 (365690015590/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin6 365690015590 2 128 (by norm_num) (by decide +kernel) axisClass2Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin6
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 128 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin6
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 128 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin6
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 128 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin6
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 128 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin6
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 128 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin6
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 128 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin6
theorem meanAxis2Bin7 : AxisReceipt 2 256 (449352139602/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin7 449352139602 2 256 (by norm_num) (by decide +kernel) axisClass2Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin7
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 256 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin7
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 256 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin7
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 256 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin7
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 256 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin7
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 256 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin7
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 256 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin7
theorem meanAxis2Bin8 : AxisReceipt 2 512 (539176719043/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin8 539176719043 2 512 (by norm_num) (by decide +kernel) axisClass2Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin8
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 512 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin8
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 512 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin8
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 512 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin8
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 512 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin8
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 512 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin8
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 512 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin8
theorem meanAxis2Bin9 : AxisReceipt 2 1024 (636648223090/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin9 636648223090 2 1024 (by norm_num) (by decide +kernel) axisClass2Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin9
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 1024 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin9
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 1024 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin9
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 1024 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin9
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 1024 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin9
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 1024 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin9
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 1024 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin9
theorem meanAxis2Bin10 : AxisReceipt 2 2048 (743357313593/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin10 743357313593 2 2048 (by norm_num) (by decide +kernel) axisClass2Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin10
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2048 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin10
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2048 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin10
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2048 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin10
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 2048 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin10
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 2048 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin10
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 2048 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin10
theorem meanAxis2Bin11 : AxisReceipt 2 4096 (858617003725/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin11 858617003725 2 4096 (by norm_num) (by decide +kernel) axisClass2Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap2Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 2)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin11
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4096 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap10Bin11
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4096 10)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin11
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4096 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin11
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 4096 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin11
    change (((21:ℚ)/(21:ℕ).totient)*coprimePrefix 4096 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin11
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 4096 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((105:ℚ)/(105:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis2Bin11
end LegendreP2.Proofs.H28
