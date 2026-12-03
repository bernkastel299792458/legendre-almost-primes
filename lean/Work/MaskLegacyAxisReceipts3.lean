import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData0

import MaskLegacyTotientClass3

import MaskLegacyTotientClass6

import MaskLegacyTotientClass15

import MaskLegacyTotientClass21

import MaskLegacyTotientClass30

import MaskLegacyTotientClass42

import MaskLegacyTotientClass105

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 3) : s=1 ∨ s=2 ∨ s=5 ∨ s=7 ∨ s=10 ∨ s=14 ∨ s=35 ∨ s=70 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 3 → t=1 ∨ t=2 ∨ t=5 ∨ t=7 ∨ t=10 ∨ t=14 ∨ t=35 ∨ t=70) s member cop
theorem meanAxis3Bin0 : AxisReceipt 3 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin0 85899345920 3 2 (by norm_num) (by decide +kernel) axisClass3Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin0
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin0
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin0
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin0
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 2 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin0
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 2 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin0
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 2 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin0
theorem meanAxis3Bin1 : AxisReceipt 3 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin1 137438953472 3 4 (by norm_num) (by decide +kernel) axisClass3Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin1
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin1
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin1
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin1
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 4 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin1
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 4 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin1
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 4 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin1
theorem meanAxis3Bin2 : AxisReceipt 3 8 (238251380281/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin2 238251380281 3 8 (by norm_num) (by decide +kernel) axisClass3Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin2
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 8 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin2
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 8 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin2
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 8 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin2
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 8 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin2
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 8 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin2
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 8 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin2
theorem meanAxis3Bin3 : AxisReceipt 3 16 (332263442205/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin3 332263442205 3 16 (by norm_num) (by decide +kernel) axisClass3Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin3
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 16 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin3
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 16 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin3
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 16 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin3
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 16 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin3
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 16 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin3
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 16 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin3
theorem meanAxis3Bin4 : AxisReceipt 3 32 (433199398416/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin4 433199398416 3 32 (by norm_num) (by decide +kernel) axisClass3Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin4
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 32 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin4
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 32 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin4
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 32 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin4
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 32 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin4
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 32 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin4
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 32 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin4
theorem meanAxis3Bin5 : AxisReceipt 3 64 (548053665292/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin5 548053665292 3 64 (by norm_num) (by decide +kernel) axisClass3Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin5
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 64 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin5
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 64 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin5
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 64 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin5
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 64 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin5
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 64 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin5
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 64 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin5
theorem meanAxis3Bin6 : AxisReceipt 3 128 (688183121224/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin6 688183121224 3 128 (by norm_num) (by decide +kernel) axisClass3Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin6
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 128 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin6
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 128 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin6
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 128 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin6
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 128 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin6
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 128 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin6
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 128 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin6
theorem meanAxis3Bin7 : AxisReceipt 3 256 (840595457369/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin7 840595457369 3 256 (by norm_num) (by decide +kernel) axisClass3Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin7
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 256 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin7
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 256 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin7
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 256 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin7
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 256 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin7
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 256 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin7
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 256 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin7
theorem meanAxis3Bin8 : AxisReceipt 3 512 (1006264228687/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin8 1006264228687 3 512 (by norm_num) (by decide +kernel) axisClass3Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin8
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 512 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin8
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 512 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin8
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 512 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin8
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 512 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin8
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 512 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin8
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 512 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin8
theorem meanAxis3Bin9 : AxisReceipt 3 1024 (1183967892247/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin9 1183967892247 3 1024 (by norm_num) (by decide +kernel) axisClass3Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin9
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 1024 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin9
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 1024 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin9
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 1024 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin9
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 1024 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin9
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 1024 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin9
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 1024 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin9
theorem meanAxis3Bin10 : AxisReceipt 3 2048 (1377663322549/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin10 1377663322549 3 2048 (by norm_num) (by decide +kernel) axisClass3Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin10
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2048 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin10
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2048 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin10
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2048 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin10
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 2048 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin10
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 2048 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin10
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 2048 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin10
theorem meanAxis3Bin11 : AxisReceipt 3 4096 (1585928746775/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin11 1585928746775 3 4096 (by norm_num) (by decide +kernel) axisClass3Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap3Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 3)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap6Bin11
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4096 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap15Bin11
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4096 15)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin11
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4096 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin11
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 4096 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin11
    change (((14:ℚ)/(14:ℕ).totient)*coprimePrefix 4096 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin11
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 4096 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((70:ℚ)/(70:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis3Bin11
end LegendreP2.Proofs.H28
