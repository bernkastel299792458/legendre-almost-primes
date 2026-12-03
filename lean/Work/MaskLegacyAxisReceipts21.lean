import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData2

import MaskLegacyTotientClass21

import MaskLegacyTotientClass42

import MaskLegacyTotientClass105

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 21) : s=1 ∨ s=2 ∨ s=5 ∨ s=10 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 21 → t=1 ∨ t=2 ∨ t=5 ∨ t=10) s member cop
theorem meanAxis21Bin0 : AxisReceipt 21 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin0 85899345920 21 2 (by norm_num) (by decide +kernel) axisClass21Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin0
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin0
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin0
theorem meanAxis21Bin1 : AxisReceipt 21 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin1 137438953472 21 4 (by norm_num) (by decide +kernel) axisClass21Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin1
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin1
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin1
theorem meanAxis21Bin2 : AxisReceipt 21 8 (194347270144/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin2 194347270144 21 8 (by norm_num) (by decide +kernel) axisClass21Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin2
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 8 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin2
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 8 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin2
theorem meanAxis21Bin3 : AxisReceipt 21 16 (264880177517/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin3 264880177517 21 16 (by norm_num) (by decide +kernel) axisClass21Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin3
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 16 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin3
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 16 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin3
theorem meanAxis21Bin4 : AxisReceipt 21 32 (355725749522/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin4 355725749522 21 32 (by norm_num) (by decide +kernel) axisClass21Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin4
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 32 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin4
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 32 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin4
theorem meanAxis21Bin5 : AxisReceipt 21 64 (444699306664/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin5 444699306664 21 64 (by norm_num) (by decide +kernel) axisClass21Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin5
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 64 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin5
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 64 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin5
theorem meanAxis21Bin6 : AxisReceipt 21 128 (548889780617/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin6 548889780617 21 128 (by norm_num) (by decide +kernel) axisClass21Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin6
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 128 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin6
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 128 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin6
theorem meanAxis21Bin7 : AxisReceipt 21 256 (666673703482/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin7 666673703482 21 256 (by norm_num) (by decide +kernel) axisClass21Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin7
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 256 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin7
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 256 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin7
theorem meanAxis21Bin8 : AxisReceipt 21 512 (790306352816/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin8 790306352816 21 512 (by norm_num) (by decide +kernel) axisClass21Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin8
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 512 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin8
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 512 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin8
theorem meanAxis21Bin9 : AxisReceipt 21 1024 (925080342429/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin9 925080342429 21 1024 (by norm_num) (by decide +kernel) axisClass21Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin9
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 1024 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin9
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 1024 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin9
theorem meanAxis21Bin10 : AxisReceipt 21 2048 (1072521367307/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin10 1072521367307 21 2048 (by norm_num) (by decide +kernel) axisClass21Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin10
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2048 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin10
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2048 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin10
theorem meanAxis21Bin11 : AxisReceipt 21 4096 (1229743855578/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin11 1229743855578 21 4096 (by norm_num) (by decide +kernel) axisClass21Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap21Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin11
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4096 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin11
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4096 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis21Bin11
end LegendreP2.Proofs.H28
