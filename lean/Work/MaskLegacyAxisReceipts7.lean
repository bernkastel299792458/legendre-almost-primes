import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData1

import MaskLegacyTotientClass7

import MaskLegacyTotientClass14

import MaskLegacyTotientClass21

import MaskLegacyTotientClass35

import MaskLegacyTotientClass42

import MaskLegacyTotientClass70

import MaskLegacyTotientClass105

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 7) : s=1 ∨ s=2 ∨ s=3 ∨ s=5 ∨ s=6 ∨ s=10 ∨ s=15 ∨ s=30 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 7 → t=1 ∨ t=2 ∨ t=3 ∨ t=5 ∨ t=6 ∨ t=10 ∨ t=15 ∨ t=30) s member cop
theorem meanAxis7Bin0 : AxisReceipt 7 2 (102005473280/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin0 102005473280 7 2 (by norm_num) (by decide +kernel) axisClass7Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin0
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin0
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin0
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin0
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 2 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin0
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 2 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin0
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 2 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin0
theorem meanAxis7Bin1 : AxisReceipt 7 4 (277741218475/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin1 277741218475 7 4 (by norm_num) (by decide +kernel) axisClass7Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin1
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin1
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin1
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin1
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 4 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin1
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 4 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin1
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 4 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin1
theorem meanAxis7Bin2 : AxisReceipt 7 8 (391915765760/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin2 391915765760 7 8 (by norm_num) (by decide +kernel) axisClass7Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin2
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 8 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin2
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 8 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin2
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 8 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin2
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 8 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin2
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 8 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin2
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 8 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin2
theorem meanAxis7Bin3 : AxisReceipt 7 16 (545758312847/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin3 545758312847 7 16 (by norm_num) (by decide +kernel) axisClass7Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin3
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 16 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin3
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 16 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin3
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 16 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin3
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 16 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin3
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 16 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin3
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 16 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin3
theorem meanAxis7Bin4 : AxisReceipt 7 32 (704605552180/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin4 704605552180 7 32 (by norm_num) (by decide +kernel) axisClass7Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin4
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 32 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin4
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 32 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin4
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 32 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin4
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 32 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin4
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 32 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin4
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 32 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin4
theorem meanAxis7Bin5 : AxisReceipt 7 64 (907177463364/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin5 907177463364 7 64 (by norm_num) (by decide +kernel) axisClass7Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin5
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 64 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin5
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 64 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin5
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 64 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin5
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 64 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin5
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 64 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin5
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 64 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin5
theorem meanAxis7Bin6 : AxisReceipt 7 128 (1127848378255/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin6 1127848378255 7 128 (by norm_num) (by decide +kernel) axisClass7Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin6
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 128 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin6
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 128 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin6
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 128 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin6
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 128 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin6
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 128 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin6
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 128 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin6
theorem meanAxis7Bin7 : AxisReceipt 7 256 (1384885850497/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin7 1384885850497 7 256 (by norm_num) (by decide +kernel) axisClass7Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin7
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 256 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin7
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 256 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin7
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 256 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin7
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 256 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin7
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 256 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin7
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 256 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin7
theorem meanAxis7Bin8 : AxisReceipt 7 512 (1653226547176/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin8 1653226547176 7 512 (by norm_num) (by decide +kernel) axisClass7Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin8
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 512 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin8
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 512 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin8
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 512 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin8
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 512 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin8
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 512 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin8
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 512 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin8
theorem meanAxis7Bin9 : AxisReceipt 7 1024 (1945853197849/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin9 1945853197849 7 1024 (by norm_num) (by decide +kernel) axisClass7Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin9
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 1024 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin9
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 1024 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin9
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 1024 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin9
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 1024 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin9
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 1024 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin9
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 1024 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin9
theorem meanAxis7Bin10 : AxisReceipt 7 2048 (2265317594732/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin10 2265317594732 7 2048 (by norm_num) (by decide +kernel) axisClass7Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin10
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 2048 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin10
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 2048 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin10
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2048 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin10
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 2048 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin10
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 2048 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin10
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 2048 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin10
theorem meanAxis7Bin11 : AxisReceipt 7 4096 (2609882585176/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin11 2609882585176 7 4096 (by norm_num) (by decide +kernel) axisClass7Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := coprimeCap7Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 7)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap14Bin11
    change (((2:ℚ)/(2:ℕ).totient)*coprimePrefix 4096 14)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap21Bin11
    change (((3:ℚ)/(3:ℕ).totient)*coprimePrefix 4096 21)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap35Bin11
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4096 35)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin11
    change (((6:ℚ)/(6:ℕ).totient)*coprimePrefix 4096 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap70Bin11
    change (((10:ℚ)/(10:ℕ).totient)*coprimePrefix 4096 70)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap105Bin11
    change (((15:ℚ)/(15:ℕ).totient)*coprimePrefix 4096 105)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((30:ℚ)/(30:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis7Bin11
end LegendreP2.Proofs.H28
