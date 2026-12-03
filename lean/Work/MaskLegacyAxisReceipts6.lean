import MaskBasis

import LegendreP2.Proofs.H28.MeanPrefixData1

import MaskLegacyTotientClass6

import MaskLegacyTotientClass30

import MaskLegacyTotientClass42

import MaskLegacyTotientClass210

namespace LegendreP2.Proofs.H28
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000
private theorem support (s : ℕ) (member : s ∈ (210:ℕ).divisors)
    (cop : s.Coprime 6) : s=1 ∨ s=5 ∨ s=7 ∨ s=35 :=
  (by decide +kernel : ∀ t ∈ (210:ℕ).divisors, t.Coprime 6 → t=1 ∨ t=5 ∨ t=7 ∨ t=35) s member cop
theorem meanAxis6Bin0 : AxisReceipt 6 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin0 34359738368 6 2 (by norm_num) (by decide +kernel) axisClass6Bin0_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin0
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin0
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin0
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin0
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 2 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin0
theorem meanAxis6Bin1 : AxisReceipt 6 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin1 34359738368 6 4 (by norm_num) (by decide +kernel) axisClass6Bin1_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin1
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin1
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin1
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin1
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 4 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin1
theorem meanAxis6Bin2 : AxisReceipt 6 8 (68958086031/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin2 68958086031 6 8 (by norm_num) (by decide +kernel) axisClass6Bin2_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin2
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 8 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin2
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 8 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin2
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 8 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin2
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 8 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin2
theorem meanAxis6Bin3 : AxisReceipt 6 16 (87960930223/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin3 87960930223 6 16 (by norm_num) (by decide +kernel) axisClass6Bin3_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin3
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 16 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin3
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 16 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin3
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 16 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin3
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 16 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin3
theorem meanAxis6Bin4 : AxisReceipt 6 32 (115389202887/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin4 115389202887 6 32 (by norm_num) (by decide +kernel) axisClass6Bin4_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin4
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 32 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin4
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 32 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin4
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 32 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin4
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 32 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin4
theorem meanAxis6Bin5 : AxisReceipt 6 64 (144493968967/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin5 144493968967 6 64 (by norm_num) (by decide +kernel) axisClass6Bin5_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin5
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 64 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin5
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 64 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin5
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 64 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin5
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 64 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin5
theorem meanAxis6Bin6 : AxisReceipt 6 128 (181582403173/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin6 181582403173 6 128 (by norm_num) (by decide +kernel) axisClass6Bin6_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin6
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 128 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin6
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 128 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin6
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 128 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin6
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 128 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin6
theorem meanAxis6Bin7 : AxisReceipt 6 256 (219977651309/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin7 219977651309 6 256 (by norm_num) (by decide +kernel) axisClass6Bin7_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin7
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 256 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin7
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 256 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin7
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 256 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin7
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 256 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin7
theorem meanAxis6Bin8 : AxisReceipt 6 512 (262407129760/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin8 262407129760 6 512 (by norm_num) (by decide +kernel) axisClass6Bin8_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin8
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 512 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin8
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 512 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin8
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 512 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin8
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 512 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin8
theorem meanAxis6Bin9 : AxisReceipt 6 1024 (307484515257/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin9 307484515257 6 1024 (by norm_num) (by decide +kernel) axisClass6Bin9_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin9
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 1024 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin9
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 1024 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin9
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 1024 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin9
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 1024 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin9
theorem meanAxis6Bin10 : AxisReceipt 6 2048 (357034591345/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin10 357034591345 6 2048 (by norm_num) (by decide +kernel) axisClass6Bin10_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin10
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 2048 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin10
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 2048 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin10
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 2048 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin10
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 2048 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin10
theorem meanAxis6Bin11 : AxisReceipt 6 4096 (409935816274/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin11 409935816274 6 4096 (by norm_num) (by decide +kernel) axisClass6Bin11_bound
  intro s member cop
  rcases support s member cop with rfl|rfl|rfl|rfl
  · have h := coprimeCap6Bin11
    change (((1:ℚ)/(1:ℕ).totient)*coprimePrefix 4096 6)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap30Bin11
    change (((5:ℚ)/(5:ℕ).totient)*coprimePrefix 4096 30)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap42Bin11
    change (((7:ℚ)/(7:ℕ).totient)*coprimePrefix 4096 42)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
  · have h := coprimeCap210Bin11
    change (((35:ℚ)/(35:ℕ).totient)*coprimePrefix 4096 210)^2 ≤ _
    apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_left h (by positivity)) 2).trans
    decide +kernel
#print axioms meanAxis6Bin11
end LegendreP2.Proofs.H28
