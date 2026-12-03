import LegendreP2.Proofs.G15.Classes

/-! S7 JOINT_PROOF §IV. Check a maximum prefix mean over the sixteen
squarefree wheel classes using short prefixes and the affine tail. -/
namespace LegendreP2.Proofs.H28
open Finset

def classPrefix (v : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ d ∈ (210:ℕ).divisors, v d * G15.coprimePrefix (N/d)

def classSlope (v : ℕ → ℚ) : ℚ :=
  ∑ d ∈ (210:ℕ).divisors, v d*(8/(35*d))

def classOffset (v : ℕ → ℚ) : ℚ :=
  ∑ d ∈ (210:ℕ).divisors, v d*(53/35)

theorem classPrefix_bound (v : ℕ → ℚ) (nonneg : ∀ d ∈ (210:ℕ).divisors, 0 ≤ v d)
    (N : ℕ) : classPrefix v N ≤ classSlope v*N + classOffset v := by
  unfold classPrefix classSlope classOffset
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have dp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by decide : 0<210)
  have dq : (0:ℚ) < d := by exact_mod_cast dp
  have low : ((N/d:ℕ):ℚ) ≤ (N:ℚ)/d := by
    apply (le_div_iff₀ dq).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  have count : 35*(G15.coprimePrefix (N/d):ℚ) ≤ 8*((N/d:ℕ):ℚ)+53 := by
    exact_mod_cast (G15.coprimePrefix_band (N/d)).1
  have c : (G15.coprimePrefix (N/d):ℚ) ≤ 8/(35*d)*N + 53/35 := by
    rw [show (8:ℚ)/(35*d)*N=8/35*(N/d) by ring]
    linarith only [count,low]
  exact (mul_le_mul_of_nonneg_left c (nonneg d hd)).trans_eq (by ring)

theorem classPrefix_all (v : ℕ → ℚ) (cap : ℚ) (threshold : ℕ)
    (nonneg : ∀ d ∈ (210:ℕ).divisors, 0 ≤ v d) (slope : classSlope v ≤ cap)
    (tail : classOffset v ≤ (cap-classSlope v)*threshold)
    (short : ∀ i : Fin threshold, classPrefix v i.val ≤ cap*i.val) (N : ℕ) :
    classPrefix v N ≤ cap*N := by
  by_cases h : N < threshold
  · exact short ⟨N,h⟩
  · have hN : (threshold:ℚ) ≤ N := by exact_mod_cast le_of_not_gt h
    have bound := tail.trans (mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr slope))
    exact (classPrefix_bound v nonneg N).trans (by linarith only [bound])

#print axioms classPrefix_all
end LegendreP2.Proofs.H28
