import LegendreP2.Primes.Finite

/-! The product update used in the finite part of L0b §3. The pair stores
integer endpoints for q times the incoming product. The multiplier lies
between zero and one, so both bounds propagate across block boundaries. -/
namespace LegendreP2.Primes

def stepProduct (p : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (v.1 * (p-1) / p, (v.2 * (p-1) + p-1) / p)

theorem stepProduct_correct {p : ℕ} (hp : 0 < p) {v : ℕ × ℕ} {z : ℝ}
    (hlo : (v.1 : ℝ) ≤ z) (hhi : z ≤ (v.2 : ℝ)) :
    ((stepProduct p v).1 : ℝ) ≤ z * (1-(p : ℝ)⁻¹) ∧
      z * (1-(p : ℝ)⁻¹) ≤ ((stepProduct p v).2 : ℝ) := by
  obtain ⟨lp,up⟩ := v
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : ((p-1 : ℕ) : ℝ) = (p:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hfac : 1-(p:ℝ)⁻¹ = ((p-1:ℕ):ℝ)/p := by rw [hs]; field_simp
  have facpos : 0 ≤ ((p-1:ℕ):ℝ)/(p:ℝ) := by positivity
  rw [hfac]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hlo facpos)
    rw [← mul_div_assoc, le_div_iff₀ hp']
    dsimp [stepProduct]
    exact_mod_cast Nat.div_mul_le_self (lp*(p-1)) p
  · apply le_trans (mul_le_mul_of_nonneg_right hhi facpos)
    rw [← mul_div_assoc, div_le_iff₀ hp']
    dsimp [stepProduct]
    have h := Nat.mod_lt (up*(p-1)+p-1) hp
    have e := Nat.div_add_mod (up*(p-1)+p-1) p
    have hc : up * (p-1) ≤ (up*(p-1)+p-1)/p * p := by
      rw [Nat.mul_comm ((up*(p-1)+p-1)/p) p]
      omega
    exact_mod_cast hc

def productBlock (b mask a : ℕ) (v : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => v
  | n+1 => let prev := productBlock b mask a v n
           if blockPrime b mask (a+n) then stepProduct (a+n) prev else prev

theorem productBlock_correct {b a n : ℕ} (hb : 1 ≤ b) (hn : a+n ≤ b^2+1)
    (v : ℕ × ℕ) (z : ℝ) (hl : (v.1 : ℝ) ≤ z) (hu : z ≤ (v.2 : ℝ)) :
    let P := z * ∏ i ∈ Finset.range n, if (a+i).Prime then 1-((a+i:ℕ):ℝ)⁻¹ else 1
    ((productBlock b (divisorMask b) a v n).1 : ℝ) ≤ P ∧
      P ≤ ((productBlock b (divisorMask b) a v n).2 : ℝ) := by
  dsimp only
  induction n with
  | zero => simpa [productBlock] using And.intro hl hu
  | succ n ih =>
    have h := ih (by omega)
    have hp := blockPrime_correct (n := a+n) hb (by omega)
    rw [Finset.prod_range_succ, ← mul_assoc, productBlock]
    by_cases hpr : (a+n).Prime
    · rw [ite_eq_left hpr, ite_eq_left (hp.mpr hpr)]
      exact stepProduct_correct hpr.pos h.1 h.2
    · simpa only [ite_eq_right hpr, ite_eq_right (fun e => hpr (hp.mp e)), mul_one] using h

end LegendreP2.Primes
