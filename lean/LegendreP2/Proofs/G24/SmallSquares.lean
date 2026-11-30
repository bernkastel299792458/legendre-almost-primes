import LegendreP2.Skeleton.Low

/-! S9 PROOF §6, small prime squares in the quotient wheel.
The multiples of a fixed square in the open window start at or after the
first admissible quotient and occupy at most the rounded-up block width. -/

namespace LegendreP2.Proofs.G24

open LegendreP2.Skeleton Finset

theorem coprime_of_sift (M m : ℕ) (z : ℝ) (hM : 0 < M) (hm : m ≠ 0)
    (hp : ∀ q ∈ M.primeFactors, (q : ℝ) < z)
    (hs : ∀ q ∈ m.primeFactors, z ≤ (q : ℝ)) : m.Coprime M := by
  apply Nat.coprime_of_dvd
  intro q hq hqm hqM
  exact (hp q (Nat.mem_primeFactors.mpr ⟨hq, hqM, hM.ne'⟩)).not_ge
    (hs q (Nat.mem_primeFactors.mpr ⟨hq, hqm, hm⟩))

theorem smallSquare_card (wheel : type_of% Skeleton.wheelCap_sound)
    (n M p : ℕ) (hM : 0 < M) (hp : 0 < p) :
    ((squareWindow n).filter fun m => p ^ 2 ∣ m ∧ m.Coprime M).card ≤
      wheelCap M ((2 * n + p ^ 2 - 1) / p ^ 2) := by
  let d := p ^ 2
  have hd : 0 < d := pow_pos hp _
  let s := (n ^ 2 + 1) ⌈/⌉ d
  let B := (2 * n + d - 1) / d
  have hs : n ^ 2 + 1 ≤ d * s := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  have hB : 2 * n ≤ d * B := (ceilDiv_le_iff_le_mul hd).mp (by rfl : 2 * n ⌈/⌉ d ≤ B)
  have hlow {m : ℕ} (hw : m ∈ squareWindow n) (hdiv : d ∣ m) :
      s ≤ m / d := by
    apply (ceilDiv_le_iff_le_mul hd).mpr
    rw [Nat.mul_div_cancel_left' hdiv]
    exact (mem_Ioo.mp hw).1
  apply le_trans _ (wheel M B s hM)
  apply card_le_card_of_injOn (fun m => m / d - s)
  · intro m hm
    obtain ⟨hw, hdiv, hcop⟩ := mem_filter.mp hm
    have hdiv' : d ∣ m := hdiv
    have lo := hlow hw hdiv'
    have hi : m ≤ n ^ 2 + 2 * n := (window_end n m).mp (mem_Ioo.mp hw).2
    have prod := Nat.mul_div_cancel_left' hdiv'
    have bound : m / d < s + B := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [prod, Nat.mul_add]
      omega
    have hc : (m / d).Coprime M := by
      rw [← prod] at hcop
      exact (Nat.coprime_mul_iff_left.mp hcop).2
    have fits : m / d - s < B := by omega
    exact mem_filter.mpr ⟨mem_range.mpr fits, by rwa [Nat.sub_add_cancel lo]⟩
  · intro m hm m' hm' he
    obtain ⟨hw, hdiv, _⟩ := mem_filter.mp hm
    obtain ⟨hw', hdiv', _⟩ := mem_filter.mp hm'
    have lo := hlow hw hdiv
    have lo' := hlow hw' hdiv'
    change m / d - s = m' / d - s at he
    have eq : m / d = m' / d := by omega
    calc
      m = d * (m / d) := (Nat.mul_div_cancel_left' hdiv).symm
      _ = d * (m' / d) := congrArg (d * ·) eq
      _ = m' := Nat.mul_div_cancel_left' hdiv'

end LegendreP2.Proofs.G24
