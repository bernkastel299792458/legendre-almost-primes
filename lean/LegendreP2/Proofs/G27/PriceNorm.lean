import LegendreP2.Proofs.G27.PriceRectangles

/-! S7 tight row. Convert the coarse table into the full R4 tail premise.
Proof of the real norm conversion adapted from G11/GridNorm. -/
noncomputable section
open Real LegendreP2.Skeleton
namespace LegendreP2.Proofs.G27.RosserPrice

/-- The cell indexed by `i` is [i+2,i+3). Numerators have denominator 2^180. -/
def UnitBounds64 (K : ℝ) (A : Fin 64 → ℕ) : Prop :=
  ∀ (i : Fin 64) (u : ℝ), ((i.val+2 : ℕ) : ℝ) ≤ u → u < ((i.val+3 : ℕ) : ℝ) →
    lossLayer K 64 u ≤ (A i : ℝ)/2^180

abbrev normCheck (a n m : ℕ) : Prop :=
  a * m * 27182818286^m * 10^15 ≤ 3 * 2^180 * n * 10000000000^m

theorem node_norm (a n m : ℕ) (hm : 0 < m) (hc : normCheck a n m) :
    (a : ℝ) / 2^180 ≤ ((n : ℝ) / 10^15) * (3 * exp (-(m : ℝ)) / m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : exp (m : ℝ) ≤ (27182818286 / 10000000000 : ℝ)^m := by
    calc
      exp (m : ℝ) = exp ((m : ℝ) * 1) := by rw [mul_one]
      _ = (exp 1)^m := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le
        (by convert Real.exp_one_lt_d9.le using 1 <;> norm_num) _
  have hr : (a : ℝ) * m * (27182818286 / 10000000000 : ℝ)^m * 10^15 ≤
      3 * 2^180 * n := by
    rw [div_pow, show (a : ℝ) * m * (27182818286^m / 10000000000^m) * 10^15 =
      ((a : ℝ) * m * 27182818286^m * 10^15) / 10000000000^m by ring,
      div_le_iff₀ (by positivity)]
    exact_mod_cast hc
  have hb : (a : ℝ) * m * exp m * 10^15 ≤ 3 * 2^180 * n := by
    calc
      _ ≤ (a : ℝ) * m * (27182818286 / 10000000000 : ℝ)^m * 10^15 := by gcongr
      _ ≤ _ := hr
  rw [Real.exp_neg, div_le_iff₀ (by positivity : (0 : ℝ) < 2^180)]
  rw [show ((n : ℝ) / 10^15) * (3 * (exp (m : ℝ))⁻¹ / m) * 2^180 =
      (3 * 2^180 * n) / ((m : ℝ) * exp m * 10^15) by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  apply (le_div_iff₀ (by positivity)).2
  simpa only [mul_assoc] using hb

theorem cell_majorant (u v : ℝ) (hu : 2 ≤ u) (hv : 3 ≤ v) (huv : u ≤ v) :
    3 * exp (-v) / v ≤ rosserH u := by
  have he := exp_le_exp.mpr (neg_le_neg huv)
  have hv0 : 0 < v := by linarith
  have hshort : 3 * exp (-v) / v ≤ exp (-u) := by
    apply (div_le_iff₀ hv0).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (exp_pos (-u)).le]
  unfold rosserH
  split_ifs with h2 h3
  · simpa only [le_antisymm h2 hu] using hshort
  · exact hshort
  · calc
      _ ≤ 3 * exp (-u) / v := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) huv

/-- A checked integer inequality at each right endpoint converts the real
left-rectangle bounds into the norm hypothesis in `envelope_tail`. -/
theorem norm64_of_unit_bounds (K : ℝ) (A : Fin 64 → ℕ) (n : ℕ)
    (hc : ∀ i : Fin 64, normCheck (A i) n (i.val+3))
    (hcell : UnitBounds64 K A) :
    ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ ((n : ℝ)/10^15) * rosserH u := by
  intro u hu
  by_cases h66 : u < 66
  · have hu0 : 0 ≤ u := by linarith
    have hlo : 2 ≤ ⌊u⌋₊ := Nat.le_floor hu
    have hhi : ⌊u⌋₊ < 66 := (Nat.floor_lt hu0).mpr (by exact_mod_cast h66)
    let i : Fin 64 := ⟨⌊u⌋₊-2, by omega⟩
    have hleft : i.val+2 = ⌊u⌋₊ := by dsimp [i]; omega
    have hright : i.val+3 = ⌊u⌋₊+1 := by omega
    have hl : ((i.val+2 : ℕ) : ℝ) ≤ u := by rw [hleft]; exact Nat.floor_le hu0
    have hr : u < ((i.val+3 : ℕ) : ℝ) := by
      rw [hright, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one u
    exact (hcell i u hl hr).trans <| (node_norm (A i) n _ (by omega) (hc i)).trans <|
      mul_le_mul_of_nonneg_left (cell_majorant u _ hu (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val]) hr.le)
        (by positivity)
  · rw [lossLayer_cutoff K 64 u (by norm_num; linarith)]
    have h : 0 ≤ rosserH u := by
      unfold rosserH
      split_ifs <;> positivity
    positivity

end LegendreP2.Proofs.G27.RosserPrice
