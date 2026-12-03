import LegendreP2.Proofs.H28.MomentClasses

/-! S7 JOINT_PROOF §I. Retain the squarefree condition at 11 when
estimating each of the sixteen small-prime classes. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G15 Finset
noncomputable section

def wheel11 (d n : ℕ) :=
  wheelValue 0 d n + (if 11 ∣ n then (1/5:ℝ)*wheelValue 0 d n else 0) -
    (if 121 ∣ n then (6/5:ℝ)*wheelValue 0 d n else 0)

private theorem prefixBand (d N t : ℕ) (hd : d ∣ 210) (ht : 0 < t) :
    let A := classWeight 0 d * 8/(35*d)
    let B := classWeight 0 d * 53/35
    A*(N:ℝ)/t - B ≤ positivePrefix (wheelValue 0 d) (N/t) ∧
    positivePrefix (wheelValue 0 d) (N/t) ≤ A*(N:ℝ)/t + B := by
  dsimp only
  rw [wheel_prefix_count _ _ _ hd, Nat.div_div_eq_div_mul]
  let k := N/(t*d)
  have hp := Nat.mul_pos ht (Nat.pos_of_dvd_of_pos hd (by decide))
  have hpos : (0:ℝ) < (t*d:ℕ) := by exact_mod_cast hp
  have lo : (k:ℝ) ≤ (N:ℝ)/(t*d:ℕ) := (le_div_iff₀ hpos).mpr (by exact_mod_cast Nat.div_mul_le_self N (t*d))
  have hi : (N:ℝ)/(t*d:ℕ) < k+1 := (div_lt_iff₀ hpos).mpr (by
    exact_mod_cast (show N < (k+1)*(t*d) by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ N hp))
  obtain ⟨up,down⟩ := coprimePrefix_band k
  have up' : 35*(coprimePrefix k:ℝ) ≤ 8*(k:ℝ)+53 := by exact_mod_cast up
  have down' : 8*(k:ℝ) ≤ 35*(coprimePrefix k:ℝ)+45 := by exact_mod_cast down
  have e : classWeight 0 d * 8/(35*d) * N / t =
      classWeight 0 d * ((8/35)*((N:ℝ)/(t*d:ℕ))) := by push_cast; ring
  rw [e]
  have A := weight_pos 0 d
  constructor
  · have m := mul_le_mul_of_nonneg_left (by linarith only [hi,down'] :
        (8/35:ℝ)*((N:ℝ)/(t*d:ℕ)) - 53/35 ≤ coprimePrefix k) A
    linarith only [m]
  · have m := mul_le_mul_of_nonneg_left (by linarith only [lo,up'] :
        (coprimePrefix k:ℝ) ≤ (8/35)*((N:ℝ)/(t*d:ℕ)) + 53/35) A
    linarith only [m]

theorem wheel11Base (d N : ℕ) (hd : d ∣ 210) :
    (∑ n ∈ Icc 1 N, wheel11 d n) ≤
      ((122/121:ℝ)*classWeight 0 d*8/(35*d))*N +
      ((12/5:ℝ)*classWeight 0 d*53/35)*Real.sqrt N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have multi (p : ℕ) (hp : 0 < p) (hc : p.Coprime 210) (c : ℝ) :
      (∑ n ∈ Icc 1 N, if p ∣ n then c*wheelValue 0 d n else 0) =
      c * positivePrefix (wheelValue 0 d) (N/p) := by
    rw [← sum_filter, sum_on_multiples _ _ _ hp]
    simp_rw [wheel_invar _ _ _ _ hc]
    rw [← mul_sum,prefix_Icc]
  simp only [wheel11, sum_sub_distrib, sum_add_distrib]
  rw [multi 11 (by decide) (by decide),multi 121 (by decide) (by decide),prefix_Icc]
  have h1 := (prefixBand d N 1 hd (by decide)).2
  have h2 := (prefixBand d N 11 hd (by decide)).2
  have h3 := (prefixBand d N 121 hd (by decide)).1
  simp only [Nat.div_one,Nat.cast_one,div_one,Nat.cast_ofNat] at h1 h2 h3
  have s : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have fee : 0 ≤ (12/5:ℝ)*classWeight 0 d*53/35 := by have := weight_pos 0 d; positivity
  have e := mul_le_mul_of_nonneg_left s fee
  apply (sub_le_sub (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 1/5)))
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 6/5))).trans
  calc
    _ = (122/121*classWeight 0 d*8/(35*d))*N + (12/5*classWeight 0 d*53/35)*1 := by ring
    _ ≤ _ := add_le_add_right e _

#print axioms wheel11Base
end
end LegendreP2.Proofs.H28
