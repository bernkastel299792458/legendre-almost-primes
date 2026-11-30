import LegendreP2.Skeleton.Low
import LegendreP2.Interval.Exp

/-! S9 §§1,4. Partition the nineteenth frozen row into sixteen closed
quarter-slabs and bound the sieve cutoff and window length on each one. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton LegendreP2.Interval
noncomputable section

abbrev row19 : LowRow := lowRows[18]
def cellLo (i : Fin 16) : ℚ := 46 + (i.val : ℚ) / 4
def cellHi (i : Fin 16) : ℚ := cellLo i + 1/4
def cellTop : Fin 16 → ℕ :=
  ![429,444,458,474,489,506,523,540,558,577,596,616,636,657,679,702]
def cellN : Fin 16 → ℕ :=
  ![9744000000,11042000000,12512000000,14178000000,16066000000,18205000000,
    20629000000,23376000000,26489000000,30016000000,34012000000,38541000000,
    43673000000,49488000000,56077000000,63544000000]

def rowW : ℚ := (1 + 1/100000000) / (259/500) - 1

theorem row19_weight (n : ℕ) : (row19.band.kernel n).W = (rowW : ℝ) := by
  change (row19.band.U : ℝ) - (row19.band.V : ℝ) = _
  exact_mod_cast (show row19.band.U - row19.band.V = rowW by decide +kernel)

theorem row19_exp_D (n : ℕ) : (row19.band.kernel n).D = Real.exp (259/500 * logX n) := by
  change Real.exp (((259/500 : ℚ) : ℝ) * _) = _
  norm_num

theorem row19_exp_Z (n : ℕ) :
    (row19.band.kernel n).Z = Real.exp ((259/500) * (253/1000) * logX n) := by
  change Real.exp (((259/500 : ℚ) : ℝ) * _) ^ (((253/1000 : ℚ) : ℝ)) = _
  rw [← Real.exp_mul]
  congr 1
  push_cast
  ring

theorem row19_cell (n : ℕ) (hc : row19.band.Contains (logX n)) :
    ∃ i : Fin 16, (cellLo i : ℝ) ≤ logX n ∧ logX n ≤ (cellHi i : ℝ) := by
  have hl : (46 : ℝ) ≤ logX n := by exact_mod_cast hc.1
  have hu : logX n ≤ (50 : ℝ) := by
    have hh := hc.2 50 (by decide)
    exact_mod_cast hh
  rcases hu.eq_or_lt with h | h
  · refine ⟨15, ?_⟩
    rw [h]
    norm_num [cellHi,cellLo]
  let j := ⌊4 * (logX n - 46)⌋₊
  have hpos : 0 ≤ 4 * (logX n - 46) := by linarith
  have hj : j < 16 := (Nat.floor_lt hpos).2 (by norm_num; linarith)
  refine ⟨⟨j,hj⟩, ?_⟩
  have hleft := Nat.floor_le hpos
  have hright := Nat.lt_floor_add_one (4 * (logX n - 46))
  dsimp only [cellHi,cellLo,j] at *
  push_cast
  constructor <;> linarith

set_option maxRecDepth 12000 in
private theorem endpointChecks : ∀ i : Fin 16,
    (expPoint 12 ((259/500)*(253/1000)*cellHi i)).hi ≤ (cellTop i : ℚ) ∧
    (cellN i : ℚ) ≤ (expPoint 12 (cellLo i/2)).lo := by decide +kernel

theorem row19_cell_bounds (i : Fin 16) (n : ℕ) (hn : 1 ≤ n)
    (hl : (cellLo i : ℝ) ≤ logX n) (hu : logX n ≤ (cellHi i : ℝ)) :
    (row19.band.kernel n).Z ≤ (cellTop i : ℝ) ∧ (cellN i : ℝ) ≤ n := by
  obtain ⟨ht,hb⟩ := endpointChecks i
  constructor
  · rw [row19_exp_Z]
    have he := (expPoint_sound 12 ((259/500)*(253/1000)*cellHi i)).2
    push_cast at he
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by norm_num))).trans
      (he.trans (by exact_mod_cast ht))
  · have he := (expPoint_sound 12 (cellLo i/2)).1
    push_cast at he
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have heq : Real.exp (logX n/2) = n := by
      rw [logX, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
        Real.exp_log hn']
    rw [← heq]
    exact (show (cellN i : ℝ) ≤ _ by exact_mod_cast hb).trans
      (he.trans (Real.exp_le_exp.mpr (by linarith)))

end
end LegendreP2.Proofs.G23
