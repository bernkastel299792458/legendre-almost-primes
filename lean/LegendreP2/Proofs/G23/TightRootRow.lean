import LegendreP2.Proofs.G23.TightGeometry
import LegendreP2.Proofs.G23.TightRootSieve

/-! S9 §4, nineteenth row. A third-order lower sieve with an exact
eight-prime wheel pays the frozen root price on every quarter-slab. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton
noncomputable section

private def wheel19 : List ℕ := [2,3,5,7,11,13,17,19]
private def largePrimes (i : Fin 16) : List ℕ :=
  (List.range (cellTop i)).filter fun q => decide (19 < q ∧ q.Prime)
private def main19 (i : Fin 16) : ℚ := (bonMain wheel19 (largePrimes i)).three
private def err19 (i : Fin 16) : ℚ := (bonError wheel19 (largePrimes i)).three
private abbrev price : ℚ := 24537047/12500000
private def densityNeeded (i : Fin 16) : ℚ := price / (rowW * (259/500) * cellLo i)

set_option maxRecDepth 16000 in
private theorem credit : ∀ i : Fin 16,
    0 < cellLo i ∧ densityNeeded i ≤ main19 i ∧
    err19 i ≤ ((1-11/50)* (2 * (cellN i : ℚ))) * (main19 i - densityNeeded i) := by
  decide +kernel

private theorem primes19 (i : Fin 16) (q : ℕ) (hq : q ∈ largePrimes i ++ wheel19) : q.Prime := by
  rcases List.mem_append.mp hq with h | h
  · exact (of_decide_eq_true (List.mem_filter.mp h).2).2
  · have hw : ∀ q ∈ wheel19, Nat.Prime q := by decide +kernel
    exact hw q h

set_option maxRecDepth 6000 in
private theorem distinct19 : ∀ i : Fin 16, (largePrimes i ++ wheel19).Nodup := by decide +kernel

private theorem cover19 (i : Fin 16) (q : ℕ) (hp : q.Prime) (hq : q < cellTop i) :
    q ∈ largePrimes i ++ wheel19 := by
  rw [List.mem_append]
  by_cases hs : 19 < q
  · exact Or.inl (List.mem_filter.mpr ⟨List.mem_range.mpr hq, decide_eq_true ⟨hs,hp⟩⟩)
  · right
    have h₁ : q ≤ 19 := by omega
    interval_cases q <;> norm_num [wheel19] at *

theorem row19_root (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (n : ℕ) (hn : 1 ≤ n) (hc : row19.band.Contains (logX n)) :
    row19.band.unitMass n * (24537047/12500000 : ℚ) ≤
      weightedTotal n row19.band.delta (rootPart (row19.band.kernel n)) := by
  obtain ⟨i,hl,hu⟩ := row19_cell n hc
  obtain ⟨hz,hnlo⟩ := row19_cell_bounds i n hn hl hu
  obtain ⟨hl₀,hm,he⟩ := credit i
  have hw : (0:ℝ) < (rowW:ℝ) := by exact_mod_cast (show 0 < rowW by decide +kernel)
  have hl' : (0:ℝ) < (cellLo i:ℝ) := by exact_mod_cast hl₀
  have hd : (0:ℝ) < 259/500 * (cellLo i:ℝ) := by positivity
  have hδ : (row19.band.delta : ℝ) = 11/50 := by
    change ((11/50 : ℚ) : ℝ) = _
    norm_num
  have h₁ := (bonBounds residue smooth n (11/50) (by omega) (by norm_num)
    wheel19 (largePrimes i) (primes19 i) (distinct19 i) 1 (by decide)).2.2.2
  have h₂ := divSiftMass_le_siftIndicator n (11/50) (largePrimes i ++ wheel19)
    (row19.band.kernel n).Z (fun q hp hq => cover19 i q hp (by exact_mod_cast hq.trans_le hz))
  simp only [Nat.cast_one,div_one] at h₁
  change (1-11/50)*(2*(n:ℝ))*(main19 i:ℝ)-(err19 i:ℝ) ≤ _ at h₁
  have hdiff : (0:ℝ) ≤ (main19 i:ℝ)-(densityNeeded i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hm)
  have he' : (err19 i:ℝ) ≤ ((1-11/50)*(2*(cellN i:ℝ))) *
      ((main19 i:ℝ)-(densityNeeded i:ℝ)) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 he
  have hc' := mul_le_mul_of_nonneg_right
    (show (1-(11:ℝ)/50)*(2*cellN i) ≤ (1-11/50)*(2*n) by linarith only [hnlo]) hdiff
  have hs : (1-11/50)*(2*(n:ℝ))*(densityNeeded i:ℝ) ≤
      weightedTotal n (11/50) (fun m => siftIndicator m (row19.band.kernel n).Z) := by
    linarith only [he',hc',h₁,h₂]
  have hscaled := mul_le_mul_of_nonneg_left hs hw.le
  have heq : (densityNeeded i:ℝ) = (price:ℝ)/((rowW:ℝ)*(259/500)*(cellLo i:ℝ)) := by
    simp [densityNeeded]
  rw [heq] at hscaled
  have hsum : weightedTotal n row19.band.delta (rootPart (row19.band.kernel n)) =
      (rowW:ℝ) * weightedTotal n (11/50) (fun m => siftIndicator m (row19.band.kernel n).Z) := by
    simp only [weightedTotal,rootPart,row19_weight,hδ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hsum]
  apply le_trans _ hscaled
  have ht : (row19.band.tau:ℝ) = 259/500 := by
    change ((259/500 : ℚ) : ℝ) = _
    norm_num
  rw [BandRow.unitMass,hδ,ht]
  change _ * (price:ℝ) ≤ _
  calc
    _ ≤ ((1-11/50)*(2*(n:ℝ)) / (259/500*(cellLo i:ℝ))) * (price:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num [price])
      apply div_le_div_of_nonneg_left (by positivity) hd
      exact mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = _ := by field_simp [ne_of_gt hw,ne_of_gt hl']

end
end LegendreP2.Proofs.G23
