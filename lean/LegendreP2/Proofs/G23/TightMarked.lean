import LegendreP2.Proofs.G23.TightMarkedSieveData
import LegendreP2.Proofs.G23.TightMarkedGeometry
import LegendreP2.Proofs.G23.TightRootUnion
import LegendreP2.Proofs.G23.Marked

/-! S9 §4, row 19. The base wheel is exact, the middle primes use a
third-order lower bound, and the remaining primes are charged with the
second-order upper bound on the same marked quotient window. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton
noncomputable section

private theorem mass_refine (H H₀ D d E : ℝ) (h0 : 0 < H₀) (hH : H₀ ≤ H) (hE : 0 ≤ E) :
    H*(D/d - E/H₀) ≤ H/d*D - E := by
  have hx : E ≤ H*(E/H₀) := by
    rw [← mul_div_assoc, le_div_iff₀ h0, mul_comm E]
    exact mul_le_mul_of_nonneg_right hH hE
  calc
    _ = H/d*D - H*(E/H₀) := by ring
    _ ≤ _ := sub_le_sub_left hx _

theorem mark_quotient (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : Fin 16) (n : ℕ) (hn : 1 ≤ n)
    (hl : (cellLo i : ℝ) ≤ logX n) (hu : logX n ≤ (cellHi i : ℝ))
    (p : ℕ) (hp : p ∈ markPrimes i) :
    (1-(11/50:ℝ))*(2*n)*(markShare i p : ℝ) ≤
      weightedTotal n row19.band.delta (divisorTarget p (row19.band.kernel n).Z) := by
  have hpr := (mark_band_weight i n hl hu p hp).1
  have ⟨ht,hn'⟩ := row19_cell_bounds i n hn hl hu
  have hδ : (0:ℝ) < 11/50 ∧ (11/50:ℝ) ≤ 1/2 := by norm_num
  have hprec : ∀ q ∈ markB ++ markA, Nat.Prime q := by decide +kernel
  have hnodup : (markB ++ markA).Nodup := by decide +kernel
  have hlarge : ∀ q ∈ markC i, q.Prime ∧ q ∉ markB ++ markA := by
    intro q hq
    obtain ⟨hq0, hq1⟩ := Finset.mem_filter.mp hq
    refine ⟨(Finset.mem_filter.mp hq0).2, ?_⟩
    have hsmall : ∀ j ∈ markB ++ markA, j ≤ 103 := by decide +kernel
    exact fun h => hq1.not_ge (hsmall _ h)
  have h := bonUnionBound residue smooth n (11/50) (by omega) hδ markA markB
    hprec hnodup (markC i) hlarge p hpr.pos
  have hχ := divSiftMass_le_quotient n (11/50) ((markC i).toList ++ (markB ++ markA))
    p (row19.band.kernel n).Z (fun q hq hqZ => cover_mark i q hq
      (Nat.cast_lt.mp (hqZ.trans_le ht)))
  have hnorm : (row19.band.delta:ℝ) = 11/50 := by
    change ((11/50:ℚ):ℝ) = _
    norm_num
  rw [hnorm]
  apply le_trans _ (h.trans hχ)
  obtain ⟨hD,hE⟩ := mark_sieve_receipt i
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hD) (by positivity))
    (Rat.cast_le.mpr hE))
  have posN : ∀ j : Fin 16, 0 < cellN j := by decide +kernel
  unfold markShare
  push_cast
  apply mass_refine
  · have hposN : (0:ℝ) < cellN i := by exact_mod_cast posN i
    positivity
  · linarith
  · positivity

theorem tightMarked (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (n : ℕ) (hn : 1 ≤ n) (hc : row19.band.Contains (logX n)) :
    row19.band.unitMass n * (10583839/100000000 : ℚ) ≤
      weightedTotal n row19.band.delta (markedPart (row19.band.kernel n)) := by
  obtain ⟨i,hl,hu⟩ := row19_cell n hc
  set H : ℝ := (1-11/50)*(2*n)
  have selected := marked_subsum_lower n row19.band.delta (row19.band.kernel n) (markPrimes i)
    (fun p => (markWeight i p : ℝ)) (fun p => H*(markShare i p : ℝ))
    (fun p hp => by
      obtain ⟨h₁,h₂,h₃,_⟩ := mark_band_weight i n hl hu p hp
      exact ⟨h₁,h₂,h₃⟩)
    (low_weight_nonneg row19 (List.getElem_mem ..) n hc)
    (fun p hp => (mark_band_weight i n hl hu p hp).2.2.2)
    (mark_quotient residue smooth i n hn hl hu)
  apply le_trans _ selected
  let S := ∑ p ∈ markPrimes i, markWeight i p*markShare i p
  have hsum : (∑ p ∈ markPrimes i, (markWeight i p:ℝ)*(H*(markShare i p:ℝ))) = H*(S:ℝ) := by
    simp only [S, Rat.cast_sum,Rat.cast_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  have S0 : 0 ≤ S :=
    Finset.sum_nonneg fun p hp => mul_nonneg
      (Rat.cast_nonneg.mp (mark_band_weight i n hl hu p hp).2.2.2.1)
      (mark_nonnegative i p hp)
  have htar : ((10583839/100000000:ℚ):ℝ) ≤ (259/500*(cellLo i:ℝ))*(S:ℝ) := by
    have hq := (Rat.cast_le (K := ℝ)).mpr (mark_prices i)
    change ((10583839/100000000:ℚ):ℝ) ≤ (((259/500*cellLo i)*S:ℚ):ℝ) at hq
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hq
  have hL : 0 < (259/500:ℝ)*logX n := by
    have h0 : ∀ j : Fin 16, (0:ℚ) < cellLo j := by decide +kernel
    have h1 := (Rat.cast_pos.mpr (h0 i)).trans_le hl
    positivity
  have hmass : row19.band.unitMass n = H/((259/500)*logX n) := by
    change (1-((11/50:ℚ):ℝ))*(2*n)/(((259/500:ℚ):ℝ)*logX n) = _
    norm_num [H]
  rw [hmass, div_mul_eq_mul_div, div_le_iff₀ hL]
  calc
    _ ≤ H * ((259/500*logX n)*(S:ℝ)) := mul_le_mul_of_nonneg_left
      (htar.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num))
        (Rat.cast_nonneg.mpr S0))) (by dsimp [H]; positivity)
    _ = _ := by ring

end
end LegendreP2.Proofs.G23
