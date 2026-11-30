import LegendreP2.Proofs.G27.MarkedShellCounts

/-! S7 FOURIER_PROOF §4. Supply the exact occupied prime-shell count
of the truncated last block and the full-axis small-denominator count. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

theorem markedShells_boxes (i : Fin 15) (n : ℕ) (hc : tightRow.Contains (logX n)) :
    markedShells i n ⊆ range (if i.val=14 then 1 else 3) := by
  by_cases h : i.val=14
  · rw [if_pos h]
    have hi : i = (⟨14,by decide⟩ : Fin 15) := Fin.ext h
    have rlo : markedBlockLo i = 11/60 := by subst i; decide +kernel
    have rhi : markedBlockHi i = 37/200 := by subst i; decide +kernel
    intro j hj
    obtain ⟨p,hJ,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hg⟩ := mem_filter.mp hJ
    obtain ⟨hl,hr⟩ := markedPrime_between n p ha hc
    rw [hg] at hl hr
    have hp := (Nat.mem_primesBelow.mp (mem_filter.mp ha).1).2.pos
    have hL : logX n ≤ 340 := by
      simpa only [Rat.cast_ofNat] using hc.2 (340:ℚ) (by rfl)
    have hdelta : (13/25:ℝ)*(1/600)*logX n < Real.log 2 := by
      linarith only [hL,Real.log_two_gt_d9]
    have h2 : Real.exp ((13/25)*(1/600)*logX n) < 2 := by
      simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using Real.exp_lt_exp.mpr hdelta
    have ht : markedPrimeTop i n < (p:ℝ)*2 := by
      calc
        _ = tightRow.cut n (markedBlockLo i)*Real.exp ((13/25)*(1/600)*logX n) := by
          rw [markedPrimeTop,tight_cut_at,tight_cut_at,rlo,rhi,←Real.exp_add]
          push_cast
          congr 1
          ring
        _ < tightRow.cut n (markedBlockLo i)*2 := mul_lt_mul_of_pos_left h2
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (by norm_num)
    apply mem_range.mpr
    by_contra! hbad
    have hpow : (2:ℝ) ≤ 2^denShell (markedPrimeTop i n) p := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hbad
    have hd := (le_div_iff₀ (by positivity)).mp (denShell_spec hp hr.le).2
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg p)).trans hd)) ht
  · simpa [h] using markedShells_subset i n hc

theorem markedShell_inputs (pe : LegendreInputs.PrimeEstimates)
    (i : Fin 15) (n : ℕ) (hc : tightRow.Contains (logX n)) (N : ℕ → ℕ)
    (hN : ∀ j ∈ markedShells i n, N j ≤ (denSlice (markedBlockPrimes i n) (markedPrimeTop i n) j).card) :
    (∀ j ∈ markedShells i n, 2 ≤ denTop (markedPrimeTop i n) j) ∧
    (∀ j ∈ markedShells i n, (N j:ℝ)/denTop (markedPrimeTop i n) j ≤ (markedCountRate i:ℝ)) ∧
    (∑ j ∈ markedShells i n,(N j:ℝ)) ≤ markedPrimeTop i n := by
  let J := markedBlockPrimes i n
  let V := markedPrimeTop i n
  let E := markedShells i n
  have hv (j : ℕ) (hj : j ∈ E) : 2 ≤ denTop V j := by
    obtain ⟨p,hp,hp'⟩ := mem_image.mp hj
    exact (marked_shell_axis i n hc j p (mem_filter.mpr ⟨hp,hp'⟩)).1
  refine ⟨hv,?_,?_⟩
  · intro j hj
    have hv' : 0 < denTop V j := lt_of_lt_of_le (by norm_num) (hv j hj)
    have hc1 : (N j:ℝ) ≤ ((denSlice J V j).card:ℝ) := by exact_mod_cast hN j hj
    have hc2 := (hc1.trans (markedShellCount pe i n hc j hj)).trans
      (mul_le_mul_of_nonneg_left (markedCountRate_bound i) hv'.le)
    exact (div_le_iff₀ hv').mpr (by simpa only [mul_comm] using hc2)
  · have hc1 := sum_le_sum (fun j hj => (show (N j:ℝ) ≤ ((denSlice J V j).card:ℝ)
        by exact_mod_cast hN j hj))
    have hparts : (∑ j ∈ E,((denSlice J V j).card:ℝ)) = J.card := by
      simpa [denSlice] using (sum_fiberwise_of_maps_to (s:=J) (t:=E) (g:=denShell V)
        (fun p hp => mem_image_of_mem (denShell V) hp) (fun _ => (1:ℝ)))
    have hs : J ⊆ Icc 1 ⌊V⌋₊ := by
      intro p hr
      obtain ⟨ha,hg⟩ := mem_filter.mp hr
      have hp := (Nat.mem_primesBelow.mp (mem_filter.mp ha).1).2
      have hcut := (markedPrime_between n p ha hc).2
      rw [hg] at hcut
      exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor hcut.le⟩
    have hj : J.card ≤ ⌊V⌋₊ := by simpa [Nat.card_Icc] using card_le_card hs
    have hV : 0 ≤ V := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
    exact (hc1.trans_eq hparts).trans ((Nat.cast_le.mpr hj).trans (Nat.floor_le hV))

end LegendreP2.Proofs.G27
