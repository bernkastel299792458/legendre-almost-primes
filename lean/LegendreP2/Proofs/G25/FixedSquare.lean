import LegendreP2.Proofs.G25.FixedSquareData
import LegendreP2.Proofs.G25.FixedDomain
import LegendreP2.Proofs.G25.SquareCrude

/-! S9 §5. A fixed (1200,600) square pays sixteen consecutive frozen
heights on the tight row. The amplitude, Gram term, actual signed error
and all residual pair costs refer to the same prime and window. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private theorem price (h q ell G E height : ℝ) (hh : 0 < h) (hq : 0 < q)
    (hl : 0 < ell) (hu : ell ≤ 259/10) (hg : 831/100 ≤ G)
    (hsize : q/h ≤ 1/20000000) (he : E ≤ q/(4*(11/50)*h)*(1200^2/2)^2)
    (hheight : 217/100 ≤ height) :
    (685/1000) * (((1-11/50)*h/q)/G + E) ≤ ((1-11/50)*h/ell)*height/q := by
  have hgp : 0 < G := by linarith
  have hsq := pow_le_pow_left₀ (div_nonneg hq.le hh.le) hsize 2
  have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 831/100) hg
  have ha : (685/1000) * (1/G + (q/h)^2 * ((1200^2/2)^2 / (4*(11/50)*(1-11/50)))) ≤
      (217/100) / (259/10) := by linarith only [hsq,hinv]
  have hb := mul_le_mul ha hu hl.le (by norm_num : (0:ℝ) ≤ (217/100)/(259/10))
  have hc : (685/1000) * (1/G + (q/h)^2 * ((1200^2/2)^2 / (4*(11/50)*(1-11/50)))) *
      ell ≤ height := hb.trans (by nlinarith only [hheight])
  let scale := (1-(11:ℝ)/50)*h/(q*ell)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  calc
    _ ≤ (685/1000) * (((1-11/50)*h/q)/G + q/(4*(11/50)*h)*(1200^2/2)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right he _) (by norm_num)
    _ = scale * ((685/1000)*(1/G + (q/h)^2*((1200^2/2)^2/(4*(11/50)*(1-11/50))))*ell) := by
      dsimp [scale]; field_simp <;> ring
    _ ≤ scale * height := mul_le_mul_of_nonneg_left hc hscale
    _ = _ := by dsimp [scale]; field_simp <;> ring

theorem fixed46Square_paid (table : type_of% lowTableChecks)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (sq : SelbergAPI) {j c : ℕ} (hj : 21 ≤ j ∧ j ≤ 36)
    (he : (packedRow 18).codes[j]? = some c) (n : ℕ) (hn : 1 ≤ n)
    (hc : fixed46Row.Contains (logX n)) : singletonPaid fixed46Row n (rowStep 18 c) := by
  let r := fixed46Row
  let k := r.kernel n
  let e := rowStep 18 c
  have tab := table (frozenRow 18) (List.getElem_mem ..)
  obtain ⟨hk,_,_⟩ := geom r n hn hc tab.1 (degree _ _ tab.2.1)
  have hδ : r.delta = 11/50 := by decide +kernel
  have hd : (r.delta:ℝ) = 11/50 := by rw [hδ]; norm_num
  have hdh : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by rw [hd]; norm_num
  intro q hpq hcut
  have hq : InCell r n e q := ⟨hpq,hcut⟩
  have h := fixed46Common_of_index hj he n q hn hc hq
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hpq)
  obtain ⟨hz,hy⟩ := cell_outer_domain _ _ n q c frozen_check19 (List.mem_of_getElem? he) hk hpq hcut
  have hqpos := Nat.cast_pos (α := ℝ).mpr hp.pos
  have hsplit := charge_le_square_and_pairs sq r n q hk ⟨hp,hz,hy⟩ 1200 600 (685/1000)
    (by norm_num) ⟨by norm_num,h.cut⟩ h.amp
  have hpair : quotientMass r n q (residualPairs k q 1200 600 (685/1000)) = 0 := by
    rw [residualPairs_price r n q hp.pos hk hy 1200 600 _ h.amp]
    exact sum_eq_zero (fun p hm => by rw [fixedSquare_pair_zero k q p h.z (h.weight p) hm, zero_mul])
  rw [hpair, add_zero, squarePart_price sq r n q hn hp.pos ⟨hdh.1.le,hdh.2⟩
    1200 600 (685/1000) (by norm_num)] at hsplit
  apply hsplit.trans
  have hE := (le_abs_self _).trans (squarePhase_le_crude sq r n q hn hp.pos hdh
    1200 (by decide) 600)
  rw [hd] at hE
  unfold BandRow.unitMass
  rw [hd]
  apply price _ _ _ _ _ _ (by positivity) hqpos
    ((by norm_num : (0:ℝ) < 119/5).trans_le h.ellLo) h.ellHi fixedSquare_gram h.size _ h.height
  exact_mod_cast hE

end
end LegendreP2.Proofs.G25
