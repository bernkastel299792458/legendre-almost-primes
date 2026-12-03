import LegendreP2.Proofs.G27.HybridWitness
import LegendreP2.Proofs.G27.HardSupport
import LegendreP2.Proofs.G27.PriceQueries

/-! S8, positive marked lower sieve. The normalized quotient bound uses the
same lower-tree witness for its density and modulus support. Its argument
allows the absolute error of a smooth or hard window. -/
noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

/-- An actual quotient window above the hybrid cutoff, for a fixed sieve ratio.
The error is expressed relative to its marked prime, so the heights in the
subsequent Abel sum are reciprocal-prime heights. -/
theorem markedQuotientLower (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (δ z Y E s loss A amp K : ℝ) (hδ : 0 ≤ δ ∧ δ ≤ 1/2)
    (hz : 463181 < z) (hY : 100 ≤ Y) (hs : 2 ≤ s)
    (hratio : Real.log Y = s * Real.log z)
    (hEuler : E ≤ Real.log z * oddEuler z) (hloss : loss ≤ 1)
    (hprice : ∀ j, layerSum .lower (100027/100000) s j ≤ loss)
    (hK : 0 ≤ K) (hbound : roughModuliCount z (0.10331*Y) ≤ K*Y)
    (hlevel : (p:ℝ)*Y ≤ n*A)
    (hamp : modulusAmplitude n p δ (0.10331*Y) ≤ amp) :
    ((1-δ) * (2*n) / 2) * (E / Real.log z) * (1-loss) -
      n * (K*A*amp) ≤ (p:ℝ) * quotientSift n δ p z := by
  have hzp : 0 < z := by linarith
  have hyp : 0 < Y := by linarith
  have hlog := Real.log_pos (by linarith : 1 < z)
  have hx : Real.log Y / Real.log z = s := (div_eq_iff hlog.ne').mpr hratio
  have hroot : z ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    apply (Real.log_le_log_iff (sq_pos_of_pos hzp) hyp).mp
    rw [Real.log_pow, hratio]
    push_cast
    exact mul_le_mul_of_nonneg_right hs hlog.le
  obtain ⟨t, hc, hb⟩ := hybridLossWitness pe rs .lower z Y hz (by linarith)
    (fun _ => hroot) (by simpa [hx] using hs)
  rw [hx] at hb
  have hE : 0 ≤ oddEuler z := by
    unfold oddEuler
    apply Finset.prod_nonneg
    intro q hq
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq' |>.trans_eq (by norm_num))
  have hf := rs.failure .lower (oddPrimes z) t Y (fun _ h => (Finset.mem_filter.mp h).2.1)
  change densityMain .lower (oddPrimes z) t Y = oddEuler z + (-1)*_ at hf
  have hdens : E/Real.log z * (1-loss) ≤ densityMain .lower (oddPrimes z) t Y := by
    apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ hlog).mpr (mul_comm (oddEuler z) _ ▸ hEuler))
      (sub_nonneg.mpr hloss)).trans
    linarith only [hf, hb.trans (mul_le_mul_of_nonneg_left (hprice _) hE)]
  have hdd : 0 ≤ 1-δ := by linarith [hδ.2]
  have H : 0 ≤ (1-δ)*(2*n)/2 := by positivity
  have hd := mul_le_mul_of_nonneg_left hdens H
  have tree := (quotientTree_bounds rs n δ p z t Y (by linarith)).1
  rw [quotientTree_expansion sq.residue .lower n δ p z t Y hn hp hδ] at tree
  have tree' := mul_le_mul_of_nonneg_left tree (Nat.cast_nonneg p)
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have eq : (p:ℝ)*(((1-δ)*(2*n)/(2*p))*densityMain .lower (oddPrimes z) t Y +
      treeLatticeError .lower n δ p z t Y) =
      (1-δ)*(2*n)/2 * densityMain .lower (oddPrimes z) t Y +
      p * treeLatticeError .lower n δ p z t Y := by field_simp <;> ring
  rw [eq] at tree'


  have he := treeLatticeError_le sq.smooth .lower n p δ z t Y (0.10331*Y) hn hp hδ
    (by positivity) hc
  have hma : 0 ≤ modulusAmplitude n p δ (0.10331*Y) := by
    unfold modulusAmplitude
    split
    · norm_num
    · exact le_min (by norm_num) (by have := hδ.1; positivity)
  have hN : 0 ≤ roughModuliCount z (0.10331*Y) := Nat.cast_nonneg _
  have hh := he.trans (mul_le_mul hbound hamp hma (by positivity))
  have scaled := mul_le_mul_of_nonneg_left ((neg_le_neg hh).trans (neg_abs_le _)) pp.le
  have paid := mul_le_mul_of_nonneg_right hlevel (mul_nonneg hK (hma.trans hamp))
  linarith only [scaled,paid,tree',hd]

end LegendreP2.Proofs.H27a
