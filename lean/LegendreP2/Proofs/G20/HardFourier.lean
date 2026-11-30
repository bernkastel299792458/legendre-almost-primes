import LegendreP2.Proofs.G20.HardFinite
import LegendreP2.Proofs.G20.Frequency

/-! B5b, the hard-window bound of S2/LEMMA_B_PLUS.md (D) and
S7/FOURIER_PROOF.md §1, with B1 as an explicit hypothesis. -/

namespace LegendreP2.Proofs.G20
open LegendreP2.Skeleton
open scoped BigOperators
noncomputable section

theorem hardFourier_bound (h : VaalerBound) : HardBound := by
  classical
  intro r a b X l θ K price hl hK hp
  let s := r.left ×ˢ r.right
  let w (p : ℕ × ℕ) := a p.1 * b p.2
  let t (y : ℝ) (p : ℕ × ℕ) := y / ((p.1 : ℝ) * p.2) + θ
  let gain (k : ℕ) := min 1 (Real.pi*k*l/(r.u₀*r.v₀))
  have hs (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      ‖hardSum s w (fun p => Real.sin (2*Real.pi*k*t X p)) -
       hardSum s w (fun p => Real.sin (2*Real.pi*k*t (X+l) p))‖ ≤ 2*price k*gain k := by
    simpa only [hardSum, s, w, t, gain, Finset.sum_product, trigBox] using
      hard_sin_diff r a b X l θ price hl hp k (Finset.mem_Icc.mp hk).1
  have hpabs : FrequencyMajorant r.left r.right
      (fun u => ‖(‖a u‖ : ℂ)‖) (fun v => ‖(‖b v‖ : ℂ)‖) X l price := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hp
  have hc (y : ℝ) (hy : y ∈ Set.Icc X (X+l)) (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      ‖hardSum s (fun p => (‖w p‖ : ℂ)) (fun p => Real.cos (2*Real.pi*k*t y p))‖ ≤ price k := by
    simpa only [hardSum, s, w, t, Finset.sum_product, trigBox, norm_mul, Complex.ofReal_mul] using
      hard_cos r (fun u => (‖a u‖ : ℂ)) (fun v => (‖b v‖ : ℂ)) X l θ price hl hpabs
        k (Finset.mem_Icc.mp hk).1 y hy
  have hbound := hard_finite h s w (t X) (t (X+l)) K hK price gain hs
    (hc X ⟨le_rfl, by linarith⟩) (hc (X+l) ⟨by linarith, le_rfl⟩)
  have hmass : (∑ p ∈ s, ‖w p‖) = (∑ u ∈ r.left, ‖a u‖) * (∑ v ∈ r.right, ‖b v‖) := by
    rw [Finset.sum_mul]
    simp only [s, w, Finset.sum_product, norm_mul, Finset.mul_sum]
  rw [hmass] at hbound
  simpa only [hardSum, sawSum, s, w, t, gain, hardPrice, Finset.sum_product] using hbound

end
end LegendreP2.Proofs.G20
