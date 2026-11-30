import LegendreP2.Skeleton.Oscillation

/-! The separated single-frequency estimates in S2/LEMMA_B_PLUS §1 and
S8/CERT_S8 §1. Conjugate weights account for the negative frequency. -/
namespace LegendreP2.Proofs.G20
noncomputable section
open LegendreP2.Skeleton
open scoped BigOperators ComplexConjugate

def trigBox (r : FourierBox) (a b : ℕ → ℂ) (g : ℝ → ℝ) (k : ℕ) (y θ : ℝ) : ℂ :=
  ∑ u ∈ r.left, ∑ v ∈ r.right, a u * b v *
    (g (2*Real.pi*k*(y/((u:ℝ)*v)+θ)) : ℝ)

private def expBox (r : FourierBox) (a b : ℕ → ℂ) (k : ℕ) (y θ : ℝ) : ℂ :=
  ∑ u ∈ r.left, ∑ v ∈ r.right, a u * b v * fourierE (k*(y/((u:ℝ)*v)+θ))

private theorem expBox_eq (r : FourierBox) (a b : ℕ → ℂ) (k : ℕ) (y θ : ℝ) :
    expBox r a b k y θ = fourierE (k*θ) * singleSum r.left r.right a b (k*y) := by
  unfold expBox singleSum
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have he : fourierE (k*(y/((u:ℝ)*v)+θ)) =
      fourierE (k*θ) * fourierE (k*y/((u:ℝ)*v)) := by
    unfold fourierE
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

private theorem expBox_le (r : FourierBox) (a b : ℕ → ℂ) (A B : ℕ → ℝ)
    (X H : ℝ) (price : ℕ → ℝ) (hp : FrequencyMajorant r.left r.right A B X H price)
    (ha : ∀ u ∈ r.left, ‖a u‖ ≤ A u) (hb : ∀ v ∈ r.right, ‖b v‖ ≤ B v)
    (k : ℕ) (hk : 1 ≤ k) (y θ : ℝ) (hy : y ∈ Set.Icc X (X+H)) :
    ‖expBox r a b k y θ‖ ≤ price k := by
  rw [expBox_eq, norm_mul]
  simpa [fourierE, Complex.norm_exp_mul_I] using hp k hk y hy a b ha hb

theorem cosBox_le (r : FourierBox) (a b : ℕ → ℂ) (A B : ℕ → ℝ)
    (X H : ℝ) (price : ℕ → ℝ) (hp : FrequencyMajorant r.left r.right A B X H price)
    (ha : ∀ u ∈ r.left, ‖a u‖ ≤ A u) (hb : ∀ v ∈ r.right, ‖b v‖ ≤ B v)
    (k : ℕ) (hk : 1 ≤ k) (y θ : ℝ) (hy : y ∈ Set.Icc X (X+H)) :
    ‖trigBox r a b Real.cos k y θ‖ ≤ price k := by
  have h₁ := expBox_le r a b A B X H price hp ha hb k hk y θ hy
  have h₂ := expBox_le r (fun u => conj (a u)) (fun v => conj (b v)) A B X H price hp
    (by simpa using ha) (by simpa using hb) k hk y θ hy
  have he : (2 : ℂ) * trigBox r a b Real.cos k y θ =
      expBox r a b k y θ + conj (expBox r (fun u => conj (a u)) (fun v => conj (b v)) k y θ) := by
    unfold trigBox expBox
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hh (z : ℂ) : conj (conj z) = z := star_star z
    simp only [fourierE, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, hh, ← mul_assoc]
    ring
  have hh := norm_add_le (expBox r a b k y θ)
    (conj (expBox r (fun u => conj (a u)) (fun v => conj (b v)) k y θ))
  rw [← he, norm_mul] at hh
  simp at hh
  linarith

theorem hard_cos (r : FourierBox) (a b : ℕ → ℂ) (X l θ : ℝ) (price : ℕ → ℝ)
    (_hl : 0 ≤ l) (hp : FrequencyMajorant r.left r.right (fun u => ‖a u‖)
      (fun v => ‖b v‖) X l price) (k : ℕ) (hk : 1 ≤ k)
    (y : ℝ) (hy : y ∈ Set.Icc X (X+l)) :
    ‖trigBox r a b Real.cos k y θ‖ ≤ price k :=
  cosBox_le r a b _ _ X l price hp (fun _ _ => le_rfl) (fun _ _ => le_rfl) k hk y θ hy

theorem sinBox_le (r : FourierBox) (a b : ℕ → ℂ) (X H θ : ℝ) (price : ℕ → ℝ)
    (hp : FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X H price)
    (k : ℕ) (hk : 1 ≤ k) (y : ℝ) (hy : y ∈ Set.Icc X (X+H)) :
    ‖trigBox r a b Real.sin k y θ‖ ≤ price k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have he : trigBox r a b Real.sin k y θ = trigBox r a b Real.cos k y (θ-1/(4*k)) := by
    unfold trigBox
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show 2*Real.pi*k*(y/((u:ℝ)*v)+(θ-1/(4*k))) =
      2*Real.pi*k*(y/((u:ℝ)*v)+θ) - Real.pi/2 by field_simp; ring, Real.cos_sub_pi_div_two]
  rw [he]
  exact cosBox_le r a b _ _ X H price hp (fun _ _ => le_rfl) (fun _ _ => le_rfl) k hk y _ hy

private theorem scale_lower (a : ℕ → ℂ) (L : ℝ) (hL : 0 < L) (u : ℕ) (hu : L ≤ u) :
    ‖a u * ((L/(u:ℝ) : ℝ) : ℂ)‖ ≤ ‖a u‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hL.trans_le hu)).2 hu)

private theorem sinBox_deriv (r : FourierBox) (a b : ℕ → ℂ) (k : ℕ) (y θ : ℝ) :
    HasDerivAt (fun z => trigBox r a b Real.sin k z θ)
      (((2*Real.pi*k/(r.u₀*r.v₀) : ℝ) : ℂ) *
       trigBox r (fun u => a u * ((r.u₀/(u:ℝ) : ℝ) : ℂ))
         (fun v => b v * ((r.v₀/(v:ℝ) : ℝ) : ℂ)) Real.cos k y θ) y := by
  unfold trigBox
  simp only [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro u hu
  apply HasDerivAt.fun_sum
  intro v hv
  have hφ := (((hasDerivAt_id y).div_const ((u:ℝ)*v)).add_const θ).const_mul (2*Real.pi*k)
  apply (hφ.sin.ofReal_comp.const_mul (a u * b v)).congr_deriv
  have hu₀ : (r.u₀ : ℂ) ≠ 0 := by exact_mod_cast r.hu.ne'
  have hv₀ : (r.v₀ : ℂ) ≠ 0 := by exact_mod_cast r.hv.ne'
  simp only [id_eq]
  push_cast
  field_simp [hu₀, hv₀]
  <;> ring

theorem hard_sin_diff (r : FourierBox) (a b : ℕ → ℂ) (X l θ : ℝ) (price : ℕ → ℝ)
    (hl : 0 ≤ l) (hp : FrequencyMajorant r.left r.right (fun u => ‖a u‖)
      (fun v => ‖b v‖) X l price) (k : ℕ) (hk : 1 ≤ k) :
    ‖trigBox r a b Real.sin k X θ - trigBox r a b Real.sin k (X+l) θ‖ ≤
      2 * price k * min 1 (Real.pi*k*l/(r.u₀*r.v₀)) := by
  have hx : X ≤ X+l := by linarith
  have h₀ := sinBox_le r a b X l θ price hp k hk X ⟨le_rfl,hx⟩
  have h₁ := sinBox_le r a b X l θ price hp k hk (X+l) ⟨hx,le_rfl⟩
  have hn : 0 ≤ 2 * price k := by linarith [norm_nonneg (trigBox r a b Real.sin k X θ)]
  rw [mul_min_of_nonneg _ _ hn]
  apply le_min
  · linarith [norm_sub_le (trigBox r a b Real.sin k X θ) (trigBox r a b Real.sin k (X+l) θ)]
  · have hC : 0 ≤ 2*Real.pi*k/(r.u₀*r.v₀) :=
      div_nonneg (by positivity) (mul_pos r.hu r.hv).le
    have hb := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z (_ : z ∈ Set.Icc X (X+l)) => (sinBox_deriv r a b k z θ).hasDerivWithinAt)
      (C := 2*Real.pi*k/(r.u₀*r.v₀) * price k) (by
        intro z hz
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
        apply mul_le_mul_of_nonneg_left _ hC
        exact cosBox_le r _ _ _ _ X l price hp
          (fun u hu => scale_lower a _ r.hu u (r.u_mem u hu).1)
          (fun v hv => scale_lower b _ r.hv v (r.v_mem v hv).1)
          k hk z θ ⟨hz.1,hz.2.le⟩) (X+l) ⟨hx,le_rfl⟩
    rw [norm_sub_rev]
    convert hb using 1 <;> ring

end
end LegendreP2.Proofs.G20

