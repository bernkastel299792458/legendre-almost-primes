import Mathlib
import LegendreP2.Proofs.G20.Frequency
import LegendreP2.Proofs.G20.SmoothSeries

/-! S8/CERT_S8 §1. Sum the integrated sine series over the original finite
box, with its complex separated weights, then subtract the two translates. -/

namespace LegendreP2.Proofs.G20
open LegendreP2.Skeleton MeasureTheory
open scoped BigOperators
noncomputable section

private lemma integrate_weighted {ι : Type*} (F : Finset ι) (w : ι → ℂ)
    (f : ι → ℝ → ℝ) (s : ℝ) (hf : ∀ p ∈ F, IntervalIntegrable (f p) volume 0 s) :
    IntervalIntegrable (fun t => ∑ p ∈ F, w p * (f p t : ℂ)) volume 0 s ∧
    (∫ t in (0:ℝ)..s, ∑ p ∈ F, w p * (f p t : ℂ)) =
      ∑ p ∈ F, w p * Complex.ofReal (∫ t in (0:ℝ)..s, f p t) := by
  have hw (p) (hp : p ∈ F) : IntervalIntegrable (fun t => w p * (f p t : ℂ)) volume 0 s := by
    apply IntervalIntegrable.const_mul
    exact ⟨(hf p hp).1.ofReal, (hf p hp).2.ofReal⟩
  constructor
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum F hw
  · rw [intervalIntegral.integral_finsetSum hw]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

private theorem hasSum_sawBox (r : FourierBox) (a b : ℕ → ℂ) (X s θ : ℝ) :
    IntervalIntegrable (fun t => sawSum r.left r.right a b (X+t) θ) volume 0 s ∧
    HasSum (fun i : ℕ => -(∫ t in (0:ℝ)..s, trigBox r a b Real.sin (i+1) (X+t) θ) /
        ((Real.pi*(i+1:ℕ) : ℝ) : ℂ))
      (∫ t in (0:ℝ)..s, sawSum r.left r.right a b (X+t) θ) := by
  let F := r.left ×ˢ r.right
  let w (p : ℕ × ℕ) := a p.1 * b p.2
  let d (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) * p.2
  let φ (p : ℕ × ℕ) (t : ℝ) := (X+t)/d p + θ
  let f (p : ℕ × ℕ) (t : ℝ) := saw (φ p t)
  let g (i : ℕ) (p : ℕ × ℕ) (t : ℝ) := Real.sin (2*Real.pi*(i+1:ℕ)*φ p t)
  let D (i : ℕ) : ℝ := Real.pi*(i+1:ℕ)
  have hd (p) (hp : p ∈ F) : 0 < d p :=
    mul_pos (r.hu.trans_le (r.u_mem p.1 (Finset.mem_product.mp hp).1).1)
      (r.hv.trans_le (r.v_mem p.2 (Finset.mem_product.mp hp).2).1)
  have hf (p) (hp : p ∈ F) : IntervalIntegrable (f p) volume 0 s :=
    intervalIntegrable_saw_shift _ X θ s (hd p hp)
  have hg (i p) : IntervalIntegrable (g i p) volume 0 s := by
    apply Continuous.intervalIntegrable
    dsimp [g, φ]
    fun_prop
  have hfi := integrate_weighted F w f s hf
  have hgi (i) := (integrate_weighted F w (g i) s (fun p _ => hg i p)).2
  have hpoint (p) (hp : p ∈ F) :
      HasSum (fun i => w p * ((-(∫ t in (0:ℝ)..s, g i p t)/D i : ℝ) : ℂ))
        (w p * Complex.ofReal (∫ t in (0:ℝ)..s, f p t)) :=
    (Complex.hasSum_ofReal.mpr (hasSum_saw_shift (d p) X θ s (hd p hp))).mul_left (w p)
  have he (t : ℝ) : sawSum r.left r.right a b (X+t) θ = ∑ p ∈ F, w p * (f p t : ℂ) := by
    simp only [F, w, f, φ, d, sawSum, Finset.sum_product]
  have he' (i : ℕ) (t : ℝ) :
      trigBox r a b Real.sin (i+1) (X+t) θ = ∑ p ∈ F, w p * (g i p t : ℂ) := by
    simp only [F, w, g, φ, d, trigBox, Finset.sum_product]
  simp_rw [he, he']
  refine ⟨hfi.1, ?_⟩
  rw [hfi.2]
  convert hasSum_sum hpoint using 1
  funext i
  rw [hgi i]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Finset.sum_neg_distrib,
    ← mul_div_assoc, mul_neg, D, ← Finset.sum_div]

theorem hasSum_sawBox_diff (r : FourierBox) (a b : ℕ → ℂ) (X l s θ : ℝ) :
    HasSum (fun i : ℕ => -(∫ t in (0:ℝ)..s,
        trigBox r a b Real.sin (i+1) (X+t) θ - trigBox r a b Real.sin (i+1) (X+l+t) θ) /
        ((Real.pi*(i+1:ℕ) : ℝ) : ℂ))
      (∫ t in (0:ℝ)..s, sawSum r.left r.right a b (X+t) θ -
        sawSum r.left r.right a b (X+l+t) θ) := by
  obtain ⟨h₀, hS₀⟩ := hasSum_sawBox r a b X s θ
  obtain ⟨h₁, hS₁⟩ := hasSum_sawBox r a b (X+l) s θ
  have hI (k : ℕ) (y : ℝ) :
      IntervalIntegrable (fun t => trigBox r a b Real.sin k (y+t) θ) volume 0 s := by
    apply Continuous.intervalIntegrable
    unfold trigBox
    fun_prop
  rw [intervalIntegral.integral_sub h₀ h₁]
  convert hS₀.sub hS₁ using 1
  funext i
  rw [intervalIntegral.integral_sub (hI _ _) (hI _ _)]
  ring

end
end LegendreP2.Proofs.G20
