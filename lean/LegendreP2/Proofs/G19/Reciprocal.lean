import LegendreP2.Skeleton.Oscillation

/-! First differences of the reciprocal phase and the two numerical regimes in
S2/TYPE_II.md §1, Lemma 1. The rightmost phase is kept separate, so both
endpoints of each increment belong to the original interval. -/
namespace LegendreP2.Proofs.G19
noncomputable section
open LegendreP2.Skeleton

def increment (G : ℝ) (n : ℕ) : ℝ := G / ((n : ℝ) * (n + 1))

theorem increment_bounds {U R G : ℝ} (hU : 0 < U) (hG : 0 < G) {n : ℕ}
    (hn : U < n) (hn' : (n : ℝ) + 1 ≤ R) :
    G / R^2 ≤ increment G n ∧ increment G n ≤ G / U^2 := by
  have hn₀ : (0 : ℝ) < n := hU.trans hn
  unfold increment
  constructor
  · apply div_le_div_of_nonneg_left hG.le (by positivity)
    rw [sq]
    exact mul_le_mul (by linarith) hn' (by positivity) (by linarith)
  · apply div_le_div_of_nonneg_left hG.le (by positivity)
    rw [sq]
    exact mul_le_mul hn.le (by linarith) hU.le hn₀.le

theorem increment_separated {R G : ℝ} (hG : 0 < G) {i j : ℕ}
    (hi : 0 < (i : ℝ)) (hij : i < j) (hj : (j : ℝ) + 1 ≤ R) :
    (2*G/R^3)*((j : ℝ)-i) ≤ increment G i - increment G j := by
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hj₀ := hi.trans hij'
  have hi₁ : 0 < (i : ℝ) + 1 := by positivity
  have hj₁ : 0 < (j : ℝ) + 1 := by positivity
  have hR : 0 < R := hj₁.trans_le hj
  have hiR : (i : ℝ) ≤ R := by linarith
  have hjR : (j : ℝ) ≤ R := by linarith
  have hiR' : (i : ℝ) + 1 ≤ R := by linarith
  have h₁ : 1 / R^3 ≤ 1 / ((i : ℝ)*j*(i+1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ, sq]
    gcongr
  have h₂ : 1 / R^3 ≤ 1 / ((j : ℝ)*(i+1)*(j+1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ, sq]
    gcongr
  calc
    _ = G*((j : ℝ)-i)*(1/R^3+1/R^3) := by ring
    _ ≤ G*((j : ℝ)-i)*(1/((i : ℝ)*j*(i+1))+1/((j : ℝ)*(i+1)*(j+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by
      unfold increment
      field_simp
      <;> ring

theorem spacing_large {U R G : ℝ} (hU : 0 < U) (hR : 2*U ≤ R) (hG : 0 < G)
    (h : 1/10 ≤ Real.sqrt (2*G/R^3)) : R ≤ spacingPrice U R G := by
  have hR₀ : 0 < R := by linarith
  let l := 2*G/R^3
  have hl : 0 < l := by dsimp [l]; positivity
  have hs := Real.sqrt_pos.2 hl
  change 1/10 ≤ Real.sqrt l at h
  have hs' := Real.sq_sqrt hl.le
  have hroot : Real.sqrt l ≤ 10*l := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h)]
  have hRat : 4*U^2 ≤ R^2 := by nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2*U) hR]
  have hmult : 10*R*l ≤ 5*(G/U^2) := by
    dsimp [l]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hRat) (mul_pos hG hR₀).le]
  have hh : R ≤ 5*(G/U^2)/Real.sqrt l := by
    apply (le_div_iff₀ hs).2
    calc R*Real.sqrt l ≤ R*(10*l) := by gcongr
         _ = 10*R*l := by ring
         _ ≤ _ := hmult
  change R ≤ 5/2 + min (1/(Real.pi*(G/R^2))) (2/Real.sqrt (Real.pi*l)) + _
  have hn : 0 ≤ min (1/(Real.pi*(G/R^2))) (2/Real.sqrt (Real.pi*l)) :=
    le_min (by positivity) (by positivity)
  linarith

theorem spacing_small_constants {l a b : ℝ} (hl : 0 < l) (hb : 0 ≤ b)
    (hs : Real.sqrt l < 1/10) :
    let δ := Real.sqrt l / Real.sqrt Real.pi
    0 < δ ∧ δ < 1/2 ∧
    3/2 + min (1/(Real.pi*a)) (δ/l+1/(Real.pi*δ)) +
      (2*b)*(2+2*δ/l+2/(Real.pi*δ)) + 1 ≤
    5/2 + min (1/(Real.pi*a)) (2/Real.sqrt (Real.pi*l)) + 5*b/Real.sqrt l := by
  dsimp only
  let x := Real.sqrt l
  let y := Real.sqrt Real.pi
  have hx : 0 < x := Real.sqrt_pos.2 hl
  have hy : 0 < y := Real.sqrt_pos.2 Real.pi_pos
  have hxx : x^2 = l := Real.sq_sqrt hl.le
  have hyy : y^2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hyl : 7/4 < y := by
    by_contra! hh
    nlinarith [Real.pi_gt_d2, mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 7/4+y by positivity)]
  change x < 1/10 at hs
  refine ⟨div_pos hx hy, (div_lt_iff₀ hy).2 (by linarith), ?_⟩
  rw [Real.sqrt_mul Real.pi_pos.le]
  change 3/2 + min (1/(Real.pi*a)) (x/y/l+1/(Real.pi*(x/y))) +
    (2*b)*(2+2*(x/y)/l+2/(Real.pi*(x/y))) + 1 ≤
    5/2 + min (1/(Real.pi*a)) (2/(y*x)) + 5*b/x
  have he : x/y/l = 1/(y*x) := by rw [← hxx]; field_simp
  have hf : 1/(Real.pi*(x/y)) = 1/(y*x) := by rw [← hyy]; field_simp
  have he₂ : 2*(x/y)/l = 2*(x/y/l) := by ring
  have hf₂ : 2/(Real.pi*(x/y)) = 2*(1/(Real.pi*(x/y))) := by ring
  rw [he₂, hf₂, he, hf, show 1/(y*x)+1/(y*x) = 2/(y*x) by ring]
  have hband : 2 + 2*(1/(y*x))+2*(1/(y*x)) ≤ (5/2)/x := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ 1/10-x by linarith) hy.le]
  have hh := mul_le_mul_of_nonneg_left hband (show 0 ≤ 2*b by positivity)
  linarith only [hh, show (2*b)*((5/2)/x) = 5*b/x by ring]

end
end LegendreP2.Proofs.G19
