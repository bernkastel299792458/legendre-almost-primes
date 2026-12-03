import LegendreP2.Proofs.Q7.PairPrice
import LegendreP2.Proofs.G25.PairPrice

/-! Q7 · the pieces shared with the S9 residual pairs (stated for general parameters).

S9's square leaves (K2 `PhaseSquareA.paidFixedPairsWith`, H25 `residualPairs`) write the unpaid
marks as `Σ_p pairCoeff k S K p · quotientMass r n (p*q) (sift · q)` (G25).  Q7's K1/S8 checker uses
the G28 form `Σ_p pairWeight · quotientTotal r n (q*p) (sift · q)`.  Both are covered by:

* `quotientMass_eq_total` : `quotientMass r n d f = quotientTotal r n d f` (`d > 0`);
* `residualPair_price`    : the pq-quotient Selberg square + phase moment price in the exact shape
  of K2's `unit` hypothesis (`F := ρ`, `T := 0`):
     `quotientMass r n (p*q) (sift · q) ≤ ((1-δ)2n/q)·(ρ/p)`,
     `ρ = 1/Gl + F²·Ph/(4δ(1-δ)Gl²)`, for any radius `R > 1`, cut `C ≤ q`, Gram floor `Gl`,
     size `R²·pq ≤ 2nF`, phase constant `phaseConst K N0` (`N0 ≤ R`, `R+1 ≤ 10⁴^{K+1}`);
* `unpaid_le` : the unpaid coefficient with the TRUE piecewise Greaves weight
  `max 0 (w p − K(1+λ_p)²) ≤ max 0 (wv − K·λl²)` from `w p ≤ wv`, `K ≥ 0` and
  `1 + λ_p ≥ λl ≥ 0`, where `λl = 1 − I·(Lp + 1.48)/Gl` comes from `coeff_abs_le`
  (`|λ_p| ≤ I(Lp+1.48)/Gl`, any `R`, `C`).  This replaces the quadratic bound `coef·t²` of
  K2 `pair_zero` (the linear branch `t − V` is the one that matters, S1 補充 S2). -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton Finset
open LegendreP2.Proofs.G28 (quotientTotal)
noncomputable section

theorem quotientMass_eq_total (r : BandRow) (n d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    G25.quotientMass r n d f = quotientTotal r n d f := by
  classical
  unfold G25.quotientMass quotientTotal weightedTotal
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  symm
  refine sum_bij' (fun m _ => m/d) (fun v _ => v*d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h, hdv⟩ := mem_filter.mp hm
    apply (G25.quotient_mem_iff n d _ hd).mpr
    rwa [Nat.div_mul_cancel hdv]
  · intro v hv
    exact mem_filter.mpr ⟨(G25.quotient_mem_iff n d v hd).mp hv, dvd_mul_left d v⟩
  · intro m hm
    exact Nat.div_mul_cancel (mem_filter.mp hm).2
  · intro v _
    exact Nat.mul_div_cancel v hd
  · intro m hm
    rw [Nat.div_mul_cancel (mem_filter.mp hm).2]

/-- **Residual pair price (S9 shape).** -/
theorem residualPair_price (r : BandRow) (n q p : ℕ) (R C Gl F : ℝ) (K N0 : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hp : 0 < p) (hδ : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (hR : 1 < R) (hCq : C ≤ q) (hGl : 0 < Gl) (hG : Gl ≤ gram (gramSupport R C)) (hF : 0 ≤ F)
    (hsize : R^2 * ((p*q:ℕ):ℝ) ≤ 2*n*F) (h1 : 1 ≤ N0) (hN0 : (N0:ℝ) ≤ R)
    (hK : R + 1 ≤ (10000:ℝ)^(K+1)) :
    G25.quotientMass r n (p*q) (fun v => siftIndicator v q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q) *
        ((1/Gl + F^2 * (phaseConst K N0 : ℝ) / (4*r.delta*(1-r.delta)*Gl^2)) / p) := by
  rw [quotientMass_eq_total r n (p*q) (Nat.mul_pos hp hq)]
  have h := pairSieve_scalar r n (p*q) q R C Gl F K N0 hn (Nat.mul_pos hp hq) hδ hR hCq hGl hG hF
    hsize h1 hN0 hK
  refine h.trans (le_of_eq ?_)
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp

/-- **Unpaid coefficient with the piecewise Greaves weight.** Works for G28 `pairWeight` and
G25 `pairCoeff` alike (both are `max 0 (w p − K(1+λ_p)²)`). -/
theorem unpaid_le {wp K lamp wv lamL : ℝ} (hw : wp ≤ wv) (hK : 0 ≤ K) (hlam : lamL ≤ 1 + lamp) :
    max 0 (wp - K*(1 + lamp)^2) ≤ max 0 (wv - K*(max 0 lamL)^2) := by
  have hsq : (max 0 lamL)^2 ≤ (1 + lamp)^2 := by
    rcases le_total lamL 0 with h | h
    · rw [max_eq_left h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _
    · rw [max_eq_right h]; exact pow_le_pow_left₀ h hlam 2
  exact max_le_max le_rfl (by nlinarith [mul_le_mul_of_nonneg_left hsq hK])

/-- `1 + λ_p ≥ 1 − I(Lp+1.48)/Gl` for a restricted (or full) primary square, general `R`, `C`. -/
theorem one_add_coeff_ge (R C : ℝ) (p : ℕ) (hp : p.Prime) (hR : 1 < R) (hpR : (p:ℝ) ≤ R)
    (I : ℝ) (hI : (p:ℝ)/((p:ℝ)-1) ≤ I) (Gl : ℝ) (hGl : 0 < Gl)
    (hG : Gl ≤ gram (gramSupport R C)) (Lp : ℝ) (hLp : Real.log R - Real.log p ≤ Lp) :
    1 - I * (Lp + 1.48) / Gl ≤ 1 + selbergCoeff (gramSupport R C) p := by
  have h := coeff_abs_le R C p hp hR hpR I hI Gl hGl hG Lp hLp
  have := neg_abs_le (selbergCoeff (gramSupport R C) p)
  linarith

end
end LegendreP2.Proofs.Q7
