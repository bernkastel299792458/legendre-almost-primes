import LegendreP2.Proofs.G25.FixedSquareData
import LegendreP2.Proofs.G25.SquareCrude

/-! S9 §5. Integer supports for the fixed-radius square. A single finite test
bounds the Gram denominator, the support moment and every residual prime.
The data K, g, l and v bound the amplitude, denominator, log D and V. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 Finset

def squareSupport (R C : ℕ) : Finset ℕ :=
  (range R).filter fun d => 0 < d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, p < C

theorem squareSupport_eq (R C : ℕ) : gramSupport R C = squareSupport R C := by
  ext d
  simp only [gramSupport, squareSupport, Nat.ceil_natCast, mem_filter]
  norm_cast

def squareInvPhi (j : ℕ) : ℚ :=
  (((j / ∏ p ∈ j.primeFactors, p) * ∏ p ∈ j.primeFactors, (p-1) : ℕ) : ℚ)⁻¹

private theorem castInv (j : ℕ) : (squareInvPhi j : ℝ) = (j.totient : ℝ)⁻¹ := by
  simp only [squareInvPhi, Rat.cast_inv, Rat.cast_natCast, ← Nat.totient_eq_div_primeFactors_mul]

def squareCoeffCap (S : Finset ℕ) (g : ℚ) (p : ℕ) : ℚ :=
  (p / g) * ∑ j ∈ S.filter (p ∣ ·), squareInvPhi j

def squareLogCap (p : ℕ) : ℚ :=
  let k := p.log2
  (k:ℚ)*(7/10) + (p:ℚ)/2^k - 1

private theorem logCap_sound (p : ℕ) (hp : 0 < p) : Real.log p ≤ (squareLogCap p : ℝ) := by
  let k := p.log2
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < p/2^k)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  have htwo : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  have hk := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) k)
  change _ ≤ (((k:ℚ)*(7/10) + (p:ℚ)/2^k - 1 : ℚ):ℝ)
  push_cast
  linarith only [h,hk]

private theorem coeff_le (S : Finset ℕ) (p : ℕ) (g : ℚ) (hg0 : 0 < (g:ℝ)) (hg : (g:ℝ) ≤ gram S) :
    |selbergCoeff S p| ≤ (squareCoeffCap S g p : ℝ) := by
  have hgpos : 0 < gram S := hg0.trans_le hg
  let T := S.filter (p ∣ ·)
  have approx (j : ℕ) :
      |(ArithmeticFunction.moebius (j/p) : ℝ) * ArithmeticFunction.moebius j /
        (gram S * j.totient)| ≤ (j.totient : ℝ)⁻¹ / (g:ℝ) := by
    have mo (v : ℕ) : |(ArithmeticFunction.moebius v : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := v))
    rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg hgpos.le (Nat.cast_nonneg _))]
    calc
      _ ≤ 1 / (gram S * (j.totient:ℝ)) := div_le_div_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul (mo (j/p)) (mo j) (abs_nonneg _) zero_le_one)
        (by positivity)
      _ = (j.totient:ℝ)⁻¹ / gram S := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hg0 hg
  unfold selbergCoeff squareCoeffCap
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  push_cast
  simp only [castInv]
  calc
    _ ≤ (p:ℝ) * ∑ j ∈ T, ((j.totient:ℝ)⁻¹ / (g:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => approx j))
    _ = _ := by rw [← sum_div]; ring

structure SquareData where
  R : ℕ
  C : ℕ
  zMin : ℕ
  gramMin : ℚ
  momentMax : ℕ
  K : ℚ
  ellMin : ℚ
  vMin : ℚ
  deriving Repr

def SquareData.check (d : SquareData) : Bool :=
  let S := squareSupport d.R d.C
  decide (1 < d.R ∧ 0 < d.C ∧ 0 < d.gramMin ∧ 0 ≤ d.K ∧ 0 < d.ellMin ∧
    d.gramMin ≤ ∑ j ∈ S, squareInvPhi j ∧ (∑ j ∈ S, j) ≤ d.momentMax ∧
    ∀ p ∈ S.filter (fun p => d.zMin ≤ p ∧ p.Prime),
      let cap := squareCoeffCap S d.gramMin p
      cap ≤ 1 ∧ squareLogCap p / d.ellMin - d.vMin ≤ d.K * (1-cap)^2)

structure SquareFacts (d : SquareData) : Prop where
  radius : 1 < d.R
  cutoff : 0 < d.C
  gramPos : 0 < (d.gramMin:ℝ)
  ampNonneg : 0 ≤ (d.K:ℝ)
  logPos : 0 < (d.ellMin:ℝ)
  gram : (d.gramMin:ℝ) ≤ Skeleton.gram (gramSupport d.R d.C)
  moment : (∑ j ∈ gramSupport d.R d.C, (j:ℝ)) ≤ (d.momentMax:ℝ)
  pair : ∀ (k : Greaves) (q p : ℕ), (d.zMin:ℝ) ≤ k.z →
    k.w p ≤ Real.log p / d.ellMin - d.vMin → p ∈ pairSupport k (gramSupport d.R d.C) q →
    pairCoeff k (gramSupport d.R d.C) d.K p = 0

theorem SquareData.sound (d : SquareData) (ok : d.check = true) : SquareFacts d := by
  simp only [SquareData.check, decide_eq_true_eq] at ok
  obtain ⟨hR,hC,hg,hK,hl,hG,hM,hP⟩ := ok
  have hg' := (Rat.cast_pos (K := ℝ)).mpr hg
  have hK' := (Rat.cast_nonneg (K := ℝ)).mpr hK
  have hl' := (Rat.cast_pos (K := ℝ)).mpr hl
  have hGr : (d.gramMin:ℝ) ≤ gram (squareSupport d.R d.C) := by
    simpa only [gram, Rat.cast_sum, castInv] using (Rat.cast_le (K := ℝ)).mpr hG
  refine ⟨hR,hC,hg',hK',hl',squareSupport_eq .. ▸ hGr,?_,?_⟩
  · rw [squareSupport_eq]
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hM
  · intro k q p hz hw hp
    obtain ⟨hs, hprime, hpz, _⟩ := mem_filter.mp hp
    rw [squareSupport_eq] at hs ⊢
    have hpz' : d.zMin ≤ p := by exact_mod_cast hz.trans hpz
    obtain ⟨hx, hprice⟩ := hP p (mem_filter.mpr ⟨hs,hpz',hprime⟩)
    let cap := squareCoeffCap (squareSupport d.R d.C) d.gramMin p
    have hx' : (cap:ℝ) ≤ 1 := by exact_mod_cast hx
    have hpr := (Rat.cast_le (K := ℝ)).mpr hprice
    change ((squareLogCap p / d.ellMin - d.vMin : ℚ):ℝ) ≤ ((d.K * (1-cap)^2 : ℚ):ℝ) at hpr
    push_cast at hpr
    have hcoef := (abs_le.mp (coeff_le _ p _ hg' hGr)).1
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hx')
      (by change 1-(cap:ℝ) ≤ 1+selbergCoeff (squareSupport d.R d.C) p; dsimp [cap]; linarith only [hcoef]) 2
    change max 0 _ = 0
    apply max_eq_left
    apply sub_nonpos.mpr
    exact hw.trans (((sub_le_sub_right (div_le_div_of_nonneg_right
      (logCap_sound p hprime.pos) hl'.le) _).trans hpr).trans (mul_le_mul_of_nonneg_left hsq hK'))

end LegendreP2.Proofs.H25
