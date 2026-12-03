import S9High.GlobalAbel
import S9High.OpenRates
namespace LegendreP2.Proofs.S9Harmonic
open LegendreP2.Skeleton G25 Finset
open private subset_mass from S9High.AbelGram
open private globalDrift from S9High.GlobalAbel
open private mass from LegendreP2.Proofs.G28.RestrictedPrice

def harmonic (a b : ℚ) : ℚ := knotLogUpper a b +
  (if 23 ≤ a then (42/100)/a^3 else S9AbelGram.fee a)

/-- Bound the harmonic mass of an arbitrary subset of one logarithmic bin. -/
theorem harmonic_bound (pe : LegendreInputs.PrimeEstimates) (S : Finset ℕ) (a b : ℚ)
    (lower : 7 ≤ a) (ab : a ≤ b)
    (points : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ (harmonic a b:ℝ) := by
  have ap : 0 < a := by linarith
  have bp := ap.trans_le ab
  have inc := knotLogUpper_sound a b ap ab
  rw [Real.log_div (Rat.cast_pos.mpr bp).ne' (Rat.cast_pos.mpr ap).ne'] at inc
  have hab : (a:ℝ) ≤ b := Rat.cast_le.mpr ab
  by_cases strong : 23 ≤ a
  · have tier : G28.GramTier (a:ℝ) 0.42 := Or.inl ⟨by exact_mod_cast strong,rfl⟩
    have bound := mass pe S tier hab points
    rw [harmonic,ite_eq_left strong]
    push_cast
    linarith only [bound,inc]
  · have delta := globalDrift pe a b lower (b:ℝ) ⟨hab,le_rfl⟩
    have bound := subset_mass S hab delta points
    rw [harmonic,ite_eq_right strong,Rat.cast_add]
    linarith only [bound,inc]

def unitRate (r : BandRow) (R U : ℕ) (G Q : ℚ) : ℚ :=
  1/G + ((R:ℚ)^2*U*Q)^2 * Q7.phaseConst (Nat.log 10000 (R+1)) R /
    (4*r.delta*(1-r.delta)*G^2)

/-- The secondary divisor and prime cutoffs are local to this bin. The final
sum uses harmonic mass, allowing a nonzero residual arbitrarily far above 524288. -/
theorem residual_bin (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n q R C U : ℕ)
    (a b G Q D : ℚ) (S : Finset ℕ) (coeff : ℕ → ℝ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (r2 : 2 ≤ R) (cq : C ≤ q) (gp : 0 < G) (base : (G:ℝ) ≤ gram (gramSupport (R:ℝ) C))
    (qr : (q:ℝ)/(2*n) ≤ (Q:ℝ)) (depth : R+1 ≤ 10000^(Nat.log 10000 (R+1)+1))
    (dp : 0 ≤ D) (positive : 0 ≤ unitRate r R U G Q) (lower : 7 ≤ a) (ab : a ≤ b)
    (points : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b ∧ p ≤ U)
    (density : ∀ p ∈ S, 0 ≤ coeff p ∧ coeff p ≤ (D:ℝ)) :
    ∑ p ∈ S, coeff p * quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q) * ((D * unitRate r R U G Q * harmonic a b:ℚ):ℝ) := by
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have dd : 0 ≤ 1-(r.delta:ℝ) := by linarith [hd.2]
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have qpos : 0 ≤ (Q:ℝ) := (div_nonneg (Nat.cast_nonneg _) (by positivity)).trans qr
  have rp : 1 < (R:ℝ) := by exact_mod_cast r2
  have up := (Rat.cast_nonneg (K:=ℝ)).mpr positive
  have d0 := (Rat.cast_nonneg (K:=ℝ)).mpr dp
  have hq' := (div_le_iff₀ (by positivity : (0:ℝ)<2*n)).mp qr
  have term (p : ℕ) (hp : p ∈ S) :
      coeff p * quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
        (X * ((D:ℝ)*(unitRate r R U G Q:ℝ))) * (p:ℝ)⁻¹ := by
    obtain ⟨pr,_,_,ub⟩ := points p hp
    have fr : (R:ℝ)^2*((p*q:ℕ):ℝ) ≤ 2*n*((R:ℝ)^2*U*Q) := by
      push_cast
      calc
        _ = ((R:ℝ)^2*p)*q := by ring
        _ ≤ ((R:ℝ)^2*U)*((Q:ℝ)*(2*n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ub) (by positivity))
            hq' (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have h := Q7.residualPair_price r n q p R C G ((R:ℝ)^2*U*Q) (Nat.log 10000 (R+1)) R
      hn hq pr.pos hd rp (Nat.cast_le.mpr cq) (Rat.cast_pos.mpr gp) base (by positivity) fr
      (by omega) le_rfl (by exact_mod_cast depth)
    have value : quotientMass r n (p*q) (fun u => siftIndicator u q) ≤ X*((unitRate r R U G Q:ℝ)/p) := by
      simpa [X,unitRate] using h
    obtain ⟨lo,hi⟩ := density p hp
    calc
      _ ≤ coeff p*(X*((unitRate r R U G Q:ℝ)/p)) := mul_le_mul_of_nonneg_left value lo
      _ ≤ (D:ℝ)*(X*((unitRate r R U G Q:ℝ)/p)) :=
        mul_le_mul_of_nonneg_right hi (mul_nonneg xp (div_nonneg up (Nat.cast_nonneg _)))
      _ = _ := by ring
  have sum := Finset.sum_le_sum term
  rw [←Finset.mul_sum] at sum
  have m := harmonic_bound pe S a b lower ab (fun p hp => ⟨(points p hp).1,(points p hp).2.1,(points p hp).2.2.1⟩)
  exact sum.trans ((mul_le_mul_of_nonneg_left m (mul_nonneg xp (mul_nonneg d0 up))).trans_eq (by push_cast; ring))

#print axioms harmonic_bound
#print axioms residual_bin
end LegendreP2.Proofs.S9Harmonic
