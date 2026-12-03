import S9High.HarmonicTail
import LegendreP2.Proofs.H27a.SmallKnots
namespace LegendreP2.Proofs.S8EarlyHarmonic
open LegendreP2.Skeleton G25 Finset
open S9Harmonic (unitRate)
open private subset_mass from S9High.AbelGram
set_option maxHeartbeats 0
set_option maxRecDepth 160000

def fee (a b : ℚ) : ℚ :=
  if b≤11 then knotLogUpper a b + H27a.smallLogHi b b - H27a.smallLogLo a a
  else S9Harmonic.harmonic a b

theorem harmonic_bound (pe : LegendreInputs.PrimeEstimates) (S : Finset ℕ) (a b : ℚ)
    (lower : 9/2≤a ∧ (7≤a ∨ b≤11)) (ab : a≤b)
    (points : ∀ p∈S, p.Prime ∧ Real.exp a≤p ∧ (p:ℝ)<Real.exp b) :
    ∑ p∈S, (p:ℝ)⁻¹ ≤ (fee a b:ℝ) := by
  by_cases early : b≤11
  · have low := (H27a.smallLogBound a a lower.1 (ab.trans early) (Real.exp (a:ℝ)) (Real.exp_pos _) (by simp) (by simp)).1
    have up := (H27a.smallLogBound b b (lower.1.trans ab) early (Real.exp (b:ℝ)) (Real.exp_pos _) (by simp) (by simp)).2
    simp only [LegendreInputs.center,Real.log_exp] at low up
    have drift : LegendreInputs.Hleft (Real.exp (b:ℝ))-LegendreInputs.Hleft (Real.exp (a:ℝ)) ≤
        Real.log (b:ℝ)-Real.log (a:ℝ)+((H27a.smallLogHi b b:ℝ)-(H27a.smallLogLo a a:ℝ)) := by linarith only [low,up]
    have sum := subset_mass S (Rat.cast_le.mpr ab) drift points
    have ap : 0<a := by linarith [lower.1]
    have inc := knotLogUpper_sound a b ap ab
    rw [Real.log_div (Rat.cast_pos.mpr (ap.trans_le ab)).ne' (Rat.cast_pos.mpr ap).ne'] at inc
    rw [fee,ite_eq_left early]
    push_cast
    linarith only [inc,sum]
  · rw [fee,ite_eq_right early]
    exact S9Harmonic.harmonic_bound pe S a b (lower.2.resolve_right early) ab points

theorem residual_bin (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n q R C U : ℕ)
    (a b G Q D : ℚ) (S : Finset ℕ) (coeff : ℕ → ℝ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (r2 : 2 ≤ R) (cq : C ≤ q) (gp : 0 < G) (base : (G:ℝ) ≤ gram (gramSupport (R:ℝ) C))
    (qr : (q:ℝ)/(2*n) ≤ (Q:ℝ)) (depth : R+1 ≤ 10000^(Nat.log 10000 (R+1)+1))
    (dp : 0 ≤ D) (positive : 0 ≤ unitRate r R U G Q) (lower : 9/2 ≤ a ∧ (7≤a ∨ b≤11)) (ab : a ≤ b)
    (points : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b ∧ p ≤ U)
    (density : ∀ p ∈ S, 0 ≤ coeff p ∧ coeff p ≤ (D:ℝ)) :
    ∑ p ∈ S, coeff p * quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q) * ((D * unitRate r R U G Q * fee a b:ℚ):ℝ) := by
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
end LegendreP2.Proofs.S8EarlyHarmonic
