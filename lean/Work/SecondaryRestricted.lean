import S9High.HarmonicTail
import S9High.OpenRates

namespace LegendreP2.Proofs.S8Secondary
open LegendreP2.Skeleton G25 K2 K2.PhaseSquareA

def depth (R : ℕ) := Nat.log 10000 (R+1)
def phase (r : BandRow) (R : ℕ) (G Q : ℚ) : ℚ :=
  ((R:ℚ)^2*Q)^2*Q7.phaseConst (depth R) R/(4*r.delta*(1-r.delta)*G^2)
def rate (r : BandRow) (R a b : ℕ) (G Q : ℚ) : ℚ := 1/G/a+phase r R G Q*(b-1:ℕ)

/-- A secondary sieve may have arbitrary radius even when its entire prime support must lie below q. -/
theorem finitePair (r : BandRow) (n p q R C a b : ℕ) (G Q : ℚ)
    (hn : 0<n) (hq : 0<q) (a0 : 0<a) (lo : a≤p) (hi : p<b) (r2 : 2≤R) (cutoff : C≤q)
    (gp : 0<G) (base : (G:ℝ)≤gram (gramSupport (R:ℝ) C))
    (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (qr : (q:ℝ)/(2*n)≤(Q:ℝ)) :
    quotientMass r n (p*q) (fun u=>siftIndicator u q) ≤ ((1-(r.delta:ℝ))*(2*n)/q)*(rate r R a b G Q:ℝ) := by
  have pp := a0.trans_le lo
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have rp : 1<(R:ℝ) := by exact_mod_cast r2
  have Q0 : 0≤(Q:ℝ) := (div_nonneg (Nat.cast_nonneg q) (by positivity)).trans qr
  have qb := (div_le_iff₀ (show 0<(2:ℝ)*n by positivity)).mp qr
  have sz : (R:ℝ)^2*((p*q:ℕ):ℝ) ≤ 2*n*((R:ℝ)^2*p*Q) := by
    push_cast
    calc
      _ = ((R:ℝ)^2*p)*q := by ring
      _ ≤ ((R:ℝ)^2*p)*((Q:ℝ)*(2*n)) := mul_le_mul_of_nonneg_left qb (by positivity)
      _ = _ := by ring
  have depthOK : R+1≤10000^(depth R+1) := (Nat.lt_pow_succ_log_self (b:=10000) (by decide) (R+1)).le
  have bound := Q7.residualPair_price r n q p R C G ((R:ℝ)^2*p*Q) (depth R) R
    hn hq pp hd rp (Nat.cast_le.mpr cutoff) (Rat.cast_pos.mpr gp) base (by positivity) sz (by omega) le_rfl (by exact_mod_cast depthOK)
  have id : ((1/(G:ℝ)+((R:ℝ)^2*p*Q)^2*(Q7.phaseConst (depth R) R:ℝ)/(4*r.delta*(1-r.delta)*(G:ℝ)^2))/p)
      = 1/(G:ℝ)/p+(phase r R G Q:ℝ)*p := by
    unfold phase
    push_cast
    rw [add_div]
    congr 1
    field_simp [pr.ne'] <;> ring
  rw [id] at bound
  have nn : 0≤(Q7.phaseConst (depth R) R:ℚ) := by
    unfold Q7.phaseConst Q5.PhaseUniform.rho Q5.PhaseUniform.c0 Q5.PhaseUniform.c1 Q5.PhaseUniform.c2
    positivity
  have dd : 0≤1-(r.delta:ℝ) := by linarith [hd.2]
  have ph : 0≤(phase r R G Q:ℝ) := by
    have coef := (Rat.cast_nonneg (K:=ℝ)).mpr nn
    have d := hd.1
    unfold phase;push_cast;positivity
  have sum := add_le_add
    (div_le_div_of_nonneg_left (one_div_nonneg.mpr ((Rat.cast_pos (K:=ℝ)).mpr gp).le) (Nat.cast_pos.mpr a0) (Nat.cast_le.mpr lo))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show p≤b-1 by omega) : (p:ℝ)≤(b-1:ℕ)) ph)
  exact bound.trans (mul_le_mul_of_nonneg_left (by simpa [rate] using sum) (by positivity))

#print axioms finitePair
end LegendreP2.Proofs.S8Secondary
