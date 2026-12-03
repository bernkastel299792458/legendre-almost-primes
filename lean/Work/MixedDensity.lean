import MixedCell
import S9High.FlexChain

namespace LegendreP2.Proofs.S8MixedBin
open LegendreP2.Skeleton G25 H25 K2 K2.PhaseSquareA S9Harmonic Finset LegendreP2.Interval
open S8MixedCell (Cert)
set_option maxHeartbeats 0
set_option maxRecDepth 160000

def floorAmp (s : SecondaryGram.Quote) (b : FlexSlab) : ℚ :=
  if s.cut ≤ b.lowN then 1 else
    max 0 (min 1 (1 - ((b.lowN:ℚ)/(b.lowN-1))*(s.logHi+37/25-b.lowLog)/s.floor))

def density (v : Cert) (r : BandRow) (e : AbelStep) (b : FlexSlab) : ℚ :=
  let x := b.highLog/(r.tau*r.lo)
  let L := (1-v.alpha)*floorAmp v.big b + v.alpha*floorAmp v.small b
  max 0 (min (r.U-r.V) (min (x-r.V) (curvature r*x^2)) - amplitude r e*L^2)

private theorem floor_nonneg (s : SecondaryGram.Quote) (b : FlexSlab) : 0 ≤ floorAmp s b := by
  unfold floorAmp; split
  · norm_num
  · exact le_max_left _ _

/-- The genuine restricted square may be absent at a prime outside its cutoff. -/
theorem floor_sound {s : SecondaryGram.Quote} {b : FlexSlab} {p : ℕ}
    (prime : p.Prime) (lower : b.lowN ≤ p) (one : 1<b.lowN)
    (loglow : (b.lowLog:ℝ) ≤ Real.log p)
    (r1 : 1<(s.radius:ℝ)) (gp : 0<(s.floor:ℝ)) (gramLo : (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut))
    (maxlog : Real.log s.radius ≤ (s.logHi:ℝ)) :
    (floorAmp s b:ℝ) ≤ 1+S8Mixed.supported (gramSupport (s.radius:ℝ) s.cut)
      (selbergCoeff (gramSupport (s.radius:ℝ) s.cut)) p := by
  classical
  let T := gramSupport (s.radius:ℝ) s.cut
  by_cases member : p∈T
  · have pc : p<s.cut := Nat.cast_lt.mp ((mem_filter.mp member).2.2.2 p (Nat.mem_primeFactors.mpr ⟨prime,dvd_rfl,prime.ne_zero⟩))
    have inside : ¬s.cut≤b.lowN := by omega
    have pr : (p:ℝ)<s.radius := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp member).1)
    have apos : (1:ℝ) < b.lowN := by exact_mod_cast one
    have ab : (b.lowN:ℝ) ≤ p := Nat.cast_le.mpr lower
    let rho := (b.lowN:ℝ)/(b.lowN-1)
    have den : 0 < (b.lowN:ℝ)-1 := by linarith
    have rho1 : 1≤rho := (le_div_iff₀ den).mpr (by linarith)
    have eq : rho*(b.lowN-1)=b.lowN := div_mul_cancel₀ _ den.ne'
    have ratio : (p:ℝ)/(p-1) ≤ rho := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith only [eq, mul_nonneg (sub_nonneg.mpr rho1) (sub_nonneg.mpr ab)]
    have base := Q7.one_add_coeff_ge (s.radius:ℝ) s.cut p prime r1 pr.le rho ratio _ gp gramLo
      ((s.logHi:ℝ)-b.lowLog) (sub_le_sub maxlog loglow)
    have mag := (abs_le.mp ((G12.optimal_square T (G12.support_divClosed r1)).2.1 p member)).1
    have zero : 0 ≤ 1+selbergCoeff T p := by linarith
    rw [floorAmp,if_neg inside]
    push_cast
    change _ ≤ 1+S8Mixed.supported T (selbergCoeff T) p
    simp only [S8Mixed.supported,if_pos member]
    apply max_le zero
    apply (min_le_right _ _).trans
    convert base using 1 <;> dsimp [rho,T] <;> ring
  · change _ ≤ 1+S8Mixed.supported T (selbergCoeff T) p
    simp only [S8Mixed.supported,if_neg member,add_zero]
    unfold floorAmp
    split
    · norm_num
    · push_cast
      exact max_le (by norm_num) (min_le_left _ _)

/-- The same marking fee is bounded simultaneously by the two nested support estimates. -/
theorem density_sound {r : BandRow} {e : AbelStep} {v : Cert} {b : FlexSlab} {n q p : ℕ}
    (pm : p ∈ pairSupport (r.kernel n) (gramSupport (v.big.radius:ℝ) v.big.cut) q)
    (a0 : 0≤(v.alpha:ℝ)) (a1 : (v.alpha:ℝ)≤1)
    (one : 1 < b.lowN) (lower : b.lowN≤p) (loglow : (b.lowLog:ℝ)≤Real.log p)
    (loghigh : Real.log p≤(b.highLog:ℝ)) (ell : 0<(r.tau:ℝ)*r.lo)
    (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0≤(amplitude r e:ℝ)) (cur : 0≤(curvature r:ℝ))
    (r1 : 1<(v.big.radius:ℝ)) (gp : 0<(v.big.floor:ℝ)) (g : (v.big.floor:ℝ) ≤ gram (gramSupport (v.big.radius:ℝ) v.big.cut))
    (lr : Real.log v.big.radius ≤ (v.big.logHi:ℝ))
    (aR : 1<(v.small.radius:ℝ)) (ap : 0<(v.small.floor:ℝ)) (ag : (v.small.floor:ℝ) ≤ gram (gramSupport (v.small.radius:ℝ) v.small.cut))
    (la : Real.log v.small.radius ≤ (v.small.logHi:ℝ))
    (wp : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    S8Mixed.shortfall (r.kernel n) (S8Mixed.blend (gramSupport (v.big.radius:ℝ) v.big.cut)
      (gramSupport (v.small.radius:ℝ) v.small.cut) v.alpha) (amplitude r e) p ≤ (density v r e b:ℝ) := by
  have pr := (mem_filter.mp pm).2.1
  have B := floor_sound pr lower one loglow r1 gp g lr
  have A := floor_sound pr lower one loglow aR ap ag la
  simp only [S8Mixed.supported,if_pos (mem_filter.mp pm).1] at B
  have cf := add_le_add (mul_le_mul_of_nonneg_left B (sub_nonneg.mpr a1))
    (mul_le_mul_of_nonneg_left A a0)
  rw [← S8Mixed.singleton] at cf
  have z : 0 ≤ (1-(v.alpha:ℝ))*(floorAmp v.big b:ℝ) + (v.alpha:ℝ)*floorAmp v.small b :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr a1) (Rat.cast_nonneg.mpr (floor_nonneg _ _)))
      (mul_nonneg a0 (Rat.cast_nonneg.mpr (floor_nonneg _ _)))
  let x := (b.highLog:ℝ)/((r.tau:ℝ)*r.lo)
  have xu : Real.log p/((r.tau:ℝ)*r.lo) ≤ x := div_le_div_of_nonneg_right loghigh ell.le
  have lin : (r.kernel n).w p ≤ Real.log p/((r.tau:ℝ)*r.lo)-r.V := by
    have hh := div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ell ell'
    change min _ (min (Real.log p/Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _) _) ≤ _
    rw [Real.log_exp]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right hh _)
  have w := le_min (min_le_left _ _ : (r.kernel n).w p ≤ (r.U:ℝ)-r.V)
    (le_min (lin.trans (sub_le_sub_right xu _)) (wp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) ell.le) xu 2) cur)))
  unfold S8Mixed.shortfall density
  push_cast
  exact max_le_max_left 0 (sub_le_sub w (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z cf 2) K))

#print axioms floor_sound
#print axioms density_sound
end LegendreP2.Proofs.S8MixedBin
