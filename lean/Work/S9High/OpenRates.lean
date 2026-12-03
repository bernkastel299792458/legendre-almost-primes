import WeightedRates
import LinearEnvelope
namespace LegendreP2.Proofs.S9OpenRates
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval Finset
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K3
open LegendreP2.Proofs.S9LinearCheck (sec)
open LegendreP2.Proofs.S9Weighted (Band density roundup)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

/-- The quote supplies a lower logarithm for any secondary radius. -/
def secondaryGram (v : ResidualQuote) : ℚ := v.eps+GramK3.bonus3 (sec v)
def depth (v : ResidualQuote) : ℕ := Nat.log 10000 (sec v+1)
def phaseRate (v : ResidualQuote) (r : BandRow) : ℚ :=
  ((sec v:ℚ)^2*v.base.ratio)^2*Q7.phaseConst (depth v) (sec v)/(4*r.delta*(1-r.delta)*(secondaryGram v)^2)

def unitRate (v : ResidualQuote) (r : BandRow) (b : Band) : ℚ :=
  1/secondaryGram v/(b.a:ℚ)+phaseRate v r*(b.b-1:ℕ)

def binCost (v : ResidualQuote) (r : BandRow) (e : AbelStep) (b : Band) : ℚ :=
  roundup (density v r e b * unitRate v r b)

theorem phaseRate_nonneg {v : ResidualQuote} {r : BandRow}
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) : 0 ≤ (phaseRate v r:ℝ) := by
  have h : 0 ≤ (Q7.phaseConst (depth v) (sec v):ℚ) := by
    unfold Q7.phaseConst Q5.PhaseUniform.rho Q5.PhaseUniform.c0 Q5.PhaseUniform.c1 Q5.PhaseUniform.c2
    positivity
  have h' := (Rat.cast_nonneg (K := ℝ)).mpr h
  have d1 := hd.1
  have dd : 0 < 1-(r.delta:ℝ) := by linarith [hd.2]
  unfold phaseRate
  push_cast
  positivity

theorem unit_bound {v : ResidualQuote} {r : BandRow} {n q p : ℕ} {b : Band}
    (ok : b.check = true) (lb : b.a ≤ p) (ub : p < b.b) (s2 : 2 ≤ sec v)
    (hn : 0 < n) (hq : 0 < q) (sc : (sec v:ℝ) ≤ q) (sK : sec v+1 ≤ 10000^(depth v+1))
    (gp : 0 < secondaryGram v) (ex : (expPoint 16 (v.eps)).hi ≤ (sec v:ℚ))
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (qe : (q:ℝ)/(2*n) ≤ (v.base.ratio:ℝ)) :
    quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q)*(unitRate v r b:ℝ) := by
  let s := sec v
  have sx : 1 < (s:ℝ) := by exact_mod_cast s2
  have hlog : (v.eps:ℝ) ≤ Real.log s := by
    have eb := (expPoint_sound 16 (v.eps)).2.trans ((Rat.cast_le (K := ℝ)).mpr ex)
    push_cast at eb
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) eb
  have gram : (secondaryGram v:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (s:ℝ) s) := by
    have lb := GramK3.gramBound3 s (by dsimp [s]; omega)
    simpa [secondaryGram,s] using (add_le_add_left hlog (GramK3.bonus3 s:ℝ)).trans lb
  have zr : 0 ≤ (v.base.ratio:ℝ) := (div_nonneg (by positivity) (by positivity)).trans qe
  have qb := (div_le_iff₀ (show 0 < (2:ℝ)*n by positivity)).mp qe
  have sz : (s:ℝ)^2 * ((p*q:ℕ):ℝ) ≤ 2*n*((s:ℝ)^2*p*v.base.ratio) := by
    push_cast
    calc
      _ = ((s:ℝ)^2*p)*q := by ring
      _ ≤ ((s:ℝ)^2*p)*((v.base.ratio:ℝ)*(2*n)) := mul_le_mul_of_nonneg_left qb (by positivity)
      _ = _ := by ring
  obtain ⟨ba,_,_,_,_⟩ := b.facts ok
  have pa : 0 < p := by omega
  have pr : (0:ℝ) < p := Nat.cast_pos.mpr pa
  have z := Q7.residualPair_price r n q p s s (secondaryGram v:ℝ) ((s:ℝ)^2*p*v.base.ratio) (depth v) s
    hn hq pa hd sx sc (Rat.cast_pos.mpr gp) gram (by positivity) sz (by dsimp [s]; omega) le_rfl (by exact_mod_cast sK)
  have calcRate : ((1/(secondaryGram v:ℝ)+((s:ℝ)^2*p*v.base.ratio)^2*(Q7.phaseConst (depth v) s:ℝ)/
      (4*r.delta*(1-r.delta)*(secondaryGram v)^2))/p) = 1/(secondaryGram v:ℝ)/p+(phaseRate v r:ℝ)*p := by
    unfold phaseRate
    push_cast
    dsimp [s]
    rw [add_div]
    congr 1
    field_simp [pr.ne'] <;> ring
  rw [calcRate] at z
  have rate := add_le_add
    (div_le_div_of_nonneg_left (one_div_nonneg.mpr ((Rat.cast_pos (K := ℝ)).mpr gp).le)
      (by exact_mod_cast (show 0 < b.a by omega)) (Nat.cast_le.mpr lb))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show p ≤ b.b-1 by omega) : (p:ℝ) ≤ (b.b-1:ℕ)) (phaseRate_nonneg (v := v) hd))
  have d : 0 ≤ 1-(r.delta:ℝ) := by linarith [hd.2]
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa [unitRate,s] using rate

theorem restrictedFacts {r : BandRow} {n q p R C : ℕ} {E V G zBase rho logHi : ℝ}
    (pr : p ∈ pairSupport (r.kernel n) (gramSupport (R:ℝ) C) q)
    (hE : 0 < E) (hl : E ≤ (r.tau:ℝ)*logX n)
    (hv : V = r.V) (hr : 1 < (R:ℝ)) (hg : 0 < G)
    (hg' : G ≤ gram (gramSupport (R:ℝ) C)) (rlog : Real.log R ≤ logHi)
    (zp : 1 < zBase) (pf : zBase ≤ p) (rh : 1 ≤ rho) (fr : zBase ≤ rho*(zBase-1)) :
    (r.kernel n).w p ≤ Real.log p/E-V ∧
    (1-rho*(logHi+1.48)/G)+(rho/G)*Real.log p ≤ 1+selbergCoeff (gramSupport (R:ℝ) C) p := by
  have pp := (Finset.mem_filter.mp pr).2.1
  have p1 : 1 < (p:ℝ) := zp.trans_le pf
  have sm : (p:ℝ) < R := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (show p ∈ gramSupport (R:ℝ) C from (Finset.mem_filter.mp pr).1)).1)
  have rat : (p:ℝ)/((p:ℝ)-1) ≤ rho := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [fr, mul_nonneg (sub_nonneg.mpr rh) (sub_nonneg.mpr pf)]
  constructor
  · subst V
    calc
      _ ≤ Real.log p / Real.log (r.kernel n).D - (r.V:ℝ) :=
        (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ _ := by
        change Real.log p / Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _ ≤ _
        rw [Real.log_exp]
        exact sub_le_sub_right (div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hE hl) _
  · have H := Q7.one_add_coeff_ge (R:ℝ) C p pp hr sm.le rho rat G hg hg' (logHi-Real.log p)
      (sub_le_sub_right rlog _)
    exact le_trans (by ring_nf; rfl) H

#print axioms unit_bound
#print axioms restrictedFacts
end LegendreP2.Proofs.S9OpenRates
