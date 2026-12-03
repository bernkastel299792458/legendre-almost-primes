import WeightedSum

namespace LegendreP2.Proofs.S9Weighted
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval Finset
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K3
open LegendreP2.Proofs.S9LinearCheck (sec secG secLog)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def density (v : ResidualQuote) (r : BandRow) (e : AbelStep) (b : Band) : ℚ :=
  let w := v.base
  let u := b.high / (r.tau*r.lo)
  let cf := 1 - (b.a:ℚ)/((b.a:ℚ)-1)*(w.logHi-b.low+37/25)/w.gram
  max 0 (min (r.U-r.V) (min (u-r.V) (curvature r*u^2))-amplitude r e*(max 0 cf)^2)

def ph (v : ResidualQuote) (r : BandRow) : ℚ :=
  ((sec v:ℚ)^2*v.base.ratio)^2*Q7.phaseConst 2 (sec v)/(4*r.delta*(1-r.delta)*(secG (sec v))^2)

def unitQuote (v : ResidualQuote) (r : BandRow) (b : Band) : ℚ :=
  1/secG (sec v)/(b.a:ℚ)+ph v r*(b.b-1:ℕ)

def roundup (x : ℚ) : ℚ := ((⌈x*10^12⌉:ℤ):ℚ)/10^12
def cost (v : ResidualQuote) (r : BandRow) (e : AbelStep) (b : Band) : ℚ :=
  roundup (density v r e b * unitQuote v r b)

theorem roundup_ge (x : ℚ) : x ≤ roundup x := by
  unfold roundup
  rw [le_div_iff₀ (by norm_num)]
  exact Int.le_ceil _

theorem density_bound {r : BandRow} {e : AbelStep} {v : ResidualQuote} {b : Band} {p n q : ℕ}
    (ok : b.check = true) (pp : p ∈ pairSupport (r.kernel n) (gramSupport (v.base.R:ℝ) v.base.R) q)
    (lb : b.a ≤ p) (ub : p < b.b)
    (ell : 0 < (r.tau:ℝ)*r.lo) (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n)
    (K : 0 ≤ (amplitude r e:ℝ)) (cur : 0 ≤ (curvature r:ℝ))
    (r1 : 1 < (v.base.R:ℝ)) (gpos : 0 < (v.base.gram:ℝ))
    (gBound : (v.base.gram:ℝ) ≤ gram (gramSupport (v.base.R:ℝ) v.base.R))
    (logHi : Real.log v.base.R ≤ (v.base.logHi:ℝ))
    (wp : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    pairCoeff (r.kernel n) (gramSupport (v.base.R:ℝ) v.base.R) (amplitude r e:ℝ) p ≤
      (density v r e b:ℝ) := by
  obtain ⟨a,_,lo,hi,_⟩ := b.facts ok
  have apos : (1:ℝ) < b.a := by exact_mod_cast a
  have ab : (b.a:ℝ) ≤ p := Nat.cast_le.mpr lb
  have pr := (Finset.mem_filter.mp pp).2.1
  have pb : p ≤ b.b-1 := by omega
  have logub := (Real.log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr pb)).trans hi
  have loglb := lo.trans (Real.log_le_log (by positivity : 0 < (b.a:ℝ)) ab)
  have denom : (0:ℝ) < (b.a:ℝ)-1 := sub_pos.mpr apos
  have rho : 1 ≤ (b.a:ℝ)/(b.a-1) := by apply (le_div_iff₀ denom).mpr; linarith
  have fr : (b.a:ℝ) ≤ (b.a:ℝ)/(b.a-1)*(b.a-1) := by rw [div_mul_cancel₀ _ denom.ne']
  obtain ⟨lin,_⟩ := S9Linear.facts pp ell ell' rfl r1 gpos gBound logHi apos ab rho fr
  have small : (p:ℝ) < v.base.R := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (show p ∈ gramSupport (v.base.R:ℝ) v.base.R from (Finset.mem_filter.mp pp).1)).1)
  have ratio : (p:ℝ)/((p:ℝ)-1) ≤ (b.a:ℝ)/(b.a-1) := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [fr, mul_nonneg (sub_nonneg.mpr rho) (sub_nonneg.mpr ab)]
  have cof := Q7.one_add_coeff_ge (v.base.R:ℝ) v.base.R p pr r1 small.le _ ratio _ gpos gBound
    ((v.base.logHi:ℝ)-b.low) (sub_le_sub logHi loglb)
  let u := (b.high:ℝ)/((r.tau:ℝ)*r.lo)
  have xu : Real.log p/((r.tau:ℝ)*r.lo) ≤ u := div_le_div_of_nonneg_right logub ell.le
  have wx : (r.kernel n).w p ≤ min ((r.U:ℝ)-r.V) (min (u-r.V) ((curvature r:ℝ)*u^2)) :=
    le_min (min_le_left _ _) (le_min (lin.trans (sub_le_sub_right xu _))
      (wp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) ell.le) xu 2) cur)))
  have H := Q7.unpaid_le wx K cof
  unfold density
  push_cast
  simpa only [pairCoeff,u,show (1.48:ℝ) = 37/25 by norm_num] using H

theorem ph_nonneg {v : ResidualQuote} {r : BandRow}
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) : 0 ≤ (ph v r:ℝ) := by
  have h : 0 ≤ (Q7.phaseConst 2 (sec v):ℚ) := by
    unfold Q7.phaseConst Q5.PhaseUniform.rho Q5.PhaseUniform.c0 Q5.PhaseUniform.c1 Q5.PhaseUniform.c2
    positivity
  have h' := (Rat.cast_nonneg (K := ℝ)).mpr h
  have d1 := hd.1
  have dd : 0 < 1-(r.delta:ℝ) := by linarith [hd.2]
  unfold ph
  push_cast
  positivity

theorem unit_bound {v : ResidualQuote} {r : BandRow} {n q p : ℕ} {b : Band}
    (ok : b.check = true) (lb : b.a ≤ p) (ub : p < b.b) (s2 : 2 ≤ sec v)
    (hn : 0 < n) (hq : 0 < q) (sc : (sec v:ℝ) ≤ q) (sK : sec v+1 ≤ 10000^3)
    (gp : 0 < secG (sec v)) (ex : (expPoint 16 (secLog (sec v))).hi ≤ (sec v:ℚ))
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (qe : (q:ℝ)/(2*n) ≤ (v.base.ratio:ℝ)) :
    quotientMass r n (p*q) (fun u => siftIndicator u q) ≤
      ((1-(r.delta:ℝ))*(2*n)/q)*(unitQuote v r b:ℝ) := by
  let s := sec v
  have sx : 1 < (s:ℝ) := by exact_mod_cast s2
  have hlog : (secLog s:ℝ) ≤ Real.log s := by
    have eb := (expPoint_sound 16 (secLog s)).2.trans ((Rat.cast_le (K := ℝ)).mpr ex)
    push_cast at eb
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) eb
  have gram : (secG s:ℝ) ≤ LegendreP2.Skeleton.gram (gramSupport (s:ℝ) s) := by
    have lb := GramK3.gramBound3 s (by dsimp [s]; omega)
    simpa [secG] using (add_le_add_left hlog (GramK3.bonus3 s:ℝ)).trans lb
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
  have z := Q7.residualPair_price r n q p s s (secG s:ℝ) ((s:ℝ)^2*p*v.base.ratio) 2 s
    hn hq pa hd sx sc (Rat.cast_pos.mpr gp) gram (by positivity) sz (by dsimp [s]; omega) le_rfl (by exact_mod_cast sK)
  have calcRate : ((1/(secG s:ℝ)+((s:ℝ)^2*p*v.base.ratio)^2*(Q7.phaseConst 2 s:ℝ)/
      (4*r.delta*(1-r.delta)*(secG s)^2))/p) = 1/(secG s:ℝ)/p+(ph v r:ℝ)*p := by
    unfold ph
    push_cast
    dsimp [s]
    rw [add_div]
    congr 1
    field_simp [pr.ne'] <;> ring
  rw [calcRate] at z
  have rate := add_le_add
    (div_le_div_of_nonneg_left (one_div_nonneg.mpr ((Rat.cast_pos (K := ℝ)).mpr gp).le)
      (by exact_mod_cast (show 0 < b.a by omega)) (Nat.cast_le.mpr lb))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show p ≤ b.b-1 by omega) : (p:ℝ) ≤ (b.b-1:ℕ)) (ph_nonneg (v := v) hd))
  have d : 0 ≤ 1-(r.delta:ℝ) := by linarith [hd.2]
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa [unitQuote,s] using rate

#print axioms density_bound
#print axioms unit_bound
end LegendreP2.Proofs.S9Weighted
