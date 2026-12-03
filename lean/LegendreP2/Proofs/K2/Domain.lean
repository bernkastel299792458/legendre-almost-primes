import LegendreP2.Proofs.K2.FiniteMoment
import LegendreP2.Proofs.H25.LPWidths
import LegendreP2.Proofs.K2.Tariff

/-! S9 §5. Geometry of a fixed radius throughout a closed log-window, and the low-radius first-moment tariff.
Ported verbatim (namespace renamed) from the H25A task by work/port.py. -/

-- ==== from H25A FutureSquare26Part01.lean lines 121-383 ====
namespace LegendreP2.Proofs.K2.MomentDomainA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval Finset
set_option Elab.async false

/-- Geometry for a square radius throughout a closed logarithmic window. -/
structure Domain (r : BandRow) (e : AbelStep) (b R Q : ℚ) (n q : ℕ) : Prop where
  ell_pos : 0 < (r.tau:ℝ)*logX n
  ell_lo : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n
  ell_hi : (r.tau:ℝ)*logX n ≤ (r.tau:ℝ)*b
  amp : (r.kernel n).W-(r.kernel n).w q ≤ (lpAmp r e:ℝ)
  cut : (R:ℝ) ≤ (r.kernel n).cut q
  quotient : (q:ℝ)/(2*n) ≤ Q
  prime_log_lo : ∀ p ∈ pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q,
    (r.tau:ℝ)*r.a*r.lo ≤ Real.log p
  prime_log_hi : ∀ p ∈ pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q,
    Real.log p ≤ Real.log R
  prime_floor : ∀ p ∈ pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q,
    (((expPoint 16 (r.tau*r.a*r.lo)).lo:ℚ):ℝ) ≤ p
  prime_weight : ∀ p ∈ pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q,
    (r.kernel n).w p ≤ ((r.curve:ℝ)*9*((r.U:ℝ)-1/3))*
      (Real.log p/((r.tau:ℝ)*r.lo))^2

theorem verify {r : BandRow} {e : AbelStep} {b R Q : ℚ} {n q : ℕ}
    (hb : r.hi = some b) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (mem : InCell r n e q)
    (hl : 0 < r.lo) (ht : 0 < r.tau) (ha : 0 ≤ r.a) (he0 : 0 ≤ e.lo)
    (he1 : e.hi ≤ 1) (hx : 0 ≤ 1/2-r.tau*e.hi) (hm : 0 ≤ r.curve*9*(r.U-1/3))
    (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hcutQ : R ≤ (expPoint 16 (r.tau*r.lo*e.lo)).lo)
    (hcutS : R ≤ (expPoint 16 (r.tau*r.lo*((1-e.hi)/2))).lo)
    (hwidth : 1 ≤ 2*Q*(expPoint 16 ((1/2-r.tau*e.hi)*r.lo)).lo) :
    Domain r e b R Q n q := by
  classical
  let ell := (r.tau:ℝ)*logX n
  have ht' : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr ht
  have ll : 0 < (r.tau:ℝ)*r.lo := mul_pos ht' (Rat.cast_pos.mpr hl)
  have lell : (r.tau:ℝ)*r.lo ≤ ell := mul_le_mul_of_nonneg_left hc.1 ht'.le
  have hell : 0 < ell := ll.trans_le lell
  have uell : ell ≤ (r.tau:ℝ)*b :=
    mul_le_mul_of_nonneg_left (hc.2 b (by simp [hb])) ht'.le
  have qpos : 0 < (q:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from mem.1)).pos
  have low := mem.2
  have high : (q:ℝ) < r.cut n e.hi :=
    Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from mem.1))
  rw [cut_exponential] at low high
  have elo : (e.lo:ℝ) ≤ Real.log q / Real.log (r.kernel n).D := by
    change (e.lo:ℝ) ≤ Real.log q / Real.log (Real.exp ell)
    rw [Real.log_exp,le_div_iff₀ hell,mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) low
  have coef := (Rat.cast_nonneg (K := ℝ)).mpr hm
  push_cast at coef
  have amp : (r.kernel n).W-(r.kernel n).w q ≤ (lpAmp r e:ℝ) := by
    dsimp only [lpAmp]
    push_cast
    apply sub_le_sub_left
    apply min_le_min le_rfl (min_le_min (sub_le_sub_right elo _) _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr he0) elo 2) coef
  have radius (u : ℚ) (hu : 0 ≤ u) (fit : R ≤ (expPoint 16 (r.tau*r.lo*u)).lo) :
      (R:ℝ) ≤ Real.exp (ell*(u:ℝ)) := by
    have h := ((Rat.cast_le (K := ℝ)).mpr fit).trans (expPoint_sound 16 _).1
    push_cast at h
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right lell (Rat.cast_nonneg.mpr hu)))
  have rcut : (R:ℝ) ≤ (r.kernel n).cut q := by
    apply le_max_of_le_right
    refine le_min ((radius _ he0 hcutQ).trans low) (Real.le_sqrt_of_sq_le ((le_div_iff₀ qpos).mpr ?_))
    have hr := radius _ (div_nonneg (sub_nonneg.mpr he1) (by decide)) hcutS
    push_cast at hr
    change (R:ℝ)^2*q ≤ Real.exp ell
    have hs := mul_le_mul (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hR) hr 2) high.le qpos.le (sq_nonneg _)
    refine hs.trans_eq ?_
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    dsimp [ell]
    ring
  have factor : Real.exp ((1/2-(r.tau:ℝ)*e.hi)*logX n) *
      Real.exp ((r.tau:ℝ)*logX n*e.hi) = n := by
    rw [← Real.exp_add,show (1/2-(r.tau:ℝ)*e.hi)*logX n + (r.tau:ℝ)*logX n*e.hi =
        logX n/2 by ring]
    dsimp [logX]
    rw [Real.log_pow]
    push_cast
    rw [show 2*Real.log n/2 = Real.log n by ring,Real.exp_log (by positivity)]
  have rr : Real.exp ((1/2-(r.tau:ℝ)*e.hi)*logX n) ≤ (n:ℝ)/q :=
    (le_div_iff₀ qpos).mpr ((mul_le_mul_of_nonneg_left high.le (Real.exp_pos _).le).trans_eq factor)
  have expLo := (expPoint_sound 16 ((1/2-r.tau*e.hi)*r.lo)).1
  have posCoef := (Rat.cast_nonneg (K := ℝ)).mpr hx
  push_cast at expLo posCoef
  have hbox := (expLo.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1 posCoef))).trans rr
  have chk := (Rat.cast_le (K := ℝ)).mpr hwidth
  push_cast at chk
  have Qpos : 0 ≤ 2*(Q:ℝ) := mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hQ)
  have hdiv := chk.trans (mul_le_mul_of_nonneg_left hbox Qpos)
  rw [← mul_div_assoc,le_div_iff₀ qpos] at hdiv
  have quotient : (q:ℝ)/(2*n) ≤ Q := (div_le_iff₀ (by positivity)).mpr (by linarith only [hdiv])
  have zexp : Real.exp ((r.tau:ℝ)*r.a*r.lo) ≤ (r.kernel n).z := by
    change _ ≤ r.cut n r.a
    rw [cut_exponential,mul_right_comm (r.tau:ℝ) (logX n) (r.a:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1
      (mul_nonneg ht'.le (Rat.cast_nonneg.mpr ha)))
  have znum := (expPoint_sound 16 (r.tau*r.a*r.lo)).1
  push_cast at znum
  have facts (p : ℕ) (hp : p ∈ pairSupport (r.kernel n) (gramSupport (R:ℝ) R) q) :
      p.Prime ∧ (r.kernel n).z ≤ p ∧ (p:ℝ) < R := by
    obtain ⟨hs,hp,hz,_⟩ := Finset.mem_filter.mp hp
    exact ⟨hp,hz,Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)⟩
  refine ⟨hell,lell,uell,amp,rcut,quotient,?_,?_,?_,?_⟩
  · intro p hp
    have h := Real.log_le_log (Real.exp_pos _) (zexp.trans (facts p hp).2.1)
    simpa only [Real.log_exp] using h
  · intro p hp
    exact Real.log_le_log (Nat.cast_pos.mpr (facts p hp).1.pos) (facts p hp).2.2.le
  · intro p hp
    exact znum.trans (zexp.trans (facts p hp).2.1)
  · intro p hp
    have hlog := Real.log_natCast_nonneg p
    have htfrac := div_le_div_of_nonneg_left hlog ll lell
    have base : (r.kernel n).w p ≤ ((r.curve:ℝ)*9*((r.U:ℝ)-1/3))*(Real.log p/ell)^2 := by
      change min _ (min _ (_ * (Real.log p/Real.log (Real.exp ell))^2)) ≤ _
      rw [Real.log_exp]
      exact (min_le_right ..).trans (min_le_right ..)
    exact base.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hlog hell.le) htfrac 2) coef)

#print axioms verify
end LegendreP2.Proofs.K2.MomentDomainA


namespace LegendreP2.Proofs.K2.LowMomentA
open LegendreP2.Proofs.H25
open Finset LegendreP2.Skeleton LegendreP2.Proofs.G15 FiniteMomentA
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option Elab.async false

private def smallScale (A d : ℕ) : ℚ := (1004/1000)*weightQ 1 d/(d:ℚ)^2*
  ((4/35)*(1035/1000)+((54/35)*(d:ℚ)/A)*(27/10))

private theorem class_bound (A R K d : ℕ) (hA : 0 < A) (hlo : A ≤ R) (hhi : R ≤ 104060400)
    (hd : d ∈ (210:ℕ).divisors) :
    massQ R K 1 d ≤ (R:ℚ)^2*smallScale A d := by
  let T := (priceSupport R K).filter fun u => u.gcd 210 = d
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdiv (by decide)
  have dh : (0:ℚ) < d := by exact_mod_cast hd0
  have rmin : (A:ℚ) ≤ R := by exact_mod_cast hlo
  have ap : (0:ℚ) < A := by exact_mod_cast hA
  have shape (u : ℕ) (hu : u ∈ T) : d ∣ u ∧ u < R ∧ (u/d).Coprime 210 ∧ Squarefree u := by
    obtain ⟨hs,hh⟩ := mem_filter.mp hu
    obtain ⟨hR,_,hsf,_⟩ := mem_filter.mp hs
    rw [←hh]
    exact ⟨Nat.gcd_dvd_left ..,mem_range.mp hR,Nat.coprime_div_gcd_of_squarefree hsf (by decide),hsf⟩
  let W := (1004/1000:ℚ)*weightQ 1 d/d
  have hW : 0 ≤ W := div_nonneg (mul_nonneg (by norm_num) (weight_pos _)) dh.le
  have point (u : ℕ) (hu : u ∈ T) : weightQ 1 u ≤ W*((u:ℚ)*∏ p ∈ medium, localFactor p (u/d)) := by
    obtain ⟨dv,hr,hc,hs⟩ := shape u hu
    have eq := Nat.mul_div_cancel' dv
    have pos := Nat.div_pos (Nat.le_of_dvd hs.ne_zero.bot_lt dv) hd0
    have fit := product_medium (u/d) pos ((Nat.div_le_self ..).trans (hr.le.trans hhi)) hc
    have sq : Squarefree (d*(u/d)) := by rwa [eq]
    have hf := split_factor hdiv sq hc
    rw [eq] at hf
    have cast : (d:ℚ)*((u/d:ℕ):ℚ) = u := by exact_mod_cast eq
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg _)) (weight_pos _)).trans_eq ?_
    dsimp [W]; rw [←cast]; field_simp <;> ring
  have B := prime_product_sum medium T d R (fun q hq => (mem_filter.mp hq).2.2) hd0 (fun u hu =>
    ⟨(shape u hu).1,(shape u hu).2.1,(shape u hu).2.2.1⟩)
  have hrem : (54/35)*(R:ℚ)*(27/10) ≤ (R:ℚ)^2*((54/35)/(A:ℚ))*(27/10) := by
    rw [show (R:ℚ)^2*((54/35)/(A:ℚ))*(27/10) = ((R:ℚ)^2*(54/35)*(27/10))/(A:ℚ) by ring]
    apply (le_div_iff₀ ap).mpr
    nlinarith only [mul_le_mul_of_nonneg_right rmin (Nat.cast_nonneg (α := ℚ) R)]
  have B' := B.trans (add_le_add
    (mul_le_mul_of_nonneg_left medium_facts.1 (by positivity : 0 ≤ (4/35)*(R:ℚ)^2/d))
    ((mul_le_mul_of_nonneg_left medium_facts.2 (by positivity : 0 ≤ (54/35)*(R:ℚ))).trans
      hrem))
  calc
    _ ≤ ∑ u ∈ T, W*((u:ℚ)*∏ p ∈ medium, localFactor p (u/d)) := sum_le_sum point
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left B' hW
    _ = _ := by dsimp [W,smallScale]; field_simp <;> ring

private def matrix (A : ℕ) : ℚ := ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
    smallScale A d*smallScale A e*kernel d e

private theorem price (A R K : ℕ) (c : ℚ) (hA : 0 < A) (hl : A ≤ R) (hh : R ≤ 104060400)
    (hmat : matrix A ≤ c) :
    wheelPrice R K 1 ≤ c*(R:ℚ)^4 := by
  let S := (210:ℕ).divisors
  have cub (d : ℕ) (hd : d ∈ S) : massQ R K 1 d ≤ (R:ℚ)^2*smallScale A d :=
    class_bound A R K d hA hl hh hd
  have wc (d : ℕ) : 0 ≤ smallScale A d := by
    unfold smallScale
    have hx := weight_pos d
    positivity
  have wm (d : ℕ) : 0 ≤ massQ R K 1 d := sum_nonneg (fun i _ => weight_pos i)
  have kg (d e : ℕ) : 0 ≤ kernel d e := by
    apply prod_nonneg; intro p hp
    have h : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold discountQ
    exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity))) (sq_nonneg _)
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (R:ℚ)^4*(smallScale A d*smallScale A e*kernel d e) := by
      apply sum_le_sum; intro d hd
      apply sum_le_sum; intro e he
      have h := mul_le_mul_of_nonneg_right (mul_le_mul (cub d hd) (cub e he)
        (wm e) (mul_nonneg (sq_nonneg _) (wc d))) (kg d e)
      exact h.trans_eq (by ring)
    _ = (R:ℚ)^4*(∑ d ∈ S, ∑ e ∈ S, smallScale A d*smallScale A e*kernel d e) := by simp only [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmat (by positivity : 0 ≤ (R:ℚ)^4)).trans_eq (mul_comm ..)

/-- A first absolute moment for every strict cutoff and each integer radius in the certified range. -/
private theorem for_radius (A R : ℕ) (C : ℝ) (c : ℚ) (ha : 1 < A) (hlo : A ≤ R)
    (hhi : R ≤ 104060400) (hmat : matrix A ≤ c) :
    let S := gramSupport (R:ℝ) C
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ) * |lcmCoeff S (selbergCoeff S) m|) ≤
      (c:ℝ)*(R:ℝ)^4 := by
  dsimp only
  have h := signed_moments_price (R:ℝ) C (by exact_mod_cast (show 1 < R by omega)) 1 (by decide)
  simp only [pow_one,Nat.ceil_natCast] at h
  refine h.trans ?_
  have hcast := (Rat.cast_le (K := ℝ)).mpr (price A R ⌈C⌉₊ c (by omega) hlo hhi hmat)
  push_cast at hcast
  exact hcast

private theorem matrix40000 : matrix 40000 ≤ 224/1000 := by decide +kernel
private theorem matrix20000 : matrix 20000 ≤ 226/1000 := by decide +kernel
private theorem matrix10000 : matrix 10000 ≤ 231/1000 := by decide +kernel
private theorem matrix5000 : matrix 5000 ≤ 241/1000 := by decide +kernel
private theorem matrix3000 : matrix 3000 ≤ 255/1000 := by decide +kernel
private theorem matrix2000 : matrix 2000 ≤ 273/1000 := by decide +kernel

/-- Radius-dependent first absolute moment coefficient. -/
def cost (R : ℕ) : ℚ :=
  if 40000 ≤ R then 224/1000 else if 20000 ≤ R then 226/1000 else if 10000 ≤ R then 231/1000 else if 5000 ≤ R then 241/1000 else if 3000 ≤ R then 255/1000 else 273/1000

/-- Uniform over all real strict cutoffs, with the radius selecting its verified matrix. -/
theorem strongMoment (R : ℕ) (C : ℝ) (hlo : 2000 ≤ R) (hhi : R ≤ 104060400) :
    let S := gramSupport (R:ℝ) C
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ) * |lcmCoeff S (selbergCoeff S) m|) ≤
      (cost R : ℝ)*(R:ℝ)^4 := by
  unfold cost
  by_cases h40000 : 40000 ≤ R
  · rw [if_pos h40000]
    exact for_radius 40000 R C (224/1000) (by decide) h40000 hhi matrix40000
  rw [if_neg h40000]
  by_cases h20000 : 20000 ≤ R
  · rw [if_pos h20000]
    exact for_radius 20000 R C (226/1000) (by decide) h20000 hhi matrix20000
  rw [if_neg h20000]
  by_cases h10000 : 10000 ≤ R
  · rw [if_pos h10000]
    exact for_radius 10000 R C (231/1000) (by decide) h10000 hhi matrix10000
  rw [if_neg h10000]
  by_cases h5000 : 5000 ≤ R
  · rw [if_pos h5000]
    exact for_radius 5000 R C (241/1000) (by decide) h5000 hhi matrix5000
  rw [if_neg h5000]
  by_cases h3000 : 3000 ≤ R
  · rw [if_pos h3000]
    exact for_radius 3000 R C (255/1000) (by decide) h3000 hhi matrix3000
  rw [if_neg h3000]
  exact for_radius 2000 R C (273/1000) (by decide) hlo hhi matrix2000

#print axioms strongMoment
end LegendreP2.Proofs.K2.LowMomentA
