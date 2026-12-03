import LegendreP2.Proofs.K4.SmallL0

/-! Q5 (A).  S8 PHASE8 §2 "平移平均的一阶矩", analytic branch, uniform in the radius.

K2 (`PhaseTariff.strongPhase`) bounds the sixteen class masses of the support with the H25A scales,
whose large-prime tail is controlled by "an integer `v ≤ 101⁴−1` has at most two prime factors
≥ 601"; this caps the radius at `R ≤ 104060400`.  Here:

* the medium primes are all primes in `[11, 10⁴)` (K4's kernel-checked list `L0`, prime, sorted
  and complete), expanded exactly as in PHASE8 (`FiniteMomentA.prime_product_sum`);
* a prime factor `p ≥ 10⁴` of `v < R` costs at most `ρ = 1 + 10001/(10000·9999)`, and there are at
  most `Nat.log 10000 R` of them (`10000^k ≤ v < R`).

The class scale `scaleU R d = ρ^k · w(d)/d² · ((4/35)·H₁ + (54/35)(d/R)·Π₂)` is therefore valid for
every integer radius `R ≥ 1`, and the 16×16 phase matrix (K2's certified primitive oscillations)
is a quadratic polynomial in `1/R`:

  `phaseCostU R = ρ^(2·Nat.log 10000 R) · (c₀ + c₁/R + c₂/R²)`,
  `c₀ = 0.163226417`, `c₁ = 97.021876`, `c₂ = 9141.014`.

`phase_uniform` : for every integer `R ≥ 2`, every real cut `C` (full support `C = R` or any
restricted support) and every `δ ∈ (0, 1/2]`,
  `G(S)²·squarePhase r n q S ≤ (q/(4δ·2n))·(phaseCostU R·R⁴)`,  `S = gramSupport R C`.
There is no upper bound on `R`.  At `R ∈ [10⁸, 5·10⁸]` the coefficient is 0.163293 (K2 band:
0.1662); at `log R = 75` it is 0.163488 (PHASE8 analytic at `log R = 20`: 0.163278). -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.Q5.PhaseUniform
open LegendreP2.Skeleton LegendreP2.Proofs.G15 LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseMoment LegendreP2.Proofs.K2.PhaseTariff
open LegendreP2.Proofs.K2.FiniteMomentA
open LegendreP2.Proofs.K4.SmallPhase (L0 L0_prime L0_sorted L0_complete)
set_option maxRecDepth 100000

/-! ### Prime factors at least 10⁴ -/

/-- Cap for `ratio p = 1 + (p+1)/(p(p-1))` at `p ≥ 10⁴`. -/
def rho : ℚ := 1 + 10001/(10000*9999)

theorem rho_ge : 1 ≤ rho := by unfold rho; norm_num

theorem addend_nonneg' {p : ℕ} (hp : p.Prime) : 0 ≤ addend p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  unfold addend
  exact div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

theorem addend_large {p : ℕ} (hp : 10000 ≤ p) : addend p ≤ 10001/(10000*9999) := by
  have h : (10000:ℚ) ≤ p := by exact_mod_cast hp
  unfold addend
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith [mul_nonneg (show (0:ℚ) ≤ p-10000 by linarith) (show (0:ℚ) ≤ p by positivity)]

theorem tail_card (v R : ℕ) (hv : 0 < v) (hvR : v < R) :
    (v.primeFactors.filter (fun p => 10000 ≤ p)).card ≤ Nat.log 10000 R := by
  set T := v.primeFactors.filter (fun p => 10000 ≤ p)
  have h₁ : 10000^T.card ≤ ∏ p ∈ T, p := by
    simpa only [prod_const] using (prod_le_prod' (fun p (hp : p ∈ T) =>
      (mem_filter.mp hp).2 : ∀ p ∈ T, 10000 ≤ p))
  have h₂ : (∏ p ∈ T, p) ∣ v :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans v.prod_primeFactors_dvd
  have h₃ := Nat.le_of_dvd hv h₂
  exact Nat.le_log_of_pow_le (by norm_num) (h₁.trans (h₃.trans hvR.le))

theorem tail_prod (v R : ℕ) (hv : 0 < v) (hvR : v < R) :
    (∏ p ∈ v.primeFactors.filter (fun p => 10000 ≤ p), ratio p) ≤ rho ^ Nat.log 10000 R := by
  set T := v.primeFactors.filter (fun p => 10000 ≤ p)
  have h₁ : (∏ p ∈ T, ratio p) ≤ rho ^ T.card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (addend_nonneg'
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))) (fun p hp => ?_)
    have := addend_large (mem_filter.mp hp).2
    unfold ratio rho
    linarith
  exact h₁.trans (pow_le_pow_right₀ rho_ge (tail_card v R hv hvR))

/-! ### The medium primes `[11, 10⁴)` -/

theorem L0_lt : ∀ q ∈ L0, q < 10000 := by
  have h : L0.all (fun q => Nat.blt q 10000) = true := by decide +kernel
  intro q hq
  exact Nat.blt_eq.mp (List.all_eq_true.mp h q hq)

theorem L0_ge : ∀ q ∈ L0, 11 ≤ q := by
  have h : L0.all (fun q => Nat.ble 11 q) = true := by decide +kernel
  intro q hq
  exact Nat.ble_eq.mp (List.all_eq_true.mp h q hq)

theorem L0_nodup : L0.Nodup := L0_sorted.imp (fun h => ne_of_lt h)

/-- All primes in `[11, 10⁴)`. -/
def Qm : Finset ℕ := L0.toFinset

theorem mem_Qm {q : ℕ} : q ∈ Qm ↔ q ∈ L0 := List.mem_toFinset

theorem product_L0 (v R : ℕ) (hv : 0 < v) (hvR : v < R) (hc : v.Coprime 210) :
    (∏ p ∈ v.primeFactors, ratio p) ≤ rho ^ Nat.log 10000 R * (∏ q ∈ Qm, localFactor q v) := by
  let T := v.primeFactors.filter (fun p => p < 10000)
  have eq : Qm.filter (fun p => p ∣ v) = T := by
    ext p
    simp only [Qm, T, mem_filter, List.mem_toFinset, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, pv⟩
      exact ⟨⟨L0_prime p hp, pv, hv.ne'⟩, L0_lt p hp⟩
    · rintro ⟨⟨pr, pv, _⟩, less⟩
      have big : 11 ≤ p := by
        by_contra! little
        have finite : ∀ k : Fin 11, k.val.Prime → k.val ∣ 210 := by decide +kernel
        have pd := finite ⟨p, by omega⟩ pr
        exact pr.not_dvd_one (hc ▸ Nat.dvd_gcd pv pd)
      exact ⟨L0_complete 10000 le_rfl p pr big less, pv⟩
  have eqp : (∏ q ∈ Qm, localFactor q v) = ∏ p ∈ T, ratio p := by
    rw [← eq, prod_filter]
    rfl
  rw [eqp, show (∏ p ∈ v.primeFactors, ratio p) =
    (∏ p ∈ T, ratio p) * ∏ p ∈ v.primeFactors.filter (fun p => 10000 ≤ p), ratio p from
      (by simpa only [T, not_lt] using
        (prod_filter_mul_prod_filter_not v.primeFactors (fun p => p < 10000) ratio).symm),
    mul_comm]
  apply mul_le_mul_of_nonneg_right (tail_prod v R hv hvR)
  apply prod_nonneg
  intro p hp
  exact add_nonneg zero_le_one (addend_nonneg' (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))

/-! ### Upward-rounded products over `L0` -/

/-- `acc ↦ ⌈acc · num q / den q⌉` along the list. -/
def upFold (num den : ℕ → ℕ) (acc : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun a q => (a * num q + den q - 1) / den q) acc

theorem ceil_div_ge (a b : ℕ) (hb : 0 < b) : (a:ℚ) / b ≤ (((a + b - 1) / b : ℕ) : ℚ) := by
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  have h' : a ≤ (a + b - 1) / b * b := by omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h'

theorem upFold_bound (num den : ℕ → ℕ) (S : ℕ) (hS : 0 < S) :
    ∀ (l : List ℕ), (∀ q ∈ l, 0 < den q) → ∀ (acc : ℕ) (x : ℚ), 0 ≤ x → x ≤ (acc:ℚ) / S →
      x * (l.map fun q => (num q : ℚ) / den q).prod ≤ (upFold num den acc l : ℚ) / S
  | [], _, acc, x, _, h => by simpa [upFold] using h
  | q :: l, hden, acc, x, hx, h => by
    have hq := hden q List.mem_cons_self
    have hS' : (0:ℚ) < S := by exact_mod_cast hS
    have hq' : (0:ℚ) < den q := by exact_mod_cast hq
    have step : x * ((num q : ℚ) / den q) ≤
        (((acc * num q + den q - 1) / den q : ℕ) : ℚ) / S := by
      have c := ceil_div_ge (acc * num q) (den q) hq
      rw [Nat.cast_mul] at c
      have m := mul_le_mul_of_nonneg_right h (div_nonneg (Nat.cast_nonneg (num q)) hq'.le)
      refine m.trans ?_
      calc (acc:ℚ) / S * ((num q : ℚ) / den q) = ((acc:ℚ) * num q / den q) / S := by ring
        _ ≤ _ := div_le_div_of_nonneg_right c hS'.le
    have rest := upFold_bound num den S hS l (fun q' h' => hden q' (List.mem_cons_of_mem _ h'))
      ((acc * num q + den q - 1) / den q) (x * ((num q : ℚ) / den q))
      (mul_nonneg hx (div_nonneg (Nat.cast_nonneg _) hq'.le)) step
    simp only [List.map_cons, List.prod_cons, upFold, List.foldl_cons] at rest ⊢
    rw [← mul_assoc]
    exact rest

def h1Num (q : ℕ) : ℕ := q*q*(q-1)+q+1
def h1Den (q : ℕ) : ℕ := q*q*(q-1)
def p2Num (q : ℕ) : ℕ := q*q+1
def p2Den (q : ℕ) : ℕ := q*(q-1)

theorem upH1 : upFold h1Num h1Den 1000000000000 L0 = 1035136737198 := by decide +kernel
theorem upP2 : upFold p2Num p2Den 1000000000000 L0 = 3871027973126 := by decide +kernel

/-- `∏_{11 ≤ q < 10⁴} (1 + addend q / q)`, rounded up. -/
def H1 : ℚ := 1035136737198/1000000000000
/-- `∏_{11 ≤ q < 10⁴} (1 + addend q)`, rounded up. -/
def P2 : ℚ := 3871027973126/1000000000000

theorem prod_Qm_eq (f g : ℕ → ℚ) (h : ∀ q ∈ L0, f q = g q) :
    ∏ q ∈ Qm, f q = (L0.map g).prod := by
  rw [Qm, List.prod_toFinset _ L0_nodup, List.map_congr_left h]

theorem L0_facts : (∏ q ∈ Qm, (1 + addend q/(q:ℚ))) ≤ H1 ∧ (∏ q ∈ Qm, (1 + addend q)) ≤ P2 := by
  have h2 (q : ℕ) (hq : q ∈ L0) : 2 ≤ q := (by norm_num : 2 ≤ 11).trans (L0_ge q hq)
  have e1 : (∏ q ∈ Qm, (1 + addend q/(q:ℚ))) = (L0.map fun q => (h1Num q : ℚ) / h1Den q).prod := by
    apply prod_Qm_eq
    intro q hq
    have hq2 := h2 q hq
    have c1 : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have c2 : (q:ℚ) - 1 ≠ 0 := by
      have : (2:ℚ) ≤ q := by exact_mod_cast hq2
      linarith
    unfold addend h1Num h1Den
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
    field_simp
    ring
  have e2 : (∏ q ∈ Qm, (1 + addend q)) = (L0.map fun q => (p2Num q : ℚ) / p2Den q).prod := by
    apply prod_Qm_eq
    intro q hq
    have hq2 := h2 q hq
    have c1 : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have c2 : (q:ℚ) - 1 ≠ 0 := by
      have : (2:ℚ) ≤ q := by exact_mod_cast hq2
      linarith
    unfold addend p2Num p2Den
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)]
    field_simp
    ring
  have d1 : ∀ q ∈ L0, 0 < h1Den q := by
    intro q hq
    have := h2 q hq
    unfold h1Den
    have : 0 < q - 1 := by omega
    positivity
  have d2 : ∀ q ∈ L0, 0 < p2Den q := by
    intro q hq
    have := h2 q hq
    unfold p2Den
    have : 0 < q - 1 := by omega
    positivity
  have b1 := upFold_bound h1Num h1Den 1000000000000 (by norm_num) L0 d1 1000000000000 1
    zero_le_one (by norm_num)
  have b2 := upFold_bound p2Num p2Den 1000000000000 (by norm_num) L0 d2 1000000000000 1
    zero_le_one (by norm_num)
  rw [upH1, one_mul] at b1
  rw [upP2, one_mul] at b2
  constructor
  · rw [e1]; refine b1.trans (le_of_eq ?_); norm_num [H1]
  · rw [e2]; refine b2.trans (le_of_eq ?_); norm_num [P2]

/-! ### Class scales valid at every radius -/

def scaleU (R d : ℕ) : ℚ := rho ^ Nat.log 10000 R * weightQ 1 d / (d:ℚ)^2 *
  ((4/35)*H1 + ((54/35)*(d:ℚ)/R)*P2)

theorem class_boundU (R K d : ℕ) (hR : 0 < R) (hd : d ∈ (210:ℕ).divisors) :
    massQ R K 1 d ≤ (R:ℚ)^2 * scaleU R d := by
  let T := (priceSupport R K).filter fun u => u.gcd 210 = d
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdiv (by decide)
  have dh : (0:ℚ) < d := by exact_mod_cast hd0
  have Rh : (0:ℚ) < R := by exact_mod_cast hR
  have shape (u : ℕ) (hu : u ∈ T) : d ∣ u ∧ u < R ∧ (u/d).Coprime 210 ∧ Squarefree u := by
    obtain ⟨hs,hh⟩ := mem_filter.mp hu
    obtain ⟨hR',_,hsf,_⟩ := mem_filter.mp hs
    rw [←hh]
    exact ⟨Nat.gcd_dvd_left ..,mem_range.mp hR',Nat.coprime_div_gcd_of_squarefree hsf (by decide),hsf⟩
  let W := rho ^ Nat.log 10000 R * weightQ 1 d / d
  have hW : 0 ≤ W := div_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans rho_ge) _)
    (weight_pos _)) dh.le
  have point (u : ℕ) (hu : u ∈ T) : weightQ 1 u ≤ W*((u:ℚ)*∏ p ∈ Qm, localFactor p (u/d)) := by
    obtain ⟨dv,hr,hc,hs⟩ := shape u hu
    have eq := Nat.mul_div_cancel' dv
    have pos := Nat.div_pos (Nat.le_of_dvd hs.ne_zero.bot_lt dv) hd0
    have fit := product_L0 (u/d) R pos ((Nat.div_le_self ..).trans_lt hr) hc
    have sq : Squarefree (d*(u/d)) := by rwa [eq]
    have hf := split_factor hdiv sq hc
    rw [eq] at hf
    have cast : (d:ℚ)*((u/d:ℕ):ℚ) = u := by exact_mod_cast eq
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg _))
      (weight_pos _)).trans_eq ?_
    dsimp [W]; rw [←cast]; field_simp; try ring
  have B := prime_product_sum Qm T d R (fun q hq => L0_prime q (mem_Qm.mp hq)) hd0 (fun u hu =>
    ⟨(shape u hu).1,(shape u hu).2.1,(shape u hu).2.2.1⟩)
  have B' := B.trans (add_le_add
    (mul_le_mul_of_nonneg_left L0_facts.1 (by positivity : 0 ≤ (4/35)*(R:ℚ)^2/d))
    (mul_le_mul_of_nonneg_left L0_facts.2 (by positivity : 0 ≤ (54/35)*(R:ℚ))))
  calc
    _ ≤ ∑ u ∈ T, W*((u:ℚ)*∏ p ∈ Qm, localFactor p (u/d)) := sum_le_sum point
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left B' hW
    _ = _ := by dsimp [W, scaleU]; field_simp; try ring

/-! ### The phase matrix as a quadratic polynomial in `1/R` -/

/-- `normQ d = ∏_{p ∣ d}(1+p²)` for `d ∣ 210`. -/
def nrmT (d : ℕ) : ℚ := (if d % 2 = 0 then 5 else 1) * (if d % 3 = 0 then 10 else 1) *
  (if d % 5 = 0 then 26 else 1) * (if d % 7 = 0 then 50 else 1)

def uT (d : ℕ) : ℚ := ((LegendreP2.Proofs.K4.SmallCore.nD d : ℕ) : ℚ) /
  (LegendreP2.Proofs.K4.SmallCore.eD d : ℕ) / (d:ℚ)^2
def kT (d e : ℕ) : ℚ := 8 * oscTab d e / (nrmT d * nrmT e)

theorem norm_div : ∀ d ∈ divs, normQ d = nrmT d := by decide +kernel

def m0 : ℚ := dsum fun d => dsum fun e => uT d * uT e * kT d e
def m1 : ℚ := dsum fun d => dsum fun e => uT d * uT e * kT d e * ((d:ℚ) + e)
def m2 : ℚ := dsum fun d => dsum fun e => uT d * uT e * kT d e * ((d:ℚ) * e)

def c0 : ℚ := 163226417/1000000000
def c1 : ℚ := 24255469/250000
def c2 : ℚ := 4570507/500

theorem m_ok : ((4/35)*H1)^2 * m0 ≤ c0 ∧ ((4/35)*H1)*((54/35)*P2) * m1 ≤ c1 ∧
    ((54/35)*P2)^2 * m2 ≤ c2 := by decide +kernel

/-- The uniform PHASE8 first-moment tariff. -/
def phaseCostU (R : ℕ) : ℚ := rho ^ (2 * Nat.log 10000 R) * (c0 + c1/R + c2/(R:ℚ)^2)

theorem phaseCostU_nonneg (R : ℕ) : 0 ≤ phaseCostU R := by
  unfold phaseCostU c0 c1 c2
  have : 0 < rho := by unfold rho; norm_num
  positivity

private theorem uT_eq {d : ℕ} (hd : d ∈ divs) : weightQ 1 d / (d:ℚ)^2 = uT d := by
  unfold uT
  rw [LegendreP2.Proofs.K4.SmallCore.weight_div d hd]

private theorem kT_eq {d e : ℕ} (hd : d ∈ divs) (he : e ∈ divs) : kappaQ d e = kT d e := by
  unfold kappaQ kT
  rw [tab_ok hd he, norm_div d hd, norm_div e he]

theorem matrixU (R : ℕ) (hR : 0 < R) :
    (∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors, scaleU R d * scaleU R e * kappaQ d e) ≤
      phaseCostU R := by
  have Rh : (0:ℚ) < R := by exact_mod_cast hR
  have key : ∀ d ∈ (210:ℕ).divisors, ∀ e ∈ (210:ℕ).divisors,
      scaleU R d * scaleU R e * kappaQ d e =
      (rho ^ Nat.log 10000 R)^2*((4/35)*H1)^2 * (uT d * uT e * kT d e) +
        (rho ^ Nat.log 10000 R)^2*((4/35)*H1*((54/35)*P2)/R) * (uT d * uT e * kT d e * ((d:ℚ) + e)) +
        (rho ^ Nat.log 10000 R)^2*(((54/35)*P2)^2/(R:ℚ)^2) * (uT d * uT e * kT d e * ((d:ℚ) * e)) := by
    intro d hd e he
    rw [divisors_eq] at hd he
    have hd' := List.mem_toFinset.mp hd
    have he' := List.mem_toFinset.mp he
    unfold scaleU
    rw [kT_eq hd' he', ← uT_eq hd', ← uT_eq he']
    ring
  rw [sum_congr rfl (fun d hd => sum_congr rfl (fun e he => key d hd e he))]
  have hm0 : m0 = ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors, uT d * uT e * kT d e := by
    unfold m0; rw [dsum_eq]; exact sum_congr rfl fun d _ => dsum_eq _
  have hm1 : m1 = ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
      uT d * uT e * kT d e * ((d:ℚ) + e) := by
    unfold m1; rw [dsum_eq]; exact sum_congr rfl fun d _ => dsum_eq _
  have hm2 : m2 = ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
      uT d * uT e * kT d e * ((d:ℚ) * e) := by
    unfold m2; rw [dsum_eq]; exact sum_congr rfl fun d _ => dsum_eq _
  have split : (∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
      ((rho ^ Nat.log 10000 R)^2*((4/35)*H1)^2 * (uT d * uT e * kT d e) +
        (rho ^ Nat.log 10000 R)^2*((4/35)*H1*((54/35)*P2)/R) * (uT d * uT e * kT d e * ((d:ℚ) + e)) +
        (rho ^ Nat.log 10000 R)^2*(((54/35)*P2)^2/(R:ℚ)^2) * (uT d * uT e * kT d e * ((d:ℚ) * e)))) =
      (rho ^ Nat.log 10000 R)^2*((4/35)*H1)^2 * m0 +
        (rho ^ Nat.log 10000 R)^2*((4/35)*H1*((54/35)*P2)/R) * m1 +
        (rho ^ Nat.log 10000 R)^2*(((54/35)*P2)^2/(R:ℚ)^2) * m2 := by
    rw [hm0, hm1, hm2]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  rw [split]
  obtain ⟨k0, k1, k2⟩ := m_ok
  have t2 : 0 ≤ (rho ^ Nat.log 10000 R)^2 := sq_nonneg _
  have e1 : (4/35*H1*((54/35)*P2)/R)*m1 ≤ c1/R := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right k1 Rh.le
  have e2 : (((54/35)*P2)^2/(R:ℚ)^2)*m2 ≤ c2/(R:ℚ)^2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right k2 (by positivity)
  have ht : rho ^ (2 * Nat.log 10000 R) = (rho ^ Nat.log 10000 R)^2 := by
    rw [mul_comm, pow_mul]
  unfold phaseCostU
  rw [ht]
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add k0 e1) e2) t2
  nlinarith [this]

/-! ### The phase bound -/

private theorem support_eq (R C : ℝ) : gramSupport R C = priceSupport ⌈R⌉₊ ⌈C⌉₊ := by
  ext u
  simp only [gramSupport, priceSupport, mem_filter, Nat.lt_ceil]

private theorem support_closed (N K : ℕ) (hN : 1 < N) : divClosed (priceSupport N K) := by
  refine ⟨by simp [priceSupport, hN], ?_, ?_⟩
  · intro d hd
    exact ⟨(mem_filter.mp hd).2.1, (mem_filter.mp hd).2.2.1⟩
  · intro d hd e he
    rcases mem_filter.mp hd with ⟨hbound, hdpos, hsf, hpr⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hdpos he).trans_lt (mem_range.mp hbound)),
      Nat.pos_of_dvd_of_pos he hdpos, hsf.squarefree_of_dvd he,
      fun p hp => hpr p (Nat.primeFactors_mono he hdpos.ne' hp)⟩

private theorem mass_cast (N K d : ℕ) :
    ((massQ N K 1 d : ℚ) : ℝ) = classMass (priceSupport N K) 1 d := by
  unfold massQ weightQ classMass classWeight
  push_cast
  rfl

/-- **Q5 (A).** PHASE8 first moment of the signed phase of the Selberg square on the support
`gramSupport R C`, for every integer radius `R ≥ 2`, every real cut `C` and every `δ ∈ (0,1/2]`. -/
theorem phase_uniform (R : ℕ) (C : ℝ) (hR : 2 ≤ R) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    (gram (gramSupport (R:ℝ) C))^2 * squarePhase r n q (gramSupport (R:ℝ) C) ≤
      ((q:ℝ)/(4*r.delta*(2*n))) * ((phaseCostU R : ℝ) * (R:ℝ)^4) := by
  set K := ⌈C⌉₊
  have hsupp : gramSupport (R:ℝ) C = priceSupport R K := by
    rw [support_eq, Nat.ceil_natCast]
  have hS : divClosed (priceSupport R K) := support_closed R K (by omega)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have main := phase_merged (priceSupport R K) hS ((n:ℝ)^2) (2*n) q r.delta hq' (by positivity) hd
    (fun d e => ((oscF (coefZ d e) : ℚ) : ℝ)) (fun d hd e he => primitiveCap_cert hd he)
  have sq : squarePhase r n q (priceSupport R K) =
      ∑ m ∈ lcmSupport (priceSupport R K), lcmCoeff (priceSupport R K)
        (selbergCoeff (priceSupport R K)) m * latticeError ((n:ℝ)^2) (2*n) ((q:ℝ)*m) 0 r.delta := by
    unfold squarePhase
    exact sum_congr rfl fun m _ => by rw [Nat.cast_mul]
  rw [hsupp, sq]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans (main.trans ?_)
  let D := (210:ℕ).divisors
  have cub (d : ℕ) (hdm : d ∈ D) :
      classMass (priceSupport R K) 1 d ≤ (R:ℝ)^2 * (scaleU R d : ℚ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (class_boundU R K d (by omega) hdm)
    rw [mass_cast] at h
    exact h.trans_eq (by push_cast; ring)
  have wc (d : ℕ) : (0:ℝ) ≤ (scaleU R d : ℚ) := by
    have h : (0:ℚ) ≤ scaleU R d := by
      unfold scaleU H1 P2
      have hx := weight_pos d
      have : 0 < rho := by unfold rho; norm_num
      positivity
    exact_mod_cast h
  have wm (d : ℕ) : 0 ≤ classMass (priceSupport R K) 1 d := by
    rw [← mass_cast]
    exact_mod_cast (sum_nonneg (fun i _ => weight_pos i) : (0:ℚ) ≤ massQ R K 1 d)
  have kq (d e : ℕ) : ((oscF (coefZ d e) : ℚ) : ℝ) / (wheelNorm d * wheelNorm e) =
      ((kappaQ d e : ℚ) : ℝ) / 8 := by
    unfold kappaQ
    rw [← norm_cast', ← norm_cast']
    push_cast
    ring
  have kg (d e : ℕ) : (0:ℝ) ≤ ((kappaQ d e : ℚ) : ℝ) / 8 := by
    have := kappaQ_nonneg d e
    have h : (0:ℝ) ≤ ((kappaQ d e : ℚ) : ℝ) := by exact_mod_cast this
    positivity
  have matR : (∑ d ∈ D, ∑ e ∈ D, ((scaleU R d : ℚ) : ℝ) * ((scaleU R e : ℚ) : ℝ) *
      ((kappaQ d e : ℚ) : ℝ)) ≤ (phaseCostU R : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (matrixU R (by omega))
    push_cast at h
    exact h
  have hfac : (0:ℝ) ≤ 2*(q:ℝ)/((r.delta:ℝ)*(2*n)) := by
    have := hd.1
    positivity
  calc (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ∑ d ∈ D, ∑ e ∈ D,
        classMass (priceSupport R K) 1 d * classMass (priceSupport R K) 1 e *
          (((oscF (coefZ d e) : ℚ) : ℝ) / (wheelNorm d * wheelNorm e))
      ≤ (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ∑ d ∈ D, ∑ e ∈ D,
        ((R:ℝ)^4/8) * (((scaleU R d : ℚ) : ℝ) * ((scaleU R e : ℚ) : ℝ) *
          ((kappaQ d e : ℚ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hdm => sum_le_sum fun e hem => ?_) hfac
        rw [kq]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul (cub d hdm) (cub e hem) (wm e)
          (mul_nonneg (sq_nonneg _) (wc d))) (kg d e)
        exact h.trans_eq (by ring)
    _ = (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ((R:ℝ)^4/8) * ∑ d ∈ D, ∑ e ∈ D,
        (((scaleU R d : ℚ) : ℝ) * ((scaleU R e : ℚ) : ℝ) * ((kappaQ d e : ℚ) : ℝ)) := by
        simp only [mul_sum, mul_assoc]
    _ ≤ (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ((R:ℝ)^4/8) * (phaseCostU R : ℝ) :=
        mul_le_mul_of_nonneg_left matR (mul_nonneg hfac (by positivity))
    _ = _ := by
        have := hd.1.ne'
        have := hn'.ne'
        field_simp
        ring

/-- Same bound at a real radius `R > 1`; the tariff is read at the integer `⌈R⌉₊`. -/
theorem phase_uniform_real (R C : ℝ) (hR : 1 < R) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    (gram (gramSupport R C))^2 * squarePhase r n q (gramSupport R C) ≤
      ((q:ℝ)/(4*r.delta*(2*n))) * ((phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4) := by
  have hN : 2 ≤ ⌈R⌉₊ := by
    have h1 : 1 < ⌈R⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hR)
    omega
  have hs : gramSupport R C = gramSupport ((⌈R⌉₊:ℕ):ℝ) C := by
    rw [support_eq, support_eq, Nat.ceil_natCast]
  rw [hs]
  exact phase_uniform ⌈R⌉₊ C hN r n q hn hq hd

/-- Full-support form, in K4's `PhaseBound` interface. -/
theorem phaseBoundU (R : ℕ) (hR : 2 ≤ R) :
    LegendreP2.Proofs.K4.SmallCore.PhaseBound R (phaseCostU R) :=
  fun r n q hn hq hd => phase_uniform R R hR r n q hn hq hd

end LegendreP2.Proofs.Q5.PhaseUniform
