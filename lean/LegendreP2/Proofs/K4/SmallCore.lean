import LegendreP2.Proofs.K4.MassWalk
import LegendreP2.Proofs.K2.PhaseMatrix
import LegendreP2.Proofs.K3.PrimeCheck

/-! K4.  S8 PHASE8 §2 (phase-merged first moment) at small integer radii with *exact* class masses.

K2's `PhaseTariff.phase_cap` feeds `PhaseMoment.phase_merged` with the analytic class scales of
`LowMomentA` (`massQ ≤ R² · smallScale A d`), whose remainder term `(54/35)·d/A` makes the tariff
useless for R < 5000 (0.18–0.32).  Here the sixteen class masses are bounded by a kernel-checked
upper walk (`MassWalk.mwalk`, natural numbers) instead:

  `phase_exact` : if `S · massQ R R 1 d ≤ W d` for every `d ∣ 210` and
                  `Σ_{d,e} W d · W e · κ(d,e) ≤ c · S² · R⁴`, then the PHASE8 bound holds with tariff `c`.

`small_bound` packages the two kernel checks for a fixed prime list. -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.K4.SmallCore
open LegendreP2.Skeleton LegendreP2.Proofs.G15 LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseMoment LegendreP2.Proofs.K2.PhaseTariff LegendreP2.Proofs.K4
set_option maxRecDepth 100000

/-- The PHASE8 first-moment statement at radius `R` with tariff `c` (the conclusion of
`PhaseTariff.phase_cap` / `strongPhase`). -/
def PhaseBound (R : ℕ) (c : ℚ) : Prop :=
  ∀ (r : BandRow) (n q : ℕ), 0 < n → 0 < q → (0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) →
    (gram (gramSupport (R:ℝ) R))^2 * squarePhase r n q (gramSupport (R:ℝ) R) ≤
      ((q:ℝ)/(4*r.delta*(2*n))) * ((c:ℝ)*(R:ℝ)^4)

/-- Numerator and denominator of `weightQ 1 d = ∏_{p ∣ d} (1+p²)/(p-1)` for `d ∣ 210`. -/
def nD (d : ℕ) : ℕ := (if d % 2 = 0 then 5 else 1) * (if d % 3 = 0 then 10 else 1) *
  (if d % 5 = 0 then 26 else 1) * (if d % 7 = 0 then 50 else 1)
def eD (d : ℕ) : ℕ := (if d % 3 = 0 then 2 else 1) * (if d % 5 = 0 then 4 else 1) *
  (if d % 7 = 0 then 6 else 1)

theorem eD_pos (d : ℕ) : 0 < eD d := by
  unfold eD
  split_ifs <;> norm_num

theorem weight_div : ∀ d ∈ divs, weightQ 1 d = (nD d : ℚ) / eD d := by decide +kernel

def wmat (W : ℕ → ℕ) : ℚ := ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
  (W d : ℚ) * (W e : ℚ) * kappaQ d e

def wmatT (W : ℕ → ℕ) : ℚ := ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
  (W d : ℚ) * (W e : ℚ) * (8 * oscTab d e / (normQ d * normQ e))

theorem wmat_eq (W : ℕ → ℕ) : wmat W = wmatT W := by
  unfold wmat wmatT
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  rw [divisors_eq] at hd he
  unfold kappaQ
  rw [tab_ok (List.mem_toFinset.mp hd) (List.mem_toFinset.mp he)]

private theorem support_eq' (R : ℕ) : gramSupport (R:ℝ) R = priceSupport R R := by
  ext u
  simp only [gramSupport, priceSupport, mem_filter, Nat.ceil_natCast, Nat.cast_lt]

private theorem support_closed' (N : ℕ) (hN : 1 < N) : divClosed (priceSupport N N) := by
  refine ⟨by simp [priceSupport, hN], ?_, ?_⟩
  · intro d hd
    exact ⟨(mem_filter.mp hd).2.1, (mem_filter.mp hd).2.2.1⟩
  · intro d hd e he
    rcases mem_filter.mp hd with ⟨hbound, hdpos, hsf, hpr⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hdpos he).trans_lt (mem_range.mp hbound)),
      Nat.pos_of_dvd_of_pos he hdpos, hsf.squarefree_of_dvd he,
      fun p hp => hpr p (Nat.primeFactors_mono he hdpos.ne' hp)⟩

private theorem mass_cast' (N K d : ℕ) :
    ((massQ N K 1 d : ℚ) : ℝ) = classMass (priceSupport N K) 1 d := by
  unfold massQ weightQ classMass classWeight
  push_cast
  rfl

/-- PHASE8 tariff from exact (scaled, rounded-up) class masses. -/
theorem phase_exact (R S : ℕ) (W : ℕ → ℕ) (c : ℚ) (hR : 1 < R) (hS : 0 < S)
    (hm : ∀ d ∈ (210:ℕ).divisors, (S:ℚ) * massQ R R 1 d ≤ W d)
    (hmat : wmat W ≤ c * (S:ℚ)^2 * (R:ℚ)^4) : PhaseBound R c := by
  intro r n q hn hq hd
  have hS0 : (0:ℝ) < S := by exact_mod_cast hS
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have main := phase_merged (priceSupport R R) (support_closed' R hR) ((n:ℝ)^2) (2*n) q r.delta hq'
    (by positivity) hd (fun d e => ((oscF (coefZ d e) : ℚ) : ℝ)) (fun d hd e he => primitiveCap_cert hd he)
  have sq : squarePhase r n q (priceSupport R R) =
      ∑ m ∈ lcmSupport (priceSupport R R), lcmCoeff (priceSupport R R)
        (selbergCoeff (priceSupport R R)) m * latticeError ((n:ℝ)^2) (2*n) ((q:ℝ)*m) 0 r.delta := by
    unfold squarePhase
    exact sum_congr rfl fun m _ => by rw [Nat.cast_mul]
  rw [support_eq', sq]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans (main.trans ?_)
  let D := (210:ℕ).divisors
  have cub (d : ℕ) (hdm : d ∈ D) : classMass (priceSupport R R) 1 d ≤ ((W d : ℕ) : ℝ) / S := by
    rw [← mass_cast', le_div_iff₀ hS0]
    have h := (Rat.cast_le (K := ℝ)).mpr (hm d hdm)
    push_cast at h
    linarith
  have wm (d : ℕ) : 0 ≤ classMass (priceSupport R R) 1 d := by
    rw [← mass_cast']
    exact_mod_cast (sum_nonneg (fun i _ => weight_nonneg i) : (0:ℚ) ≤ massQ R R 1 d)
  have kq (d e : ℕ) : ((oscF (coefZ d e) : ℚ) : ℝ) / (wheelNorm d * wheelNorm e) =
      ((kappaQ d e : ℚ) : ℝ) / 8 := by
    unfold kappaQ
    rw [← norm_cast', ← norm_cast']
    push_cast
    ring
  have kg (d e : ℕ) : (0:ℝ) ≤ ((kappaQ d e : ℚ) : ℝ) / 8 := by
    have h : (0:ℝ) ≤ ((kappaQ d e : ℚ) : ℝ) := by exact_mod_cast kappaQ_nonneg d e
    positivity
  have matR : (∑ d ∈ D, ∑ e ∈ D, ((W d : ℕ) : ℝ) * ((W e : ℕ) : ℝ) * ((kappaQ d e : ℚ) : ℝ)) ≤
      (c:ℝ) * (S:ℝ)^2 * (R:ℝ)^4 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hmat
    unfold wmat at h
    push_cast at h
    exact h
  have hfac : (0:ℝ) ≤ 2*(q:ℝ)/((r.delta:ℝ)*(2*n)) := by
    have := hd.1
    positivity
  calc (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ∑ d ∈ D, ∑ e ∈ D,
        classMass (priceSupport R R) 1 d * classMass (priceSupport R R) 1 e *
          (((oscF (coefZ d e) : ℚ) : ℝ) / (wheelNorm d * wheelNorm e))
      ≤ (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ∑ d ∈ D, ∑ e ∈ D,
        (1/(8*(S:ℝ)^2)) * (((W d : ℕ) : ℝ) * ((W e : ℕ) : ℝ) * ((kappaQ d e : ℚ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hdm => sum_le_sum fun e hem => ?_) hfac
        rw [kq]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul (cub d hdm) (cub e hem) (wm e)
          (by positivity)) (kg d e)
        exact h.trans_eq (by field_simp)
    _ = (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * (1/(8*(S:ℝ)^2)) * ∑ d ∈ D, ∑ e ∈ D,
        (((W d : ℕ) : ℝ) * ((W e : ℕ) : ℝ) * ((kappaQ d e : ℚ) : ℝ)) := by
        simp only [mul_sum, mul_assoc]
    _ ≤ (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * (1/(8*(S:ℝ)^2)) * ((c:ℝ) * (S:ℝ)^2 * (R:ℝ)^4) :=
        mul_le_mul_of_nonneg_left matR (mul_nonneg hfac (by positivity))
    _ = _ := by
        have := hd.1.ne'
        have := hn'.ne'
        have := hS0.ne'
        field_simp
        ring

/-- The two kernel checks behind one small radius: the sixteen upper walks and the matrix. -/
def walkCheck (R S : ℕ) (L : List ℕ) (W : ℕ → ℕ) : Bool :=
  divs.all fun d => Nat.ble (mwalk R S L d (nD d) (eD d)) (W d)

theorem small_bound (R S : ℕ) (L : List ℕ) (W : ℕ → ℕ) (c : ℚ)
    (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·))
    (hcomp : ∀ q : ℕ, q.Prime → 11 ≤ q → q < R → q ∈ L) (hcop : ∀ q ∈ L, ¬ q ∣ 210)
    (hR : 210 < R) (hS : 0 < S) (hw : walkCheck R S L W = true)
    (hmat : wmatT W ≤ c * (S:ℚ)^2 * (R:ℚ)^4) : PhaseBound R c := by
  refine phase_exact R S W c (by omega) hS (fun d hd => ?_) (by rw [wmat_eq]; exact hmat)
  have hdl : d ∈ divs := by rw [divisors_eq] at hd; exact List.mem_toFinset.mp hd
  have hdd : d ∣ 210 := Nat.dvd_of_mem_divisors hd
  have hdR : d < R := (Nat.le_of_dvd (by norm_num) hdd).trans_lt hR
  have h1 := mass_le_walk R S d (nD d) (eD d) L hp hL hcomp hdd hdR hcop (eD_pos d)
    (weight_div d hdl)
  have h2 : mwalk R S L d (nD d) (eD d) ≤ W d := by
    have := List.all_eq_true.mp hw d hdl
    simpa using this
  exact h1.trans (by exact_mod_cast h2)

end LegendreP2.Proofs.K4.SmallCore
