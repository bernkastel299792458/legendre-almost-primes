import LegendreP2.Proofs.H25.Registry
import LegendreP2.Proofs.H25.WorkOrders
import LegendreP2.Proofs.G15.Price
import LegendreP2.Proofs.G16.F2b
import LegendreP2.Proofs.G24.WheelPeriod
import LegendreP2.Proofs.G25.SmoothedWheel

/-! S9 §5 / S8 SMOOTH_PROOF. Phase-square tariffs on the original support: zeroth/first signed moments and a translated 2310 wheel for the residual cofactor.
Ported verbatim (namespace renamed) from the H25A task by work/port.py. -/

-- ==== from H25A FutureSquare30Part01.lean lines 11-149 ====
namespace LegendreP2.Proofs.K2.MomentTariffA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 Finset
noncomputable section

def moment (R C : ℝ) (j : ℕ) : ℝ :=
  (G15.wheelPrice ⌈R⌉₊ ⌈C⌉₊ j : ℝ) / gram (gramSupport R C)^2

private theorem moment_upper (R C : ℝ) (hR : 1 < R) (j : ℕ) (hj : j ≤ 1) :
    let S := gramSupport R C
    ∑ m ∈ lcmSupport S, (m:ℝ)^j * |lcmCoeff S (selbergCoeff S) m| ≤ moment R C j := by
  let S := gramSupport R C
  have hone : 1 ∈ S := by simp [S, gramSupport, Nat.lt_ceil, hR]
  have one := Finset.single_le_sum (s := S) (f := fun m : ℕ => (m.totient:ℝ)⁻¹)
    (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m.totient)) hone
  have hG : 0 < gram S := lt_of_lt_of_le (by norm_num : 0 < (Nat.totient 1:ℝ)⁻¹) one
  apply (le_div_iff₀ (sq_pos_of_pos hG)).mpr
  simpa only [mul_comm _ (gram S ^ 2)] using G15.signed_moments_price R C hR j hj

def phase (r : BandRow) (n q : ℕ) (R C : ℝ) : ℝ :=
  min (moment R C 0) (((q:ℝ)/(4*r.delta*(2*n)))*moment R C 1)

theorem phase_upper (r : BandRow) (n q : ℕ) (R C : ℝ) (hn : 0 < n) (hq : 0 < q)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R) :
    squarePhase r n q (gramSupport R C) ≤ phase r n q R C := by
  let S := gramSupport R C
  let co := lcmCoeff S (selbergCoeff S)
  let E := fun d : ℕ => latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta
  let f : ℝ := q/(4*r.delta*(2*n))
  have hδ := hd.1
  have fn : 0 ≤ f := by dsimp [f]; positivity
  have loc (d : ℕ) (hh : d ∈ lcmSupport S) : |E d| ≤ 1 ∧ |E d| ≤ f*d := by
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := Finset.mem_image.mp hh
    have uv := Finset.mem_product.mp huv
    have hu : 0 < u := (Finset.mem_filter.mp uv.1).2.1
    have hv : 0 < v := (Finset.mem_filter.mp uv.2).2.1
    have hm : 0 < q*(u.lcm v) := Nat.mul_pos hq (Nat.lcm_pos hu hv)
    have h := G16.lattice_smooth ((n:ℝ)^2) (2*n) ((q*(u.lcm v):ℕ):ℝ) 0 r.delta
      (by positivity) (Nat.cast_pos.mpr hm) hd
    refine ⟨h.trans (min_le_left _ _), (h.trans (min_le_right _ _)).trans_eq ?_⟩
    dsimp [f]
    rw [Nat.cast_mul]
    ring
  have common (d : ℕ) : co d * E d ≤ |co d| * |E d| := by
    simpa only [abs_mul] using le_abs_self (co d*E d)
  have m0 := moment_upper R C hR 0 (by decide)
  have m1 := moment_upper R C hR 1 (by decide)
  simp only [pow_zero, one_mul] at m0
  simp only [pow_one] at m1
  apply le_min
  · apply le_trans _ m0
    apply Finset.sum_le_sum
    intro d hd'
    exact (common d).trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (loc d hd').1 (abs_nonneg (co d)))
  · apply le_trans _ (mul_le_mul_of_nonneg_left m1 fn)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd'
    apply (common d).trans
    convert mul_le_mul_of_nonneg_left (loc d hd').2 (abs_nonneg (co d)) using 1 <;> ring

def modulus (q : ℕ) : ℕ := if 11 < q then 2310 else 1

private theorem factors (q p : ℕ) (hp : p ∈ (modulus q).primeFactors) : p < q := by
  by_cases h : 11 < q
  · have bound : ∀ t ∈ (2310:ℕ).primeFactors, t ≤ 11 := by decide +kernel
    exact lt_of_le_of_lt (bound p (by simpa [modulus,h] using hp)) h
  · simp [modulus,h] at hp

def pair (r : BandRow) (n q p : ℕ) : ℝ :=
  let M := modulus q
  let B := ⌈((1-r.delta:ℝ)*(2*n))/(p*q:ℕ)⌉₊
  ((B/M*M.totient + wheelCap M (B%M) : ℕ):ℝ)

theorem pair_upper (r : BandRow) (n q p : ℕ) (hn : 0 < n) (hq : 0 < q) (hp : 0 < p)
    (hd : 0 < (r.delta:ℝ)) :
    quotientMass r n (p*q) (fun v => siftIndicator v q) ≤ pair r n q p := by
  let M := modulus q
  let B := ⌈((1-r.delta:ℝ)*(2*n))/(p*q:ℕ)⌉₊
  have hM : 0 < M := by dsimp [M,modulus]; split <;> decide
  have hL : (1-(r.delta:ℝ))*(2*n) ≤ (B:ℝ)*(p*q:ℕ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hp hq))).mp (Nat.le_ceil _)
  apply (quotientMass_le_shifted_cap G24.wheelCap_sound r n (p*q) M B q hn (Nat.mul_pos hp hq)
    hM hd hL (fun d hd' => by exact_mod_cast factors q d hd')).trans
  change (wheelCap M B : ℝ) ≤ ((B/M*M.totient + wheelCap M (B%M) : ℕ):ℝ)
  exact_mod_cast G24.wheelCap_period_bound M B hM

def prices (r : BandRow) (a b : ℚ) : PhasePrices where
  amplitude n q := (r.kernel n).W - (r.kernel n).w q
  phase n q := phase r n q (r.cut n a) (r.cut n b)
  pair n q p := pair r n q p

theorem phaseAndPairs (r : BandRow) (e : AbelStep) (a b : ℚ)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (hr : ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q, InCell r n e q → 1 < r.cut n a) :
    PhaseErrorJob r e a b (prices r a b) ∧ PairCountJob r e a b (prices r a b) := by
  constructor
  · intro n hn hw q hq
    exact phase_upper r n q _ _ hn (G22.mem_primesLT_iff.mp hq.1).1.pos hd (hr n hn hw q hq)
  · intro n hn hw q hq
    dsimp only
    intro p hp _
    exact pair_upper r n q p hn (G22.mem_primesLT_iff.mp hq.1).1.pos
      (Finset.mem_filter.mp hp).2.1.pos hd.1

private theorem strictDelta (i : Fin 38) : 0 < (frozenRow i).band.delta := by
  have h : ∀ k : Fin 38, 0 < (frozenRow k).band.delta := by decide +kernel
  exact h i

theorem frozenPrices {i : Fin 38} {c : ℕ} {a b : ℚ} (hc : c ∈ (packedRow i).codes)
    (method : recipeNumber c ≠ 0) (radii : (packedRow i).squareRadii c = some (a,b)) :
    let r := (frozenRow i).band
    PhaseErrorJob r (rowStep i c) a b (prices r a b) ∧
      PairCountJob r (rowStep i c) a b (prices r a b) := by
  have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  obtain ⟨_,_,_,_,half,_⟩ := tab.1
  apply phaseAndPairs
  · exact ⟨Rat.cast_pos.mpr (strictDelta i), by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr half⟩
  · obtain ⟨a',b',h',fit⟩ := radius_of_check (frozen_radius_check i) c hc method
    rw [radii] at h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h')
    intro n hn hw q hq
    have valid := (G21.band_geometry _ n hn hw (lowTableChecks _ (List.getElem_mem ..)).1
      (verifiedDegree _ _ tab.2.1)).1
    exact (cell_square_domain _ _ n q c _ _ valid hq.1 hq.2 fit).1

theorem paid_of_budget {i : Fin 38} {j c : ℕ} {a b : ℚ}
    (idx : (packedRow i).codes[j]? = some c) (method : recipeNumber c ≠ 0)
    (radii : (packedRow i).squareRadii c = some (a,b))
    (budget : PhaseBudgetJob (frozenRow i).band (rowStep i c) a b (prices (frozenRow i).band a b)) :
    PaidIndex i j := by
  obtain ⟨phaseOK,pairOK⟩ := frozenPrices (List.mem_of_getElem? idx) method radii
  exact paidIndex_of_phasePrices idx method radii _ phaseOK pairOK budget

#print axioms frozenPrices
#print axioms paid_of_budget
end
end LegendreP2.Proofs.K2.MomentTariffA
