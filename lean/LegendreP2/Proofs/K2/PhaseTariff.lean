import LegendreP2.Proofs.K2.PhaseMoment
import LegendreP2.Proofs.K2.Domain
import LegendreP2.Proofs.G25.SquarePrice
import Mathlib.Data.Rat.Floor

/-! S8 PHASE8 §2 「平移平均的一阶矩」, rational certificate.  The oscillation of the periodic
primitive of each of the 16×16 wheel classes is evaluated in ℚ at the 2·211 test points of
G16 `phase_block` (integers and the interior stationary point of every unit cell).  Together
with the class-mass bounds of `LowMomentA` this gives a first-moment tariff for the signed
phase of the full-support Selberg square, about 26% below the absolute first moment. -/

open private smallScale class_bound from LegendreP2.Proofs.K2.Domain

noncomputable section
namespace LegendreP2.Proofs.K2.PhaseTariff
open Finset LegendreP2.Skeleton LegendreP2.Proofs.G15 LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseMoment LegendreP2.Proofs.K2.FiniteMomentA
set_option maxRecDepth 65536

/-! ### Rational mirror of the phase functions at modulus 210 -/

def tauQ (d e p : ℕ) : ℚ :=
  if p ∈ d.primeFactors ∩ e.primeFactors then (p:ℚ)*((p:ℚ)-2)
  else if p ∈ d.primeFactors ∪ e.primeFactors then -(p:ℚ) else 0

def coefQ (d e x : ℕ) : ℚ := ∏ p ∈ x.primeFactors, tauQ d e p

theorem coef_cast (d e x : ℕ) : ((coefQ d e x : ℚ) : ℝ) = wheelCoef d e x := by
  unfold coefQ wheelCoef
  rw [Rat.cast_prod]
  refine prod_congr rfl fun p _ => ?_
  unfold tauQ tau
  split_ifs <;> push_cast <;> rfl

/-- The sixteen divisors of 210 as a list, for cheap kernel evaluation. -/
def divs : List ℕ := [1,2,3,5,6,7,10,14,15,21,30,35,42,70,105,210]

theorem divisors_eq : (210:ℕ).divisors = divs.toFinset := by decide +kernel

def dsum (f : ℕ → ℚ) : ℚ := (divs.map f).sum

theorem dsum_eq (f : ℕ → ℚ) : dsum f = ∑ d ∈ (210:ℕ).divisors, f d := by
  rw [divisors_eq, List.sum_toFinset f (by decide)]
  rfl

def edgeQ (a : ℕ → ℚ) (i : ℕ) (left : Bool) : ℚ :=
  dsum fun d => a d * (Int.fract ((i:ℚ)/d) - 1/2 +
    (if left = true ∧ d ∣ i then 1 else 0))

def slopeQ (a : ℕ → ℚ) : ℚ := dsum fun d => a d / d

def primQ (a : ℕ → ℚ) (t : ℚ) : ℚ :=
  dsum fun d => a d * d * ((Int.fract (t/d))^2 - Int.fract (t/d))/2

def testQ (a : ℕ → ℚ) (i : ℕ) (interior : Bool) : ℚ :=
  if interior then (i:ℚ) + min 1 (max 0 (-edgeQ a i false / slopeQ a)) else i

theorem edge_cast (a : ℕ → ℚ) (i : ℕ) (b : Bool) :
    ((edgeQ a i b : ℚ) : ℝ) = phaseEdge 210 (fun d => (a d : ℝ)) i b := by
  unfold edgeQ phaseEdge
  rw [dsum_eq, Rat.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp [Rat.cast_fract]

theorem prim_cast (a : ℕ → ℚ) (t : ℚ) :
    ((primQ a t : ℚ) : ℝ) = phasePrimitive 210 (fun d => (a d : ℝ)) (t:ℝ) := by
  unfold primQ phasePrimitive
  rw [dsum_eq, Rat.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  simp [Rat.cast_fract]

theorem test_cast (a : ℕ → ℚ) (i : ℕ) (b : Bool) :
    ((testQ a i b : ℚ) : ℝ) = phaseTest 210 (fun d => (a d : ℝ)) i b := by
  unfold testQ phaseTest
  cases b
  · simp
  · have hs : ((slopeQ a : ℚ) : ℝ) = ∑ d ∈ (210:ℕ).divisors, (a d : ℝ) / d := by
      unfold slopeQ
      rw [dsum_eq, Rat.cast_sum]
      exact sum_congr rfl fun d _ => by simp
    simp only [if_true, Rat.cast_add, Rat.cast_natCast, Rat.cast_min, Rat.cast_max, Rat.cast_one,
      Rat.cast_zero, Rat.cast_div, Rat.cast_neg, edge_cast, hs]

/-! ### Extremes over the test points -/

/-- The primitive at `num/den`, written with integer remainders. -/
def primN (a : ℕ → ℚ) (num : ℤ) (den : ℕ) : ℚ :=
  dsum fun d => a d * d *
    ((((num % ((den*d : ℕ) : ℤ) : ℤ) : ℚ) / ((den*d : ℕ) : ℚ))^2 -
      ((num % ((den*d : ℕ) : ℤ) : ℤ) : ℚ) / ((den*d : ℕ) : ℚ))/2

theorem primN_eq (a : ℕ → ℚ) (t : ℚ) : primN a t.num t.den = primQ a t := by
  unfold primN primQ dsum
  congr 1
  apply List.map_congr_left
  intro d _
  have hfr : Int.fract (t/d) = ((t.num % ((t.den*d : ℕ) : ℤ) : ℤ) : ℚ) / ((t.den*d : ℕ) : ℚ) := by
    rw [← Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    conv_lhs => rw [← Rat.num_div_den t]
    rw [Nat.cast_mul, div_div]
  rw [hfr]

def valsQ (a : ℕ → ℚ) : List ℚ :=
  (List.range 211).flatMap fun (i : ℕ) =>
    [primN a (Int.ofNat i) 1, primN a (testQ a i true).num (testQ a i true).den]

private theorem le_foldl_max (l : List ℚ) (init : ℚ) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (max init y)
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

private theorem foldl_min_le (l : List ℚ) (init : ℚ) :
    l.foldl min init ≤ init ∧ ∀ x ∈ l, l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (min init y)
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

/-- Oscillation of the primitive over all test points. -/
def oscQ (a : ℕ → ℚ) : ℚ := (valsQ a).foldl max 0 - (valsQ a).foldl min 0

theorem mem_vals (a : ℕ → ℚ) {i : ℕ} (hi : i ≤ 210) (b : Bool) :
    primQ a (testQ a i b) ∈ valsQ a := by
  unfold valsQ
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
  cases b
  · have h := primN_eq a (i:ℚ)
    rw [Rat.num_natCast, Rat.den_natCast] at h
    have ht : testQ a i false = (i:ℚ) := by simp [testQ]
    rw [ht, ← h]
    exact List.mem_cons_self
  · rw [← primN_eq a (testQ a i true)]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Divisibility form of `tauQ`, with the factor 1 at primes not dividing `x`. -/
def tauZ (d e x p : ℕ) : ℤ :=
  if p ∣ x then
    (if p ∣ d then (if p ∣ e then (p:ℤ)*((p:ℤ)-2) else -(p:ℤ)) else (if p ∣ e then -(p:ℤ) else 0))
  else 1

def coefZ (d e x : ℕ) : ℤ := tauZ d e x 2 * (tauZ d e x 3 * (tauZ d e x 5 * tauZ d e x 7))

/-- Kernel-friendly wheel polynomial; agrees with `coefQ` on the divisors of 210. -/
def coefF (d e x : ℕ) : ℚ := (coefZ d e x : ℚ)

private theorem pf210 : (210:ℕ).primeFactors = {2,3,5,7} := by decide +kernel

private theorem wheel_prime {p : ℕ} (hp : p ∈ ({2,3,5,7} : Finset ℕ)) : p.Prime := by
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem mem_pf {d p : ℕ} (hd : d ∣ 210) (hp : p ∈ ({2,3,5,7} : Finset ℕ)) :
    p ∈ d.primeFactors ↔ p ∣ d := by
  have hd0 : d ≠ 0 := fun h => by
    rw [h] at hd
    exact absurd (Nat.eq_zero_of_zero_dvd hd) (by norm_num)
  simp [Nat.mem_primeFactors, wheel_prime hp, hd0]

private theorem pf_div {x : ℕ} (hx : x ∣ 210) :
    x.primeFactors = ({2,3,5,7} : Finset ℕ).filter (· ∣ x) := by
  ext p
  constructor
  · intro hp
    have h := Nat.primeFactors_mono hx (by norm_num) hp
    rw [pf210] at h
    exact mem_filter.mpr ⟨h, Nat.dvd_of_mem_primeFactors hp⟩
  · intro hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact (mem_pf hx h1).mpr h2

private theorem tau_eq {d e x p : ℕ} (hd : d ∣ 210) (he : e ∣ 210)
    (hp : p ∈ ({2,3,5,7} : Finset ℕ)) :
    (if p ∣ x then tauQ d e p else 1) = ((tauZ d e x p : ℤ) : ℚ) := by
  unfold tauQ tauZ
  simp only [mem_inter, mem_union, mem_pf hd hp, mem_pf he hp]
  by_cases h0 : p ∣ x <;> by_cases h1 : p ∣ d <;> by_cases h2 : p ∣ e <;>
    simp [h0, h1, h2]

theorem coefF_eq {d e x : ℕ} (hd : d ∣ 210) (he : e ∣ 210) (hx : x ∣ 210) :
    coefF d e x = coefQ d e x := by
  unfold coefF coefQ coefZ
  rw [pf_div hx, prod_filter, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    tau_eq hd he (by decide), tau_eq hd he (by decide), tau_eq hd he (by decide),
    tau_eq hd he (by decide)]
  push_cast
  rfl

private theorem prim_congr {a b : ℕ → ℝ} (h : ∀ x ∈ (210:ℕ).divisors, a x = b x) (t : ℝ) :
    phasePrimitive 210 a t = phasePrimitive 210 b t :=
  sum_congr rfl fun x hx => by rw [h x hx]

private theorem edge_congr {a b : ℕ → ℝ} (h : ∀ x ∈ (210:ℕ).divisors, a x = b x) (i : ℕ)
    (l : Bool) : phaseEdge 210 a i l = phaseEdge 210 b i l :=
  sum_congr rfl fun x hx => by rw [h x hx]

private theorem test_congr {a b : ℕ → ℝ} (h : ∀ x ∈ (210:ℕ).divisors, a x = b x) (i : ℕ)
    (l : Bool) : phaseTest 210 a i l = phaseTest 210 b i l := by
  unfold phaseTest
  rw [edge_congr h, sum_congr rfl fun x hx => by rw [h x hx]]

/-! ### Integer evaluation -/

private theorem divs_facts {x : ℕ} (hx : x ∈ divs) :
    (x:ℚ) ≠ 0 ∧ ((210 / x : ℕ) : ℚ) = 210 / (x:ℚ) := by
  have h : ∀ y ∈ divs, y ∣ 210 ∧ y ≠ 0 := by decide
  obtain ⟨hd, h0⟩ := h x hx
  have hq : (x:ℚ) ≠ 0 := by exact_mod_cast h0
  exact ⟨hq, by rw [Nat.cast_div hd hq]; norm_num⟩

private theorem list_sum_int (l : List ℕ) (g : ℕ → ℤ) (D : ℚ) :
    (l.map fun x => ((g x : ℤ) : ℚ) / D).sum = (((l.map g).sum : ℤ) : ℚ) / D := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_div]

private theorem dsum_int (f : ℕ → ℚ) (g : ℕ → ℤ) (D : ℚ)
    (h : ∀ x ∈ divs, f x = ((g x : ℤ) : ℚ) / D) :
    dsum f = (((divs.map g).sum : ℤ) : ℚ) / D := by
  unfold dsum
  rw [List.map_congr_left h, list_sum_int]

/-- `420 · phaseEdge(i, right value)` -/
def edgeI (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  (divs.map fun x => a x * (2 * ((i % x : ℕ) : ℤ) * ((210 / x : ℕ) : ℤ) - 210)).sum

/-- `210 · slope` -/
def slopeI (a : ℕ → ℤ) : ℤ := (divs.map fun x => a x * ((210 / x : ℕ) : ℤ)).sum

/-- `420 · den² · primitive(num/den)` -/
def primI (a : ℕ → ℤ) (num : ℤ) (den : ℕ) : ℤ :=
  (divs.map fun x => a x * ((num % ((den*x : ℕ) : ℤ))^2 -
    (num % ((den*x : ℕ) : ℤ)) * ((den*x : ℕ) : ℤ)) * ((210 / x : ℕ) : ℤ)).sum

def testF (a : ℕ → ℤ) (i : ℕ) : ℚ :=
  (i:ℚ) + min 1 (max 0 (-((edgeI a i : ℚ)/420) / ((slopeI a : ℚ)/210)))

def valF (a : ℕ → ℤ) (num : ℤ) (den : ℕ) : ℚ := (primI a num den : ℚ) / (420 * (den:ℚ)^2)

theorem edgeI_eq (a : ℕ → ℤ) (i : ℕ) :
    edgeQ (fun x => (a x : ℚ)) i false = (edgeI a i : ℚ) / 420 := by
  unfold edgeQ edgeI
  apply dsum_int
  intro x hx
  obtain ⟨h0, hc⟩ := divs_facts hx
  have hfr : Int.fract ((i:ℚ)/x) = ((i % x : ℕ) : ℚ) / x := Int.fract_div_natCast_eq_div_natCast_mod
  rw [hfr]
  simp only [Bool.false_eq_true, false_and, if_false, add_zero]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_mul, hc]
  field_simp
  ring

theorem slopeI_eq (a : ℕ → ℤ) : slopeQ (fun x => (a x : ℚ)) = (slopeI a : ℚ) / 210 := by
  unfold slopeQ slopeI
  apply dsum_int
  intro x hx
  obtain ⟨h0, hc⟩ := divs_facts hx
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_mul, hc]
  field_simp

theorem testF_eq (a : ℕ → ℤ) (i : ℕ) : testQ (fun x => (a x : ℚ)) i true = testF a i := by
  unfold testQ testF
  rw [if_pos rfl, edgeI_eq, slopeI_eq]

theorem valF_eq (a : ℕ → ℤ) (num : ℤ) {den : ℕ} (hden : 0 < den) :
    primN (fun x => (a x : ℚ)) num den = valF a num den := by
  unfold primN valF primI
  apply dsum_int
  intro x hx
  obtain ⟨h0, hc⟩ := divs_facts hx
  have hd0 : (den:ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_mul, hc]
  field_simp
  ring

def valsF (a : ℕ → ℤ) : List ℚ :=
  (List.range 211).flatMap fun (i : ℕ) =>
    [valF a (Int.ofNat i) 1, valF a (testF a i).num (testF a i).den]

/-- Oscillation of the primitive over all test points, integer evaluation. -/
def oscF (a : ℕ → ℤ) : ℚ := (valsF a).foldl max 0 - (valsF a).foldl min 0

theorem mem_valsF (a : ℕ → ℤ) {i : ℕ} (hi : i ≤ 210) (b : Bool) :
    primQ (fun x => (a x : ℚ)) (testQ (fun x => (a x : ℚ)) i b) ∈ valsF a := by
  unfold valsF
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
  cases b
  · have h := primN_eq (fun x => (a x : ℚ)) (i:ℚ)
    rw [Rat.num_natCast, Rat.den_natCast] at h
    have ht : testQ (fun x => (a x : ℚ)) i false = (i:ℚ) := by simp [testQ]
    rw [ht, ← h, valF_eq a _ one_pos]
    exact List.mem_cons_self
  · rw [← primN_eq, testF_eq, valF_eq a _ (testF a i).den_pos]
    exact List.mem_cons_of_mem _ List.mem_cons_self

theorem primitiveCap_cert {d e : ℕ} (hd : d ∈ (210:ℕ).divisors) (he : e ∈ (210:ℕ).divisors) :
    PrimitiveCap d e ((oscF (coefZ d e) : ℚ) : ℝ) := by
  intro i hi j hj b c
  have hdd := Nat.dvd_of_mem_divisors hd
  have hee := Nat.dvd_of_mem_divisors he
  have hfun : ∀ x ∈ (210:ℕ).divisors, wheelCoef d e x = ((coefF d e x : ℚ) : ℝ) := by
    intro x hx
    rw [coefF_eq hdd hee (Nat.dvd_of_mem_divisors hx), coef_cast]
  rw [test_congr hfun, test_congr hfun, prim_congr hfun, prim_congr hfun,
    ← test_cast, ← test_cast, ← prim_cast, ← prim_cast, ← Rat.cast_sub, ← Rat.cast_abs,
    Rat.cast_le]
  change |primQ (fun x => ((coefZ d e x : ℤ) : ℚ)) (testQ (fun x => ((coefZ d e x : ℤ) : ℚ)) i b) -
    primQ (fun x => ((coefZ d e x : ℤ) : ℚ)) (testQ (fun x => ((coefZ d e x : ℤ) : ℚ)) j c)| ≤ _
  have hi1 := (le_foldl_max (valsF (coefZ d e)) 0).2 _ (mem_valsF (coefZ d e) hi b)
  have hi2 := (foldl_min_le (valsF (coefZ d e)) 0).2 _ (mem_valsF (coefZ d e) hi b)
  have hj1 := (le_foldl_max (valsF (coefZ d e)) 0).2 _ (mem_valsF (coefZ d e) hj c)
  have hj2 := (foldl_min_le (valsF (coefZ d e)) 0).2 _ (mem_valsF (coefZ d e) hj c)
  unfold oscF
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ### The kernel and the tariff -/

def normQ (d : ℕ) : ℚ := ∏ p ∈ d.primeFactors, (1 + (p:ℚ)^2)

theorem norm_cast' (d : ℕ) : ((normQ d : ℚ) : ℝ) = wheelNorm d := by
  unfold normQ wheelNorm
  push_cast
  rfl

/-- First-moment kernel with the wheel primes merged inside the primitive. -/
def kappaQ (d e : ℕ) : ℚ := 8 * oscF (coefZ d e) / (normQ d * normQ e)

theorem oscF_nonneg (a : ℕ → ℤ) : 0 ≤ oscF a := by
  unfold oscF
  linarith [(le_foldl_max (valsF a) 0).1, (foldl_min_le (valsF a) 0).1]

theorem kappaQ_nonneg (d e : ℕ) : 0 ≤ kappaQ d e := by
  unfold kappaQ normQ
  have := oscF_nonneg (coefZ d e)
  positivity

def phaseMatrix (A : ℕ) : ℚ := ∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
  smallScale A d * smallScale A e * kappaQ d e

private theorem support_eq (R C : ℝ) :
    gramSupport R C = priceSupport ⌈R⌉₊ ⌈C⌉₊ := by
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

/-- Signed phase of the complete square at an integer radius, against a checked matrix. -/
theorem phase_cap (A R : ℕ) (c : ℚ) (hA : 1 < A) (hlo : A ≤ R) (hhi : R ≤ 104060400)
    (hmat : phaseMatrix A ≤ c) (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    (gram (gramSupport (R:ℝ) R))^2 * squarePhase r n q (gramSupport (R:ℝ) R) ≤
      ((q:ℝ)/(4*r.delta*(2*n))) * ((c:ℝ)*(R:ℝ)^4) := by
  have hsupp : gramSupport (R:ℝ) R = priceSupport R R := by
    rw [support_eq, Nat.ceil_natCast]
  have hS : divClosed (priceSupport R R) := support_closed R R (by omega)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have main := phase_merged (priceSupport R R) hS ((n:ℝ)^2) (2*n) q r.delta hq' (by positivity) hd
    (fun d e => ((oscF (coefZ d e) : ℚ) : ℝ)) (fun d hd e he => primitiveCap_cert hd he)
  have sq : squarePhase r n q (priceSupport R R) =
      ∑ m ∈ lcmSupport (priceSupport R R), lcmCoeff (priceSupport R R)
        (selbergCoeff (priceSupport R R)) m * latticeError ((n:ℝ)^2) (2*n) ((q:ℝ)*m) 0 r.delta := by
    unfold squarePhase
    exact sum_congr rfl fun m _ => by rw [Nat.cast_mul]
  rw [hsupp, sq]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans (main.trans ?_)
  -- class masses against their scales
  let D := (210:ℕ).divisors
  have cub (d : ℕ) (hdm : d ∈ D) : classMass (priceSupport R R) 1 d ≤ (R:ℝ)^2 * (smallScale A d : ℚ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (class_bound A R R d (by omega) hlo hhi hdm)
    rw [mass_cast] at h
    exact h.trans_eq (by push_cast; ring)
  have wc (d : ℕ) : (0:ℝ) ≤ (smallScale A d : ℚ) := by
    have h : (0:ℚ) ≤ smallScale A d := by
      unfold smallScale
      have hx := weight_pos d
      positivity
    exact_mod_cast h
  have wm (d : ℕ) : 0 ≤ classMass (priceSupport R R) 1 d := by
    rw [← mass_cast]
    exact_mod_cast (sum_nonneg (fun i _ => weight_pos i) : (0:ℚ) ≤ massQ R R 1 d)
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
  have matR : (∑ d ∈ D, ∑ e ∈ D, ((smallScale A d : ℚ) : ℝ) * ((smallScale A e : ℚ) : ℝ) *
      ((kappaQ d e : ℚ) : ℝ)) ≤ (c:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hmat
    unfold phaseMatrix at h
    push_cast at h
    exact h
  have hfac : (0:ℝ) ≤ 2*(q:ℝ)/((r.delta:ℝ)*(2*n)) := by
    have := hd.1
    positivity
  calc (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ∑ d ∈ D, ∑ e ∈ D,
        classMass (priceSupport R R) 1 d * classMass (priceSupport R R) 1 e *
          (((oscF (coefZ d e) : ℚ) : ℝ) / (wheelNorm d * wheelNorm e))
      ≤ (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ∑ d ∈ D, ∑ e ∈ D,
        ((R:ℝ)^4/8) * (((smallScale A d : ℚ) : ℝ) * ((smallScale A e : ℚ) : ℝ) *
          ((kappaQ d e : ℚ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hdm => sum_le_sum fun e hem => ?_) hfac
        rw [kq]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul (cub d hdm) (cub e hem) (wm e)
          (mul_nonneg (sq_nonneg _) (wc d))) (kg d e)
        exact h.trans_eq (by ring)
    _ = (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ((R:ℝ)^4/8) * ∑ d ∈ D, ∑ e ∈ D,
        (((smallScale A d : ℚ) : ℝ) * ((smallScale A e : ℚ) : ℝ) * ((kappaQ d e : ℚ) : ℝ)) := by
        simp only [mul_sum, mul_assoc]
    _ ≤ (2*(q:ℝ)/((r.delta:ℝ)*(2*n))) * ((R:ℝ)^4/8) * (c:ℝ) :=
        mul_le_mul_of_nonneg_left matR (mul_nonneg hfac (by positivity))
    _ = _ := by
        have := hd.1.ne'
        have := hn'.ne'
        field_simp
        ring

#print axioms phase_cap
end LegendreP2.Proofs.K2.PhaseTariff
