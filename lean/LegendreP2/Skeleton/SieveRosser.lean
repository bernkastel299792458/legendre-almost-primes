import LegendreP2.Skeleton.Inputs

/-! R1 audit_hybrid §§1–3, S1 KERNELS, S9 PROOF §§3–4. The subset S represents
the strictly descending list of its primes. Each independent random coordinate
is integrated once, even when a prime occurs in several monomials. -/
noncomputable section
open Finset MeasureTheory
namespace LegendreP2.Skeleton

inductive TreeSide | lower | upper deriving DecidableEq
def tested (s : TreeSide) (i : ℕ) : Prop :=
  match s with | .lower => Even i | .upper => Odd i

def kept (s : TreeSide) (t : ℕ → ℝ) (Y : ℝ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, let above := S.filter (p < ·)
           tested s (above.card + 1) → (∑ q ∈ above, t q) + 3*t p < Real.log Y
def subsetCoeff (s : TreeSide) (t : ℕ → ℝ) (Y : ℝ) (S : Finset ℕ) : ℝ := by
  classical
  exact if kept s t Y S then (-1 : ℝ)^S.card else 0
def treeAt (s : TreeSide) (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ m then subsetCoeff s t Y S else 0
abbrev fixedLower := treeAt TreeSide.lower
def densityMain (s : TreeSide) (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ) : ℝ :=
  ∑ S ∈ P.powerset, subsetCoeff s t Y S / (∏ p ∈ S, (p : ℝ))

def oddPrimes (z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter fun p => p.Prime ∧ 2 < p
def oddEuler (z : ℝ) := ∏ p ∈ oddPrimes z, (1 - 1/(p : ℝ))
def tagDensity (u : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  if u ≤ t ∧ t < u*p/(p-1 : ℝ) then p*u/t^2 else 0

/-- B is the first prime carrying its true logarithm. At B=z this gives the
all-continuous model. u_p/(1-v/p), v uniform in [0,1], has density tagDensity. -/
def averageTags (c : ℝ) (B : ℝ) (F : (ℕ → ℝ) → ℝ) :
    List ℕ → (ℕ → ℝ) → ℝ
  | [], t => F t
  | p :: ps, t =>
    if (p : ℝ) < B then
      ∫ v in (0 : ℝ)..1, averageTags c B F ps
        (Function.update t p ((c / oddEuler p) / (1-v/p)))
    else averageTags c B F ps (Function.update t p (Real.log p))

def tagMean (c B z : ℝ) (F : (ℕ → ℝ) → ℝ) : ℝ :=
  averageTags c B F ((oddPrimes z).sort (· ≤ ·)) (fun p => Real.log p)
def tagTop (c B z : ℝ) := if z ≤ B then c / oddEuler z else Real.log z
def tagPotential (c B t : ℝ) :=
  if t < Real.log B then min 1 (c/t) else oddEuler (Real.exp t)
def PositiveRatio (W : ℝ → ℝ) (K top : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ top → 0 < W v ∧ W u ≤ K * (v/u) * W v
def hybridC : ℝ := Real.log 463181 * oddEuler 463181

/-- R1 audit_hybrid §1, hybrid_tag_record.py. Dependencies: finite primes
and directed log/product checks; 38683 odd primes. 200–600 lines plus trace, high. -/
theorem hybrid_record :
    (1.12288:ℝ) ≤ hybridC ∧
      ∀ p : ℕ, p ∈ oddPrimes 463181 → Real.log p ≤ hybridC / oddEuler p := by
  sorry

/-- R1 audit_hybrid §2, L0b INPUTS §2B. Dependencies: two-endpoint dimension
estimate, c/log B=V_o(B), low continuous ratio ≤v/u. Applies to every internal
endpoint, including pairs straddling B. 300–750 lines, high. -/
theorem hybrid_ratio (dim : LegendreInputs.dimension 463181 (100027/100000))
    (top : ℝ) : PositiveRatio (tagPotential hybridC 463181) (100027/100000) top := by
  sorry
def rosserStep (K : ℝ) (b : ℝ → ℝ) (s : ℝ) :=
  (K-1)*b (s-1) + K/s * ∫ y in Set.Ici s, b (y-1)
def lossLayer (K : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => if s < 3 then 3*K/s-1 else 0
  | j+2, s =>
    let R := rosserStep K (lossLayer K (j+1))
    if Odd (j+2) ∧ s < 3 then 3*K/s * R 3 else R s
def layerSum (side : TreeSide) (K s : ℝ) (N : ℕ) :=
  ∑ j ∈ Finset.range (N+1), if j % 2 = (if side = .lower then 0 else 1)
                            then lossLayer K j s else 0

def treeIndicator (P : Finset ℕ) (m : ℕ) : ℝ :=
  if Nat.Coprime m (∏ p ∈ P, p) then 1 else 0

/-- R1_review_repair/audit_hybrid §1, P2 MANUSCRIPT_v2 §4.1. Dependencies:
finite inclusion–exclusion grouped by the first failed prefix. 1200–2600 lines, high. -/
theorem rosser_pointwise (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ) (m : ℕ)
    (hp : ∀ p ∈ P, p.Prime) :
    fixedLower P t Y m ≤ treeIndicator P m ∧
      treeIndicator P m ≤ treeAt .upper P t Y m := by
  sorry

def boundaryMass (side : TreeSide) (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ P.powerset, if h : S.Nonempty then
    let p := S.min' h
    if ¬ kept side t Y S ∧ kept side t Y (S.erase p)
    then (∏ q ∈ P.filter (· < p), (1-1/(q : ℝ))) / (∏ q ∈ S, (q : ℝ))
    else 0 else 0

/-- R1 audit_hybrid §1, F7 first-failure formula. Dependencies: same signed
prefix partition as rosser_pointwise. 600–1400 lines, high. -/
theorem first_failure (side : TreeSide) (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ)
    (hp : ∀ p ∈ P, p.Prime) :
    densityMain side P t Y = (∏ p ∈ P, (1-1/(p : ℝ))) +
      (if side = .upper then 1 else -1) * boundaryMass side P t Y := by
  sorry

/-- R1 audit_hybrid §§1–2, S9 PROOF §3. Dependencies: first_failure, disjoint
independent label boxes, Stieltjes comparison at every interior ratio. In the
all-continuous case the potential is min(1,c/t) throughout. 3000–6500 lines, very high. -/
theorem averaged_boundary (side : TreeSide) (c B z Y K : ℝ)
    (hc : 0 < c) (hB : 3 ≤ B) (hz : 3 ≤ z) (hK : 1 ≤ K)
    (hglue : B < z → c = Real.log B * oddEuler B)
    (hdom : ∀ p ∈ oddPrimes (min B z), Real.log p ≤ c/oddEuler p)
    (hratio : PositiveRatio (if z ≤ B then fun t => min 1 (c/t)
                               else tagPotential c B) K (tagTop c B z))
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / tagTop c B z) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) ≤
      oddEuler z * layerSum side K (Real.log Y / tagTop c B z) (oddPrimes z).card := by
  sorry

def rosserH (s : ℝ) := if s ≤ 2 then Real.exp (-2) else
  if s ≤ 3 then Real.exp (-s) else 3 * Real.exp (-s) / s

/-- R1 audit_rosser_envelope, S1 KERNELS, S9 PROOF §3. Dependencies:
rosserStep, contraction on even and odd admissible domains. 900–2500 lines, high. -/
theorem envelope_tail (side : TreeSide) (K s N : ℝ) (j : ℕ)
    (hK : 1 ≤ K ∧ K ≤ 1.00027) (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) (hN : 0 ≤ N)
    (h64 : ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ N * rosserH u) :
    layerSum side K s j ≤ layerSum side K s 64 +
      N * rosserH s * (if side = .lower then (0.99:ℝ)^2 else 0.99)/(1-0.99^2) := by
  sorry

/-- S5 MAIN_S5, S9 PROOF §4. Dependencies: last constrained prime and its
predecessor, the six enumerated inequalities at 3,5,7. 400–1100 lines, high. -/
theorem tag_support (side : TreeSide) (z Y : ℝ) (S : Finset ℕ) (t : ℕ → ℝ)
    (hY : 100 ≤ Y) (hz : side = .lower → z ≤ Real.sqrt Y) (hS : S ⊆ oddPrimes z)
    (ht : ∀ p ∈ S, Real.log p ≤ t p)
    (hsmall : ∀ p ∈ S, p ≤ 7 → (1.12288:ℝ)/oddEuler p ≤ t p)
    (hk : kept side t Y S) : (∏ p ∈ S, (p : ℝ)) < 0.10331 * Y := by
  sorry

def roughModuliCount (z y : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun d : ℕ => Odd d ∧ Squarefree d ∧
    ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < z).card

/-- S8 SMOOTH_PROOF §正下筛的实际光滑支撑, S9 PROOF §4.
Dependencies: sum log p over squarefree d and layer integration up to real y.
The resulting nonnegative recursion allows rounding up at every grid step.
600–1500 lines, high. -/
theorem smooth_support_count (z y : ℝ) (hy : 1 ≤ y) :
    roughModuliCount z y * Real.log y ≤
      (∑ p ∈ oddPrimes z, Real.log p * roughModuliCount z (y/p)) +
        ∫ t in (1:ℝ)..y, roughModuliCount z t / t := by
  sorry

structure RosserAPI : Prop where
  record : type_of% hybrid_record
  mixed : type_of% hybrid_ratio
  pointwise : ∀ P t Y m, (∀ p ∈ P, p.Prime) →
    fixedLower P t Y m ≤ treeIndicator P m ∧ treeIndicator P m ≤ treeAt .upper P t Y m
  failure : ∀ side P t Y, (∀ p ∈ P, p.Prime) → densityMain side P t Y =
    (∏ p ∈ P, (1-1/(p : ℝ))) + (if side = .upper then 1 else -1) * boundaryMass side P t Y
  averaged : type_of% averaged_boundary
  tail : type_of% envelope_tail
  support : type_of% tag_support
  count : type_of% smooth_support_count
theorem rosserAPI : RosserAPI :=
  ⟨hybrid_record, hybrid_ratio, rosser_pointwise, first_failure, averaged_boundary,
    envelope_tail, tag_support, smooth_support_count⟩

end LegendreP2.Skeleton
