import LegendreP2.Skeleton.LowData
import LegendreP2.Skeleton.BandsLedger
import LegendreP2.Skeleton.SieveRosser
import LegendreP2.Skeleton.SieveSquare

/-! S9 PROOF §§1–7. The first 31 grants record the two lower trees and the
bad-square debit separately. All 38 rows use a wheel / Selberg exterior
tariff. Its cells pay the actual combined charge for each exterior prime. -/
namespace LegendreP2.Skeleton
noncomputable section

/-- L1 · S9 PROOF §3, tag9.py primes_at; V9 CERTIFICATE_AUDIT §标签.
Dependencies: primeBitOK_sound, checkOp_sound. 180–430 lines, medium.
65536 includes the largest support tested by the all-continuous family. -/
theorem finiteTagDomain (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hu : p ≤ 65536) :
    Real.log p * oddEuler p < (1123/1000 : ℝ) := by sorry

/-- L2 · S9 PROOF §3, S9 audit9 §1. Dependencies: elementary monotonicity.
60–120 lines, low. All interior endpoints up to c/Vₒ(Z) are quantified. -/
theorem continuousTagRatio (c top : ℝ) (hc : 0 < c) :
    PositiveRatio (fun t => min 1 (c/t)) 1 top := by sorry

/-- Maximal number of surviving residues in B consecutive integer positions. -/
def wheelCap (M B : ℕ) : ℕ :=
  (Finset.range M).sup fun j =>
    ((Finset.range B).filter fun i => (i+j).Coprime M).card

/-- L3 · S9 PROOF §§5–6, audit9_square.py wheel; S8 FINITE8.
Dependencies: periodicity modulo M. 90–250 lines, low. -/
theorem wheelCap_sound (M B s : ℕ) (hM : 0 < M) :
    ((Finset.range B).filter fun i => (i+s).Coprime M).card ≤ wheelCap M B := by sorry

def badPriceAt (k : Greaves) (p : ℕ) : ℝ :=
  max 0 (min k.W (Real.log p / Real.log k.D - k.V))

/-- Small primes use their quotient windows. Each fixed cofactor ≥2 on the
large-prime side contributes at most once. The condition p² | m can hold
for several p, which only increases this upper bound. -/
def squareSplitCap (n M T : ℕ) (k : Greaves) : ℝ :=
  (∑ p ∈ (Nat.primesLE T).filter (fun p : ℕ => k.z ≤ (p : ℝ)),
     (wheelCap M ((2*n + p^2 - 1) / p^2) : ℝ) * badPriceAt k p) +
    ∑ j ∈ (Finset.Icc 2 ((n^2+2*n)/(T+1)^2)).filter (fun j : ℕ => k.z ≤ (j.minFac : ℝ)),
      badPriceAt k j.minFac

/-- L4 · S9 PROOF §6 / audit9 §3, p²k split. Dependencies: wheelCap_sound,
minFac ordering and the length of the square-root interval. 400–900 lines,
medium. All prime divisors of the wheel really lie below the current cutoff. -/
theorem squareSplit_sound (wheel : type_of% wheelCap_sound)
    (n M T : ℕ) (hn : 1 ≤ n) (hM : 0 < M) (k : Greaves) (hk : k.Valid)
    (hp : ∀ p : ℕ, p ∈ M.primeFactors → (p : ℝ) < k.z) (δ : ℝ) (hd : 0 ≤ δ ∧ δ ≤ 1/2) :
    badTotal n δ k ≤ squareSplitCap n M T k := by sorry

def rootPart (k : Greaves) (m : ℕ) := k.W * siftIndicator m k.Z
def markedPart (k : Greaves) (m : ℕ) :=
  ∑ p ∈ primeBand m k.z k.Z, k.w p * siftIndicator (m/p) k.Z

theorem positiveParts (n : ℕ) (δ : ℝ) (k : Greaves) :
    positiveTotal n δ k =
      weightedTotal n δ (rootPart k) + weightedTotal n δ (markedPart k) := by
  simp only [positiveTotal, weightedTotal, positiveAt, rootPart, markedPart,
    mul_add, Finset.sum_add_distrib]

/-- L5 · S9 PROOF §§3–4, tag9.py factor, endpoint_tables, weighted_bounds.
Dependencies: RosserAPI, L1,L2, lattice_smooth, endpoint tiers for the
support recurrence. 1400–3500 lines plus the integer recurrence trace, high.
The zero-tree choice gives a genuine lower bound of zero for its column. -/
theorem allTagColumns (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (dom : type_of% finiteTagDomain) (ratio : type_of% continuousTagRatio)
    (smooth : type_of% lattice_smooth)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * x ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n)) ∧
    s.band.unitMass n * y ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n)) := by
  sorry

/-- L6 · S9 PROOF §§5–6, audit9_square.py and smooth_general.bad_square.
Dependencies: L4 for the small alternative, prime-square prefix and integer
reciprocal-square tail for both families. 400–1100 lines plus tables, high. -/
theorem allTagBadCap (split : type_of% squareSplit_sound)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    badTotal n s.band.delta (s.band.kernel n) ≤ s.band.unitMass n * b := by sorry

/-- L7 · S9 PROOF §2, smooth9_proof.md; S8 SMOOTH_PROOF positive ledgers.
Dependencies: RosserAPI, lattice_smooth, PrimeEstimates including the mixed
dimension and product bound. 400–1100 lines with shared S8 routines, high.
Both selected offsets are zero here (total exponent 1/2, not a zero tree). -/
theorem hybridLowGrant (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (smooth : type_of% lattice_smooth) (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n) := by
  sorry

/-- L9 · S9 PROOF §5, audit9 §§1–2, V8 freeze_ledger.py and
outer_prices.tsv.gz. Dependencies: SelbergAPI (signed moments and smooth
lattice), L3, prime endpoint tiers, finite wheel and phase tables.
2200–5500 lines plus witnesses, very high. Export one rational ledger for the
whole row. For each selected wheel or square prove the price at every prime
in that half-open cell. Abel step heights can add the two original columns:
the triangle inequality only decreases their combined jump charge. -/
theorem lowOuterReceipts (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (wheel : type_of% wheelCap_sound) (s : LowRow) (hs : s ∈ lowRows) :
    ∃ p : NegativeReceipt, p.check s.band = true ∧
      ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
        p.Knots s.band n ∧ ∀ b ∈ p.blocks,
          (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
          stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e := by
  sorry

def LowRow.pricesFit (s : LowRow) : Bool :=
  match s.method with
  | .allTags _ x y b => decide (s.band.grant = x+y-b)
  | .hybrid => true

def LowRow.expTerms (s : LowRow) : ℕ :=
  match s.method with
  | .allTags true .. => 6
  | .allTags false .. => 11
  | .hybrid => 50

def LowRow.geometryCheck (s : LowRow) : Bool :=
  decide (s.band.Admissible ∧ s.band.DegreeTest s.expTerms) && s.pricesFit

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
/-- L10. Exact row validation, S9 PROOF §1. The left endpoint uses only
6, 11 or 50 exponential Taylor terms. -/
theorem lowGeometryChecks : lowRows.all LowRow.geometryCheck = true := by decide +kernel

theorem lowTableChecks (s : LowRow) (hs : s ∈ lowRows) :
    s.band.Admissible ∧ s.band.DegreeTest s.expTerms ∧ s.pricesFit = true := by
  have h := List.all_eq_true.mp lowGeometryChecks s hs
  simpa only [LowRow.geometryCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem lowBounds (pe : LegendreInputs.PrimeEstimates) (s : LowRow) (hs : s ∈ lowRows)
    (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) : s.band.Bounds n := by
  constructor
  · cases hf : s.method with
    | hybrid => exact hybridLowGrant pe rosserAPI lattice_smooth s hs hf n hn hc
    | allTags sm x y b =>
      obtain ⟨hx,hy⟩ := allTagColumns pe rosserAPI finiteTagDomain continuousTagRatio
        lattice_smooth s hs sm x y b hf n hn hc
      have hb := allTagBadCap squareSplit_sound s hs sm x y b hf n hn hc
      have hfit := (lowTableChecks s hs).2.2
      simp only [LowRow.pricesFit,hf,decide_eq_true_eq] at hfit
      rw [positiveParts, hfit]
      push_cast
      linarith only [hx,hy,hb]
  · obtain ⟨p, hcheck, h⟩ := lowOuterReceipts pe selbergAPI wheelCap_sound s hs
    obtain ⟨hk, hb⟩ := h n hn hc
    have checks := lowTableChecks s hs
    obtain ⟨hbase, _, hmass⟩ := band_geometry s.band n hn hc checks.1
      (degreeOK_of_test _ _ checks.2.1)
    apply p.bound s.band n hcheck hk _ hbase.base hmass.le
    intro b bh
    obtain ⟨_, he, hf, hs'⟩ := hb b bh
    exact block_of_singletons _ _ _ hbase.base hmass.le hf (by rw [he]) hs'

set_option maxRecDepth 8000 in
theorem lowChain : chainCheck (lowRows.map LowRow.band) (75/4) (some 130) = true := by
  decide +kernel

theorem s9 (h : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n)
    (hl : 75/4 ≤ logX n) (hu : logX n ≤ 130) : Good n := by
  have start : ((75/4 : ℚ) : ℝ) ≤ logX n := by
    convert hl using 1
    norm_num
  obtain ⟨r,hr,hc⟩ := chainCovers lowChain (logX n) start (by
    intro t ht
    simp at ht
    subst t
    exact_mod_cast hu)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have checks := lowTableChecks s hs
  exact bandWitness s.band n hn hc checks.1 (degreeOK_of_test _ _ checks.2.1)
    (lowBounds h s hs n hn hc)

end
end LegendreP2.Skeleton
