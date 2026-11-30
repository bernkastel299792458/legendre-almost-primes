import LegendreP2.Skeleton.SieveWeight
import LegendreP2.Skeleton.Numeric

/-! S5 ASSEMBLY §§1,4, V6 certificate_audit §3, S8 CERT_S8 §3 and S9
PROOF §1. One row means one choice of weight for every integer in a real
closed interval, or on a ray. All quoted grants already pay bad squares. -/
namespace LegendreP2.Skeleton

structure BandRow where
  lo : ℚ
  hi : Option ℚ
  tau : ℚ
  a : ℚ
  b : ℚ
  delta : ℚ
  eps : ℚ
  curve : ℚ
  grant : ℚ
  cost : ℚ
  deriving DecidableEq, Repr

def BandRow.g (r : BandRow) := (1 + r.eps) / r.tau
def BandRow.U (r : BandRow) := (2 * r.g - 1) / 3
def BandRow.V (r : BandRow) := (1 - r.U) / 2

def BandRow.Admissible (r : BandRow) : Prop :=
  0 < r.lo ∧ 0 < r.tau ∧ 0 < r.eps ∧ 0 ≤ r.delta ∧ r.delta ≤ 1/2 ∧
  0 ≤ r.curve ∧ 0 < r.V ∧ r.V < r.a ∧ r.a ≤ r.b ∧ r.b < 1/3 ∧
  1/3 < r.U ∧ r.U < 1 ∧ r.tau*r.U < 1/2 ∧ r.cost < r.grant

instance (r : BandRow) : Decidable r.Admissible := by
  unfold BandRow.Admissible
  infer_instance

def BandRow.Contains (r : BandRow) (L : ℝ) : Prop :=
  (r.lo : ℝ) ≤ L ∧ ∀ t ∈ r.hi, L ≤ (t : ℝ)

noncomputable def BandRow.DegreeOK (r : BandRow) : Prop :=
  2 * Real.exp (-(r.lo : ℝ)/2) < (r.eps : ℝ) * r.lo

def BandRow.DegreeTest (r : BandRow) (terms : ℕ) : Prop :=
  0 < r.eps ∧ 0 < r.lo ∧ 2 < r.eps*r.lo * expLowerSum (r.lo/2) terms

instance (r : BandRow) (terms : ℕ) : Decidable (r.DegreeTest terms) := by
  unfold BandRow.DegreeTest
  infer_instance

theorem degreeOK_of_test (r : BandRow) (terms : ℕ) (h : r.DegreeTest terms) : r.DegreeOK := by
  obtain ⟨he, hl, ht⟩ := h
  have hE := expLowerSum_sound (r.lo/2) terms (by positivity)
  have hT : (2 : ℝ) < (r.eps : ℝ) * r.lo * (expLowerSum (r.lo/2) terms : ℝ) :=
    by exact_mod_cast ht
  push_cast at hE
  have hP : (0 : ℝ) ≤ (r.eps : ℝ) * r.lo := by positivity
  have hM := mul_le_mul_of_nonneg_left hE hP
  unfold BandRow.DegreeOK
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hT.trans_le hM)

noncomputable def BandRow.kernel (r : BandRow) (n : ℕ) : Greaves :=
  let D := Real.exp ((r.tau : ℝ) * logX n)
  ⟨D, r.g, r.U, r.V, D ^ (r.a : ℝ), D ^ (r.b : ℝ), r.curve⟩

noncomputable def BandRow.unitMass (r : BandRow) (n : ℕ) : ℝ :=
  (1 - (r.delta : ℝ)) * (2 * n) / ((r.tau : ℝ) * logX n)

structure BandRow.Bounds (r : BandRow) (n : ℕ) : Prop where
  positive : r.unitMass n * r.grant ≤
    positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n)
  negative : negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost

/-- T2a · S5 ASSEMBLY §1 and S9 PROOF §1. Dependencies: real power order,
log(1+t) ≤ t, the rational row inequalities and the left-end slack.
110–200 lines, medium. Includes the actual last integer of the window. -/
theorem band_geometry (r : BandRow) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (ha : r.Admissible) (hd : r.DegreeOK) :
    (r.kernel n).Valid ∧ ((n^2 + 2*n : ℕ) : ℝ) < (r.kernel n).D ^ (r.kernel n).g ∧
    0 < r.unitMass n := by sorry

theorem bandWitness (r : BandRow) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (ha : r.Admissible) (hd : r.DegreeOK) (hb : r.Bounds n) : Good n := by
  obtain ⟨hk, he, hm⟩ := band_geometry r n hn hc ha hd
  have hgc : (r.cost : ℝ) < (r.grant : ℝ) := by
    exact_mod_cast ha.2.2.2.2.2.2.2.2.2.2.2.2.2
  apply witness_of_score n r.delta (r.kernel n) hk he
  unfold windowScore
  linarith [hb.positive, hb.negative, mul_lt_mul_of_pos_left hgc hm]

/-- Consume a row crossing the current frontier. A finite row can end the
check as soon as the requested endpoint has been reached. -/
def chainCheck (rows : List BandRow) (start : ℚ) (stop : Option ℚ) : Bool :=
  match rows with
  | [] => false
  | r :: rs => decide (r.lo ≤ start) &&
    match r.hi with
    | none => true
    | some u => decide (start ≤ u) &&
      ((stop.any fun v => decide (v ≤ u)) || chainCheck rs u stop)

theorem chainCovers {rows : List BandRow} {start : ℚ} {stop : Option ℚ}
    (ok : chainCheck rows start stop = true) (L : ℝ) (hl : (start : ℝ) ≤ L)
    (hu : ∀ t ∈ stop, L ≤ (t : ℝ)) : ∃ r ∈ rows, r.Contains L := by
  induction rows generalizing start with
  | nil => simp [chainCheck] at ok
  | cons r rs ih =>
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hasLo : (r.lo : ℝ) ≤ L := (Rat.cast_le.mpr ok.1).trans hl
    obtain ⟨_,hok⟩ := ok
    cases he : r.hi with
    | none => exact ⟨r, by simp, hasLo, by simp [he]⟩
    | some u =>
      by_cases within : L ≤ (u : ℝ)
      · exact ⟨r, by simp, hasLo, by simpa [he] using within⟩
      · simp only [he, Bool.and_eq_true, Bool.or_eq_true] at hok
        rcases hok.2 with enough | more
        · cases hs : stop with
          | none => simp [hs] at enough
          | some v =>
            have hv : v ≤ u := by simpa [hs] using enough
            exact False.elim (within ((hu v (by simp [hs])).trans (Rat.cast_le.mpr hv)))
        · obtain ⟨s, hmem, hs⟩ := ih more (le_of_not_ge within)
          exact ⟨s, List.mem_cons_of_mem _ hmem, hs⟩

end LegendreP2.Skeleton
