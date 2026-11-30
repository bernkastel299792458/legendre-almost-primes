import LegendreP2.Proofs.G23.Rows
import LegendreP2.Proofs.G23.Marked

/-! L5, S9 §§3–4. For each L-cell the same finite polynomial supplies
the pointwise minorant, the main term and the lattice charge. A marked
cell uses a separate polynomial on each selected prime quotient. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton Finset
noncomputable section

structure DivisorPoly where
  support : Finset ℕ
  coeff : ℕ → ℝ

def DivisorPoly.Minorizes (c : DivisorPoly) (n p : ℕ) (Z : ℝ) : Prop :=
  (∀ d ∈ c.support, 0 < d) ∧ ∀ m ∈ squareWindow n,
    (∑ d ∈ c.support, c.coeff d * oddClass p d m) ≤ divisorTarget p Z m

def rawMain (r : BandRow) (n p : ℕ) (c : DivisorPoly) : ℝ :=
  (1-(r.delta:ℝ))*(2*n) * polyDensity p c.support c.coeff

def rawFee (r : BandRow) (n p : ℕ) (c : DivisorPoly) : ℝ :=
  polyFee n r.delta p c.support c.coeff

def RootMainOK (i : TagIndex) (n : ℕ) (c : DivisorPoly) : Prop :=
  let r := (tagRow i).band
  r.unitMass n * (tagQuote i).rootMain ≤ (r.kernel n).W * rawMain r n 1 c

def RootFeeOK (i : TagIndex) (n : ℕ) (c : DivisorPoly) : Prop :=
  let r := (tagRow i).band
  (r.kernel n).W * rawFee r n 1 c ≤ r.unitMass n * (tagQuote i).rootFee

structure MarkPlan where
  primes : Finset ℕ
  weight : ℕ → ℝ
  poly : ℕ → DivisorPoly

def MarkPlan.Supports (c : MarkPlan) (n : ℕ) (k : Greaves) : Prop :=
  ∀ p ∈ c.primes, (p.Prime ∧ k.z ≤ (p:ℝ) ∧ (p:ℝ) < k.Z) ∧
    (0 ≤ c.weight p ∧ c.weight p ≤ k.w p) ∧ (c.poly p).Minorizes n p k.Z

def MarkedMainOK (i : TagIndex) (n : ℕ) (c : MarkPlan) : Prop :=
  let r := (tagRow i).band
  r.unitMass n * (tagQuote i).markedMain ≤
    ∑ p ∈ c.primes, c.weight p * rawMain r n p (c.poly p)

def MarkedFeeOK (i : TagIndex) (n : ℕ) (c : MarkPlan) : Prop :=
  let r := (tagRow i).band
  (∑ p ∈ c.primes, c.weight p * rawFee r n p (c.poly p)) ≤
    r.unitMass n * (tagQuote i).markedFee

def RootCell (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (tagRow i).band.Contains (logX n) → InCell i j n →
    ∃ c : DivisorPoly, c.Minorizes n 1 ((tagRow i).band.kernel n).Z ∧
      RootMainOK i n c ∧ RootFeeOK i n c

def MarkedCell (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (tagRow i).band.Contains (logX n) → InCell i j n →
    ∃ c : MarkPlan, c.Supports n ((tagRow i).band.kernel n) ∧
      MarkedMainOK i n c ∧ MarkedFeeOK i n c

def RootColumn (i : TagIndex) : Prop :=
  let s := tagRow i
  ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
    s.band.unitMass n * rootQuote s ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n))

def MarkedColumn (i : TagIndex) : Prop :=
  let s := tagRow i
  ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
    s.band.unitMass n * markedQuote s ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n))

/-- Actual weighted root price on one closed cell, for any choice of lower sieve. -/
def RootCellBound (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  let s := tagRow i
  ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) → InCell i j n →
    s.band.unitMass n * rootQuote s ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n))

/-- Actual weighted marked price on the same grid as the root column. -/
def MarkedCellBound (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  let s := tagRow i
  ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) → InCell i j n →
    s.band.unitMass n * markedQuote s ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n))

theorem root_column_of_bounds (i : TagIndex) (bounds : ∀ j, RootCellBound i j) :
    RootColumn i := by
  intro n hn hc
  obtain ⟨j,hj⟩ := exists_cell i n hc
  exact bounds j n hn hc hj

theorem marked_column_of_bounds (i : TagIndex) (bounds : ∀ j, MarkedCellBound i j) :
    MarkedColumn i := by
  intro n hn hc
  obtain ⟨j,hj⟩ := exists_cell i n hc
  exact bounds j n hn hc hj

private theorem raw_lower (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : TagIndex) (n p : ℕ) (c : DivisorPoly) (hn : 1 ≤ n) (hp : 0 < p)
    (hm : c.Minorizes n p ((tagRow i).band.kernel n).Z) :
    rawMain (tagRow i).band n p c - rawFee (tagRow i).band n p c ≤
      weightedTotal n (tagRow i).band.delta (divisorTarget p ((tagRow i).band.kernel n).Z) := by
  obtain ⟨hpos,hδ⟩ := (low_row_signs _ (tagRow_mem i)).2.2.1
  have hδ' : ((tagRow i).band.delta:ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr hδ
  push_cast at hδ'
  exact oddPolynomial_lower residue smooth n p _ _ hn hp
    ⟨Rat.cast_pos.mpr hpos, hδ'⟩ _ _ hm.1 hm.2

theorem root_bound_of_certificate (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : TagIndex) (j : Fin (cellCount i)) (cert : RootCell i j) : RootCellBound i j := by
  intro n hn hc hj
  obtain ⟨c, hm, hmain, hfee⟩ := cert n hn hc hj
  have hW : 0 ≤ ((tagRow i).band.kernel n).W := by
    have h : ∀ t : TagIndex, 0 ≤ (tagRow t).band.U - (tagRow t).band.V := by decide +kernel
    change 0 ≤ ((tagRow i).band.U:ℝ) - ((tagRow i).band.V:ℝ)
    exact_mod_cast h i
  have hl := mul_le_mul_of_nonneg_left (raw_lower residue smooth i n 1 c hn (by decide) hm) hW
  have hq := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (tag_prices i).1) (unitMass_nonneg i n hc)
  rw [Rat.cast_sub, mul_sub] at hq
  unfold RootMainOK at hmain
  unfold RootFeeOK at hfee
  rw [mul_sub] at hl
  have eqn : weightedTotal n (tagRow i).band.delta (rootPart ((tagRow i).band.kernel n)) =
      ((tagRow i).band.kernel n).W * weightedTotal n (tagRow i).band.delta
        (divisorTarget 1 ((tagRow i).band.kernel n).Z) := by
    simp only [weightedTotal, rootPart, divisorTarget, one_dvd, ite_true, Nat.div_one, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eqn]
  linarith only [hq,hmain,hfee,hl]

theorem marked_bound_of_certificate (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : TagIndex) (j : Fin (cellCount i)) (cert : MarkedCell i j) : MarkedCellBound i j := by
  intro n hn hc hj
  obtain ⟨c, hs, hmain, hfee⟩ := cert n hn hc hj
  have hl := marked_subsum_lower n (tagRow i).band.delta ((tagRow i).band.kernel n)
    c.primes c.weight (fun p => rawMain (tagRow i).band n p (c.poly p) -
      rawFee (tagRow i).band n p (c.poly p)) (fun p hp => (hs p hp).1)
    (low_weight_nonneg _ (tagRow_mem i) n hc) (fun p hp => (hs p hp).2.1)
    (fun p hp => raw_lower residue smooth i n p _ hn (hs p hp).1.1.pos (hs p hp).2.2)
  simp only [mul_sub, sum_sub_distrib] at hl
  have hq := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (tag_prices i).2) (unitMass_nonneg i n hc)
  rw [Rat.cast_sub, mul_sub] at hq
  unfold MarkedMainOK at hmain
  unfold MarkedFeeOK at hfee
  linarith only [hq,hmain,hfee,hl]

theorem root_of_cells (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : TagIndex) (cells : ∀ j, RootCell i j) : RootColumn i :=
  root_column_of_bounds i fun j => root_bound_of_certificate residue smooth i j (cells j)

theorem marked_of_cells (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : TagIndex) (cells : ∀ j, MarkedCell i j) : MarkedColumn i :=
  marked_column_of_bounds i fun j => marked_bound_of_certificate residue smooth i j (cells j)

theorem zero_marked_column (i : TagIndex) (hz : markedQuote (tagRow i) = 0) : MarkedColumn i := by
  intro n _ hc
  simpa [hz] using zero_marked _ (tagRow_mem i) n hc

theorem assemble_columns (roots : ∀ i, RootColumn i) (marks : ∀ i, MarkedColumn i)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * x ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n)) ∧
    s.band.unitMass n * y ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n)) := by
  obtain ⟨i, rfl⟩ := exists_tagIndex s hs sm x y b hf
  simpa [rootQuote,markedQuote,hf] using And.intro (roots i n hn hc) (marks i n hn hc)

end
end LegendreP2.Proofs.G23
