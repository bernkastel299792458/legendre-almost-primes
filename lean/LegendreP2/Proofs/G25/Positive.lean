import LegendreP2.Proofs.G25.PositiveLattice

/-! S9 §2 and S8 SMOOTH_PROOF. Seven hybrid rows with two independently
selected lower polynomials on the same window. Numbers from the two trees
at total exponent 1/2 are rounded outward by positive_prices.py. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton
noncomputable section

def hybridRow (i : Fin 7) : LowRow :=
  lowRows[31+i.val]'(by have := i.isLt; change 31+i.val < 38; omega)

structure PositivePrices where
  rootMain : ℚ
  rootFee : ℚ
  markedMain : ℚ
  markedFee : ℚ
  bad : ℚ
  deriving DecidableEq

private def scaled (r f m e b : ℕ) : PositivePrices :=
  ⟨r/10^14, f/10^14, m/10^14, e/10^14, b/10^14⟩

def hybridPrices : Fin 7 → PositivePrices
  | 0 => scaled 213735304406088 231121069087 25218073614733 232428173461 646201164295
  | 1 => scaled 221305298261151 254120064295 25331782629146 226322814601 605322368474
  | 2 => scaled 230213453399717 134404772959 25525210603246 132413817353 565338028458
  | 3 => scaled 234798050145421 163966396348 25497510218589 143561811335 555594815376
  | 4 => scaled 244289781923801 121370627967 25548171617688 106380886688 554564275709
  | 5 => scaled 253013828979897 60976977119 25189756470576 59149116702 536592964913
  | 6 => scaled 258205635051501 71142163285 25101794288859 61633782025 523962657977

set_option maxRecDepth 6000 in
theorem hybridRow_filter :
    lowRows.filter (fun s => decide (s.method = .hybrid)) = List.ofFn hybridRow := by
  decide +kernel

theorem hybridPrices_checked : ∀ i : Fin 7,
    let r := (hybridRow i).band
    let x := hybridPrices i
    0 < r.delta ∧ r.delta ≤ 1/2 ∧ 0 < r.tau ∧ 0 < r.lo ∧
      r.grant ≤ (x.rootMain-x.rootFee) + (x.markedMain-x.markedFee) - x.bad := by
  decide +kernel

inductive PositiveColumn where
  | root | marked

def PositiveColumn.part : PositiveColumn → Greaves → ℕ → ℝ
  | .root => rootPart
  | .marked => markedPart

def PositiveColumn.main : PositiveColumn → PositivePrices → ℚ
  | .root => PositivePrices.rootMain
  | .marked => PositivePrices.markedMain

def PositiveColumn.fee : PositiveColumn → PositivePrices → ℚ
  | .root => PositivePrices.rootFee
  | .marked => PositivePrices.markedFee

/-- Construct the signed polynomial for this row and column. Each coefficient
is indexed by the actual product p*d; equal products may first be collected.
Main uses its signed coefficients, while the error is an absolute sum. -/
def ColumnJob (i : Fin 7) (c : PositiveColumn) : Prop :=
  let r := (hybridRow i).band
  let x := hybridPrices i
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∃ P : OddPolynomial,
    (∀ m ∈ squareWindow n, P.value m ≤ c.part (r.kernel n) m) ∧
    r.unitMass n * c.main x ≤ P.main n r.delta ∧
    P.fee n r.delta ≤ r.unitMass n * c.fee x

def HybridBadJob (i : Fin 7) : Prop :=
  let r := (hybridRow i).band
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) →
    badTotal n r.delta (r.kernel n) ≤ r.unitMass n * (hybridPrices i).bad

theorem columnJob_bound (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : Fin 7) (c : PositiveColumn) (job : ColumnJob i c)
    (n : ℕ) (hn : 1 ≤ n) (hc : (hybridRow i).band.Contains (logX n)) :
    let r := (hybridRow i).band
    let x := hybridPrices i
    r.unitMass n * (c.main x - c.fee x : ℚ) ≤
      weightedTotal n r.delta (c.part (r.kernel n)) := by
  obtain ⟨P,hpoint,hmain,hfee⟩ := job n hn hc
  obtain ⟨hd,hhalf,_⟩ := hybridPrices_checked i
  have hδ : 0 < ((hybridRow i).band.delta : ℝ) ∧
      ((hybridRow i).band.delta : ℝ) ≤ 1/2 := by
    constructor
    · exact_mod_cast hd
    · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hhalf
  have hl := oddPolynomial_lower residue smooth P n _ hn hδ
  have hp : weightedTotal n (hybridRow i).band.delta P.value ≤
      weightedTotal n (hybridRow i).band.delta (c.part ((hybridRow i).band.kernel n)) := by
    apply Finset.sum_le_sum
    intro m hm
    exact mul_le_mul_of_nonneg_left (hpoint m hm) (windowWeight_nonnegative _ _ _)
  dsimp only
  push_cast
  linarith only [hl,hp,hmain,hfee]

theorem hybridRowGrant (parts : type_of% positiveParts)
    (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (i : Fin 7) (root : ColumnJob i .root) (marked : ColumnJob i .marked)
    (bad : HybridBadJob i) (n : ℕ) (hn : 1 ≤ n) (hc : (hybridRow i).band.Contains (logX n)) :
    let r := (hybridRow i).band
    r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n) := by
  let r := (hybridRow i).band
  let x := hybridPrices i
  obtain ⟨_,hhalf,htau,hlo,hfit⟩ := hybridPrices_checked i
  have hhalf' : (r.delta : ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hhalf
  have hlog : 0 < logX n := lt_of_lt_of_le (by exact_mod_cast hlo) hc.1
  have ht : 0 < (r.tau : ℝ) := by exact_mod_cast htau
  have hm : 0 ≤ r.unitMass n := by
    apply div_nonneg (mul_nonneg (by linarith only [hhalf']) (by positivity))
    exact mul_nonneg ht.le hlog.le
  have hfit' : (r.grant : ℝ) ≤
      ((x.rootMain-x.rootFee : ℚ) : ℝ) + ((x.markedMain-x.markedFee : ℚ) : ℝ) - x.bad := by
    exact_mod_cast hfit
  have hr := columnJob_bound residue smooth i .root root n hn hc
  have hp := columnJob_bound residue smooth i .marked marked n hn hc
  have hb := bad n hn hc
  change r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n)
  rw [parts]
  change r.unitMass n * ((x.rootMain-x.rootFee : ℚ) : ℝ) ≤ _ at hr
  change r.unitMass n * ((x.markedMain-x.markedFee : ℚ) : ℝ) ≤ _ at hp
  change badTotal n r.delta (r.kernel n) ≤ r.unitMass n * x.bad at hb
  exact (mul_le_mul_of_nonneg_left hfit' hm).trans (by
    rw [mul_sub, mul_add]
    exact sub_le_sub (add_le_add hr hp) hb)

/-- L7 with the seven real-window jobs per column and the missing F2a
identity supplied explicitly. All original arguments follow these inputs. -/
theorem hybridLowGrant_of_badJobs
    (parts : type_of% positiveParts)
    (residue : type_of% residue_mass)
    (root : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .root)
    (marked : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .marked)
    (bad : ∀ i, HybridBadJob i)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (smooth : type_of% lattice_smooth) (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n) := by
  have h : s ∈ lowRows.filter (fun t => decide (t.method = .hybrid)) :=
    List.mem_filter.mpr ⟨hs, by simp [hf]⟩
  rw [hybridRow_filter] at h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact hybridRowGrant parts residue smooth i (root i pe rs) (marked i pe rs) (bad i) n hn hc

example (parts : type_of% positiveParts) (residue : type_of% residue_mass)
    (root : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .root)
    (marked : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .marked)
    (bad : ∀ i, HybridBadJob i) : type_of% LegendreP2.Skeleton.hybridLowGrant :=
  hybridLowGrant_of_badJobs parts residue root marked bad

end
end LegendreP2.Proofs.G25
