import LegendreP2.Proofs.G27.TightData
import LegendreP2.Proofs.G27.TightWindow

/-! S7 EXTENSION_PROOF §4, tight row [339,340]. The 34 upper-tree errors
and 15 marked lower-tree errors refer to their own true quotient sums.
Reciprocal-prime calibration stays global, including total variation across
the internal edges of the 193 marked fine cells. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

abbrev tightIndex : MiddleIndex := ⟨54, by decide⟩
abbrev tightRow := middleRow tightIndex
abbrev tightReceipt := middleReceipt tightIndex

def tightMoney (u : ℕ) : ℚ := (u : ℚ) / 10^24
def tightBaseNet : ℚ :=
  tightMoney 3161631858214104108451511 - tightMoney 58674294021213248623
def tightRootFee (i : Fin 34) : ℚ :=
  tightMoney (tightRootFees.get ⟨i.val, i.isLt⟩)
def tightMarkedFee (i : Fin 15) : ℚ :=
  tightMoney (tightMarkedFees.get ⟨i.val, i.isLt⟩)

def tightC (n : ℕ) : ℝ := tightRow.cut n (131/800)
def tightRootAxis (n : ℕ) := axisPrimes (tightC n) (tightRow.kernel n).Z
def tightMarkedAxis (n : ℕ) := axisPrimes (tightRow.kernel n).z (tightRow.kernel n).Z

/-- Upper cuts are strict. The default is outside the input prime band or
unreachable above the final cut for the actual row. -/
def tightPrice {N : ℕ} (cells : List (TightCell (N+1))) (n p : ℕ) : TightCell (N+1) :=
  (cells.find? (fun s => decide ((p : ℝ) < tightRow.cut n s.hi))).getD ⟨0,0,0,0⟩

def tightIdeal (n p h : ℕ) : ℝ := tightRow.unitMass n * (tightMoney h : ℝ) / p

def tightRootTerm (n p : ℕ) : ℝ :=
  (tightRow.kernel n).W * quotientSift n tightRow.delta p p
def tightMarkedTerm (n p : ℕ) : ℝ :=
  (tightRow.kernel n).w p * quotientSift n tightRow.delta p (tightRow.kernel n).Z

structure TightRootInputs : Prop where
  /-- Root at the smaller sieve endpoint, including its support-count error. -/
  base : OnRow tightRow fun n => tightRow.unitMass n * (tightBaseNet : ℝ) ≤
    (tightRow.kernel n).W * quotientSift n tightRow.delta 1 (tightC n)
  /-- Upper Abel price of the 34 main heights on the true prime axis. -/
  main : OnRow tightRow fun n => (∑ p ∈ tightRootAxis n,
    tightIdeal n p (tightPrice tightRootCells n p).mainNum) ≤
      tightRow.unitMass n * (tightMoney tightRootMainCap : ℝ)
  /-- One entire upper-tree q-inner Fourier budget per selected cell. -/
  cell (i : Fin 34) : OnRow tightRow fun n =>
    (∑ p ∈ (tightRootAxis n).filter (fun p => (tightPrice tightRootCells n p).group = i),
      (tightRootTerm n p - tightIdeal n p (tightPrice tightRootCells n p).mainNum)) ≤
      tightRow.unitMass n * (tightRootFee i : ℝ)

structure TightMarkedInputs : Prop where
  /-- One lower Abel sum across all 193 heights. -/
  main : OnRow tightRow fun n =>
    tightRow.unitMass n * (tightMoney tightMarkedMainFloor : ℝ) ≤
      ∑ p ∈ tightMarkedAxis n, tightIdeal n p (tightPrice tightMarkedCells n p).mainNum
  /-- Absolute support-count fees on the first three coarse cells. -/
  abs : OnRow tightRow fun n => (∑ p ∈ tightMarkedAxis n,
    tightIdeal n p (tightPrice tightMarkedCells n p).absNum) ≤
      tightRow.unitMass n * (tightMoney tightMarkedAbsCap : ℝ)
  /-- Residual of the common lower sieve. The first three Fourier fees
  are zero, the remaining twelve pay one entire signed coarse cell each. -/
  cell (i : Fin 15) : OnRow tightRow fun n =>
    (∑ p ∈ (tightMarkedAxis n).filter (fun p => (tightPrice tightMarkedCells n p).group = i),
      (tightIdeal n p (tightPrice tightMarkedCells n p).mainNum - tightMarkedTerm n p -
        tightIdeal n p (tightPrice tightMarkedCells n p).absNum)) ≤
      tightRow.unitMass n * (tightMarkedFee i : ℝ)

private theorem collect {N : ℕ} (s : Finset ℕ) (group : ℕ → Fin N) (err : ℕ → ℝ)
    (M : ℝ) (fee : Fin N → ℚ)
    (h : ∀ i, (∑ p ∈ s.filter (fun p => group p = i), err p) ≤ M * (fee i : ℝ)) :
    ∑ p ∈ s, err p ≤ M * (↑(∑ i, fee i) : ℝ) := by
  push_cast
  rw [← s.sum_fiberwise group, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

private theorem tightL_nonneg {n : ℕ} (hc : tightRow.Contains (logX n)) :
    0 ≤ logX n := by
  have h : tightRow.lo = 339 := rfl
  have hl := hc.1
  rw [h] at hl
  exact le_trans (by norm_num) hl

private theorem tightMass_nonneg {n : ℕ} (hc : tightRow.Contains (logX n)) :
    0 ≤ tightRow.unitMass n := by
  have hτ : tightRow.tau = 13/25 := rfl
  have hδ : tightRow.delta = 0 := rfl
  have hL := tightL_nonneg hc
  simp only [BandRow.unitMass, hτ, hδ, Rat.cast_zero, sub_zero, one_mul]
  push_cast
  positivity

private theorem tightC_le {n : ℕ} (hc : tightRow.Contains (logX n)) :
    tightC n ≤ (tightRow.kernel n).Z := by
  have hτ : tightRow.tau = 13/25 := rfl
  have hb : tightRow.b = 37/200 := rfl
  have hL := tightL_nonneg hc
  unfold tightC BandRow.cut BandRow.kernel
  dsimp only
  apply Real.rpow_le_rpow_of_exponent_le
  · apply Real.one_le_exp_iff.mpr
    rw [hτ]
    push_cast
    positivity
  · rw [hb]
    norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem tightColumnPrices :
    tightReceipt.root ≤ tightBaseNet - tightMoney tightRootMainCap - ∑ i, tightRootFee i ∧
    tightReceipt.marked ≤ tightMoney tightMarkedMainFloor - tightMoney tightMarkedAbsCap -
      ∑ i, tightMarkedFee i := by
  decide +kernel

theorem tightRootJob (h : TightRootInputs) : RootJob tightRow tightReceipt := by
  intro n hn hc
  have h0 := h.base n hn hc
  have h1 := h.main n hn hc
  have h2 := collect (tightRootAxis n) (fun p => (tightPrice tightRootCells n p).group)
    (fun p => tightRootTerm n p - tightIdeal n p (tightPrice tightRootCells n p).mainNum)
    (tightRow.unitMass n) tightRootFee (fun i => h.cell i n hn hc)
  simp only [Finset.sum_sub_distrib] at h2
  have hq := Rat.cast_le (K := ℝ) |>.mpr tightColumnPrices.1
  rw [Rat.cast_sub, Rat.cast_sub] at hq
  have h3 := mul_le_mul_of_nonneg_left hq (tightMass_nonneg hc)
  rw [root_buchstab_axis tightRow n (tightC n) (tightC_le hc)]
  change _ ≤ _ - ∑ p ∈ tightRootAxis n, tightRootTerm n p
  linarith only [h0, h1, h2, h3]

theorem tightMarkedJob (h : TightMarkedInputs) : MarkedJob tightRow tightReceipt := by
  intro n hn hc
  have h0 := h.main n hn hc
  have h1 := h.abs n hn hc
  have h2 := collect (tightMarkedAxis n) (fun p => (tightPrice tightMarkedCells n p).group)
    (fun p => tightIdeal n p (tightPrice tightMarkedCells n p).mainNum - tightMarkedTerm n p -
      tightIdeal n p (tightPrice tightMarkedCells n p).absNum)
    (tightRow.unitMass n) tightMarkedFee (fun i => h.cell i n hn hc)
  simp only [Finset.sum_sub_distrib] at h2
  have hq := Rat.cast_le (K := ℝ) |>.mpr tightColumnPrices.2
  rw [Rat.cast_sub, Rat.cast_sub] at hq
  have h3 := mul_le_mul_of_nonneg_left hq (tightMass_nonneg hc)
  rw [markedAxis_total]
  change _ ≤ ∑ p ∈ tightMarkedAxis n, tightMarkedTerm n p
  linarith only [h0, h1, h2, h3]

end LegendreP2.Proofs.G27
