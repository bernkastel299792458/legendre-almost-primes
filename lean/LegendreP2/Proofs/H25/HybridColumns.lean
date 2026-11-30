import LegendreP2.Proofs.G25.AllBad
import LegendreP2.Proofs.H25.Geometry
import LegendreP2.Proofs.G24.SquareSplit
import LegendreP2.Proofs.G24.WheelCap

/-! S9 §§2,4,7 (L7). Interface for direct weighted root and marked lower
bounds on the seven hybrid rows. It uses the same 1/32 closed window cells
as G23/H23, with the G25 hybrid prices and row indices 0 through 6. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25
noncomputable section

def hybridCount (i : Fin 7) : ℕ := #[96,128,64,128,128,96,160][i.val]!
def hybridLeft (i : Fin 7) (j : ℕ) : ℚ := (hybridRow i).band.lo + j/32

def HybridWindow (i : Fin 7) (j : Fin (hybridCount i)) (n : ℕ) : Prop :=
  (hybridLeft i j.val : ℝ) ≤ logX n ∧ logX n ≤ (hybridLeft i (j.val+1) : ℝ)

def HybridCellBound (i : Fin 7) (j : Fin (hybridCount i)) (c : PositiveColumn) : Prop :=
  let r := (hybridRow i).band
  let x := hybridPrices i
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → HybridWindow i j n →
    r.unitMass n * (c.main x - c.fee x : ℚ) ≤ weightedTotal n r.delta (c.part (r.kernel n))

private theorem hybridEndpoints : ∀ i : Fin 7, 0 < hybridCount i ∧
    (hybridRow i).band.hi = some (hybridLeft i (hybridCount i)) := by decide +kernel

theorem hybridCover (i : Fin 7) (n : ℕ) (hc : (hybridRow i).band.Contains (logX n)) :
    ∃ j : Fin (hybridCount i), HybridWindow i j n := by
  obtain ⟨hc0,hhi⟩ := hybridEndpoints i
  have hl := hc.1
  have hu := hc.2 _ (by rw [hhi]; rfl)
  let a : ℝ := 32*(logX n - ((hybridRow i).band.lo : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hLE : a ≤ (hybridCount i : ℝ) := by
    dsimp [a]
    unfold hybridLeft at hu
    push_cast at hu
    linarith
  let j := min ⌊a⌋₊ (hybridCount i - 1)
  have hj : j < hybridCount i := lt_of_le_of_lt (min_le_right ..) (by omega)
  have hjl : (j:ℝ) ≤ a := (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le ha)
  have hju : a ≤ (j:ℝ)+1 := by
    by_cases h : ⌊a⌋₊ ≤ hybridCount i - 1
    · simpa [j, min_eq_left h] using (Nat.lt_floor_add_one a).le
    · have he : hybridCount i - 1 + 1 = hybridCount i := by omega
      rw [show j = hybridCount i - 1 from min_eq_right (le_of_not_ge h), ← Nat.cast_add_one, he]
      exact hLE
  refine ⟨⟨j,hj⟩, ?_⟩
  unfold HybridWindow hybridLeft
  push_cast
  dsimp [a] at hjl hju
  constructor <;> linarith

/-- The skeleton L7 signature, with just the two direct cell-price families
added. The righthand endpoint is covered by the last cell of each row. -/
theorem hybridLowGrant
    (root : ∀ i j, HybridCellBound i j .root)
    (marked : ∀ i j, HybridCellBound i j .marked)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (smooth : type_of% lattice_smooth) (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n) := by
  have h : s ∈ lowRows.filter (fun t => decide (t.method = .hybrid)) :=
    List.mem_filter.mpr ⟨hs, by simp [hf]⟩
  rw [hybridRow_filter] at h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  obtain ⟨j,hj⟩ := hybridCover i n hc
  have rootPay := root i j n hn hc hj
  have markPay := marked i j n hn hc hj
  let r := (hybridRow i).band
  let x := hybridPrices i
  have bad := hybridBad_all lowTableChecks G24.squareSplit_sound G24.wheelCap_sound
    G21.band_geometry verifiedDegree i n hn hc
  have tab := lowTableChecks (hybridRow i) (List.getElem_mem ..)
  have hm := (G21.band_geometry r n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).2.2
  have fit : (r.grant : ℝ) ≤ ((x.rootMain-x.rootFee : ℚ) : ℝ) +
      ((x.markedMain-x.markedFee : ℚ) : ℝ) - x.bad := by
    exact_mod_cast (hybridPrices_checked i).2.2.2.2
  change r.unitMass n * ((x.rootMain-x.rootFee : ℚ) : ℝ) ≤ _ at rootPay
  change r.unitMass n * ((x.markedMain-x.markedFee : ℚ) : ℝ) ≤ _ at markPay
  rw [positiveParts]
  exact (mul_le_mul_of_nonneg_left fit hm.le).trans (by
    rw [mul_sub,mul_add]
    exact sub_le_sub (add_le_add rootPay markPay) bad)

example (root : ∀ i j, HybridCellBound i j .root)
    (marked : ∀ i j, HybridCellBound i j .marked) :
    type_of% LegendreP2.Skeleton.hybridLowGrant := hybridLowGrant root marked

end
end LegendreP2.Proofs.H25
