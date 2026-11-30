import LegendreP2.Proofs.G10.Layers
import LegendreP2.Proofs.G10.TerminalHybrid
import LegendreP2.Proofs.G10.Operator

/-! R23, R1 §2. Identification of the skeleton's first averaged layer with
the inclusive terminal tail, including discrete atoms at equality. -/
noncomputable section
open Finset MeasureTheory LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

abbrev modelPotential (c B z : ℝ) : ℝ → ℝ :=
  if z ≤ B then fun t => min 1 (c/t) else tagPotential c B

theorem tagTop_pos (c B z : ℝ) (hc : 0 < c) (hz : 3 ≤ z) : 0 < tagTop c B z := by
  unfold tagTop
  split
  · exact div_pos hc (euler_positive z)
  · exact Real.log_pos (by linarith)

theorem averagedLayer_one_eq (c B z Y : ℝ) :
    averagedLayer .upper c B z Y 1 = ∑ p ∈ oddPrimes z, terminalAt c B (Real.log Y/3) p := by
  classical
  rw [averagedLayer, powersetCard_one, sum_map]
  apply sum_congr rfl
  intro p hp
  let f := fun u : ℝ => if Real.log Y/3 ≤ u then oddEuler p / p else 0
  have he : boundaryTerm .upper (oddPrimes z) {p} Y = fun t => f (t p) := by
    funext t
    have hcut : Real.log Y ≤ 3 * t p ↔ Real.log Y / 3 ≤ t p := by constructor <;> intro h <;> linarith
    have hk : kept .upper t Y {p} ↔ 3*t p < Real.log Y := by
      simp [kept, tested, Finset.filter_singleton]
    have hk₀ : kept .upper t Y ∅ := by simp [kept]
    simp [boundaryTerm, hk, hk₀, f, not_lt, filter_oddPrimes z p hp, oddEuler, hcut]
  change tagMean c B z (boundaryTerm .upper (oddPrimes z) {p} Y) = _
  rw [he, tagMean, averageTags_eval c B p f _ (Finset.sort_nodup ..)]
  simp only [mem_sort, hp, if_true, f, terminalAt]

/-- The singleton layer bound for every cutoff in either label model. -/
theorem averagedLayer_one_le (c B z Y K : ℝ) (hc : 0 < c) (hB : 3 ≤ B)
    (hz : 3 ≤ z) (hglue : B < z → c = Real.log B * oddEuler B)
    (hratio : PositiveRatio (modelPotential c B z) K (tagTop c B z))
    (hd : 0 < Real.log Y) :
    averagedLayer .upper c B z Y 1 ≤ oddEuler z * lossLayer K 1 (Real.log Y / tagTop c B z) := by
  have h := firstLayer_of_positiveRatio hratio (tagTop_pos c B z hc hz) le_rfl hd
  have ht : modelPotential c B z (tagTop c B z) = oddEuler z :=
    potential_at_top c B z hc hB
  rw [ht, div_le_iff₀ (euler_positive z)] at h
  rw [averagedLayer_one_eq, terminal_tail _ _ _ _ hc hB hglue (by positivity)]
  simpa only [mul_comm (oddEuler z)] using h

end LegendreP2.Proofs.G10
