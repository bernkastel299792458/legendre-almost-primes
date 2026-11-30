import LegendreP2.Proofs.G23.Domain
import LegendreP2.Proofs.G23.Ratio
import LegendreP2.Proofs.G23.Rows
import LegendreP2.Interval.Exp

/-! S9 §3. Specialisation of the Rosser lower boundary to the continuous
tags. The level-64 norm remains an explicit numerical obligation when the
geometric tail is used. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton
noncomputable section

set_option maxRecDepth 8000 in
private theorem exponentRange : ∀ i : TagIndex,
    let r := (tagRow i).band
    0 ≤ r.tau*r.b ∧ 2 ≤ (r.tau*r.b)*r.lo ∧
      (r.tau*r.b)*cellLeft i (cellCount i) ≤ 11 := by decide +kernel

theorem all_tag_sieve_cutoff (i : TagIndex) (n : ℕ) (hc : (tagRow i).band.Contains (logX n)) :
    3 ≤ ((tagRow i).band.kernel n).Z ∧ ((tagRow i).band.kernel n).Z ≤ 65536 := by
  let r := (tagRow i).band
  have heq : (r.kernel n).Z = Real.exp (((r.tau*r.b : ℚ):ℝ) * logX n) := by
    change Real.exp ((r.tau:ℝ)*logX n) ^ (r.b:ℝ) = _
    rw [← Real.exp_mul, Rat.cast_mul]
    congr 1
    ring
  obtain ⟨hs,hl,hu⟩ := exponentRange i
  have hsign : 0 ≤ ((r.tau*r.b : ℚ):ℝ) := Rat.cast_nonneg.mpr hs
  have hl' : (2:ℝ) ≤ ((r.tau*r.b : ℚ):ℝ)*(r.lo:ℝ) := by exact_mod_cast hl
  have hu' : ((r.tau*r.b : ℚ):ℝ)*(cellLeft i (cellCount i):ℝ) ≤ 11 := by exact_mod_cast hu
  have htop := hc.2 _ (by rw [(tag_endpoints i).2]; rfl)
  have h₂ := hl'.trans (mul_le_mul_of_nonneg_left hc.1 hsign)
  have h₁₁ := (mul_le_mul_of_nonneg_left htop hsign).trans hu'
  have he := (Interval.expPoint_sound 12 11).2
  have hnum : (Interval.expPoint 12 11).hi ≤ 65536 := by decide +kernel
  change 3 ≤ (r.kernel n).Z ∧ (r.kernel n).Z ≤ 65536
  rw [heq]
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr h₂)
    linarith only [Real.add_one_le_exp (2:ℝ)]
  · exact (Real.exp_le_exp.mpr h₁₁).trans (he.trans (by exact_mod_cast hnum))

private theorem positive_oddEuler (z : ℝ) : 0 < oddEuler z := by
  apply Finset.prod_pos
  intro p hp
  have h : 2 < p := (Finset.mem_filter.mp hp).2.2
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact sub_pos.mpr ((div_lt_one₀ (by positivity)).mpr hp')

def continuousLevel (z Y : ℝ) := Real.log Y / ((1123/1000 : ℝ) / oddEuler z)

theorem lower_boundary_finite (rs : RosserAPI)
    (dom : type_of% Skeleton.finiteTagDomain) (ratio : type_of% Skeleton.continuousTagRatio)
    (z Y : ℝ) (hz : 3 ≤ z) (hcap : z ≤ 65536) (hs : 2 ≤ continuousLevel z Y) :
    tagMean (1123/1000) z z (fun t => boundaryMass .lower (oddPrimes z) t Y) ≤
      oddEuler z * layerSum .lower 1 (continuousLevel z Y) (oddPrimes z).card := by
  have dom' : ∀ p ∈ oddPrimes (min z z), Real.log p ≤ (1123/1000) / oddEuler p := by
    rw [min_self]
    intro p hp
    obtain ⟨hr,hpr,hodd⟩ := Finset.mem_filter.mp hp
    have hlt : (p:ℝ) < z := Nat.lt_ceil.mp (Finset.mem_range.mp hr)
    have hle : p ≤ 65536 := by exact_mod_cast hlt.le.trans hcap
    exact (le_div_iff₀ (positive_oddEuler p)).mpr (dom p hpr hodd hle).le
  have h := rs.averaged .lower (1123/1000) z z Y 1 (by norm_num) hz hz le_rfl (by simp)
    dom' (by simpa using ratio (1123/1000) (tagTop (1123/1000) z z) (by norm_num))
    (by simpa [tagTop, continuousLevel] using hs)
  simpa [tagTop,continuousLevel] using h

theorem lower_boundary_64 (rs : RosserAPI)
    (dom : type_of% Skeleton.finiteTagDomain) (ratio : type_of% Skeleton.continuousTagRatio)
    (z Y N : ℝ) (hz : 3 ≤ z) (hcap : z ≤ 65536) (hs : 2 ≤ continuousLevel z Y)
    (hN : 0 ≤ N) (h64 : ∀ u : ℝ, 2 ≤ u → lossLayer 1 64 u ≤ N * rosserH u) :
    tagMean (1123/1000) z z (fun t => boundaryMass .lower (oddPrimes z) t Y) ≤
      oddEuler z * (layerSum .lower 1 (continuousLevel z Y) 64 +
        N * rosserH (continuousLevel z Y) * (0.99:ℝ)^2/(1-0.99^2)) := by
  apply (lower_boundary_finite rs dom ratio z Y hz hcap hs).trans
  apply mul_le_mul_of_nonneg_left _ (positive_oddEuler z).le
  exact rs.tail .lower 1 _ N _ ⟨le_rfl, by norm_num⟩ hs hN h64

end
end LegendreP2.Proofs.G23
