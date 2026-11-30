import LegendreP2.Skeleton.Low

/-! S9 §4–5. The priority interval [46,50] is the 19th row and uses
the all-tag positive columns from L5 and the bad-square receipt from L6. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton
noncomputable section

def allTags46 : LowRow := lowRows[18]'(by decide)

theorem prices46 :
    allTags46.band.lo = 46 ∧ allTags46.band.hi = some 50 ∧
    allTags46.band.grant = 203358623/100000000 ∧
    allTags46.band.cost = 40531359/20000000 ∧
    allTags46.band.grant-allTags46.band.cost = 175457/25000000 ∧
    allTags46.method = .allTags false (24537047/12500000)
      (10583839/100000000) (440199/12500000) := by decide +kernel

theorem positive46 (parts : type_of% positiveParts)
    (columns : type_of% allTagColumns) (bad : type_of% allTagBadCap)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (dom : type_of% finiteTagDomain) (ratio : type_of% continuousTagRatio)
    (smooth : type_of% lattice_smooth) (split : type_of% squareSplit_sound)
    (n : ℕ) (hn : 1 ≤ n) (hlo : 46 ≤ logX n) (hhi : logX n ≤ 50) :
    let r := allTags46.band
    r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n) := by
  obtain ⟨he0,he1,_,_,_,hf⟩ := prices46
  have hs : allTags46 ∈ lowRows := List.getElem_mem ..
  have hc : allTags46.band.Contains (logX n) := by
    constructor
    · simpa only [he0,Rat.cast_ofNat] using (show (46:ℝ) ≤ logX n from hlo)
    · intro t ht
      rw [he1] at ht
      obtain rfl : t = 50 := (Option.mem_some_iff.mp ht).symm
      exact_mod_cast hhi
  obtain ⟨hr,hm⟩ := columns pe rs dom ratio smooth _ hs _ _ _ _ hf n hn hc
  have hb := bad split _ hs _ _ _ _ hf n hn hc
  have fit : allTags46.band.grant = (24537047/12500000 + 10583839/100000000 -
      440199/12500000 : ℚ) := by decide +kernel
  dsimp only
  rw [parts, fit, Rat.cast_sub, Rat.cast_add, mul_sub, mul_add]
  exact sub_le_sub (add_le_add hr hm) hb

end
end LegendreP2.Proofs.G25
