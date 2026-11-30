import LegendreP2.Proofs.G28.PriorityPlans
import LegendreP2.Proofs.G28.TightRemaining
import LegendreP2.Proofs.G28.TightOddSpectrum

/-! S8/S7/S5 U2t. Use the four fixed priority plans, the reduced S7
tariffs, and the remaining row owners' independently proved jobs. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

theorem registerFromTariffs (geometry : type_of% band_geometry) (n1 : type_of% expLowerSum_sound)
    (n2 : type_of% expBox_sound)
    (early : WithInputs EarlyLcmFees) (norm : OddNorm64) (long : TightOddLongSamples)
    (three : OddFrontSample 3 1 tightOddLayerThree)
    (pairs : WithInputs TightOddPositivePairs) (point : WithInputs PointFees)
    (dc : WithInputs (TightSpectralFees true)) (ac : WithInputs (TightSpectralFees false))
    (oddAC : WithInputs TightOddAC)
    (plans : RowId → OuterPlan)
    (checked : ∀ id, priorityPlan id = none → (plans id).check (rowAt id) = true)
    (prices : ∀ id, id ≠ row339 → ∀ m, WithInputs
      (CellPrices (rowAt id) ((priorityPlan id).getD (plans id)) m))
    (square : ∀ id, id ≠ row339 → WithInputs
      (SquareOscillations (rowAt id) ((priorityPlan id).getD (plans id))))
    (tree : ∀ id, id ≠ row339 → WithInputs
      (TreeOscillations (rowAt id) ((priorityPlan id).getD (plans id)))) :
    type_of% LegendreP2.Skeleton.registerOuterPlan := by
  intro stage h rs sq wh f tail r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  let id : RowId := ⟨stage, i, hi⟩
  change ∃ p, NegativeRegistration (rowAt id) p
  by_cases same : id = row339
  · rw [same]
    exact ⟨tightPlan, tightRegistration_of_samples h rs sq f geometry n1 (early h rs sq wh f tail)
      norm long three (pairs h rs sq wh f tail) (point h rs sq wh f tail) (dc h rs sq wh f tail)
      (ac h rs sq wh f tail) (tightTreeOsc_of_ac h rs f n2 geometry (oddAC h rs sq wh f tail))⟩
  · let p := (priorityPlan id).getD (plans id)
    have ck : p.check (rowAt id) = true := by
      dsimp only [p]
      cases found : priorityPlan id with
      | none => exact checked id found
      | some plan => exact priorityPlan_checked id plan found
    exact ⟨p, registerRow _ _ ck (fun m => prices id same m h rs sq wh f tail)
      (square id same h rs sq wh f tail) (tree id same h rs sq wh f tail)⟩

end LegendreP2.Proofs.G28
