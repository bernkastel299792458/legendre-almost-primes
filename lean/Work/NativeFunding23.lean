import LocalFunds

-- NativeFunding23
section
namespace ClosedCusp.NativeFunding23
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G27 H27a
abbrev old := middleRow ⟨23,by decide⟩
abbrev band := old
def gain : ℚ := 0
theorem member : band∈s8Rows := by decide +kernel
theorem degree : band.DegreeOK := (rowsGeometry (upperRowsChecked .s8) _ member).2
noncomputable def receipt (pe : LegendreInputs.PrimeEstimates) := (s8Positive pe band member).choose
theorem credit (pe : LegendreInputs.PrimeEstimates) : PositiveReserve.Credit band gain (receipt pe) := by
  have pos : PositiveRegistration band (receipt pe) := (s8Positive pe band member).choose_spec
  refine ⟨?_,pos.root,pos.marked,pos.bad⟩
  simpa only [gain,add_zero] using of_decide_eq_true pos.check
#print axioms credit
end ClosedCusp.NativeFunding23
end
