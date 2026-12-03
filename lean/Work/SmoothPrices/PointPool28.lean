import SmoothPrices.PointGroups
import SmoothPrices.CtxPool
namespace K1Next.SmoothPrices.Row5.Point28
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s141_0 := (job 141).block.steps[0]'(by decide +kernel)
theorem s141_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 141) s141_0 :=
  pointPaid ctx.row (job 141) s141_0 ⟨(121/5200),(3/16),(727495707309100677/1000000000000000000),800,1⟩ ⟨(121/5200),(563/400),(6455358515215111/25000000000000000),(4454754973313925279/125000000000000000),(1213965726983588451/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s141_1 := (job 141).block.steps[1]'(by decide +kernel)
theorem s141_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 141) s141_1 :=
  pointPaid ctx.row (job 141) s141_1 ⟨(2379094909909909909909915499/104053068108108108108108288000),(3/16),(727495707309100677/1000000000000000000),714,1⟩ ⟨(2379094909909909909909915499/104053068108108108108108288000),(563/400),(274155790610277591/1000000000000000000),(36159931587140557881/1000000000000000000),(663298250121634359/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p141 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 141).block.steps, PrimeHeightJob r (job 141) s := by
  intro s hs
  change s ∈ [s141_0,s141_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s141_0_paid pe
  · exact s141_1_paid pe
def s142_0 := (job 142).block.steps[0]'(by decide +kernel)
theorem s142_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 142) s142_0 :=
  pointPaid ctx.row (job 142) s142_0 ⟨(14231345000000000000000033723/641660586666666666666667776000),(3/16),(727495707309100677/1000000000000000000),590,1⟩ ⟨(14231345000000000000000033723/641660586666666666666667776000),(563/400),(153206926746226231/500000000000000000),(37078780106690556143/1000000000000000000),(62331550939408407/40000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p142 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 142).block.steps, PrimeHeightJob r (job 142) s := by
  intro s hs
  change s ∈ [s142_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s142_0_paid pe
def s143_0 := (job 143).block.steps[0]'(by decide +kernel)
theorem s143_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 143) s143_0 :=
  pointPaid ctx.row (job 143) s143_0 ⟨(229/10400),(3/16),(727495707309100677/1000000000000000000),564,1⟩ ⟨(229/10400),(563/400),(31521957595247321/100000000000000000),(37299647697337099693/1000000000000000000),(1622048480903974607/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s143_1 := (job 143).block.steps[1]'(by decide +kernel)
theorem s143_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 143) s143_1 :=
  pointPaid ctx.row (job 143) s143_1 ⟨(82749628333333333333333531213/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),518,1⟩ ⟨(82749628333333333333333531213/3849963520000000000000006656000),(147/100),(8558666596453891/20000000000000000),(37740096894423875817/1000000000000000000),(2252000669310011507/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p143 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 143).block.steps, PrimeHeightJob r (job 143) s := by
  intro s hs
  change s ∈ [s143_0,s143_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s143_0_paid pe
  · exact s143_1_paid pe
def s145_0 := (job 145).block.steps[0]'(by decide +kernel)
theorem s145_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 145) s145_0 :=
  pointPaid ctx.row (job 145) s145_0 ⟨(27/1300),(7/16),(599718823491774483/500000000000000000),511,1⟩ ⟨(27/1300),(663/400),(457144404098689229/500000000000000000),(18931632192795927573/500000000000000000),(4830535309413485713/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s145_1 := (job 145).block.steps[1]'(by decide +kernel)
theorem s145_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 145) s145_1 :=
  pointPaid ctx.row (job 145) s145_1 ⟨(25824248333333333333333396321/1283321173333333333333335552000),(5/8),(1745171478730920719/1000000000000000000),514,1⟩ ⟨(25824248333333333333333396321/1283321173333333333333335552000),(369/200),(481975687250277053/250000000000000000),(4734352858070429653/125000000000000000),(1270829283596426581/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p145 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 145).block.steps, PrimeHeightJob r (job 145) s := by
  intro s hs
  change s ∈ [s145_0,s145_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s145_0_paid pe
  · exact s145_1_paid pe
def slots : List ℕ := [141, 142, 143, 145]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact p141 pe
  · exact p142 pe
  · exact p143 pe
  · exact p145 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row5.Point28
