import SmoothPrices.PointGroups
import SmoothPrices.Ctx1
import SmoothPrices.CtxPool
namespace K1Next.SmoothPrices.Row1.Point14
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s127_0 := (job 127).block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_0 :=
  pointPaid ctx.row (job 127) s127_0 ⟨(173/5200),(3/16),(727495707309100677/1000000000000000000),752,1⟩ ⟨(173/5200),(563/400),(66653821967486367/250000000000000000),(6277769982694916047/250000000000000000),(930814069455730963/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s127_1 := (job 127).block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_1 :=
  pointPaid ctx.row (job 127) s127_1 ⟨(63801568333333333333333470169/1924981760000000000000003328000),(3/16),(727495707309100677/1000000000000000000),734,1⟩ ⟨(63801568333333333333333470169/1924981760000000000000003328000),(563/400),(270079418294917311/1000000000000000000),(3148788035623978713/125000000000000000),(948760526260919773/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 127).block.steps, PrimeHeightJob r (job 127) s := by
  intro s hs
  change s ∈ [s127_0,s127_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
def s128_0 := (job 128).block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 128) s128_0 :=
  pointPaid ctx.row (job 128) s128_0 ⟨(41654898333333333333333423071/1283321173333333333333335552000),(3/16),(727495707309100677/1000000000000000000),643,1⟩ ⟨(41654898333333333333333423071/1283321173333333333333335552000),(563/400),(58184683000346141/200000000000000000),(25632811690317798033/1000000000000000000),(105754007318490189/100000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 128).block.steps, PrimeHeightJob r (job 128) s := by
  intro s hs
  change s ∈ [s128_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s128_0_paid pe
def s129_0 := (job 129).block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_0 :=
  pointPaid ctx.row (job 129) s129_0 ⟨(15290781666666666666666699761/481245440000000000000000832000),(1/8),(642012708343870751/1000000000000000000),529,1⟩ ⟨(15290781666666666666666699761/481245440000000000000000832000),(269/200),(25593898203246511/100000000000000000),(13145386255511375871/500000000000000000),(24486273812295623/25000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 129).block.steps, PrimeHeightJob r (job 129) s := by
  intro s hs
  change s ∈ [s129_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s129_0_paid pe
def slots : List ℕ := [127, 128, 129]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact p127 pe
  · exact p128 pe
  · exact p129 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row1.Point14

namespace K1Next.SmoothPrices.Row2.Point14
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s127_0 := (job 127).block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_0 :=
  pointPaid ctx.row (job 127) s127_0 ⟨(173/5200),(1/4),(412180317675032041/500000000000000000),1627,1⟩ ⟨(173/5200),(147/100),(10019767980644943/40000000000000000),(25327838141626077183/1000000000000000000),(199642013569735331/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s127_1 := (job 127).block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_1 :=
  pointPaid ctx.row (job 127) s127_1 ⟨(63801568333333333333333470169/1924981760000000000000003328000),(1/4),(412180317675032041/500000000000000000),1584,1⟩ ⟨(63801568333333333333333470169/1924981760000000000000003328000),(147/100),(31564144734234483/125000000000000000),(12704219159608604647/500000000000000000),(810054870717334419/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 127).block.steps, PrimeHeightJob r (job 127) s := by
  intro s hs
  change s ∈ [s127_0,s127_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
def s128_0 := (job 128).block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 128) s128_0 :=
  pointPaid ctx.row (job 128) s128_0 ⟨(41654898333333333333333423071/1283321173333333333333335552000),(1/4),(412180317675032041/500000000000000000),1367,1⟩ ⟨(41654898333333333333333423071/1283321173333333333333335552000),(147/100),(132381972940841841/500000000000000000),(12929355568405903909/500000000000000000),(17584656801927219/20000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 128).block.steps, PrimeHeightJob r (job 128) s := by
  intro s hs
  change s ∈ [s128_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s128_0_paid pe
def s129_0 := (job 129).block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_0 :=
  pointPaid ctx.row (job 129) s129_0 ⟨(15290781666666666666666699761/481245440000000000000000832000),(1/4),(412180317675032041/500000000000000000),1180,1⟩ ⟨(15290781666666666666666699761/481245440000000000000000832000),(147/100),(139600747345971959/500000000000000000),(2632523079035686091/100000000000000000),(38415061830624127/40000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 129).block.steps, PrimeHeightJob r (job 129) s := by
  intro s hs
  change s ∈ [s129_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s129_0_paid pe
def s130_0 := (job 130).block.steps[0]'(by decide +kernel)
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 130) s130_0 :=
  pointPaid ctx.row (job 130) s130_0 ⟨(119687811666666666666666926963/3849963520000000000000006656000),(3/16),(727495707309100677/1000000000000000000),957,1⟩ ⟨(119687811666666666666666926963/3849963520000000000000006656000),(563/400),(237107847638916369/1000000000000000000),(27000102311358544753/1000000000000000000),(107305409532531667/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 130).block.steps, PrimeHeightJob r (job 130) s := by
  intro s hs
  change s ∈ [s130_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s130_0_paid pe
def s131_0 := (job 131).block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_0 :=
  pointPaid ctx.row (job 131) s131_0 ⟨(2/65),(3/16),(727495707309100677/1000000000000000000),893,1⟩ ⟨(2/65),(563/400),(244734768244953701/1000000000000000000),(1089381294964028777/40000000000000000),(901258088026092601/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s131_1 := (job 131).block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_1 :=
  pointPaid ctx.row (job 131) s131_1 ⟨(114410928333333333333333584713/3849963520000000000000006656000),(3/16),(727495707309100677/1000000000000000000),713,1⟩ ⟨(114410928333333333333333584713/3849963520000000000000006656000),(563/400),(137183134384630437/500000000000000000),(14018849599051288337/500000000000000000),(1069828147241884693/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 131).block.steps, PrimeHeightJob r (job 131) s := by
  intro s hs
  change s ∈ [s131_0,s131_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
def s132_0 := (job 132).block.steps[0]'(by decide +kernel)
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_0 :=
  pointPaid ctx.row (job 132) s132_0 ⟨(27943121666666666666666728397/962490880000000000000001664000),(3/16),(727495707309100677/1000000000000000000),615,1⟩ ⟨(27943121666666666666666728397/962490880000000000000001664000),(563/400),(298733632673114553/1000000000000000000),(714674729289891341/25000000000000000),(1210140340621353857/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 132).block.steps, PrimeHeightJob r (job 132) s := by
  intro s hs
  change s ∈ [s132_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s132_0_paid pe
def s133_0 := (job 133).block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 133) s133_0 :=
  pointPaid ctx.row (job 133) s133_0 ⟨(36378015000000000000000080821/1283321173333333333333335552000),(3/16),(727495707309100677/1000000000000000000),531,1⟩ ⟨(36378015000000000000000080821/1283321173333333333333335552000),(563/400),(65562304848491679/200000000000000000),(14579115816113596851/500000000000000000),(1380595163124687797/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 133).block.steps, PrimeHeightJob r (job 133) s := by
  intro s hs
  change s ∈ [s133_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s133_0_paid pe
def slots : List ℕ := [127, 128, 129, 130, 131, 132, 133]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p127 pe
  · exact p128 pe
  · exact p129 pe
  · exact p130 pe
  · exact p131 pe
  · exact p132 pe
  · exact p133 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row2.Point14

namespace K1Next.SmoothPrices.Row3.Point14
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s127_0 := (job 127).block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_0 :=
  pointPaid ctx.row (job 127) s127_0 ⟨(173/5200),(1/4),(412180317675032041/500000000000000000),3366,1⟩ ⟨(173/5200),(147/100),(213193943159277543/1000000000000000000),(2563882027022972527/100000000000000000),(25052546689723227/40000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s127_1 := (job 127).block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_1 :=
  pointPaid ctx.row (job 127) s127_1 ⟨(63801568333333333333333470169/1924981760000000000000003328000),(1/4),(412180317675032041/500000000000000000),3267,1⟩ ⟨(63801568333333333333333470169/1924981760000000000000003328000),(147/100),(214222089613270649/1000000000000000000),(5144283017615325817/200000000000000000),(12666918459183817/20000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 127).block.steps, PrimeHeightJob r (job 127) s := by
  intro s hs
  change s ∈ [s127_0,s127_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
def s128_0 := (job 128).block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 128) s128_0 :=
  pointPaid ctx.row (job 128) s128_0 ⟨(41654898333333333333333423071/1283321173333333333333335552000),(1/4),(412180317675032041/500000000000000000),2778,1⟩ ⟨(41654898333333333333333423071/1283321173333333333333335552000),(147/100),(220411209476878129/1000000000000000000),(5236589947820669249/200000000000000000),(33747236409966861/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 128).block.steps, PrimeHeightJob r (job 128) s := by
  intro s hs
  change s ∈ [s128_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s128_0_paid pe
def s129_0 := (job 129).block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_0 :=
  pointPaid ctx.row (job 129) s129_0 ⟨(15290781666666666666666699761/481245440000000000000000832000),(1/4),(412180317675032041/500000000000000000),2362,1⟩ ⟨(15290781666666666666666699761/481245440000000000000000832000),(147/100),(22777231592838811/100000000000000000),(3332668775630486419/125000000000000000),(722879809028891459/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 129).block.steps, PrimeHeightJob r (job 129) s := by
  intro s hs
  change s ∈ [s129_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s129_0_paid pe
def s130_0 := (job 130).block.steps[0]'(by decide +kernel)
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 130) s130_0 :=
  pointPaid ctx.row (job 130) s130_0 ⟨(119687811666666666666666926963/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),2009,1⟩ ⟨(119687811666666666666666926963/3849963520000000000000006656000),(147/100),(236517987819465729/1000000000000000000),(13578779090363776413/500000000000000000),(194617872982081173/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 130).block.steps, PrimeHeightJob r (job 130) s := by
  intro s hs
  change s ∈ [s130_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s130_0_paid pe
def s131_0 := (job 131).block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_0 :=
  pointPaid ctx.row (job 131) s131_0 ⟨(2/65),(1/4),(412180317675032041/500000000000000000),1863,1⟩ ⟨(2/65),(147/100),(241150844830472959/1000000000000000000),(27394742466338961317/1000000000000000000),(100932947886922527/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s131_1 := (job 131).block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_1 :=
  pointPaid ctx.row (job 131) s131_1 ⟨(114410928333333333333333584713/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),1452,1⟩ ⟨(114410928333333333333333584713/3849963520000000000000006656000),(147/100),(25950293622928143/100000000000000000),(28207527520022575347/1000000000000000000),(920530927822314079/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 131).block.steps, PrimeHeightJob r (job 131) s := by
  intro s hs
  change s ∈ [s131_0,s131_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
def s132_0 := (job 132).block.steps[0]'(by decide +kernel)
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_0 :=
  pointPaid ctx.row (job 132) s132_0 ⟨(27943121666666666666666728397/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),1235,1⟩ ⟨(27943121666666666666666728397/962490880000000000000001664000),(147/100),(274469956708708779/1000000000000000000),(7190889470752659843/250000000000000000),(50592707313548781/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 132).block.steps, PrimeHeightJob r (job 132) s := by
  intro s hs
  change s ∈ [s132_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s132_0_paid pe
def s133_0 := (job 133).block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 133) s133_0 :=
  pointPaid ctx.row (job 133) s133_0 ⟨(36378015000000000000000080821/1283321173333333333333335552000),(1/4),(412180317675032041/500000000000000000),1050,1⟩ ⟨(36378015000000000000000080821/1283321173333333333333335552000),(147/100),(146257347882919567/500000000000000000),(29341950128453663763/1000000000000000000),(1121569636826049567/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 133).block.steps, PrimeHeightJob r (job 133) s := by
  intro s hs
  change s ∈ [s133_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s133_0_paid pe
def s134_0 := (job 134).block.steps[0]'(by decide +kernel)
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_0 :=
  pointPaid ctx.row (job 134) s134_0 ⟨(147/5200),(3/16),(727495707309100677/1000000000000000000),968,1⟩ ⟨(147/5200),(563/400),(235907084892895443/1000000000000000000),(2962124188292930927/100000000000000000),(922678175065327053/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s134_1 := (job 134).block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_1 :=
  pointPaid ctx.row (job 134) s134_1 ⟨(53247801666666666666666785669/1924981760000000000000003328000),(3/16),(727495707309100677/1000000000000000000),838,1⟩ ⟨(53247801666666666666666785669/1924981760000000000000003328000),(563/400),(126155226654522017/500000000000000000),(1206571572418757809/40000000000000000),(1022847337900905249/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 134).block.steps, PrimeHeightJob r (job 134) s := by
  intro s hs
  change s ∈ [s134_0,s134_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
def s135_0 := (job 135).block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 135) s135_0 :=
  pointPaid ctx.row (job 135) s135_0 ⟨(7989012435897435897435915401/296151040000000000000000512000),(3/16),(727495707309100677/1000000000000000000),713,1⟩ ⟨(7989012435897435897435915401/296151040000000000000000512000),(563/400),(137183134384630437/500000000000000000),(15400504981770351499/500000000000000000),(1159043982848854137/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 135).block.steps, PrimeHeightJob r (job 135) s := by
  intro s hs
  change s ∈ [s135_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s135_0_paid pe
def s136_0 := (job 136).block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 136) s136_0 :=
  pointPaid ctx.row (job 136) s136_0 ⟨(1054361666666666666666669053/40103786666666666666666736000),(3/16),(727495707309100677/1000000000000000000),606,1⟩ ⟨(1054361666666666666666669053/40103786666666666666666736000),(563/400),(301416483639951533/1000000000000000000),(3146519059442181301/100000000000000000),(53120995414105349/40000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 136).block.steps, PrimeHeightJob r (job 136) s := by
  intro s hs
  change s ∈ [s136_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s136_0_paid pe
def s137_0 := (job 137).block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_0 :=
  pointPaid ctx.row (job 137) s137_0 ⟨(67/2600),(1/8),(642012708343870751/1000000000000000000),503,1⟩ ⟨(67/2600),(269/200),(132388382532664281/500000000000000000),(32241674212697454473/1000000000000000000),(1225605788267892687/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s137_1 := (job 137).block.steps[1]'(by decide +kernel)
theorem s137_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_1 :=
  pointPaid ctx.row (job 137) s137_1 ⟨(98580278333333333333333557963/3849963520000000000000006656000),(3/16),(727495707309100677/1000000000000000000),515,1⟩ ⟨(98580278333333333333333557963/3849963520000000000000006656000),(563/400),(334580254006710189/1000000000000000000),(128634587043727943/4000000000000000),(769435297806483963/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 137).block.steps, PrimeHeightJob r (job 137) s := by
  intro s hs
  change s ∈ [s137_0,s137_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s137_0_paid pe
  · exact s137_1_paid pe
def slots : List ℕ := [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p127 pe
  · exact p128 pe
  · exact p129 pe
  · exact p130 pe
  · exact p131 pe
  · exact p132 pe
  · exact p133 pe
  · exact p134 pe
  · exact p135 pe
  · exact p136 pe
  · exact p137 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row3.Point14

namespace K1Next.SmoothPrices.Row4.Point14
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s127_0 := (job 127).block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_0 :=
  pointPaid ctx.row (job 127) s127_0 ⟨(173/5200),(5/16),(233530744679027803/250000000000000000),6914,2⟩ ⟨(173/5200),(127/80),(62943551736997923/250000000000000000),(3208887989997793631/125000000000000000),(686968589615894359/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s127_1 := (job 127).block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_1 :=
  pointPaid ctx.row (job 127) s127_1 ⟨(63801568333333333333333470169/1924981760000000000000003328000),(5/16),(233530744679027803/250000000000000000),6696,2⟩ ⟨(63801568333333333333333470169/1924981760000000000000003328000),(127/80),(3155564061391029/12500000000000000),(12876953603302912513/500000000000000000),(173298092092079707/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 127).block.steps, PrimeHeightJob r (job 127) s := by
  intro s hs
  change s ∈ [s127_0,s127_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
def s128_0 := (job 128).block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 128) s128_0 :=
  pointPaid ctx.row (job 128) s128_0 ⟨(41654898333333333333333423071/1283321173333333333333335552000),(5/16),(233530744679027803/250000000000000000),5617,2⟩ ⟨(41654898333333333333333423071/1283321173333333333333335552000),(127/80),(256545610944147829/1000000000000000000),(1638538695825415431/62500000000000000),(729654424666119907/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 128).block.steps, PrimeHeightJob r (job 128) s := by
  intro s hs
  change s ∈ [s128_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s128_0_paid pe
def s129_0 := (job 129).block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_0 :=
  pointPaid ctx.row (job 129) s129_0 ⟨(333/10400),(5/16),(233530744679027803/250000000000000000),5018,2⟩ ⟨(333/10400),(127/80),(259597547114908373/1000000000000000000),(26522170669275446287/1000000000000000000),(377707056632642751/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s129_1 := (job 129).block.steps[1]'(by decide +kernel)
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_1 :=
  pointPaid ctx.row (job 129) s129_1 ⟨(15290781666666666666666699761/481245440000000000000000832000),(3/8),(1058500008306337343/1000000000000000000),5016,2⟩ ⟨(15290781666666666666666699761/481245440000000000000000832000),(33/20),(333344530157453891/1000000000000000000),(26537693863429062993/1000000000000000000),(48505960502071407/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 129).block.steps, PrimeHeightJob r (job 129) s := by
  intro s hs
  change s ∈ [s129_0,s129_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s129_0_paid pe
  · exact s129_1_paid pe
def s130_0 := (job 130).block.steps[0]'(by decide +kernel)
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 130) s130_0 :=
  pointPaid ctx.row (job 130) s130_0 ⟨(119687811666666666666666926963/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),3713,1⟩ ⟨(119687811666666666666666926963/3849963520000000000000006656000),(147/100),(42006777558114383/200000000000000000),(27508555637078616143/1000000000000000000),(26327395852716163/40000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 130).block.steps, PrimeHeightJob r (job 130) s := by
  intro s hs
  change s ∈ [s130_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s130_0_paid pe
def s131_0 := (job 131).block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_0 :=
  pointPaid ctx.row (job 131) s131_0 ⟨(2/65),(1/4),(412180317675032041/500000000000000000),3422,1⟩ ⟨(2/65),(147/100),(212639419774463943/1000000000000000000),(216812015503875969/7812500000000000),(678040017120295343/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s131_1 := (job 131).block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_1 :=
  pointPaid ctx.row (job 131) s131_1 ⟨(114410928333333333333333584713/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),2613,1⟩ ⟨(114410928333333333333333584713/3849963520000000000000006656000),(147/100),(111520324779146291/500000000000000000),(14293189783918278293/500000000000000000),(754034411083849993/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 131).block.steps, PrimeHeightJob r (job 131) s := by
  intro s hs
  change s ∈ [s131_0,s131_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
def s132_0 := (job 132).block.steps[0]'(by decide +kernel)
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_0 :=
  pointPaid ctx.row (job 132) s132_0 ⟨(307/10400),(1/4),(412180317675032041/500000000000000000),2483,1⟩ ⟨(307/10400),(147/100),(22536751881949313/100000000000000000),(28749247139128689019/1000000000000000000),(770490922793968537/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s132_1 := (job 132).block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_1 :=
  pointPaid ctx.row (job 132) s132_1 ⟨(27943121666666666666666728397/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),2192,1⟩ ⟨(27943121666666666666666728397/962490880000000000000001664000),(147/100),(115809027191222451/500000000000000000),(14578798711190419149/500000000000000000),(814206794275156967/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 132).block.steps, PrimeHeightJob r (job 132) s := by
  intro s hs
  change s ∈ [s132_0,s132_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s132_0_paid pe
  · exact s132_1_paid pe
def s133_0 := (job 133).block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 133) s133_0 :=
  pointPaid ctx.row (job 133) s133_0 ⟨(36378015000000000000000080821/1283321173333333333333335552000),(1/4),(412180317675032041/500000000000000000),1838,1⟩ ⟨(36378015000000000000000080821/1283321173333333333333335552000),(147/100),(121010763527932719/500000000000000000),(29752109080522574053/1000000000000000000),(110667235824842549/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 133).block.steps, PrimeHeightJob r (job 133) s := by
  intro s hs
  change s ∈ [s133_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s133_0_paid pe
def s134_0 := (job 134).block.steps[0]'(by decide +kernel)
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_0 :=
  pointPaid ctx.row (job 134) s134_0 ⟨(147/5200),(1/4),(412180317675032041/500000000000000000),1802,1⟩ ⟨(147/5200),(147/100),(243319843049889513/1000000000000000000),(29820907955018742191/1000000000000000000),(894151482130047347/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s134_1 := (job 134).block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_1 :=
  pointPaid ctx.row (job 134) s134_1 ⟨(53247801666666666666666785669/1924981760000000000000003328000),(1/4),(412180317675032041/500000000000000000),1542,1⟩ ⟨(53247801666666666666666785669/1924981760000000000000003328000),(147/100),(127300021294595063/500000000000000000),(15185684526472730627/500000000000000000),(969968322701627803/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 134).block.steps, PrimeHeightJob r (job 134) s := by
  intro s hs
  change s ∈ [s134_0,s134_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
def s135_0 := (job 135).block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 135) s135_0 :=
  pointPaid ctx.row (job 135) s135_0 ⟨(281/10400),(1/4),(412180317675032041/500000000000000000),1308,1⟩ ⟨(281/10400),(147/100),(268844284680861799/1000000000000000000),(30975556997620592689/1000000000000000000),(1064795816513125803/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s135_1 := (job 135).block.steps[1]'(by decide +kernel)
theorem s135_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 135) s135_1 :=
  pointPaid ctx.row (job 135) s135_1 ⟨(7989012435897435897435915401/296151040000000000000000512000),(1/4),(412180317675032041/500000000000000000),1294,1⟩ ⟨(7989012435897435897435915401/296151040000000000000000512000),(147/100),(134935372781577269/500000000000000000),(15508477760536186643/500000000000000000),(535839561185364619/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 135).block.steps, PrimeHeightJob r (job 135) s := by
  intro s hs
  change s ∈ [s135_0,s135_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s135_0_paid pe
  · exact s135_1_paid pe
def s136_0 := (job 136).block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 136) s136_0 :=
  pointPaid ctx.row (job 136) s136_0 ⟨(1054361666666666666666669053/40103786666666666666666736000),(1/4),(412180317675032041/500000000000000000),1085,1⟩ ⟨(1054361666666666666666669053/40103786666666666666666736000),(147/100),(288592295255251323/1000000000000000000),(31690583766510906903/1000000000000000000),(18681207794795511/15625000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 136).block.steps, PrimeHeightJob r (job 136) s := by
  intro s hs
  change s ∈ [s136_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s136_0_paid pe
def s137_0 := (job 137).block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_0 :=
  pointPaid ctx.row (job 137) s137_0 ⟨(67/2600),(3/16),(727495707309100677/1000000000000000000),892,1⟩ ⟨(67/2600),(563/400),(244863416272319943/1000000000000000000),(6491462578312972929/200000000000000000),(212943980998217521/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s137_1 := (job 137).block.steps[1]'(by decide +kernel)
theorem s137_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_1 :=
  pointPaid ctx.row (job 137) s137_1 ⟨(98580278333333333333333557963/3849963520000000000000006656000),(3/16),(727495707309100677/1000000000000000000),855,1⟩ ⟨(98580278333333333333333557963/3849963520000000000000006656000),(563/400),(249854998866508299/1000000000000000000),(16315355351983806603/500000000000000000),(274473667658348867/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 137).block.steps, PrimeHeightJob r (job 137) s := by
  intro s hs
  change s ∈ [s137_0,s137_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s137_0_paid pe
  · exact s137_1_paid pe
def s138_0 := (job 138).block.steps[0]'(by decide +kernel)
theorem s138_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 138) s138_0 :=
  pointPaid ctx.row (job 138) s138_0 ⟨(47970918333333333333333443419/1924981760000000000000003328000),(3/16),(727495707309100677/1000000000000000000),717,1⟩ ⟨(47970918333333333333333443419/1924981760000000000000003328000),(563/400),(1709551629411263/6250000000000000),(8344275269250186677/250000000000000000),(628350007460951989/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p138 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 138).block.steps, PrimeHeightJob r (job 138) s := by
  intro s hs
  change s ∈ [s138_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s138_0_paid pe
def s139_0 := (job 139).block.steps[0]'(by decide +kernel)
theorem s139_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 139) s139_0 :=
  pointPaid ctx.row (job 139) s139_0 ⟨(51/2080),(3/16),(727495707309100677/1000000000000000000),647,1⟩ ⟨(51/2080),(563/400),(144934653642198263/500000000000000000),(8457461307811127601/250000000000000000),(1367603397332058737/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s139_1 := (job 139).block.steps[1]'(by decide +kernel)
theorem s139_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 139) s139_1 :=
  pointPaid ctx.row (job 139) s139_1 ⟨(10367043888888888888888912857/427773724444444444444445184000),(3/16),(727495707309100677/1000000000000000000),602,1⟩ ⟨(10367043888888888888888912857/427773724444444444444445184000),(563/400),(151318913480168673/500000000000000000),(4269804554701546193/125000000000000000),(727646821014524723/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p139 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 139).block.steps, PrimeHeightJob r (job 139) s := by
  intro s hs
  change s ∈ [s139_0,s139_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s139_0_paid pe
  · exact s139_1_paid pe
def slots : List ℕ := [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p127 pe
  · exact p128 pe
  · exact p129 pe
  · exact p130 pe
  · exact p131 pe
  · exact p132 pe
  · exact p133 pe
  · exact p134 pe
  · exact p135 pe
  · exact p136 pe
  · exact p137 pe
  · exact p138 pe
  · exact p139 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row4.Point14

namespace K1Next.SmoothPrices.Row5.Point14
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def s127_0 := (job 127).block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_0 :=
  pointPaid ctx.row (job 127) s127_0 ⟨(173/5200),(5/16),(233530744679027803/250000000000000000),14803,2⟩ ⟨(173/5200),(641/400),(240877038518870989/1000000000000000000),(12912015469807506373/500000000000000000),(596463789184061727/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s127_1 := (job 127).block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 127) s127_1 :=
  pointPaid ctx.row (job 127) s127_1 ⟨(63801568333333333333333470169/1924981760000000000000003328000),(5/16),(233530744679027803/250000000000000000),14294,2⟩ ⟨(63801568333333333333333470169/1924981760000000000000003328000),(641/400),(120607345715917953/500000000000000000),(25907825320661580047/1000000000000000000),(601153999637662703/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 127).block.steps, PrimeHeightJob r (job 127) s := by
  intro s hs
  change s ∈ [s127_0,s127_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
def s128_0 := (job 128).block.steps[0]'(by decide +kernel)
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 128) s128_0 :=
  pointPaid ctx.row (job 128) s128_0 ⟨(41654898333333333333333423071/1283321173333333333333335552000),(5/16),(233530744679027803/250000000000000000),11804,2⟩ ⟨(41654898333333333333333423071/1283321173333333333333335552000),(641/400),(60822389616172621/250000000000000000),(26376134852268702939/1000000000000000000),(628276785446798973/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 128).block.steps, PrimeHeightJob r (job 128) s := by
  intro s hs
  change s ∈ [s128_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s128_0_paid pe
def s129_0 := (job 129).block.steps[0]'(by decide +kernel)
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_0 :=
  pointPaid ctx.row (job 129) s129_0 ⟨(333/10400),(5/16),(233530744679027803/250000000000000000),10441,2⟩ ⟨(333/10400),(641/400),(244848306304741679/1000000000000000000),(13342718953654715139/500000000000000000),(32355281018182397/50000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s129_1 := (job 129).block.steps[1]'(by decide +kernel)
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 129) s129_1 :=
  pointPaid ctx.row (job 129) s129_1 ⟨(15290781666666666666666699761/481245440000000000000000832000),(3/8),(1058500008306337343/1000000000000000000),10377,2⟩ ⟨(15290781666666666666666699761/481245440000000000000000832000),(333/200),(78624617834258201/250000000000000000),(5341812660824843679/200000000000000000),(832154779732638117/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 129).block.steps, PrimeHeightJob r (job 129) s := by
  intro s hs
  change s ∈ [s129_0,s129_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s129_0_paid pe
  · exact s129_1_paid pe
def s130_0 := (job 130).block.steps[0]'(by decide +kernel)
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 130) s130_0 :=
  pointPaid ctx.row (job 130) s130_0 ⟨(119687811666666666666666926963/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),8050,2⟩ ⟨(119687811666666666666666926963/3849963520000000000000006656000),(127/80),(1244365184066113/5000000000000000),(27403736969459311553/1000000000000000000),(173361888150778279/250000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 130).block.steps, PrimeHeightJob r (job 130) s := by
  intro s hs
  change s ∈ [s130_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s130_0_paid pe
def s131_0 := (job 131).block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_0 :=
  pointPaid ctx.row (job 131) s131_0 ⟨(2/65),(5/16),(233530744679027803/250000000000000000),7364,2⟩ ⟨(2/65),(127/80),(25051653381022037/100000000000000000),(2764525993883792049/100000000000000000),(142057866461209597/200000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s131_1 := (job 131).block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 131) s131_1 :=
  pointPaid ctx.row (job 131) s131_1 ⟨(114410928333333333333333584713/3849963520000000000000006656000),(5/16),(233530744679027803/250000000000000000),5490,2⟩ ⟨(114410928333333333333333584713/3849963520000000000000006656000),(127/80),(1285680476299429/5000000000000000),(28473202995447865087/1000000000000000000),(773022642763174253/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 131).block.steps, PrimeHeightJob r (job 131) s := by
  intro s hs
  change s ∈ [s131_0,s131_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
def s132_0 := (job 132).block.steps[0]'(by decide +kernel)
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_0 :=
  pointPaid ctx.row (job 132) s132_0 ⟨(307/10400),(5/16),(233530744679027803/250000000000000000),5194,1⟩ ⟨(307/10400),(127/80),(10342989372046251/40000000000000000),(5726955970858409883/200000000000000000),(786124047143706631/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s132_1 := (job 132).block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 132) s132_1 :=
  pointPaid ctx.row (job 132) s132_1 ⟨(27943121666666666666666728397/962490880000000000000001664000),(7/16),(599718823491774483/500000000000000000),5137,1⟩ ⟨(27943121666666666666666728397/962490880000000000000001664000),(137/80),(2134119263369993/5000000000000000),(7171361274263542149/250000000000000000),(162569378921204881/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 132).block.steps, PrimeHeightJob r (job 132) s := by
  intro s hs
  change s ∈ [s132_0,s132_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s132_0_paid pe
  · exact s132_1_paid pe
def s133_0 := (job 133).block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 133) s133_0 :=
  pointPaid ctx.row (job 133) s133_0 ⟨(36378015000000000000000080821/1283321173333333333333335552000),(5/16),(233530744679027803/250000000000000000),3744,1⟩ ⟨(36378015000000000000000080821/1283321173333333333333335552000),(613/400),(134681930560660897/500000000000000000),(14897398393265201709/500000000000000000),(55409787603152351/62500000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 133).block.steps, PrimeHeightJob r (job 133) s := by
  intro s hs
  change s ∈ [s133_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s133_0_paid pe
def s134_0 := (job 134).block.steps[0]'(by decide +kernel)
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_0 :=
  pointPaid ctx.row (job 134) s134_0 ⟨(147/5200),(5/16),(233530744679027803/250000000000000000),3664,1⟩ ⟨(147/5200),(613/400),(270214043531279457/1000000000000000000),(29863793453954055703/1000000000000000000),(893445320421095357/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s134_1 := (job 134).block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 134) s134_1 :=
  pointPaid ctx.row (job 134) s134_1 ⟨(53247801666666666666666785669/1924981760000000000000003328000),(5/16),(233530744679027803/250000000000000000),3092,1⟩ ⟨(53247801666666666666666785669/1924981760000000000000003328000),(613/400),(55522643136278867/200000000000000000),(15207926791636273863/500000000000000000),(951877176861244939/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 134).block.steps, PrimeHeightJob r (job 134) s := by
  intro s hs
  change s ∈ [s134_0,s134_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
def s135_0 := (job 135).block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 135) s135_0 :=
  pointPaid ctx.row (job 135) s135_0 ⟨(281/10400),(5/16),(233530744679027803/250000000000000000),2584,1⟩ ⟨(281/10400),(613/400),(287029394164968921/1000000000000000000),(31021830372462582161/1000000000000000000),(511717191865761301/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s135_1 := (job 135).block.steps[1]'(by decide +kernel)
theorem s135_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 135) s135_1 :=
  pointPaid ctx.row (job 135) s135_1 ⟨(7989012435897435897435915401/296151040000000000000000512000),(5/16),(233530744679027803/250000000000000000),2553,1⟩ ⟨(7989012435897435897435915401/296151040000000000000000512000),(613/400),(7193241781149289/25000000000000000),(1941459547438207851/62500000000000000),(1028656492262238941/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 135).block.steps, PrimeHeightJob r (job 135) s := by
  intro s hs
  change s ∈ [s135_0,s135_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s135_0_paid pe
  · exact s135_1_paid pe
def s136_0 := (job 136).block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 136) s136_0 :=
  pointPaid ctx.row (job 136) s136_0 ⟨(1054361666666666666666669053/40103786666666666666666736000),(1/4),(412180317675032041/500000000000000000),1981,1⟩ ⟨(1054361666666666666666669053/40103786666666666666666736000),(147/100),(23735117585329127/100000000000000000),(15977386546063985867/500000000000000000),(112268627153233459/125000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 136).block.steps, PrimeHeightJob r (job 136) s := by
  intro s hs
  change s ∈ [s136_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s136_0_paid pe
def s137_0 := (job 137).block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_0 :=
  pointPaid ctx.row (job 137) s137_0 ⟨(67/2600),(1/4),(412180317675032041/500000000000000000),1712,1⟩ ⟨(67/2600),(147/100),(61704222486415169/250000000000000000),(32496405264904324743/1000000000000000000),(482813436849114123/500000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s137_1 := (job 137).block.steps[1]'(by decide +kernel)
theorem s137_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 137) s137_1 :=
  pointPaid ctx.row (job 137) s137_1 ⟨(98580278333333333333333557963/3849963520000000000000006656000),(1/4),(412180317675032041/500000000000000000),1636,1⟩ ⟨(98580278333333333333333557963/3849963520000000000000006656000),(147/100),(62521444337531967/250000000000000000),(8167555534075874503/250000000000000000),(7910572659939843/8000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 137).block.steps, PrimeHeightJob r (job 137) s := by
  intro s hs
  change s ∈ [s137_0,s137_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s137_0_paid pe
  · exact s137_1_paid pe
def s138_0 := (job 138).block.steps[0]'(by decide +kernel)
theorem s138_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 138) s138_0 :=
  pointPaid ctx.row (job 138) s138_0 ⟨(47970918333333333333333443419/1924981760000000000000003328000),(1/4),(412180317675032041/500000000000000000),1351,1⟩ ⟨(47970918333333333333333443419/1924981760000000000000003328000),(147/100),(53166604346579579/200000000000000000),(16709220942689070799/500000000000000000),(1099355091683305611/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p138 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 138).block.steps, PrimeHeightJob r (job 138) s := by
  intro s hs
  change s ∈ [s138_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s138_0_paid pe
def s139_0 := (job 139).block.steps[0]'(by decide +kernel)
theorem s139_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 139) s139_0 :=
  pointPaid ctx.row (job 139) s139_0 ⟨(51/2080),(1/4),(412180317675032041/500000000000000000),1208,1⟩ ⟨(51/2080),(147/100),(11069403838281731/40000000000000000),(6774463179132439833/200000000000000000),(1175462390533091077/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
def s139_1 := (job 139).block.steps[1]'(by decide +kernel)
theorem s139_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 139) s139_1 :=
  pointPaid ctx.row (job 139) s139_1 ⟨(10367043888888888888888912857/427773724444444444444445184000),(1/4),(412180317675032041/500000000000000000),1115,1⟩ ⟨(10367043888888888888888912857/427773724444444444444445184000),(147/100),(142720438093655339/500000000000000000),(6840347335361696013/200000000000000000),(1235928107859364393/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p139 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 139).block.steps, PrimeHeightJob r (job 139) s := by
  intro s hs
  change s ∈ [s139_0,s139_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s139_0_paid pe
  · exact s139_1_paid pe
def s140_0 := (job 140).block.steps[0]'(by decide +kernel)
theorem s140_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 140) s140_0 :=
  pointPaid ctx.row (job 140) s140_0 ⟨(22666238333333333333333386147/962490880000000000000001664000),(1/4),(412180317675032041/500000000000000000),921,1⟩ ⟨(22666238333333333333333386147/962490880000000000000001664000),(147/100),(9680589529481743/31250000000000000),(35022632078924938627/1000000000000000000),(1405871805595014733/1000000000000000000)⟩ (by decide +kernel) rfl ctx.geometry
theorem p140 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 140).block.steps, PrimeHeightJob r (job 140) s := by
  intro s hs
  change s ∈ [s140_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s140_0_paid pe
def slots : List ℕ := [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p127 pe
  · exact p128 pe
  · exact p129 pe
  · exact p130 pe
  · exact p131 pe
  · exact p132 pe
  · exact p133 pe
  · exact p134 pe
  · exact p135 pe
  · exact p136 pe
  · exact p137 pe
  · exact p138 pe
  · exact p139 pe
  · exact p140 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row5.Point14
