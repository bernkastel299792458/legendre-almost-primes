import PrimeAlternative.LcmPhysical
import PrimeAlternative.LcmTables.LC950J7Data
import PrimeAlternative.LcmTables.LC950J8Data
import PrimeAlternative.LcmTables.LC950J9Data
import PrimeAlternative.LcmTables.LC950J10Data
import PrimeAlternative.LcmTables.LC950J11Data
import PrimeAlternative.LcmTables.LC950J12Data
import PrimeAlternative.LcmTables.LC950J13Data
import PrimeAlternative.LcmTables.LC950J14Data
import PrimeAlternative.LcmTables.LC950J15Data
import PrimeAlternative.LcmTables.LC950J16Data
import PrimeAlternative.LcmTables.LC950J17Data
import PrimeAlternative.LcmTables.LC950J18Data
import PrimeAlternative.LcmTables.LC950J19Data

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
namespace PrimeAlternative.LcmTables.LC950J7
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 7) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (45657/400:ℚ) (1659783/25000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J7

namespace PrimeAlternative.LcmTables.LC950J8
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 8) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (187701/1600:ℚ) (3274121/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J8

namespace PrimeAlternative.LcmTables.LC950J9
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 9) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (96387/800:ℚ) (3230493/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J9

namespace PrimeAlternative.LcmTables.LC950J10
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 10) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (197847/1600:ℚ) (797141/12500000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J10

namespace PrimeAlternative.LcmTables.LC950J11
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 11) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (5073/40:ℚ) (1574113/25000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J11

namespace PrimeAlternative.LcmTables.LC950J12
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 12) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (207993/1600:ℚ) (6218763/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J12

namespace PrimeAlternative.LcmTables.LC950J13
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 13) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (106533/800:ℚ) (6143881/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J13

namespace PrimeAlternative.LcmTables.LC950J14
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 14) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (218139/1600:ℚ) (6071641/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J14

namespace PrimeAlternative.LcmTables.LC950J15
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 15) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (55803/400:ℚ) (600189/10000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J15

namespace PrimeAlternative.LcmTables.LC950J16
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 16) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (45657/320:ℚ) (593449/10000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J16

namespace PrimeAlternative.LcmTables.LC950J17
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 17) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (116679/800:ℚ) (586931/10000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J17

namespace PrimeAlternative.LcmTables.LC950J18
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 18) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (238431/1600:ℚ) (725779/12500000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J18

namespace PrimeAlternative.LcmTables.LC950J19
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 19) := by
  have mem : v∈K1Next.Wide.ResDC950_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC950_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx).block v.rad v.cut fre cap (15219/100:ℚ) (1149029/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.Ray.degree (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC950J19

namespace PrimeAlternative.LcmTables.All950
open LegendreP2.Skeleton Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := LC950J7.r
abbrev job := LC950J7.job
structure Paid where
  idx : ℕ
  proof : ∀ pe : LegendreInputs.PrimeEstimates, OscillationJob r (job idx)
def paid : List Paid := [
  ⟨7,LC950J7.packed⟩,
  ⟨8,LC950J8.packed⟩,
  ⟨9,LC950J9.packed⟩,
  ⟨10,LC950J10.packed⟩,
  ⟨11,LC950J11.packed⟩,
  ⟨12,LC950J12.packed⟩,
  ⟨13,LC950J13.packed⟩,
  ⟨14,LC950J14.packed⟩,
  ⟨15,LC950J15.packed⟩,
  ⟨16,LC950J16.packed⟩,
  ⟨17,LC950J17.packed⟩,
  ⟨18,LC950J18.packed⟩,
  ⟨19,LC950J19.packed⟩]
theorem exactly : (paid.map Paid.idx).toFinset=Icc 7 19 := by decide +kernel
theorem oscillation (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : 7≤j) (high : j≤19) :
    OscillationJob r (job j) := by
  have h : j∈(paid.map Paid.idx).toFinset := exactly ▸ mem_Icc.mpr ⟨low,high⟩
  obtain ⟨a,_,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ea ▸ a.proof pe
#print axioms oscillation
end
end PrimeAlternative.LcmTables.All950
