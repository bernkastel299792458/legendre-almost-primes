import PrimeAlternative.LcmPhysical
import PrimeAlternative.LcmTables.LC565J16Data
import PrimeAlternative.LcmTables.LC565J17Data
import PrimeAlternative.LcmTables.LC565J18Data
import PrimeAlternative.LcmTables.LC565J19Data
import PrimeAlternative.LcmTables.LC565J20Data
import PrimeAlternative.LcmTables.LC565J21Data
import PrimeAlternative.LcmTables.LC565J22Data
import PrimeAlternative.LcmTables.LC565J23Data
import PrimeAlternative.LcmTables.LC565J24Data
import PrimeAlternative.LcmTables.LC565J25Data
import PrimeAlternative.LcmTables.LC565J26Data
import PrimeAlternative.LcmTables.LC565J27Data
import PrimeAlternative.LcmTables.LC565J28Data
import PrimeAlternative.LcmTables.LC565J29Data
import PrimeAlternative.LcmTables.LC565J30Data
import PrimeAlternative.LcmTables.LC565J31Data
import PrimeAlternative.LcmTables.LC565J32Data
import PrimeAlternative.LcmTables.LC565J33Data
import PrimeAlternative.LcmTables.LC565J34Data
import PrimeAlternative.LcmTables.LC565J35Data
import PrimeAlternative.LcmTables.LC565J36Data
import PrimeAlternative.LcmTables.LC565J37Data
import PrimeAlternative.LcmTables.LC565J38Data
import PrimeAlternative.LcmTables.LC565J39Data
import PrimeAlternative.LcmTables.LC565J27DC

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
namespace PrimeAlternative.LcmTables.LC565J16
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 16) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (211197/3200:ℚ) (1750267/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J16

namespace PrimeAlternative.LcmTables.LC565J17
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 17) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (2986929/44800:ℚ) (1088317/12500000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J17

namespace PrimeAlternative.LcmTables.LC565J18
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 18) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (30171/448:ℚ) (8662417/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J18

namespace PrimeAlternative.LcmTables.LC565J19
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 19) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (3047271/44800:ℚ) (8618963/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J19

namespace PrimeAlternative.LcmTables.LC565J20
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 20) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (1538721/22400:ℚ) (2144039/25000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J20

namespace PrimeAlternative.LcmTables.LC565J21
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 21) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (3107613/44800:ℚ) (8533981/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J21

namespace PrimeAlternative.LcmTables.LC565J22
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 22) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (392223/5600:ℚ) (8492423/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J22

namespace PrimeAlternative.LcmTables.LC565J23
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 23) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (90513/1280:ℚ) (1690293/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J23

namespace PrimeAlternative.LcmTables.LC565J24
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 24) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (1599063/22400:ℚ) (1682219/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J24

namespace PrimeAlternative.LcmTables.LC565J25
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 25) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (3228297/44800:ℚ) (4185649/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J25

namespace PrimeAlternative.LcmTables.LC565J26
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 26) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (814617/11200:ℚ) (8332061/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J26

namespace PrimeAlternative.LcmTables.LC565J27
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 27) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : PrimeAlternative.SharpDC.check r (job v.idx).block v.rad v.cut fre cap=true := by exact dcChecked
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (3288639/44800:ℚ) (829337/10000000:ℚ) checked
  exact PrimeAlternative.SharpDC.oscillation pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J27

namespace PrimeAlternative.LcmTables.LC565J28
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 28) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (331881/4480:ℚ) (4127607/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J28

namespace PrimeAlternative.LcmTables.LC565J29
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 29) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (3348981/44800:ℚ) (8217579/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J29

namespace PrimeAlternative.LcmTables.LC565J30
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 30) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (30171/400:ℚ) (1636091/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J30

namespace PrimeAlternative.LcmTables.LC565J31
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 31) := by
  have mem : v∈K1Next.Wide.ResDC565_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (3409323/44800:ℚ) (814383/10000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J31

namespace PrimeAlternative.LcmTables.LC565J32
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 32) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (1719747/22400:ℚ) (2026923/25000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J32

namespace PrimeAlternative.LcmTables.LC565J33
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 33) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (693933/8960:ℚ) (8072031/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J33

namespace PrimeAlternative.LcmTables.LC565J34
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 34) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (874959/11200:ℚ) (2009209/25000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J34

namespace PrimeAlternative.LcmTables.LC565J35
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 35) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (3530007/44800:ℚ) (4001049/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J35

namespace PrimeAlternative.LcmTables.LC565J36
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 36) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (1780089/22400:ℚ) (7967807/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J36

namespace PrimeAlternative.LcmTables.LC565J37
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 37) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (512907/6400:ℚ) (7933953/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J37

namespace PrimeAlternative.LcmTables.LC565J38
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 38) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (90513/1120:ℚ) (7900527/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J38

namespace PrimeAlternative.LcmTables.LC565J39
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 39) := by
  have mem : v∈K1Next.Wide.ResDC565_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC565_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree565 (job v.idx).block v.rad v.cut fre cap (1840431/22400:ℚ) (7834923/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree565 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC565J39

namespace PrimeAlternative.LcmTables.All565
open LegendreP2.Skeleton Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := LC565J16.r
abbrev job := LC565J16.job
structure Paid where
  idx : ℕ
  proof : ∀ pe : LegendreInputs.PrimeEstimates, OscillationJob r (job idx)
def paid : List Paid := [
  ⟨16,LC565J16.packed⟩,
  ⟨17,LC565J17.packed⟩,
  ⟨18,LC565J18.packed⟩,
  ⟨19,LC565J19.packed⟩,
  ⟨20,LC565J20.packed⟩,
  ⟨21,LC565J21.packed⟩,
  ⟨22,LC565J22.packed⟩,
  ⟨23,LC565J23.packed⟩,
  ⟨24,LC565J24.packed⟩,
  ⟨25,LC565J25.packed⟩,
  ⟨26,LC565J26.packed⟩,
  ⟨27,LC565J27.packed⟩,
  ⟨28,LC565J28.packed⟩,
  ⟨29,LC565J29.packed⟩,
  ⟨30,LC565J30.packed⟩,
  ⟨31,LC565J31.packed⟩,
  ⟨32,LC565J32.packed⟩,
  ⟨33,LC565J33.packed⟩,
  ⟨34,LC565J34.packed⟩,
  ⟨35,LC565J35.packed⟩,
  ⟨36,LC565J36.packed⟩,
  ⟨37,LC565J37.packed⟩,
  ⟨38,LC565J38.packed⟩,
  ⟨39,LC565J39.packed⟩]
theorem exactly : (paid.map Paid.idx).toFinset=Icc 16 39 := by decide +kernel
theorem oscillation (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : 16≤j) (high : j≤39) :
    OscillationJob r (job j) := by
  have h : j∈(paid.map Paid.idx).toFinset := exactly ▸ mem_Icc.mpr ⟨low,high⟩
  obtain ⟨a,_,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ea ▸ a.proof pe
#print axioms oscillation
end
end PrimeAlternative.LcmTables.All565
