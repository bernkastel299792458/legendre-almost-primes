import PrimeAlternative.LcmPhysical
import PrimeAlternative.LcmTables.LC625J11Data
import PrimeAlternative.LcmTables.LC625J12Data
import PrimeAlternative.LcmTables.LC625J13Data
import PrimeAlternative.LcmTables.LC625J14Data
import PrimeAlternative.LcmTables.LC625J15Data
import PrimeAlternative.LcmTables.LC625J16Data
import PrimeAlternative.LcmTables.LC625J17Data
import PrimeAlternative.LcmTables.LC625J18Data
import PrimeAlternative.LcmTables.LC625J19Data
import PrimeAlternative.LcmTables.LC625J20Data
import PrimeAlternative.LcmTables.LC625J21Data
import PrimeAlternative.LcmTables.LC625J22Data
import PrimeAlternative.LcmTables.LC625J23Data
import PrimeAlternative.LcmTables.LC625J24Data
import PrimeAlternative.LcmTables.LC625J25Data
import PrimeAlternative.LcmTables.LC625J26Data
import PrimeAlternative.LcmTables.LC625J27Data
import PrimeAlternative.LcmTables.LC625J28Data
import PrimeAlternative.LcmTables.LC625J29Data
import PrimeAlternative.LcmTables.LC625J30Data
import PrimeAlternative.LcmTables.LC625J31Data
import PrimeAlternative.LcmTables.LC625J32Data

set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
namespace PrimeAlternative.LcmTables.LC625J11
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 11) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (9345/128:ℚ) (1663249/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J11

namespace PrimeAlternative.LcmTables.LC625J12
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 12) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (18957/256:ℚ) (8256891/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J12

namespace PrimeAlternative.LcmTables.LC625J13
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 13) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (2403/32:ℚ) (819879/10000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J13

namespace PrimeAlternative.LcmTables.LC625J14
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 14) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (19491/256:ℚ) (8141899/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J14

namespace PrimeAlternative.LcmTables.LC625J15
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 15) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (9879/128:ℚ) (323447/4000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J15

namespace PrimeAlternative.LcmTables.LC625J16
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 16) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (20025/256:ℚ) (8031581/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J16

namespace PrimeAlternative.LcmTables.LC625J17
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 17) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (5073/64:ℚ) (3989039/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J17

namespace PrimeAlternative.LcmTables.LC625J18
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 18) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (20559/256:ℚ) (7925631/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J18

namespace PrimeAlternative.LcmTables.LC625J19
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 19) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (10413/128:ℚ) (1968551/25000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J19

namespace PrimeAlternative.LcmTables.LC625J20
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 20) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (21093/256:ℚ) (3911883/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J20

namespace PrimeAlternative.LcmTables.LC625J21
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 21) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (1335/16:ℚ) (1554857/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J21

namespace PrimeAlternative.LcmTables.LC625J22
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 22) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (21627/256:ℚ) (1931433/25000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J22

namespace PrimeAlternative.LcmTables.LC625J23
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 23) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (10947/128:ℚ) (7678077/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J23

namespace PrimeAlternative.LcmTables.LC625J24
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 24) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (22161/256:ℚ) (7631293/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J24

namespace PrimeAlternative.LcmTables.LC625J25
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 25) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (5607/64:ℚ) (3792677/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J25

namespace PrimeAlternative.LcmTables.LC625J26
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 26) := by
  have mem : v∈K1Next.Wide.ResDC625_0.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_0.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (22695/256:ℚ) (1508047/20000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J26

namespace PrimeAlternative.LcmTables.LC625J27
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 27) := by
  have mem : v∈K1Next.Wide.ResDC625_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (11481/128:ℚ) (936989/12500000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J27

namespace PrimeAlternative.LcmTables.LC625J28
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 28) := by
  have mem : v∈K1Next.Wide.ResDC625_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (23229/256:ℚ) (3726181/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J28

namespace PrimeAlternative.LcmTables.LC625J29
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 29) := by
  have mem : v∈K1Next.Wide.ResDC625_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (2937/32:ℚ) (3704781/50000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J29

namespace PrimeAlternative.LcmTables.LC625J30
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 30) := by
  have mem : v∈K1Next.Wide.ResDC625_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (23763/256:ℚ) (7367491/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J30

namespace PrimeAlternative.LcmTables.LC625J31
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 31) := by
  have mem : v∈K1Next.Wide.ResDC625_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (12015/128:ℚ) (7326129/100000000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J31

namespace PrimeAlternative.LcmTables.LC625J32
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide
noncomputable section
private theorem packed (pe : LegendreInputs.PrimeEstimates) : OscillationJob r (job 32) := by
  have mem : v∈K1Next.Wide.ResDC625_16.rows := List.getElem_mem ..
  obtain ⟨model,old⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp K1Next.Wide.ResDC625_16.checked v mem)
  have dc : restrictedOK r (job v.idx).block v.rad v.cut fre cap=true := by exact old
  have ac := MovingLcm.nonzero prof pe r (by decide +kernel) K1Tail.degree625 (job v.idx).block v.rad v.cut fre cap (24297/256:ℚ) (455341/6250000:ℚ) checked
  exact restrictedOscFromAC pe r (by decide +kernel) K1Tail.degree625 (job v.idx) v.rad v.cut fre cap (of_decide_eq_true model).1 dc .lcm ac

end
end PrimeAlternative.LcmTables.LC625J32

namespace PrimeAlternative.LcmTables.All625
open LegendreP2.Skeleton Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := LC625J11.r
abbrev job := LC625J11.job
structure Paid where
  idx : ℕ
  proof : ∀ pe : LegendreInputs.PrimeEstimates, OscillationJob r (job idx)
def paid : List Paid := [
  ⟨11,LC625J11.packed⟩,
  ⟨12,LC625J12.packed⟩,
  ⟨13,LC625J13.packed⟩,
  ⟨14,LC625J14.packed⟩,
  ⟨15,LC625J15.packed⟩,
  ⟨16,LC625J16.packed⟩,
  ⟨17,LC625J17.packed⟩,
  ⟨18,LC625J18.packed⟩,
  ⟨19,LC625J19.packed⟩,
  ⟨20,LC625J20.packed⟩,
  ⟨21,LC625J21.packed⟩,
  ⟨22,LC625J22.packed⟩,
  ⟨23,LC625J23.packed⟩,
  ⟨24,LC625J24.packed⟩,
  ⟨25,LC625J25.packed⟩,
  ⟨26,LC625J26.packed⟩,
  ⟨27,LC625J27.packed⟩,
  ⟨28,LC625J28.packed⟩,
  ⟨29,LC625J29.packed⟩,
  ⟨30,LC625J30.packed⟩,
  ⟨31,LC625J31.packed⟩,
  ⟨32,LC625J32.packed⟩]
theorem exactly : (paid.map Paid.idx).toFinset=Icc 11 32 := by decide +kernel
theorem oscillation (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (low : 11≤j) (high : j≤32) :
    OscillationJob r (job j) := by
  have h : j∈(paid.map Paid.idx).toFinset := exactly ▸ mem_Icc.mpr ⟨low,high⟩
  obtain ⟨a,_,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ea ▸ a.proof pe
#print axioms oscillation
end
end PrimeAlternative.LcmTables.All625
