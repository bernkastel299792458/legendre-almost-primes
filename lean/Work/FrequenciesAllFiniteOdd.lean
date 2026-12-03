import LocalRegister
import PrimeAlternative.FrozenRay
import RHeadGroup565_0
import RHeadGroup565_8
import RGroup565_0
import FBlock565_130
import FBlock565_131
import FBlock565_132
import RGroup565_5
import RGroup565_10
import RGroup565_15
import RGroup565_20
import FBlock565_155
import FBlock565_156
import FBlock565_157
import FBlock565_158
import FBlock565_159
import FBlock565_160
import RHeadGroup625_0
import RHeadGroup625_8
import RGroup625_0
import RGroup625_5
import RGroup625_10
import RGroup625_15
namespace K1Next.Wide.FrequenciesAllFiniteOdd
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def row565 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160]
theorem osc565 (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (idx : plan565.jobs[j]?=some b) (done : j∈row565) : OscillationJob r565 b := by
  simp only [row565,List.mem_cons,List.not_mem_nil,or_false] at done
  rcases done with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : Tiles.RHead565_0.job=b := by change plan565.jobs[0]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_0.paid pe
  · have eq : Tiles.RHead565_1.job=b := by change plan565.jobs[1]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_1.paid pe
  · have eq : Tiles.RHead565_2.job=b := by change plan565.jobs[2]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_2.paid pe
  · have eq : Tiles.RHead565_3.job=b := by change plan565.jobs[3]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_3.paid pe
  · have eq : Tiles.RHead565_4.job=b := by change plan565.jobs[4]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_4.paid pe
  · have eq : Tiles.RHead565_5.job=b := by change plan565.jobs[5]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_5.paid pe
  · have eq : Tiles.RHead565_6.job=b := by change plan565.jobs[6]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_6.paid pe
  · have eq : Tiles.RHead565_7.job=b := by change plan565.jobs[7]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_7.paid pe
  · have eq : Tiles.RHead565_8.job=b := by change plan565.jobs[8]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_8.paid pe
  · have eq : Tiles.RHead565_9.job=b := by change plan565.jobs[9]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_9.paid pe
  · have eq : Tiles.RHead565_10.job=b := by change plan565.jobs[10]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_10.paid pe
  · have eq : Tiles.RHead565_11.job=b := by change plan565.jobs[11]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_11.paid pe
  · have eq : Tiles.RHead565_12.job=b := by change plan565.jobs[12]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_12.paid pe
  · have eq : Tiles.RHead565_13.job=b := by change plan565.jobs[13]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_13.paid pe
  · have eq : Tiles.RHead565_14.job=b := by change plan565.jobs[14]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_14.paid pe
  · have eq : Tiles.RHead565_15.job=b := by change plan565.jobs[15]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead565_15.paid pe
  · have eq : Tiles.RBlock565_129.job=b := by change plan565.jobs[129]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_129.paid pe
  · have eq : Tiles.FBlock565_130.job=b := by change plan565.jobs[130]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_130.paid pe
  · have eq : Tiles.FBlock565_131.job=b := by change plan565.jobs[131]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_131.paid pe
  · have eq : Tiles.FBlock565_132.job=b := by change plan565.jobs[132]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_132.paid pe
  · have eq : Tiles.RBlock565_133.job=b := by change plan565.jobs[133]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_133.paid pe
  · have eq : Tiles.RBlock565_134.job=b := by change plan565.jobs[134]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_134.paid pe
  · have eq : Tiles.RBlock565_135.job=b := by change plan565.jobs[135]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_135.paid pe
  · have eq : Tiles.RBlock565_136.job=b := by change plan565.jobs[136]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_136.paid pe
  · have eq : Tiles.RBlock565_137.job=b := by change plan565.jobs[137]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_137.paid pe
  · have eq : Tiles.RBlock565_138.job=b := by change plan565.jobs[138]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_138.paid pe
  · have eq : Tiles.RBlock565_139.job=b := by change plan565.jobs[139]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_139.paid pe
  · have eq : Tiles.RBlock565_140.job=b := by change plan565.jobs[140]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_140.paid pe
  · have eq : Tiles.RBlock565_141.job=b := by change plan565.jobs[141]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_141.paid pe
  · have eq : Tiles.RBlock565_142.job=b := by change plan565.jobs[142]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_142.paid pe
  · have eq : Tiles.RBlock565_143.job=b := by change plan565.jobs[143]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_143.paid pe
  · have eq : Tiles.RBlock565_144.job=b := by change plan565.jobs[144]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_144.paid pe
  · have eq : Tiles.RBlock565_145.job=b := by change plan565.jobs[145]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_145.paid pe
  · have eq : Tiles.RBlock565_146.job=b := by change plan565.jobs[146]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_146.paid pe
  · have eq : Tiles.RBlock565_147.job=b := by change plan565.jobs[147]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_147.paid pe
  · have eq : Tiles.RBlock565_148.job=b := by change plan565.jobs[148]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_148.paid pe
  · have eq : Tiles.RBlock565_149.job=b := by change plan565.jobs[149]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_149.paid pe
  · have eq : Tiles.RBlock565_150.job=b := by change plan565.jobs[150]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_150.paid pe
  · have eq : Tiles.RBlock565_151.job=b := by change plan565.jobs[151]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_151.paid pe
  · have eq : Tiles.RBlock565_152.job=b := by change plan565.jobs[152]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_152.paid pe
  · have eq : Tiles.RBlock565_153.job=b := by change plan565.jobs[153]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_153.paid pe
  · have eq : Tiles.RBlock565_154.job=b := by change plan565.jobs[154]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock565_154.paid pe
  · have eq : Tiles.FBlock565_155.job=b := by change plan565.jobs[155]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_155.paid pe
  · have eq : Tiles.FBlock565_156.job=b := by change plan565.jobs[156]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_156.paid pe
  · have eq : Tiles.FBlock565_157.job=b := by change plan565.jobs[157]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_157.paid pe
  · have eq : Tiles.FBlock565_158.job=b := by change plan565.jobs[158]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_158.paid pe
  · have eq : Tiles.FBlock565_159.job=b := by change plan565.jobs[159]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_159.paid pe
  · have eq : Tiles.FBlock565_160.job=b := by change plan565.jobs[160]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.FBlock565_160.paid pe
def row625 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138]
theorem osc625 (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (b : BlockJob) (idx : plan625.jobs[j]?=some b) (done : j∈row625) : OscillationJob r625 b := by
  simp only [row625,List.mem_cons,List.not_mem_nil,or_false] at done
  rcases done with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : Tiles.RHead625_0.job=b := by change plan625.jobs[0]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_0.paid pe
  · have eq : Tiles.RHead625_1.job=b := by change plan625.jobs[1]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_1.paid pe
  · have eq : Tiles.RHead625_2.job=b := by change plan625.jobs[2]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_2.paid pe
  · have eq : Tiles.RHead625_3.job=b := by change plan625.jobs[3]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_3.paid pe
  · have eq : Tiles.RHead625_4.job=b := by change plan625.jobs[4]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_4.paid pe
  · have eq : Tiles.RHead625_5.job=b := by change plan625.jobs[5]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_5.paid pe
  · have eq : Tiles.RHead625_6.job=b := by change plan625.jobs[6]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_6.paid pe
  · have eq : Tiles.RHead625_7.job=b := by change plan625.jobs[7]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_7.paid pe
  · have eq : Tiles.RHead625_8.job=b := by change plan625.jobs[8]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_8.paid pe
  · have eq : Tiles.RHead625_9.job=b := by change plan625.jobs[9]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_9.paid pe
  · have eq : Tiles.RHead625_10.job=b := by change plan625.jobs[10]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RHead625_10.paid pe
  · have eq : Tiles.RBlock625_119.job=b := by change plan625.jobs[119]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_119.paid pe
  · have eq : Tiles.RBlock625_120.job=b := by change plan625.jobs[120]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_120.paid pe
  · have eq : Tiles.RBlock625_121.job=b := by change plan625.jobs[121]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_121.paid pe
  · have eq : Tiles.RBlock625_122.job=b := by change plan625.jobs[122]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_122.paid pe
  · have eq : Tiles.RBlock625_123.job=b := by change plan625.jobs[123]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_123.paid pe
  · have eq : Tiles.RBlock625_124.job=b := by change plan625.jobs[124]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_124.paid pe
  · have eq : Tiles.RBlock625_125.job=b := by change plan625.jobs[125]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_125.paid pe
  · have eq : Tiles.RBlock625_126.job=b := by change plan625.jobs[126]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_126.paid pe
  · have eq : Tiles.RBlock625_127.job=b := by change plan625.jobs[127]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_127.paid pe
  · have eq : Tiles.RBlock625_128.job=b := by change plan625.jobs[128]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_128.paid pe
  · have eq : Tiles.RBlock625_129.job=b := by change plan625.jobs[129]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_129.paid pe
  · have eq : Tiles.RBlock625_130.job=b := by change plan625.jobs[130]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_130.paid pe
  · have eq : Tiles.RBlock625_131.job=b := by change plan625.jobs[131]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_131.paid pe
  · have eq : Tiles.RBlock625_132.job=b := by change plan625.jobs[132]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_132.paid pe
  · have eq : Tiles.RBlock625_133.job=b := by change plan625.jobs[133]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_133.paid pe
  · have eq : Tiles.RBlock625_134.job=b := by change plan625.jobs[134]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_134.paid pe
  · have eq : Tiles.RBlock625_135.job=b := by change plan625.jobs[135]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_135.paid pe
  · have eq : Tiles.RBlock625_136.job=b := by change plan625.jobs[136]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_136.paid pe
  · have eq : Tiles.RBlock625_137.job=b := by change plan625.jobs[137]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_137.paid pe
  · have eq : Tiles.RBlock625_138.job=b := by change plan625.jobs[138]?.getD job565_0=b; rw [idx];rfl
    exact eq ▸ Tiles.RBlock625_138.paid pe
def rayIndices : List ℕ := (DC950_0.rows.filter (fun v=>decide (v.layout=.ge))).map (·.idx)
theorem rayCensus : rayIndices=[69,70,71,72,73,74,75,76] := by decide +kernel
def tickets : Local.Receipts where
  finite i j := if i=0 then j∈row565 else j∈row625
  ray j := j∈rayIndices
  finitePays pe i j b idx done := by
    fin_cases i
    · exact osc565 pe j b idx done
    · exact osc625 pe j b idx done
  rayPays pe j b idx done := by
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp done
    obtain ⟨mem,ly⟩ := List.mem_filter.mp hv
    subst j
    have job : DC950_0.job v.idx=b := by unfold DC950_0.job; rw [idx]; rfl
    exact job ▸ PrimeAlternative.K1Ray.paid_oscillation pe v mem (of_decide_eq_true ly)
abbrev Remaining := Local.Remaining tickets
theorem good (h : Remaining) (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (hl : 339≤logX n) : Good n := h.good pe n hn hl
#print axioms good
end
end K1Next.Wide.FrequenciesAllFiniteOdd
