import RaySplit
import LegendreP2.Proofs.G25.DataRounding
import LegendreP2.Proofs.H28.WheelBase468
import LegendreP2.Proofs.H28.WheelPeriod210_00
import LegendreP2.Proofs.H28.WheelPeriod30030_01
import LegendreP2.Proofs.H28.WheelSquare210B74
import LegendreP2.Proofs.H28.WheelSquare210B84
import LegendreP2.Proofs.H28.WheelSquare210B95
import LegendreP2.Proofs.H28.WheelSquare30030B1664
import LegendreP2.Proofs.H28.WheelSquare30030B1872
namespace K1Tail.Ray
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 G25
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

theorem endFee0 : (r.tau:ℝ)/2*2000*Real.exp (-((47/20000:ℚ):ℝ)*2000) ≤ ((2428439/500000:ℚ):ℝ) := by
  change (↑(267/500:ℚ):ℝ)/2*2000*Real.exp (-((47/20000:ℚ):ℝ)*2000) ≤ ((2428439/500000:ℚ):ℝ)
  apply le_of_lt; norm_num; interval_cert 40 24
def terminal0 : AbelStep := ⟨(73/80:ℚ),(8761/9600:ℚ),(28463579/100000000:ℚ),knotTierError (r.lo*r.tau*(73/80:ℚ)),knotLogUpper (73/80:ℚ) (8761/9600:ℚ)⟩
def terminal1 : AbelStep := ⟨(8761/9600:ℚ),(4381/4800:ℚ),(1716709/6250000:ℚ),knotTierError (r.lo*r.tau*(8761/9600:ℚ)),knotLogUpper (8761/9600:ℚ) (4381/4800:ℚ)⟩
def terminal2 : AbelStep := ⟨(4381/4800:ℚ),(2921/3200:ℚ),(3307601/12500000:ℚ),knotTierError (r.lo*r.tau*(4381/4800:ℚ)),knotLogUpper (4381/4800:ℚ) (2921/3200:ℚ)⟩
theorem endFee1 : (r.tau:ℝ)/2*2000*Real.exp (-((23/10000:ℚ):ℝ)*2000) ≤ ((5367681/1000000:ℚ):ℝ) := by
  change (↑(267/500:ℚ):ℝ)/2*2000*Real.exp (-((23/10000:ℚ):ℝ)*2000) ≤ ((5367681/1000000:ℚ):ℝ)
  apply le_of_lt; norm_num; interval_cert 40 24
def terminal3 : AbelStep := ⟨(2921/3200:ℚ),(2191/2400:ℚ),(12721353/50000000:ℚ),knotTierError (r.lo*r.tau*(2921/3200:ℚ)),knotLogUpper (2921/3200:ℚ) (2191/2400:ℚ)⟩
def terminal4 : AbelStep := ⟨(2191/2400:ℚ),(1753/1920:ℚ),(488277/2000000:ℚ),knotTierError (r.lo*r.tau*(2191/2400:ℚ)),knotLogUpper (2191/2400:ℚ) (1753/1920:ℚ)⟩
def terminal5 : AbelStep := ⟨(1753/1920:ℚ),(1461/1600:ℚ),(11687137/50000000:ℚ),knotTierError (r.lo*r.tau*(1753/1920:ℚ)),knotLogUpper (1753/1920:ℚ) (1461/1600:ℚ)⟩
def terminal6 : AbelStep := ⟨(1461/1600:ℚ),(8767/9600:ℚ),(11161899/50000000:ℚ),knotTierError (r.lo*r.tau*(1461/1600:ℚ)),knotLogUpper (1461/1600:ℚ) (8767/9600:ℚ)⟩
def terminal7 : AbelStep := ⟨(8767/9600:ℚ),(137/150:ℚ),(21262241/100000000:ℚ),knotTierError (r.lo*r.tau*(8767/9600:ℚ)),knotLogUpper (8767/9600:ℚ) (137/150:ℚ)⟩
def terminal8 : AbelStep := ⟨(137/150:ℚ),(2923/3200:ℚ),(2523677/12500000:ℚ),knotTierError (r.lo*r.tau*(137/150:ℚ)),knotLogUpper (137/150:ℚ) (2923/3200:ℚ)⟩
def terminal9 : AbelStep := ⟨(2923/3200:ℚ),(877/960:ℚ),(4776283/25000000:ℚ),knotTierError (r.lo*r.tau*(2923/3200:ℚ)),knotLogUpper (2923/3200:ℚ) (877/960:ℚ)⟩
def terminal10 : AbelStep := ⟨(877/960:ℚ),(8771/9600:ℚ),(9004597/50000000:ℚ),knotTierError (r.lo*r.tau*(877/960:ℚ)),knotLogUpper (877/960:ℚ) (8771/9600:ℚ)⟩
def terminal11 : AbelStep := ⟨(8771/9600:ℚ),(731/800:ℚ),(4225351/25000000:ℚ),knotTierError (r.lo*r.tau*(8771/9600:ℚ)),knotLogUpper (8771/9600:ℚ) (731/800:ℚ)⟩
def terminal12 : AbelStep := ⟨(731/800:ℚ),(8773/9600:ℚ),(15781557/100000000:ℚ),knotTierError (r.lo*r.tau*(731/800:ℚ)),knotLogUpper (731/800:ℚ) (8773/9600:ℚ)⟩
theorem endFee2 : (r.tau:ℝ)/2*2000*Real.exp (-((9/4000:ℚ):ℝ)*2000) ≤ ((1186441/200000:ℚ):ℝ) := by
  change (↑(267/500:ℚ):ℝ)/2*2000*Real.exp (-((9/4000:ℚ):ℝ)*2000) ≤ ((1186441/200000:ℚ):ℝ)
  apply le_of_lt; norm_num; interval_cert 40 24
def terminal13 : AbelStep := ⟨(8773/9600:ℚ),(4387/4800:ℚ),(7324319/50000000:ℚ),knotTierError (r.lo*r.tau*(8773/9600:ℚ)),knotLogUpper (8773/9600:ℚ) (4387/4800:ℚ)⟩
def terminal14 : AbelStep := ⟨(4387/4800:ℚ),(117/128:ℚ),(3375837/25000000:ℚ),knotTierError (r.lo*r.tau*(4387/4800:ℚ)),knotLogUpper (4387/4800:ℚ) (117/128:ℚ)⟩
def terminal15 : AbelStep := ⟨(117/128:ℚ),(1097/1200:ℚ),(771593/6250000:ℚ),knotTierError (r.lo*r.tau*(117/128:ℚ)),knotLogUpper (117/128:ℚ) (1097/1200:ℚ)⟩
def terminal16 : AbelStep := ⟨(1097/1200:ℚ),(8777/9600:ℚ),(5587419/50000000:ℚ),knotTierError (r.lo*r.tau*(1097/1200:ℚ)),knotLogUpper (1097/1200:ℚ) (8777/9600:ℚ)⟩
def terminal17 : AbelStep := ⟨(8777/9600:ℚ),(1463/1600:ℚ),(9991173/100000000:ℚ),knotTierError (r.lo*r.tau*(8777/9600:ℚ)),knotLogUpper (8777/9600:ℚ) (1463/1600:ℚ)⟩
def terminal18 : AbelStep := ⟨(1463/1600:ℚ),(8779/9600:ℚ),(8794261/100000000:ℚ),knotTierError (r.lo*r.tau*(1463/1600:ℚ)),knotLogUpper (1463/1600:ℚ) (8779/9600:ℚ)⟩
def terminal19 : AbelStep := ⟨(8779/9600:ℚ),(439/480:ℚ),(1895967/25000000:ℚ),knotTierError (r.lo*r.tau*(8779/9600:ℚ)),knotLogUpper (8779/9600:ℚ) (439/480:ℚ)⟩
def terminal20 : AbelStep := ⟨(439/480:ℚ),(2927/3200:ℚ),(25439/400000:ℚ),knotTierError (r.lo*r.tau*(439/480:ℚ)),knotLogUpper (439/480:ℚ) (2927/3200:ℚ)⟩
def terminal21 : AbelStep := ⟨(2927/3200:ℚ),(4391/4800:ℚ),(5121661/100000000:ℚ),knotTierError (r.lo*r.tau*(2927/3200:ℚ)),knotLogUpper (2927/3200:ℚ) (4391/4800:ℚ)⟩
theorem endFee3 : (r.tau:ℝ)/2*2000*Real.exp (-((11/5000:ℚ):ℝ)*2000) ≤ ((65561/10000:ℚ):ℝ) := by
  change (↑(267/500:ℚ):ℝ)/2*2000*Real.exp (-((11/5000:ℚ):ℝ)*2000) ≤ ((65561/10000:ℚ):ℝ)
  apply le_of_lt; norm_num; interval_cert 40 24
def terminal22 : AbelStep := ⟨(4391/4800:ℚ),(8783/9600:ℚ),(1934607/50000000:ℚ),knotTierError (r.lo*r.tau*(4391/4800:ℚ)),knotLogUpper (4391/4800:ℚ) (8783/9600:ℚ)⟩
def terminal23 : AbelStep := ⟨(8783/9600:ℚ),(183/200:ℚ),(2602297/100000000:ℚ),knotTierError (r.lo*r.tau*(8783/9600:ℚ)),knotLogUpper (8783/9600:ℚ) (183/200:ℚ)⟩
def terminal24 : AbelStep := ⟨(183/200:ℚ),(2931745000000000000000001/3204000000000000000000000:ℚ),(657569/50000000:ℚ),knotTierError (r.lo*r.tau*(183/200:ℚ)),knotLogUpper (183/200:ℚ) (2931745000000000000000001/3204000000000000000000000:ℚ)⟩
def terminal25 : AbelStep := ⟨(2931745000000000000000001/3204000000000000000000000:ℚ),(1465915000000000000000001/1602000000000000000000000:ℚ),(493899/50000000:ℚ),knotTierError (r.lo*r.tau*(2931745000000000000000001/3204000000000000000000000:ℚ)),knotLogUpper (2931745000000000000000001/3204000000000000000000000:ℚ) (1465915000000000000000001/1602000000000000000000000:ℚ)⟩
def terminal26 : AbelStep := ⟨(1465915000000000000000001/1602000000000000000000000:ℚ),(977305000000000000000001/1068000000000000000000000:ℚ),(659497/100000000:ℚ),knotTierError (r.lo*r.tau*(1465915000000000000000001/1602000000000000000000000:ℚ)),knotLogUpper (1465915000000000000000001/1602000000000000000000000:ℚ) (977305000000000000000001/1068000000000000000000000:ℚ)⟩
def terminal27 : AbelStep := ⟨(977305000000000000000001/1068000000000000000000000:ℚ),(733000000000000000000001/801000000000000000000000:ℚ),(330233/100000000:ℚ),knotTierError (r.lo*r.tau*(977305000000000000000001/1068000000000000000000000:ℚ)),knotLogUpper (977305000000000000000001/1068000000000000000000000:ℚ) (733000000000000000000001/801000000000000000000000:ℚ)⟩
def terminalJob : BlockJob := {job950_117 with block := {job950_117.block with steps := [terminal0, terminal1, terminal2, terminal3, terminal4, terminal5, terminal6, terminal7, terminal8, terminal9, terminal10, terminal11, terminal12, terminal13, terminal14, terminal15, terminal16, terminal17, terminal18, terminal19, terminal20, terminal21, terminal22, terminal23, terminal24, terminal25, terminal26, terminal27]}}
def terminalPlan : OuterPlan := {plan950 with jobs := plan950.jobs.set 117 terminalJob}
theorem terminal_check : terminalPlan.check r = true := by decide +kernel
theorem saved : (1/100000:ℚ) ≤ plan950.receipt.amount-terminalPlan.receipt.amount := by decide +kernel
theorem same_models : terminalPlan.jobs.map BlockJob.model = plan950.jobs.map BlockJob.model := rfl
theorem same_intervals : terminalPlan.jobs.map (fun j=>(j.block.lo,j.block.hi)) = plan950.jobs.map (fun j=>(j.block.lo,j.block.hi)) := rfl
theorem original_other (j : ℕ) (h : j≠117) : terminalPlan.jobs[j]? = plan950.jobs[j]? := List.getElem?_set_ne (Ne.symm h)
#print axioms terminal_check
#print axioms saved
end
end K1Tail.Ray
