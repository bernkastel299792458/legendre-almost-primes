import RayTerminalPaid
namespace K1Next
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail.Ray
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
namespace OddRay

def s112_0 : AbelStep := {job950_112.block.steps[0]'(by decide +kernel) with height:=(63924771/50000000:ℚ)}
def s112_1 : AbelStep := {job950_112.block.steps[1]'(by decide +kernel) with height:=(31819157/25000000:ℚ)}
def s112_2 : AbelStep := {job950_112.block.steps[2]'(by decide +kernel) with height:=(6334729/5000000:ℚ)}
def s112_3 : AbelStep := {job950_112.block.steps[3]'(by decide +kernel) with height:=(63051569/50000000:ℚ)}
def s112_4 : AbelStep := {job950_112.block.steps[4]'(by decide +kernel) with height:=(25100419/20000000:ℚ)}
def s112_5 : AbelStep := {job950_112.block.steps[5]'(by decide +kernel) with height:=(31222809/25000000:ℚ)}
def s112_6 : AbelStep := {job950_112.block.steps[6]'(by decide +kernel) with height:=(1941723/1562500:ℚ)}
def s112_7 : AbelStep := {job950_112.block.steps[7]'(by decide +kernel) with height:=(61819489/50000000:ℚ)}
def s112_8 : AbelStep := {job950_112.block.steps[8]'(by decide +kernel) with height:=(61498557/50000000:ℚ)}
def s112_9 : AbelStep := {job950_112.block.steps[9]'(by decide +kernel) with height:=(24475967/20000000:ℚ)}
def s112_10 : AbelStep := {job950_112.block.steps[10]'(by decide +kernel) with height:=(122675491/100000000:ℚ)}
def s112_11 : AbelStep := {job950_112.block.steps[11]'(by decide +kernel) with height:=(30488823/25000000:ℚ)}
def s112_12 : AbelStep := {job950_112.block.steps[12]'(by decide +kernel) with height:=(12121831/10000000:ℚ)}
def s112_13 : AbelStep := {job950_112.block.steps[13]'(by decide +kernel) with height:=(3011609/2500000:ℚ)}
def s112_14 : AbelStep := {job950_112.block.steps[14]'(by decide +kernel) with height:=(120026993/100000000:ℚ)}
def b112 : BlockJob := ⟨{job950_112.block with method:=.absoluteSquare,steps:=[s112_0,s112_1,s112_2,s112_3,s112_4,s112_5,s112_6,s112_7,s112_8,s112_9,s112_10,s112_11,s112_12,s112_13,s112_14],oscillation:=0},.pointwise⟩
def s113_0 : AbelStep := {job950_113.block.steps[0]'(by decide +kernel) with height:=(119835291/100000000:ℚ)}
def s113_1 : AbelStep := {job950_113.block.steps[1]'(by decide +kernel) with height:=(59514071/50000000:ℚ)}
def s113_2 : AbelStep := {job950_113.block.steps[2]'(by decide +kernel) with height:=(14774957/12500000:ℚ)}
def s113_3 : AbelStep := {job950_113.block.steps[3]'(by decide +kernel) with height:=(23469977/20000000:ℚ)}
def s113_4 : AbelStep := {job950_113.block.steps[4]'(by decide +kernel) with height:=(1455987/1250000:ℚ)}
def s113_5 : AbelStep := {job950_113.block.steps[5]'(by decide +kernel) with height:=(115587093/100000000:ℚ)}
def s113_6 : AbelStep := {job950_113.block.steps[6]'(by decide +kernel) with height:=(114854151/100000000:ℚ)}
def s113_7 : AbelStep := {job950_113.block.steps[7]'(by decide +kernel) with height:=(28598949/25000000:ℚ)}
def s113_8 : AbelStep := {job950_113.block.steps[8]'(by decide +kernel) with height:=(113462253/100000000:ℚ)}
def s113_9 : AbelStep := {job950_113.block.steps[9]'(by decide +kernel) with height:=(112507703/100000000:ℚ)}
def s113_10 : AbelStep := {job950_113.block.steps[10]'(by decide +kernel) with height:=(27887153/25000000:ℚ)}
def s113_11 : AbelStep := {job950_113.block.steps[11]'(by decide +kernel) with height:=(110722019/100000000:ℚ)}
def s113_12 : AbelStep := {job950_113.block.steps[12]'(by decide +kernel) with height:=(110031727/100000000:ℚ)}
def s113_13 : AbelStep := {job950_113.block.steps[13]'(by decide +kernel) with height:=(3433639/3125000:ℚ)}
def s113_14 : AbelStep := {job950_113.block.steps[14]'(by decide +kernel) with height:=(55041683/50000000:ℚ)}
def b113 : BlockJob := ⟨{job950_113.block with method:=.absoluteSquare,steps:=[s113_0,s113_1,s113_2,s113_3,s113_4,s113_5,s113_6,s113_7,s113_8,s113_9,s113_10,s113_11,s113_12,s113_13,s113_14],oscillation:=0},.pointwise⟩
def s114_0 : AbelStep := {job950_114.block.steps[0]'(by decide +kernel) with height:=(109178071/100000000:ℚ)}
def s114_1 : AbelStep := {job950_114.block.steps[1]'(by decide +kernel) with height:=(107935037/100000000:ℚ)}
def s114_2 : AbelStep := {job950_114.block.steps[2]'(by decide +kernel) with height:=(106656787/100000000:ℚ)}
def s114_3 : AbelStep := {job950_114.block.steps[3]'(by decide +kernel) with height:=(26395069/25000000:ℚ)}
def s114_4 : AbelStep := {job950_114.block.steps[4]'(by decide +kernel) with height:=(52376751/50000000:ℚ)}
def s114_5 : AbelStep := {job950_114.block.steps[5]'(by decide +kernel) with height:=(51711943/50000000:ℚ)}
def s114_6 : AbelStep := {job950_114.block.steps[6]'(by decide +kernel) with height:=(25502531/25000000:ℚ)}
def s114_7 : AbelStep := {job950_114.block.steps[7]'(by decide +kernel) with height:=(50586987/50000000:ℚ)}
def s114_8 : AbelStep := {job950_114.block.steps[8]'(by decide +kernel) with height:=(99768289/100000000:ℚ)}
def s114_9 : AbelStep := {job950_114.block.steps[9]'(by decide +kernel) with height:=(24618373/25000000:ℚ)}
def s114_10 : AbelStep := {job950_114.block.steps[10]'(by decide +kernel) with height:=(97338157/100000000:ℚ)}
def s114_11 : AbelStep := {job950_114.block.steps[11]'(by decide +kernel) with height:=(4790247/5000000:ℚ)}
def s114_12 : AbelStep := {job950_114.block.steps[12]'(by decide +kernel) with height:=(94696657/100000000:ℚ)}
def s114_13 : AbelStep := {job950_114.block.steps[13]'(by decide +kernel) with height:=(46571627/50000000:ℚ)}
def s114_14 : AbelStep := {job950_114.block.steps[14]'(by decide +kernel) with height:=(91843761/100000000:ℚ)}
def b114 : BlockJob := ⟨{job950_114.block with method:=.absoluteSquare,steps:=[s114_0,s114_1,s114_2,s114_3,s114_4,s114_5,s114_6,s114_7,s114_8,s114_9,s114_10,s114_11,s114_12,s114_13,s114_14],oscillation:=0},.pointwise⟩
def s115_0 : AbelStep := {job950_115.block.steps[0]'(by decide +kernel) with height:=(90474639/100000000:ℚ)}
def s115_1 : AbelStep := {job950_115.block.steps[1]'(by decide +kernel) with height:=(17755891/20000000:ℚ)}
def s115_2 : AbelStep := {job950_115.block.steps[2]'(by decide +kernel) with height:=(2186729/2500000:ℚ)}
def s115_3 : AbelStep := {job950_115.block.steps[3]'(by decide +kernel) with height:=(86020733/100000000:ℚ)}
def s115_4 : AbelStep := {job950_115.block.steps[4]'(by decide +kernel) with height:=(526673/625000:ℚ)}
def s115_5 : AbelStep := {job950_115.block.steps[5]'(by decide +kernel) with height:=(20641503/25000000:ℚ)}
def s115_6 : AbelStep := {job950_115.block.steps[6]'(by decide +kernel) with height:=(20247869/25000000:ℚ)}
def s115_7 : AbelStep := {job950_115.block.steps[7]'(by decide +kernel) with height:=(3173859/4000000:ℚ)}
def s115_8 : AbelStep := {job950_115.block.steps[8]'(by decide +kernel) with height:=(77631003/100000000:ℚ)}
def s115_9 : AbelStep := {job950_115.block.steps[9]'(by decide +kernel) with height:=(75845051/100000000:ℚ)}
def s115_10 : AbelStep := {job950_115.block.steps[10]'(by decide +kernel) with height:=(36994307/50000000:ℚ)}
def s115_11 : AbelStep := {job950_115.block.steps[11]'(by decide +kernel) with height:=(9007711/12500000:ℚ)}
def s115_12 : AbelStep := {job950_115.block.steps[12]'(by decide +kernel) with height:=(70115919/100000000:ℚ)}
def s115_13 : AbelStep := {job950_115.block.steps[13]'(by decide +kernel) with height:=(6826747/10000000:ℚ)}
def s115_14 : AbelStep := {job950_115.block.steps[14]'(by decide +kernel) with height:=(33124609/50000000:ℚ)}
def b115 : BlockJob := ⟨{job950_115.block with method:=.absoluteSquare,steps:=[s115_0,s115_1,s115_2,s115_3,s115_4,s115_5,s115_6,s115_7,s115_8,s115_9,s115_10,s115_11,s115_12,s115_13,s115_14],oscillation:=0},.pointwise⟩
def s116_0 : AbelStep := {job950_116.block.steps[0]'(by decide +kernel) with height:=(64022677/100000000:ℚ)}
def s116_1 : AbelStep := {job950_116.block.steps[1]'(by decide +kernel) with height:=(62028011/100000000:ℚ)}
def s116_2 : AbelStep := {job950_116.block.steps[2]'(by decide +kernel) with height:=(59696577/100000000:ℚ)}
def s116_3 : AbelStep := {job950_116.block.steps[3]'(by decide +kernel) with height:=(28780921/50000000:ℚ)}
def s116_4 : AbelStep := {job950_116.block.steps[4]'(by decide +kernel) with height:=(6883603/12500000:ℚ)}
def s116_5 : AbelStep := {job950_116.block.steps[5]'(by decide +kernel) with height:=(13172341/25000000:ℚ)}
def s116_6 : AbelStep := {job950_116.block.steps[6]'(by decide +kernel) with height:=(50255019/100000000:ℚ)}
def s116_7 : AbelStep := {job950_116.block.steps[7]'(by decide +kernel) with height:=(47714923/100000000:ℚ)}
def s116_8 : AbelStep := {job950_116.block.steps[8]'(by decide +kernel) with height:=(45069061/100000000:ℚ)}
def s116_9 : AbelStep := {job950_116.block.steps[9]'(by decide +kernel) with height:=(42317423/100000000:ℚ)}
def s116_10 : AbelStep := {job950_116.block.steps[10]'(by decide +kernel) with height:=(7891999/20000000:ℚ)}
def s116_11 : AbelStep := {job950_116.block.steps[11]'(by decide +kernel) with height:=(1460729/4000000:ℚ)}
def s116_12 : AbelStep := {job950_116.block.steps[12]'(by decide +kernel) with height:=(16795227/50000000:ℚ)}
def s116_13 : AbelStep := {job950_116.block.steps[13]'(by decide +kernel) with height:=(7618641/25000000:ℚ)}
def s116_14 : AbelStep := {job950_116.block.steps[14]'(by decide +kernel) with height:=(852683/3125000:ℚ)}
def b116 : BlockJob := ⟨{job950_116.block with method:=.absoluteSquare,steps:=[s116_0,s116_1,s116_2,s116_3,s116_4,s116_5,s116_6,s116_7,s116_8,s116_9,s116_10,s116_11,s116_12,s116_13,s116_14],oscillation:=0},.pointwise⟩
def plan : OuterPlan := {terminalPlan with jobs:=((((terminalPlan.jobs.set 112 b112).set 113 b113).set 114 b114).set 115 b115).set 116 b116}
theorem checked : plan.check r = true := by decide +kernel
theorem saving : (2/10000:ℚ) ≤ terminalPlan.receipt.amount-plan.receipt.amount := by decide +kernel
theorem previous (j : ℕ) (h : j<112) : plan.jobs[j]?=terminalPlan.jobs[j]? := by
  simp [plan,List.getElem?_set,show 112≠j by omega, show 113≠j by omega, show 114≠j by omega, show 115≠j by omega, show 116≠j by omega]
#print axioms checked
#print axioms saving
end OddRay
end
end K1Next
