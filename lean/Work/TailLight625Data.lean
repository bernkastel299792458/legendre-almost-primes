import TailWheel625
namespace K1Tail
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

noncomputable section
namespace Light625
def s169_7 : AbelStep := {job625_169.block.steps[7]'(by decide +kernel) with height:=(1554509337/1000000000:ℚ)}
def job169 : BlockJob := {job625_169 with block:={job625_169.block with steps:=[job625_169.block.steps[0]'(by decide +kernel), job625_169.block.steps[1]'(by decide +kernel), job625_169.block.steps[2]'(by decide +kernel), job625_169.block.steps[3]'(by decide +kernel), job625_169.block.steps[4]'(by decide +kernel), job625_169.block.steps[5]'(by decide +kernel), job625_169.block.steps[6]'(by decide +kernel), s169_7]}}
def s170_0 : AbelStep := {job625_170.block.steps[0]'(by decide +kernel) with height:=(1544042157/1000000000:ℚ)}
def s170_7 : AbelStep := {job625_170.block.steps[7]'(by decide +kernel) with height:=(28159459/20000000:ℚ)}
def job170 : BlockJob := {job625_170 with block:={job625_170.block with steps:=[s170_0, job625_170.block.steps[1]'(by decide +kernel), job625_170.block.steps[2]'(by decide +kernel), job625_170.block.steps[3]'(by decide +kernel), job625_170.block.steps[4]'(by decide +kernel), job625_170.block.steps[5]'(by decide +kernel), job625_170.block.steps[6]'(by decide +kernel), s170_7]}}
def s171_0 : AbelStep := {job625_171.block.steps[0]'(by decide +kernel) with height:=(173380021/125000000:ℚ)}
def s171_1 : AbelStep := {job625_171.block.steps[1]'(by decide +kernel) with height:=(68305391/50000000:ℚ)}
def s171_2 : AbelStep := {job625_171.block.steps[2]'(by decide +kernel) with height:=(1345175997/1000000000:ℚ)}
def s171_3 : AbelStep := {job625_171.block.steps[3]'(by decide +kernel) with height:=(1324244809/1000000000:ℚ)}
def s171_4 : AbelStep := {job625_171.block.steps[4]'(by decide +kernel) with height:=(1303314393/1000000000:ℚ)}
def s171_5 : AbelStep := {job625_171.block.steps[5]'(by decide +kernel) with height:=(1282384909/1000000000:ℚ)}
def s171_6 : AbelStep := {job625_171.block.steps[6]'(by decide +kernel) with height:=(315364139/250000000:ℚ)}
def s171_7 : AbelStep := {job625_171.block.steps[7]'(by decide +kernel) with height:=(77532821/62500000:ℚ)}
def job171 : BlockJob := {job625_171 with block:={job625_171.block with steps:=[s171_0, s171_1, s171_2, s171_3, s171_4, s171_5, s171_6, s171_7]}}
def s172_0 : AbelStep := {job625_172.block.steps[0]'(by decide +kernel) with height:=(1230061793/1000000000:ℚ)}
def s172_1 : AbelStep := {job625_172.block.steps[1]'(by decide +kernel) with height:=(1219604237/1000000000:ℚ)}
def s172_2 : AbelStep := {job625_172.block.steps[2]'(by decide +kernel) with height:=(149835113/125000000:ℚ)}
def s172_3 : AbelStep := {job625_172.block.steps[3]'(by decide +kernel) with height:=(1177759989/1000000000:ℚ)}
def s172_4 : AbelStep := {job625_172.block.steps[4]'(by decide +kernel) with height:=(1156841993/1000000000:ℚ)}
def s172_5 : AbelStep := {job625_172.block.steps[5]'(by decide +kernel) with height:=(283981881/250000000:ℚ)}
def s172_6 : AbelStep := {job625_172.block.steps[6]'(by decide +kernel) with height:=(1115017311/1000000000:ℚ)}
def s172_7 : AbelStep := {job625_172.block.steps[7]'(by decide +kernel) with height:=(547056117/500000000:ℚ)}
def job172 : BlockJob := {job625_172 with block:={job625_172.block with steps:=[s172_0, s172_1, s172_2, s172_3, s172_4, s172_5, s172_6, s172_7]}}
def s173_0 : AbelStep := {job625_173.block.steps[0]'(by decide +kernel) with height:=(1073213347/1000000000:ℚ)}
def s173_1 : AbelStep := {job625_173.block.steps[1]'(by decide +kernel) with height:=(526160961/500000000:ℚ)}
def s173_2 : AbelStep := {job625_173.block.steps[2]'(by decide +kernel) with height:=(257859871/250000000:ℚ)}
def s173_3 : AbelStep := {job625_173.block.steps[3]'(by decide +kernel) with height:=(505283931/500000000:ℚ)}
def s173_4 : AbelStep := {job625_173.block.steps[4]'(by decide +kernel) with height:=(989709253/1000000000:ℚ)}
def s173_5 : AbelStep := {job625_173.block.steps[5]'(by decide +kernel) with height:=(193773257/200000000:ℚ)}
def s173_6 : AbelStep := {job625_173.block.steps[6]'(by decide +kernel) with height:=(237010527/250000000:ℚ)}
def s173_7 : AbelStep := {job625_173.block.steps[7]'(by decide +kernel) with height:=(927162907/1000000000:ℚ)}
def job173 : BlockJob := {job625_173 with block:={job625_173.block with steps:=[s173_0, s173_1, s173_2, s173_3, s173_4, s173_5, s173_6, s173_7]}}
def s174_0 : AbelStep := {job625_174.block.steps[0]'(by decide +kernel) with height:=(458382151/500000000:ℚ)}
def s174_1 : AbelStep := {job625_174.block.steps[1]'(by decide +kernel) with height:=(456504811/500000000:ℚ)}
def s174_2 : AbelStep := {job625_174.block.steps[2]'(by decide +kernel) with height:=(903004329/1000000000:ℚ)}
def s174_3 : AbelStep := {job625_174.block.steps[3]'(by decide +kernel) with height:=(35699109/40000000:ℚ)}
def s174_4 : AbelStep := {job625_174.block.steps[4]'(by decide +kernel) with height:=(881429421/1000000000:ℚ)}
def s174_5 : AbelStep := {job625_174.block.steps[5]'(by decide +kernel) with height:=(34794363/40000000:ℚ)}
def s174_6 : AbelStep := {job625_174.block.steps[6]'(by decide +kernel) with height:=(857766389/1000000000:ℚ)}
def s174_7 : AbelStep := {job625_174.block.steps[7]'(by decide +kernel) with height:=(845151103/1000000000:ℚ)}
def job174 : BlockJob := {job625_174 with block:={job625_174.block with steps:=[s174_0, s174_1, s174_2, s174_3, s174_4, s174_5, s174_6, s174_7]}}
def s175_0 : AbelStep := {job625_175.block.steps[0]'(by decide +kernel) with height:=(208003247/250000000:ℚ)}
def s175_1 : AbelStep := {job625_175.block.steps[1]'(by decide +kernel) with height:=(818351849/1000000000:ℚ)}
def s175_2 : AbelStep := {job625_175.block.steps[2]'(by decide +kernel) with height:=(100520939/125000000:ℚ)}
def s175_3 : AbelStep := {job625_175.block.steps[3]'(by decide +kernel) with height:=(789459831/1000000000:ℚ)}
def s175_4 : AbelStep := {job625_175.block.steps[4]'(by decide +kernel) with height:=(774228677/1000000000:ℚ)}
def s175_5 : AbelStep := {job625_175.block.steps[5]'(by decide +kernel) with height:=(758473939/1000000000:ℚ)}
def s175_6 : AbelStep := {job625_175.block.steps[6]'(by decide +kernel) with height:=(742195521/1000000000:ℚ)}
def s175_7 : AbelStep := {job625_175.block.steps[7]'(by decide +kernel) with height:=(181328281/250000000:ℚ)}
def job175 : BlockJob := {job625_175 with block:={job625_175.block with steps:=[s175_0, s175_1, s175_2, s175_3, s175_4, s175_5, s175_6, s175_7]}}
def s176_0 : AbelStep := {job625_176.block.steps[0]'(by decide +kernel) with height:=(713584697/1000000000:ℚ)}
def s176_1 : AbelStep := {job625_176.block.steps[1]'(by decide +kernel) with height:=(714995249/1000000000:ℚ)}
def s176_2 : AbelStep := {job625_176.block.steps[2]'(by decide +kernel) with height:=(697266087/1000000000:ℚ)}
def s176_3 : AbelStep := {job625_176.block.steps[3]'(by decide +kernel) with height:=(678629827/1000000000:ℚ)}
def s176_4 : AbelStep := {job625_176.block.steps[4]'(by decide +kernel) with height:=(659872479/1000000000:ℚ)}
def s176_5 : AbelStep := {job625_176.block.steps[5]'(by decide +kernel) with height:=(64605911/100000000:ℚ)}
def s176_6 : AbelStep := {job625_176.block.steps[6]'(by decide +kernel) with height:=(625586777/1000000000:ℚ)}
def s176_7 : AbelStep := {job625_176.block.steps[7]'(by decide +kernel) with height:=(303836539/500000000:ℚ)}
def job176 : BlockJob := {job625_176 with block:={job625_176.block with steps:=[s176_0, s176_1, s176_2, s176_3, s176_4, s176_5, s176_6, s176_7]}}
def s177_0 : AbelStep := {job625_177.block.steps[0]'(by decide +kernel) with height:=(588564709/1000000000:ℚ)}
def s177_1 : AbelStep := {job625_177.block.steps[1]'(by decide +kernel) with height:=(567601799/1000000000:ℚ)}
def s177_2 : AbelStep := {job625_177.block.steps[2]'(by decide +kernel) with height:=(548399119/1000000000:ℚ)}
def s177_3 : AbelStep := {job625_177.block.steps[3]'(by decide +kernel) with height:=(66022923/125000000:ℚ)}
def s177_4 : AbelStep := {job625_177.block.steps[4]'(by decide +kernel) with height:=(101017333/200000000:ℚ)}
def s177_5 : AbelStep := {job625_177.block.steps[5]'(by decide +kernel) with height:=(484352777/1000000000:ℚ)}
def s177_6 : AbelStep := {job625_177.block.steps[6]'(by decide +kernel) with height:=(46179599/100000000:ℚ)}
def s177_7 : AbelStep := {job625_177.block.steps[7]'(by decide +kernel) with height:=(3467067/8000000:ℚ)}
def job177 : BlockJob := {job625_177 with block:={job625_177.block with steps:=[s177_0, s177_1, s177_2, s177_3, s177_4, s177_5, s177_6, s177_7]}}
def s178_0 : AbelStep := {job625_178.block.steps[0]'(by decide +kernel) with height:=(42075881/100000000:ℚ)}
def s178_1 : AbelStep := {job625_178.block.steps[1]'(by decide +kernel) with height:=(25777241/62500000:ℚ)}
def s178_2 : AbelStep := {job625_178.block.steps[2]'(by decide +kernel) with height:=(383389399/1000000000:ℚ)}
def s178_3 : AbelStep := {job625_178.block.steps[3]'(by decide +kernel) with height:=(352224731/1000000000:ℚ)}
def s178_4 : AbelStep := {job625_178.block.steps[4]'(by decide +kernel) with height:=(321064341/1000000000:ℚ)}
def s178_5 : AbelStep := {job625_178.block.steps[5]'(by decide +kernel) with height:=(289906139/1000000000:ℚ)}
def s178_6 : AbelStep := {job625_178.block.steps[6]'(by decide +kernel) with height:=(129373411/500000000:ℚ)}
def s178_7 : AbelStep := {job625_178.block.steps[7]'(by decide +kernel) with height:=(113790711/500000000:ℚ)}
def job178 : BlockJob := {job625_178 with block:={job625_178.block with steps:=[s178_0, s178_1, s178_2, s178_3, s178_4, s178_5, s178_6, s178_7]}}
def s179_0 : AbelStep := {job625_179.block.steps[0]'(by decide +kernel) with height:=(19640271/100000000:ℚ)}
def s179_1 : AbelStep := {job625_179.block.steps[1]'(by decide +kernel) with height:=(165200401/1000000000:ℚ)}
def s179_2 : AbelStep := {job625_179.block.steps[2]'(by decide +kernel) with height:=(13396013/100000000:ℚ)}
def s179_3 : AbelStep := {job625_179.block.steps[3]'(by decide +kernel) with height:=(102662101/1000000000:ℚ)}
def s179_4 : AbelStep := {job625_179.block.steps[4]'(by decide +kernel) with height:=(71279331/1000000000:ℚ)}
def s179_5 : AbelStep := {job625_179.block.steps[5]'(by decide +kernel) with height:=(39775369/1000000000:ℚ)}
def s179_6 : AbelStep := {job625_179.block.steps[6]'(by decide +kernel) with height:=(4040141/500000000:ℚ)}
def job179 : BlockJob := {job625_179 with block:={job625_179.block with steps:=[s179_0, s179_1, s179_2, s179_3, s179_4, s179_5, s179_6]}}
def plan : OuterPlan := {plan625 with jobs:=[job625_0, job625_1, job625_2, job625_3, job625_4, job625_5, job625_6, job625_7, job625_8, job625_9, job625_10, job625_11, job625_12, job625_13, job625_14, job625_15, job625_16, job625_17, job625_18, job625_19, job625_20, job625_21, job625_22, job625_23, job625_24, job625_25, job625_26, job625_27, job625_28, job625_29, job625_30, job625_31, job625_32, job625_33, job625_34, job625_35, job625_36, job625_37, job625_38, job625_39, job625_40, job625_41, job625_42, job625_43, job625_44, job625_45, job625_46, job625_47, job625_48, job625_49, job625_50, job625_51, job625_52, job625_53, job625_54, job625_55, job625_56, job625_57, job625_58, job625_59, job625_60, job625_61, job625_62, job625_63, job625_64, job625_65, job625_66, job625_67, job625_68, job625_69, job625_70, job625_71, job625_72, job625_73, job625_74, job625_75, job625_76, job625_77, job625_78, job625_79, job625_80, job625_81, job625_82, job625_83, job625_84, job625_85, job625_86, job625_87, job625_88, job625_89, job625_90, job625_91, job625_92, job625_93, job625_94, job625_95, job625_96, job625_97, job625_98, job625_99, job625_100, job625_101, job625_102, job625_103, job625_104, job625_105, job625_106, job625_107, job625_108, job625_109, job625_110, job625_111, job625_112, job625_113, job625_114, job625_115, job625_116, job625_117, job625_118, job625_119, job625_120, job625_121, job625_122, job625_123, job625_124, job625_125, job625_126, job625_127, job625_128, job625_129, job625_130, job625_131, job625_132, job625_133, job625_134, job625_135, job625_136, job625_137, job625_138, job625_139, job625_140, job625_141, job625_142, job625_143, job625_144, job625_145, job625_146, job625_147, job625_148, job625_149, job625_150, job625_151, job625_152, job625_153, job625_154, job625_155, job625_156, job625_157, job625_158, job625_159, job625_160, job625_161, job625_162, job625_163, job625_164, job625_165, job625_166, job625_167, job625_168, job169, job170, job171, job172, job173, job174, job175, job176, job177, job178, job179]}
def slots : List ℕ := [171, 172, 173, 174, 175, 176, 177, 178, 179]
def prices : List (ℕ×ℕ) := [(169, 7), (170, 0), (170, 7), (171, 0), (171, 1), (171, 2), (171, 3), (171, 4), (171, 5), (171, 6), (171, 7), (172, 0), (172, 1), (172, 2), (172, 3), (172, 4), (172, 5), (172, 6), (172, 7), (173, 0), (173, 1), (173, 2), (173, 3), (173, 4), (173, 5), (173, 6), (173, 7), (174, 0), (174, 1), (174, 2), (174, 3), (174, 4), (174, 5), (174, 6), (174, 7), (175, 0), (175, 1), (175, 2), (175, 3), (175, 4), (175, 5), (175, 6), (175, 7), (176, 0), (176, 1), (176, 2), (176, 3), (176, 4), (176, 5), (176, 6), (176, 7), (177, 0), (177, 1), (177, 2), (177, 3), (177, 4), (177, 5), (177, 6), (177, 7), (178, 0), (178, 1), (178, 2), (178, 3), (178, 4), (178, 5), (178, 6), (178, 7), (179, 0), (179, 1), (179, 2), (179, 3), (179, 4), (179, 5), (179, 6)]
theorem checked : plan.check r625=true := by decide +kernel
theorem saving : (1/100000:ℚ) ≤ plan625.receipt.amount-plan.receipt.amount := by decide +kernel
theorem preserved_models : plan.jobs.map BlockJob.model=plan625.jobs.map BlockJob.model := rfl
theorem preserved_intervals : plan.jobs.map (fun j => (j.block.lo,j.block.hi))=plan625.jobs.map (fun j => (j.block.lo,j.block.hi)) := rfl
#print axioms checked
end Light625
end
end K1Tail
