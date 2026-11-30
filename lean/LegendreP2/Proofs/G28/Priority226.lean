import LegendreP2.Proofs.G28.Priority226Data0
import LegendreP2.Proofs.G28.Priority226Data1
import LegendreP2.Proofs.G28.Priority226Data2
import LegendreP2.Proofs.G28.Priority226Data3
import LegendreP2.Proofs.G28.Priority226Data4

/-! U2t. Full Abel and endpoint check of the fixed plan starting at 226. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def plan226 : OuterPlan :=
  ⟨[job226_0, job226_1, job226_2, job226_3, job226_4, job226_5,
    job226_6, job226_7, job226_8, job226_9, job226_10, job226_11,
    job226_12, job226_13, job226_14, job226_15, job226_16, job226_17,
    job226_18, job226_19, job226_20, job226_21, job226_22, job226_23,
    job226_24, job226_25, job226_26, job226_27, job226_28, job226_29,
    job226_30, job226_31, job226_32, job226_33, job226_34, job226_35,
    job226_36, job226_37, job226_38, job226_39, job226_40, job226_41,
    job226_42, job226_43, job226_44, job226_45, job226_46, job226_47,
    job226_48, job226_49, job226_50, job226_51, job226_52, job226_53,
    job226_54, job226_55, job226_56, job226_57, job226_58, job226_59,
    job226_60, job226_61, job226_62, job226_63, job226_64, job226_65,
    job226_66, job226_67, job226_68, job226_69, job226_70, job226_71,
    job226_72, job226_73, job226_74, job226_75, job226_76, job226_77,
    job226_78, job226_79, job226_80, job226_81, job226_82, job226_83,
    job226_84, job226_85, job226_86, job226_87, job226_88, job226_89,
    job226_90, job226_91, job226_92, job226_93, job226_94, job226_95,
    job226_96, job226_97, job226_98, job226_99, job226_100, job226_101,
    job226_102, job226_103, job226_104, job226_105, job226_106, job226_107,
    job226_108], (37880229709/250000000000000000), 7⟩

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem plan226_check : plan226.check (rowAt row226) = true := by
  decide +kernel

end LegendreP2.Proofs.G28
