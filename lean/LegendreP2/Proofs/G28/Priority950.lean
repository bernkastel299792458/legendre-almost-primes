import LegendreP2.Proofs.G28.Priority950Data0
import LegendreP2.Proofs.G28.Priority950Data1
import LegendreP2.Proofs.G28.Priority950Data2
import LegendreP2.Proofs.G28.Priority950Data3

/-! U2t. Full Abel and endpoint check of the fixed plan starting at 950. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def plan950 : OuterPlan :=
  ⟨[job950_0, job950_1, job950_2, job950_3, job950_4, job950_5,
    job950_6, job950_7, job950_8, job950_9, job950_10, job950_11,
    job950_12, job950_13, job950_14, job950_15, job950_16, job950_17,
    job950_18, job950_19, job950_20, job950_21, job950_22, job950_23,
    job950_24, job950_25, job950_26, job950_27, job950_28, job950_29,
    job950_30, job950_31, job950_32, job950_33, job950_34, job950_35,
    job950_36, job950_37, job950_38, job950_39, job950_40, job950_41,
    job950_42, job950_43, job950_44, job950_45, job950_46, job950_47,
    job950_48, job950_49, job950_50, job950_51, job950_52, job950_53,
    job950_54, job950_55, job950_56, job950_57, job950_58, job950_59,
    job950_60, job950_61, job950_62, job950_63, job950_64, job950_65,
    job950_66, job950_67, job950_68, job950_69, job950_70, job950_71,
    job950_72, job950_73, job950_74, job950_75, job950_76, job950_77,
    job950_78, job950_79, job950_80, job950_81, job950_82, job950_83,
    job950_84, job950_85, job950_86, job950_87, job950_88, job950_89,
    job950_90, job950_91, job950_92, job950_93, job950_94, job950_95,
    job950_96, job950_97, job950_98, job950_99, job950_100, job950_101,
    job950_102, job950_103, job950_104, job950_105, job950_106, job950_107,
    job950_108, job950_109, job950_110, job950_111, job950_112, job950_113,
    job950_114, job950_115, job950_116, job950_117], (104949491/50000000000000000), 7⟩

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem plan950_check : plan950.check (rowAt row950) = true := by
  decide +kernel

end LegendreP2.Proofs.G28
