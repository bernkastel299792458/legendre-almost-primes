import LegendreP2.Proofs.G28.Priority468Data0
import LegendreP2.Proofs.G28.Priority468Data1
import LegendreP2.Proofs.G28.Priority468Data2
import LegendreP2.Proofs.G28.Priority468Data3
import LegendreP2.Proofs.G28.Priority468Data4

/-! U2t. Full Abel and endpoint check of the fixed plan starting at 468. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def plan468 : OuterPlan :=
  ⟨[job468_0, job468_1, job468_2, job468_3, job468_4, job468_5,
    job468_6, job468_7, job468_8, job468_9, job468_10, job468_11,
    job468_12, job468_13, job468_14, job468_15, job468_16, job468_17,
    job468_18, job468_19, job468_20, job468_21, job468_22, job468_23,
    job468_24, job468_25, job468_26, job468_27, job468_28, job468_29,
    job468_30, job468_31, job468_32, job468_33, job468_34, job468_35,
    job468_36, job468_37, job468_38, job468_39, job468_40, job468_41,
    job468_42, job468_43, job468_44, job468_45, job468_46, job468_47,
    job468_48, job468_49, job468_50, job468_51, job468_52, job468_53,
    job468_54, job468_55, job468_56, job468_57, job468_58, job468_59,
    job468_60, job468_61, job468_62, job468_63, job468_64, job468_65,
    job468_66, job468_67, job468_68, job468_69, job468_70, job468_71,
    job468_72, job468_73, job468_74, job468_75, job468_76, job468_77,
    job468_78, job468_79, job468_80, job468_81, job468_82, job468_83,
    job468_84, job468_85, job468_86, job468_87, job468_88, job468_89,
    job468_90, job468_91, job468_92, job468_93, job468_94, job468_95,
    job468_96, job468_97, job468_98, job468_99, job468_100, job468_101,
    job468_102, job468_103, job468_104, job468_105, job468_106, job468_107,
    job468_108, job468_109, job468_110, job468_111, job468_112, job468_113,
    job468_114, job468_115, job468_116, job468_117, job468_118, job468_119,
    job468_120, job468_121, job468_122, job468_123, job468_124, job468_125,
    job468_126, job468_127, job468_128, job468_129, job468_130, job468_131,
    job468_132, job468_133, job468_134, job468_135, job468_136, job468_137,
    job468_138, job468_139, job468_140, job468_141, job468_142, job468_143,
    job468_144, job468_145, job468_146, job468_147, job468_148, job468_149,
    job468_150, job468_151, job468_152, job468_153, job468_154, job468_155,
    job468_156, job468_157, job468_158, job468_159, job468_160, job468_161,
    job468_162, job468_163, job468_164, job468_165, job468_166, job468_167,
    job468_168, job468_169, job468_170, job468_171, job468_172, job468_173,
    job468_174, job468_175, job468_176, job468_177, job468_178, job468_179,
    job468_180, job468_181, job468_182, job468_183, job468_184, job468_185,
    job468_186, job468_187, job468_188, job468_189, job468_190, job468_191,
    job468_192, job468_193, job468_194, job468_195, job468_196, job468_197,
    job468_198, job468_199, job468_200, job468_201, job468_202, job468_203,
    job468_204, job468_205, job468_206, job468_207, job468_208, job468_209,
    job468_210, job468_211, job468_212, job468_213, job468_214, job468_215,
    job468_216, job468_217, job468_218, job468_219, job468_220, job468_221,
    job468_222, job468_223, job468_224, job468_225, job468_226, job468_227,
    job468_228, job468_229, job468_230, job468_231, job468_232, job468_233,
    job468_234, job468_235, job468_236, job468_237, job468_238, job468_239,
    job468_240, job468_241, job468_242, job468_243, job468_244, job468_245,
    job468_246, job468_247, job468_248, job468_249, job468_250, job468_251,
    job468_252, job468_253, job468_254, job468_255, job468_256, job468_257], (4398176303/250000000000000000), 7⟩

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem plan468_check : plan468.check (rowAt row468) = true := by
  decide +kernel

end LegendreP2.Proofs.G28
