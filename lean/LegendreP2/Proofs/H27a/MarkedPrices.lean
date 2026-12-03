import LegendreP2.Proofs.G27.PriceQueries

/-! S8 §3 and S7 §4. Reuse the G27 hybrid Rosser tables at every
1/256 lower-sieve query needed by the marked rows. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def markPrices : Array ℕ := #[
  9937715, 9862607, 9787980, 9713830, 9640155, 9566952, 9494218, 9421952, 9350149, 9278808, 9207926, 9137501,
  9067530, 8998010, 8925243, 8856618, 8788437, 8720697, 8653396, 8586532, 8520102, 8454104, 8388534, 8323392,
  8258674, 8194379, 8130503, 8067045, 8004002, 7941372, 7875663, 7813852, 7752447, 7691447, 7630848, 7570648,
  7510846, 7451439, 7392425, 7333802, 7275568, 7217720, 7160257, 7103176, 7046476, 6990154, 6930909, 6875337,
  6820138, 6765308, 6710847, 6656752, 6603021, 6549652, 6496644, 6443994, 6391700, 6339760, 6288174, 6236937,
  6186050, 6135510, 6082194, 6032342, 5982831, 5933660, 5884826, 5836329, 5788165, 5740334, 5692834, 5645662,
  5598818, 5552298, 5506103, 5460229, 5414676, 5369441, 5321568, 5276965, 5232675, 5188698, 5145030, 5101671,
  5058619, 5015872, 4973429, 4931288, 4889448, 4847906, 4806662, 4765714, 4725060, 4684698, 4641828, 4602048,
  4562555, 4523349, 4484429, 4445792, 4407437, 4369363, 4331569, 4294052, 4256811, 4219846, 4183154, 4146734,
  4110584, 4074704, 4036437, 4001091, 3966010, 3931194, 3896639, 3862346, 3828313, 3794537, 3761019, 3727757,
  3694749, 3661994, 3629491, 3597238, 3565235, 3533479, 3499450, 3468186, 3437167, 3406391, 3375856, 3345562,
  3315507, 3285690, 3256110, 3226766, 3197655, 3168778, 3140133, 3111719, 3083535, 3055579, 3025456, 2997953,
  2970676, 2943622, 2916792, 2890183, 2863794, 2837625, 2811674, 2785941, 2760423, 2735121, 2710032, 2685157,
  2660493, 2636040, 2609520, 2585485, 2561658, 2538038, 2514623, 2491412, 2468405, 2445600, 2422997, 2400594,
  2378390, 2356385, 2334578, 2312967, 2291551, 2270330, 2247129, 2226325, 2205714, 2185294, 2165064, 2145021,
  2125165, 2105492, 2086002, 2066692, 2047561, 2028608, 2009829, 1991225, 1972793, 1954531, 1934376, 1916451,
  1898691, 1881096, 1863663, 1846391, 1829279, 1812325, 1795527, 1778885, 1762396, 1746060, 1729874, 1713838,
  1697949, 1682207, 1664774, 1649321, 1634011, 1618842, 1603812, 1588921, 1574168, 1559550, 1545067, 1530718,
  1516500, 1502414, 1488457, 1474629, 1460929, 1447354, 1432267, 1418942, 1405738, 1392657, 1379696, 1366854,
  1354130, 1341523, 1329033, 1316657, 1304395, 1292246, 1280209, 1268282, 1256466, 1244758, 1231698, 1220204,
  1208816, 1197533, 1186354, 1175277, 1164303, 1153429, 1142655, 1131981, 1121405, 1110926, 1100543, 1090256,
  1080064, 1069965, 1058657, 1048743, 1038921, 1029189, 1019547, 1009993, 1000527, 991149, 981857, 972650,
  963528, 954490, 945535, 936663, 927873, 919163, 909371, 900822, 892351, 883958, 875642, 867403,
  859240, 851152, 843139, 835200, 827334, 819541, 811819, 804169, 796589, 789079, 780601, 773230,
  765926, 758690, 751521, 744417, 737380, 730408, 723500, 716656, 709875, 703157, 696501, 689906,
  683373, 676900, 669561, 663208, 656913, 650677, 644498, 638377, 632313, 626304, 620352, 614455,
  608612, 602824, 597089, 591408, 585779, 580203, 573852, 568379, 562957, 557585, 552263, 546991,
  541768, 536594, 531467, 526389, 521358, 516373, 511436, 506544, 501698, 496897, 491403, 486691,
  482024, 477400, 472819, 468282, 463786, 459333, 454921, 450551, 446222, 441933, 437684, 433476,
  429306, 425176, 420427, 416374, 412359, 408382, 404442, 400539, 396674, 392844, 389051, 385293,
  381571, 377884, 374231, 370613, 367029, 363479, 359376, 355892, 352442, 349025, 345639, 342286,
  338965, 335675, 332416, 329188, 325991, 322824, 319687, 316580, 313502, 310454, 306911, 303920,
  300958, 298025, 295119, 292241, 289390, 286566, 283770, 281000, 278257, 275540, 272849, 270183,
  267543, 264929, 261872, 259308, 256768, 254252, 251761, 249293, 246849, 244429, 242032, 239658,
  237307, 234978, 232672, 230389, 228127, 225887, 223253, 221057, 218881, 216727, 214593, 212480,
  210388, 208316, 206264, 204232, 202220, 200227, 198254, 196299, 194364, 192448, 190180, 188301]
def lookupMarkLoss (k : ℕ) : ℚ := (markPrices[k-850]! : ℚ)/100000000
private def markPriceOK (k : ℕ) : Bool :=
  decide (RosserPrice.price .lower ((k:ℚ)/256) ≤ lookupMarkLoss k)
private theorem m0 : ∀ j : Fin 8, markPriceOK (850+j.val) = true := by decide +kernel
private theorem m1 : ∀ j : Fin 8, markPriceOK (858+j.val) = true := by decide +kernel
private theorem m2 : ∀ j : Fin 8, markPriceOK (866+j.val) = true := by decide +kernel
private theorem m3 : ∀ j : Fin 8, markPriceOK (874+j.val) = true := by decide +kernel
private theorem m4 : ∀ j : Fin 8, markPriceOK (882+j.val) = true := by decide +kernel
private theorem m5 : ∀ j : Fin 8, markPriceOK (890+j.val) = true := by decide +kernel
private theorem m6 : ∀ j : Fin 8, markPriceOK (898+j.val) = true := by decide +kernel
private theorem m7 : ∀ j : Fin 8, markPriceOK (906+j.val) = true := by decide +kernel
private theorem m8 : ∀ j : Fin 8, markPriceOK (914+j.val) = true := by decide +kernel
private theorem m9 : ∀ j : Fin 8, markPriceOK (922+j.val) = true := by decide +kernel
private theorem m10 : ∀ j : Fin 8, markPriceOK (930+j.val) = true := by decide +kernel
private theorem m11 : ∀ j : Fin 8, markPriceOK (938+j.val) = true := by decide +kernel
private theorem m12 : ∀ j : Fin 8, markPriceOK (946+j.val) = true := by decide +kernel
private theorem m13 : ∀ j : Fin 8, markPriceOK (954+j.val) = true := by decide +kernel
private theorem m14 : ∀ j : Fin 8, markPriceOK (962+j.val) = true := by decide +kernel
private theorem m15 : ∀ j : Fin 8, markPriceOK (970+j.val) = true := by decide +kernel
private theorem m16 : ∀ j : Fin 8, markPriceOK (978+j.val) = true := by decide +kernel
private theorem m17 : ∀ j : Fin 8, markPriceOK (986+j.val) = true := by decide +kernel
private theorem m18 : ∀ j : Fin 8, markPriceOK (994+j.val) = true := by decide +kernel
private theorem m19 : ∀ j : Fin 8, markPriceOK (1002+j.val) = true := by decide +kernel
private theorem m20 : ∀ j : Fin 8, markPriceOK (1010+j.val) = true := by decide +kernel
private theorem m21 : ∀ j : Fin 8, markPriceOK (1018+j.val) = true := by decide +kernel
private theorem m22 : ∀ j : Fin 8, markPriceOK (1026+j.val) = true := by decide +kernel
private theorem m23 : ∀ j : Fin 8, markPriceOK (1034+j.val) = true := by decide +kernel
private theorem m24 : ∀ j : Fin 8, markPriceOK (1042+j.val) = true := by decide +kernel
private theorem m25 : ∀ j : Fin 8, markPriceOK (1050+j.val) = true := by decide +kernel
private theorem m26 : ∀ j : Fin 8, markPriceOK (1058+j.val) = true := by decide +kernel
private theorem m27 : ∀ j : Fin 8, markPriceOK (1066+j.val) = true := by decide +kernel
private theorem m28 : ∀ j : Fin 8, markPriceOK (1074+j.val) = true := by decide +kernel
private theorem m29 : ∀ j : Fin 8, markPriceOK (1082+j.val) = true := by decide +kernel
private theorem m30 : ∀ j : Fin 8, markPriceOK (1090+j.val) = true := by decide +kernel
private theorem m31 : ∀ j : Fin 8, markPriceOK (1098+j.val) = true := by decide +kernel
private theorem m32 : ∀ j : Fin 8, markPriceOK (1106+j.val) = true := by decide +kernel
private theorem m33 : ∀ j : Fin 8, markPriceOK (1114+j.val) = true := by decide +kernel
private theorem m34 : ∀ j : Fin 8, markPriceOK (1122+j.val) = true := by decide +kernel
private theorem m35 : ∀ j : Fin 8, markPriceOK (1130+j.val) = true := by decide +kernel
private theorem m36 : ∀ j : Fin 8, markPriceOK (1138+j.val) = true := by decide +kernel
private theorem m37 : ∀ j : Fin 8, markPriceOK (1146+j.val) = true := by decide +kernel
private theorem m38 : ∀ j : Fin 8, markPriceOK (1154+j.val) = true := by decide +kernel
private theorem m39 : ∀ j : Fin 8, markPriceOK (1162+j.val) = true := by decide +kernel
private theorem m40 : ∀ j : Fin 8, markPriceOK (1170+j.val) = true := by decide +kernel
private theorem m41 : ∀ j : Fin 8, markPriceOK (1178+j.val) = true := by decide +kernel
private theorem m42 : ∀ j : Fin 8, markPriceOK (1186+j.val) = true := by decide +kernel
private theorem m43 : ∀ j : Fin 8, markPriceOK (1194+j.val) = true := by decide +kernel
private theorem m44 : ∀ j : Fin 8, markPriceOK (1202+j.val) = true := by decide +kernel
private theorem m45 : ∀ j : Fin 8, markPriceOK (1210+j.val) = true := by decide +kernel
private theorem m46 : ∀ j : Fin 8, markPriceOK (1218+j.val) = true := by decide +kernel
private theorem m47 : ∀ j : Fin 8, markPriceOK (1226+j.val) = true := by decide +kernel
private theorem m48 : ∀ j : Fin 8, markPriceOK (1234+j.val) = true := by decide +kernel
private theorem m49 : ∀ j : Fin 8, markPriceOK (1242+j.val) = true := by decide +kernel
private theorem m50 : ∀ j : Fin 8, markPriceOK (1250+j.val) = true := by decide +kernel
private theorem m51 : ∀ j : Fin 8, markPriceOK (1258+j.val) = true := by decide +kernel
private theorem m52 : ∀ j : Fin 8, markPriceOK (1266+j.val) = true := by decide +kernel
private theorem m53 : ∀ j : Fin 8, markPriceOK (1274+j.val) = true := by decide +kernel
private theorem priceBlocks : ∀ j : Fin 54, ∀ t : Fin 8,
    markPriceOK (850+8*j.val+t.val) = true
  | ⟨0,_⟩ => m0
  | ⟨1,_⟩ => m1
  | ⟨2,_⟩ => m2
  | ⟨3,_⟩ => m3
  | ⟨4,_⟩ => m4
  | ⟨5,_⟩ => m5
  | ⟨6,_⟩ => m6
  | ⟨7,_⟩ => m7
  | ⟨8,_⟩ => m8
  | ⟨9,_⟩ => m9
  | ⟨10,_⟩ => m10
  | ⟨11,_⟩ => m11
  | ⟨12,_⟩ => m12
  | ⟨13,_⟩ => m13
  | ⟨14,_⟩ => m14
  | ⟨15,_⟩ => m15
  | ⟨16,_⟩ => m16
  | ⟨17,_⟩ => m17
  | ⟨18,_⟩ => m18
  | ⟨19,_⟩ => m19
  | ⟨20,_⟩ => m20
  | ⟨21,_⟩ => m21
  | ⟨22,_⟩ => m22
  | ⟨23,_⟩ => m23
  | ⟨24,_⟩ => m24
  | ⟨25,_⟩ => m25
  | ⟨26,_⟩ => m26
  | ⟨27,_⟩ => m27
  | ⟨28,_⟩ => m28
  | ⟨29,_⟩ => m29
  | ⟨30,_⟩ => m30
  | ⟨31,_⟩ => m31
  | ⟨32,_⟩ => m32
  | ⟨33,_⟩ => m33
  | ⟨34,_⟩ => m34
  | ⟨35,_⟩ => m35
  | ⟨36,_⟩ => m36
  | ⟨37,_⟩ => m37
  | ⟨38,_⟩ => m38
  | ⟨39,_⟩ => m39
  | ⟨40,_⟩ => m40
  | ⟨41,_⟩ => m41
  | ⟨42,_⟩ => m42
  | ⟨43,_⟩ => m43
  | ⟨44,_⟩ => m44
  | ⟨45,_⟩ => m45
  | ⟨46,_⟩ => m46
  | ⟨47,_⟩ => m47
  | ⟨48,_⟩ => m48
  | ⟨49,_⟩ => m49
  | ⟨50,_⟩ => m50
  | ⟨51,_⟩ => m51
  | ⟨52,_⟩ => m52
  | ⟨53,_⟩ => m53
  | ⟨i+54, hi⟩ => by omega
theorem lookupMarkLoss_sound (k : ℕ) (h : 850 ≤ k ∧ k < 1282) :
    RosserPrice.price .lower ((k:ℚ)/256) ≤ lookupMarkLoss k := by
  let j := (k-850)/8
  have hx := priceBlocks ⟨j,by dsimp [j]; omega⟩ ⟨(k-850)%8,by omega⟩
  have eq : 850+8*j+(k-850)%8=k := by dsimp [j]; omega
  change markPriceOK _ = true at hx
  exact of_decide_eq_true (eq ▸ hx : markPriceOK k = true)
end LegendreP2.Proofs.H27a
