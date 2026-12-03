import MaskLegacyAxisReceipts1

import MaskLegacyAxisReceipts2

import MaskLegacyAxisReceipts3

import MaskLegacyAxisReceipts5

import MaskLegacyAxisReceipts6

import MaskLegacyAxisReceipts7

import MaskLegacyAxisReceipts10

import MaskLegacyAxisReceipts14

import MaskLegacyAxisReceipts15

import MaskLegacyAxisReceipts21

import MaskLegacyAxisReceipts30

import MaskLegacyAxisReceipts35

import MaskLegacyAxisReceipts42

import MaskLegacyAxisReceipts70

import MaskLegacyAxisReceipts105

import MaskLegacyAxisReceipts210

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def meanAxisCap : ℕ → ℕ → ℚ
  | 1, 0 => 102005473280/axisScale
  | 1, 1 => 277741218475/axisScale
  | 1, 2 => 452999745082/axisScale
  | 1, 3 => 657777422841/axisScale
  | 1, 4 => 859551748165/axisScale
  | 1, 5 => 1116738189928/axisScale
  | 1, 6 => 1411420025395/axisScale
  | 1, 7 => 1742022778776/axisScale
  | 1, 8 => 2098733317975/axisScale
  | 1, 9 => 2484896892598/axisScale
  | 1, 10 => 2905160708370/axisScale
  | 1, 11 => 3360507300403/axisScale
  | 2, 0 => 37223049899/axisScale
  | 2, 1 => 77309411328/axisScale
  | 2, 2 => 126224316644/axisScale
  | 2, 3 => 170102179759/axisScale
  | 2, 4 => 221830846452/axisScale
  | 2, 5 => 290905193003/axisScale
  | 2, 6 => 365690015590/axisScale
  | 2, 7 => 449352139602/axisScale
  | 2, 8 => 539176719043/axisScale
  | 2, 9 => 636648223090/axisScale
  | 2, 10 => 743357313593/axisScale
  | 2, 11 => 858617003725/axisScale
  | 3, 0 => 85899345920/axisScale
  | 3, 1 => 137438953472/axisScale
  | 3, 2 => 238251380281/axisScale
  | 3, 3 => 332263442205/axisScale
  | 3, 4 => 433199398416/axisScale
  | 3, 5 => 548053665292/axisScale
  | 3, 6 => 688183121224/axisScale
  | 3, 7 => 840595457369/axisScale
  | 3, 8 => 1006264228687/axisScale
  | 3, 9 => 1183967892247/axisScale
  | 3, 10 => 1377663322549/axisScale
  | 3, 11 => 1585928746775/axisScale
  | 5, 0 => 93057624747/axisScale
  | 5, 1 => 277741218475/axisScale
  | 5, 2 => 363163345807/axisScale
  | 5, 3 => 461652513454/axisScale
  | 5, 4 => 621241025443/axisScale
  | 5, 5 => 808460091334/axisScale
  | 5, 6 => 998080776012/axisScale
  | 5, 7 => 1216027225965/axisScale
  | 5, 8 => 1455694348117/axisScale
  | 5, 9 => 1713589643579/axisScale
  | 5, 10 => 1992151345859/axisScale
  | 5, 11 => 2292483334709/axisScale
  | 6, 0 => 34359738368/axisScale
  | 6, 1 => 34359738368/axisScale
  | 6, 2 => 68958086031/axisScale
  | 6, 3 => 87960930223/axisScale
  | 6, 4 => 115389202887/axisScale
  | 6, 5 => 144493968967/axisScale
  | 6, 6 => 181582403173/axisScale
  | 6, 7 => 219977651309/axisScale
  | 6, 8 => 262407129760/axisScale
  | 6, 9 => 307484515257/axisScale
  | 6, 10 => 357034591345/axisScale
  | 6, 11 => 409935816274/axisScale
  | 7, 0 => 102005473280/axisScale
  | 7, 1 => 277741218475/axisScale
  | 7, 2 => 391915765760/axisScale
  | 7, 3 => 545758312847/axisScale
  | 7, 4 => 704605552180/axisScale
  | 7, 5 => 907177463364/axisScale
  | 7, 6 => 1127848378255/axisScale
  | 7, 7 => 1384885850497/axisScale
  | 7, 8 => 1653226547176/axisScale
  | 7, 9 => 1945853197849/axisScale
  | 7, 10 => 2265317594732/axisScale
  | 7, 11 => 2609882585176/axisScale
  | 10, 0 => 37223049899/axisScale
  | 10, 1 => 77309411328/axisScale
  | 10, 2 => 95443717689/axisScale
  | 10, 3 => 117596204565/axisScale
  | 10, 4 => 161184420798/axisScale
  | 10, 5 => 209294597468/axisScale
  | 10, 6 => 257610426682/axisScale
  | 10, 7 => 313281181546/axisScale
  | 10, 8 => 373572685211/axisScale
  | 10, 9 => 438752894117/axisScale
  | 10, 10 => 509361457967/axisScale
  | 10, 11 => 585255056475/axisScale
  | 14, 0 => 37223049899/axisScale
  | 14, 1 => 77309411328/axisScale
  | 14, 2 => 105226698752/axisScale
  | 14, 3 => 145573144313/axisScale
  | 14, 4 => 180326154192/axisScale
  | 14, 5 => 235508164946/axisScale
  | 14, 6 => 290738943129/axisScale
  | 14, 7 => 357625435632/axisScale
  | 14, 8 => 423436895019/axisScale
  | 14, 9 => 498591066717/axisScale
  | 14, 10 => 579139928561/axisScale
  | 14, 11 => 666447622348/axisScale
  | 15, 0 => 85899345920/axisScale
  | 15, 1 => 137438953472/axisScale
  | 15, 2 => 174184784783/axisScale
  | 15, 3 => 234051856703/axisScale
  | 15, 4 => 319852236606/axisScale
  | 15, 5 => 395601707725/axisScale
  | 15, 6 => 482897837821/axisScale
  | 15, 7 => 585043628919/axisScale
  | 15, 8 => 696406840469/axisScale
  | 15, 9 => 814263460003/axisScale
  | 15, 10 => 942467458588/axisScale
  | 15, 11 => 1079784427198/axisScale
  | 21, 0 => 85899345920/axisScale
  | 21, 1 => 137438953472/axisScale
  | 21, 2 => 194347270144/axisScale
  | 21, 3 => 264880177517/axisScale
  | 21, 4 => 355725749522/axisScale
  | 21, 5 => 444699306664/axisScale
  | 21, 6 => 548889780617/axisScale
  | 21, 7 => 666673703482/axisScale
  | 21, 8 => 790306352816/axisScale
  | 21, 9 => 925080342429/axisScale
  | 21, 10 => 1072521367307/axisScale
  | 21, 11 => 1229743855578/axisScale
  | 30, 0 => 34359738368/axisScale
  | 30, 1 => 34359738368/axisScale
  | 30, 2 => 46767421668/axisScale
  | 30, 3 => 62620623176/axisScale
  | 30, 4 => 86053584632/axisScale
  | 30, 5 => 103314086287/axisScale
  | 30, 6 => 126727009109/axisScale
  | 30, 7 => 152977970176/axisScale
  | 30, 8 => 181343880465/axisScale
  | 30, 9 => 211162239300/axisScale
  | 30, 10 => 243965689327/axisScale
  | 30, 11 => 278799890999/axisScale
  | 35, 0 => 93057624747/axisScale
  | 35, 1 => 277741218475/axisScale
  | 35, 2 => 309237645312/axisScale
  | 35, 3 => 368818386080/axisScale
  | 35, 4 => 490632977468/axisScale
  | 35, 5 => 650463542391/axisScale
  | 35, 6 => 800906020049/axisScale
  | 35, 7 => 966006830310/axisScale
  | 35, 8 => 1142547037133/axisScale
  | 35, 9 => 1337304846365/axisScale
  | 35, 10 => 1550203075876/axisScale
  | 35, 11 => 1777745009846/axisScale
  | 42, 0 => 34359738368/axisScale
  | 42, 1 => 34359738368/axisScale
  | 42, 2 => 53687091200/axisScale
  | 42, 3 => 70590173603/axisScale
  | 42, 4 => 95354905462/axisScale
  | 42, 5 => 116626460682/axisScale
  | 42, 6 => 144333616237/axisScale
  | 42, 7 => 174349479716/axisScale
  | 42, 8 => 205532627561/axisScale
  | 42, 9 => 240072682056/axisScale
  | 42, 10 => 277711197257/axisScale
  | 42, 11 => 317566840406/axisScale
  | 70, 0 => 37223049899/axisScale
  | 70, 1 => 77309411328/axisScale
  | 70, 2 => 77309411328/axisScale
  | 70, 3 => 97362136415/axisScale
  | 70, 4 => 126122179482/axisScale
  | 70, 5 => 169041292177/axisScale
  | 70, 6 => 205768978212/axisScale
  | 70, 7 => 248982133757/axisScale
  | 70, 8 => 292292571883/axisScale
  | 70, 9 => 342378978900/axisScale
  | 70, 10 => 396138772444/axisScale
  | 70, 11 => 453614486613/axisScale
  | 105, 0 => 85899345920/axisScale
  | 105, 1 => 137438953472/axisScale
  | 105, 2 => 137438953472/axisScale
  | 105, 3 => 178121838137/axisScale
  | 105, 4 => 253831833834/axisScale
  | 105, 5 => 321713457881/axisScale
  | 105, 6 => 386460864714/axisScale
  | 105, 7 => 462380596246/axisScale
  | 105, 8 => 544580696474/axisScale
  | 105, 9 => 634685599888/axisScale
  | 105, 10 => 732404088007/axisScale
  | 105, 11 => 836144718976/axisScale
  | 210, 0 => 34359738368/axisScale
  | 210, 1 => 34359738368/axisScale
  | 210, 2 => 34359738368/axisScale
  | 210, 3 => 48113178087/axisScale
  | 210, 4 => 68882598738/axisScale
  | 210, 5 => 84408331637/axisScale
  | 210, 6 => 100805385537/axisScale
  | 210, 7 => 120673901059/axisScale
  | 210, 8 => 141439575898/axisScale
  | 210, 9 => 164561139453/axisScale
  | 210, 10 => 189426717980/axisScale
  | 210, 11 => 215714963056/axisScale
  | _, _ => 0
theorem meanAxisReceipt (d j : ℕ) (dvd : d ∣ 210) (bin : j < 12) :
    AxisReceipt d (2^(j+1)) (meanAxisCap d j) := by
  have mem : d ∈ (210:ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have ds := (by decide +kernel : ∀ s ∈ (210:ℕ).divisors, s=1 ∨ s=2 ∨ s=3 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=10 ∨ s=14 ∨ s=15 ∨ s=21 ∨ s=30 ∨ s=35 ∨ s=42 ∨ s=70 ∨ s=105 ∨ s=210) d mem
  rcases ds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · interval_cases j
    · exact meanAxis1Bin0
    · exact meanAxis1Bin1
    · exact meanAxis1Bin2
    · exact meanAxis1Bin3
    · exact meanAxis1Bin4
    · exact meanAxis1Bin5
    · exact meanAxis1Bin6
    · exact meanAxis1Bin7
    · exact meanAxis1Bin8
    · exact meanAxis1Bin9
    · exact meanAxis1Bin10
    · exact meanAxis1Bin11
  · interval_cases j
    · exact meanAxis2Bin0
    · exact meanAxis2Bin1
    · exact meanAxis2Bin2
    · exact meanAxis2Bin3
    · exact meanAxis2Bin4
    · exact meanAxis2Bin5
    · exact meanAxis2Bin6
    · exact meanAxis2Bin7
    · exact meanAxis2Bin8
    · exact meanAxis2Bin9
    · exact meanAxis2Bin10
    · exact meanAxis2Bin11
  · interval_cases j
    · exact meanAxis3Bin0
    · exact meanAxis3Bin1
    · exact meanAxis3Bin2
    · exact meanAxis3Bin3
    · exact meanAxis3Bin4
    · exact meanAxis3Bin5
    · exact meanAxis3Bin6
    · exact meanAxis3Bin7
    · exact meanAxis3Bin8
    · exact meanAxis3Bin9
    · exact meanAxis3Bin10
    · exact meanAxis3Bin11
  · interval_cases j
    · exact meanAxis5Bin0
    · exact meanAxis5Bin1
    · exact meanAxis5Bin2
    · exact meanAxis5Bin3
    · exact meanAxis5Bin4
    · exact meanAxis5Bin5
    · exact meanAxis5Bin6
    · exact meanAxis5Bin7
    · exact meanAxis5Bin8
    · exact meanAxis5Bin9
    · exact meanAxis5Bin10
    · exact meanAxis5Bin11
  · interval_cases j
    · exact meanAxis6Bin0
    · exact meanAxis6Bin1
    · exact meanAxis6Bin2
    · exact meanAxis6Bin3
    · exact meanAxis6Bin4
    · exact meanAxis6Bin5
    · exact meanAxis6Bin6
    · exact meanAxis6Bin7
    · exact meanAxis6Bin8
    · exact meanAxis6Bin9
    · exact meanAxis6Bin10
    · exact meanAxis6Bin11
  · interval_cases j
    · exact meanAxis7Bin0
    · exact meanAxis7Bin1
    · exact meanAxis7Bin2
    · exact meanAxis7Bin3
    · exact meanAxis7Bin4
    · exact meanAxis7Bin5
    · exact meanAxis7Bin6
    · exact meanAxis7Bin7
    · exact meanAxis7Bin8
    · exact meanAxis7Bin9
    · exact meanAxis7Bin10
    · exact meanAxis7Bin11
  · interval_cases j
    · exact meanAxis10Bin0
    · exact meanAxis10Bin1
    · exact meanAxis10Bin2
    · exact meanAxis10Bin3
    · exact meanAxis10Bin4
    · exact meanAxis10Bin5
    · exact meanAxis10Bin6
    · exact meanAxis10Bin7
    · exact meanAxis10Bin8
    · exact meanAxis10Bin9
    · exact meanAxis10Bin10
    · exact meanAxis10Bin11
  · interval_cases j
    · exact meanAxis14Bin0
    · exact meanAxis14Bin1
    · exact meanAxis14Bin2
    · exact meanAxis14Bin3
    · exact meanAxis14Bin4
    · exact meanAxis14Bin5
    · exact meanAxis14Bin6
    · exact meanAxis14Bin7
    · exact meanAxis14Bin8
    · exact meanAxis14Bin9
    · exact meanAxis14Bin10
    · exact meanAxis14Bin11
  · interval_cases j
    · exact meanAxis15Bin0
    · exact meanAxis15Bin1
    · exact meanAxis15Bin2
    · exact meanAxis15Bin3
    · exact meanAxis15Bin4
    · exact meanAxis15Bin5
    · exact meanAxis15Bin6
    · exact meanAxis15Bin7
    · exact meanAxis15Bin8
    · exact meanAxis15Bin9
    · exact meanAxis15Bin10
    · exact meanAxis15Bin11
  · interval_cases j
    · exact meanAxis21Bin0
    · exact meanAxis21Bin1
    · exact meanAxis21Bin2
    · exact meanAxis21Bin3
    · exact meanAxis21Bin4
    · exact meanAxis21Bin5
    · exact meanAxis21Bin6
    · exact meanAxis21Bin7
    · exact meanAxis21Bin8
    · exact meanAxis21Bin9
    · exact meanAxis21Bin10
    · exact meanAxis21Bin11
  · interval_cases j
    · exact meanAxis30Bin0
    · exact meanAxis30Bin1
    · exact meanAxis30Bin2
    · exact meanAxis30Bin3
    · exact meanAxis30Bin4
    · exact meanAxis30Bin5
    · exact meanAxis30Bin6
    · exact meanAxis30Bin7
    · exact meanAxis30Bin8
    · exact meanAxis30Bin9
    · exact meanAxis30Bin10
    · exact meanAxis30Bin11
  · interval_cases j
    · exact meanAxis35Bin0
    · exact meanAxis35Bin1
    · exact meanAxis35Bin2
    · exact meanAxis35Bin3
    · exact meanAxis35Bin4
    · exact meanAxis35Bin5
    · exact meanAxis35Bin6
    · exact meanAxis35Bin7
    · exact meanAxis35Bin8
    · exact meanAxis35Bin9
    · exact meanAxis35Bin10
    · exact meanAxis35Bin11
  · interval_cases j
    · exact meanAxis42Bin0
    · exact meanAxis42Bin1
    · exact meanAxis42Bin2
    · exact meanAxis42Bin3
    · exact meanAxis42Bin4
    · exact meanAxis42Bin5
    · exact meanAxis42Bin6
    · exact meanAxis42Bin7
    · exact meanAxis42Bin8
    · exact meanAxis42Bin9
    · exact meanAxis42Bin10
    · exact meanAxis42Bin11
  · interval_cases j
    · exact meanAxis70Bin0
    · exact meanAxis70Bin1
    · exact meanAxis70Bin2
    · exact meanAxis70Bin3
    · exact meanAxis70Bin4
    · exact meanAxis70Bin5
    · exact meanAxis70Bin6
    · exact meanAxis70Bin7
    · exact meanAxis70Bin8
    · exact meanAxis70Bin9
    · exact meanAxis70Bin10
    · exact meanAxis70Bin11
  · interval_cases j
    · exact meanAxis105Bin0
    · exact meanAxis105Bin1
    · exact meanAxis105Bin2
    · exact meanAxis105Bin3
    · exact meanAxis105Bin4
    · exact meanAxis105Bin5
    · exact meanAxis105Bin6
    · exact meanAxis105Bin7
    · exact meanAxis105Bin8
    · exact meanAxis105Bin9
    · exact meanAxis105Bin10
    · exact meanAxis105Bin11
  · interval_cases j
    · exact meanAxis210Bin0
    · exact meanAxis210Bin1
    · exact meanAxis210Bin2
    · exact meanAxis210Bin3
    · exact meanAxis210Bin4
    · exact meanAxis210Bin5
    · exact meanAxis210Bin6
    · exact meanAxis210Bin7
    · exact meanAxis210Bin8
    · exact meanAxis210Bin9
    · exact meanAxis210Bin10
    · exact meanAxis210Bin11
#print axioms meanAxisReceipt
end LegendreP2.Proofs.H28
