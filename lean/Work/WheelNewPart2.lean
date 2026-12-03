import RepriceData
import S8WheelTransfer
import CapsGroup109
import CapsGroup113
import CapsGroup127
import CapsGroup97
namespace ClosedCusp.Reprice
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 WheelDomain WheelTables
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
def n64_3 := job226_64.block.steps[3]
private def n64_3bounds : List (ℕ × ℕ) := [(6808,1075), (6812,1076), (6820,1077), (6832,1078), (6852,1080), (6872,1083), (6876,1084), (6888,1087), (6904,1089), (6916,1091), (6936,1093), (6948,1096), (6960,1097), (6976,1099), (6980,1100), (6996,1103), (7012,1106), (7036,1109), (7060,1112), (7072,1113), (7076,1114), (7080,1115), (7084,1116), (7096,1118), (7108,1120), (7112,1121), (7116,1122), (7124,1123), (7132,1124), (7144,1125), (7152,1127), (7156,1128), (7168,1129), (7180,1130), (7188,1131), (7200,1133), (7204,1135), (7208,1136), (7228,1137), (7232,1138), (7240,1140), (7256,1141), (7260,1142), (7268,1145), (7284,1146), (7288,1147), (7300,1148), (7308,1149), (7312,1150), (7320,1151), (7324,1153), (7332,1154), (7340,1156), (7348,1157), (7352,1158), (7360,1159), (7364,1160), (7392,1161), (7404,1163), (7412,1164), (7416,1165), (7428,1166), (7460,1167), (7464,1168), (7468,1169), (7480,1170), (7500,1173), (7504,1175), (7516,1177), (7528,1179), (7576,1182), (7592,1184), (7620,1189)]
private def n64_3step : AbelStep := {n64_3 with height:=(558547/500000)}
theorem n64_3paid : PrimeHeightJob Block16.row job226_64 (bump n64_3) := by
  have identity : bump n64_3 = n64_3step := by
    have h : (bump n64_3).height = n64_3step.height := by decide +kernel
    simp only [bump,n64_3step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n64_3bounds.Sublist Caps113u4.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n64_3bounds) (fun c h => Caps113u4.sound c (sub h)) (.slab (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) (.cut (.slab (.slab (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf))) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf))) (.slab .leaf .leaf))) (.cut (.slab .leaf .leaf) (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut .leaf .leaf))) .leaf))) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n64_4 := job226_64.block.steps[4]
private def n64_4bounds : List (ℕ × ℕ) := [(6648,1053), (6652,1054), (6668,1055), (6688,1058), (6724,1061), (6752,1067), (6780,1070), (6792,1073), (6808,1075), (6832,1078), (6852,1080), (6856,1081), (6876,1084), (6888,1087), (6892,1088), (6908,1090), (6916,1091), (6936,1093), (6944,1095), (6960,1097), (6976,1099), (6984,1101), (6988,1102), (7004,1104), (7008,1105), (7012,1106), (7024,1107), (7028,1108), (7036,1109), (7056,1111), (7072,1113), (7076,1114), (7088,1117), (7104,1119), (7112,1121), (7116,1122), (7124,1123), (7132,1124), (7144,1125), (7148,1126), (7152,1127), (7156,1128), (7168,1129), (7180,1130), (7188,1131), (7192,1132), (7200,1133), (7208,1136), (7228,1137), (7232,1138), (7240,1140), (7256,1141), (7260,1142), (7264,1143), (7268,1145), (7284,1146), (7288,1147), (7300,1148), (7308,1149), (7312,1150), (7320,1151), (7332,1154), (7336,1155)]
private def n64_4step : AbelStep := {n64_4 with height:=(1115021/1000000)}
theorem n64_4paid : PrimeHeightJob Block16.row job226_64 (bump n64_4) := by
  have identity : bump n64_4 = n64_4step := by
    have h : (bump n64_4).height = n64_4step.height := by decide +kernel
    simp only [bump,n64_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n64_4bounds.Sublist Caps127u4.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n64_4bounds) (fun c h => Caps127u4.sound c (sub h)) (.slab (.slab .leaf .leaf) (.slab (.cut .leaf .leaf) (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n65_0 := job226_65.block.steps[0]
private def n65_0bounds : List (ℕ × ℕ) := [(6564,1040), (6576,1042), (6584,1044), (6588,1045), (6604,1046), (6624,1048), (6640,1051), (6652,1054), (6676,1056), (6692,1059), (6696,1060), (6724,1061), (6736,1063), (6748,1066), (6760,1068), (6772,1069), (6780,1070), (6796,1074), (6808,1075), (6812,1076), (6820,1077), (6844,1079), (6872,1083), (6876,1084), (6888,1087), (6892,1088), (6904,1089), (6908,1090), (6916,1091), (6936,1093), (6944,1095), (6948,1096), (6960,1097), (6972,1098), (6976,1099), (6984,1101), (6988,1102), (6996,1103), (7004,1104), (7008,1105), (7012,1106), (7024,1107), (7028,1108), (7036,1109), (7044,1110), (7056,1111), (7060,1112), (7072,1113), (7076,1114), (7084,1116), (7096,1118), (7104,1119), (7108,1120), (7112,1121), (7116,1122), (7124,1123), (7132,1124), (7144,1125), (7148,1126), (7152,1127), (7156,1128)]
private def n65_0step : AbelStep := {n65_0 with height:=(277939/250000)}
theorem n65_0paid : PrimeHeightJob Block16.row job226_65 (bump n65_0) := by
  have identity : bump n65_0 = n65_0step := by
    have h : (bump n65_0).height = n65_0step.height := by decide +kernel
    simp only [bump,n65_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n65_0bounds.Sublist Caps113u4.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n65_0bounds) (fun c h => Caps113u4.sound c (sub h)) (.slab (.slab .leaf (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf (.cut (.slab .leaf (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf) .leaf) (.cut .leaf (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)))) (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)))) .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n65_1 := job226_65.block.steps[1]
private def n65_1bounds : List (ℕ × ℕ) := [(6328,1005), (6348,1007), (6368,1010), (6400,1014), (6424,1019), (6448,1022), (6452,1023), (6468,1024), (6472,1025), (6480,1026), (6484,1028), (6500,1029), (6516,1031), (6540,1034), (6556,1037), (6560,1039), (6568,1041), (6576,1042), (6580,1043), (6584,1044), (6588,1045), (6604,1046), (6612,1047), (6624,1048), (6628,1049), (6636,1050), (6640,1051), (6644,1052), (6648,1053), (6652,1054), (6668,1055), (6676,1056), (6680,1057), (6688,1058), (6692,1059), (6696,1060), (6724,1061), (6744,1065), (6748,1066), (6752,1067), (6760,1068), (6772,1069), (6780,1070), (6788,1072), (6792,1073), (6796,1074), (6808,1075), (6812,1076), (6820,1077), (6832,1078), (6844,1079), (6852,1080), (6856,1081), (6864,1082), (6872,1083), (6876,1084), (6880,1086), (6888,1087), (6892,1088), (6904,1089), (6908,1090), (6916,1091), (6928,1092), (6936,1093), (6944,1095), (6948,1096), (6960,1097), (6972,1098), (6976,1099), (6980,1100), (6984,1101), (6988,1102), (6996,1103), (7004,1104), (7008,1105), (7012,1106), (7024,1107), (7028,1108), (7036,1109), (7044,1110), (7056,1111), (7072,1113)]
private def n65_1step : AbelStep := {n65_1 with height:=(277551/250000)}
theorem n65_1paid : PrimeHeightJob Block16.row job226_65 (bump n65_1) := by
  have identity : bump n65_1 = n65_1step := by
    have h : (bump n65_1).height = n65_1step.height := by decide +kernel
    simp only [bump,n65_1step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n65_1bounds.Sublist Caps127u4.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n65_1bounds) (fun c h => Caps127u4.sound c (sub h)) (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab .leaf .leaf)) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut (.slab (.cut .leaf .leaf) (.cut (.slab .leaf (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) .leaf)) (.slab .leaf (.cut .leaf .leaf)))) (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) (.cut .leaf (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n65_2 := job226_65.block.steps[2]
private def n65_2bounds : List (ℕ × ℕ) := [(6120,975), (6144,979), (6164,981), (6172,982), (6192,985), (6204,986), (6208,987), (6216,988), (6220,989), (6224,990), (6232,991), (6256,993), (6268,995), (6272,996), (6276,997), (6284,999), (6292,1000), (6300,1001), (6312,1003), (6316,1004), (6328,1005), (6348,1007), (6352,1008), (6368,1010), (6380,1011), (6384,1012), (6396,1013), (6400,1014), (6408,1015), (6420,1018), (6424,1019), (6432,1020), (6440,1021), (6448,1022), (6452,1023), (6468,1024), (6472,1025), (6480,1026), (6484,1028), (6500,1029), (6516,1031), (6520,1033), (6540,1034), (6552,1036), (6556,1037), (6560,1039), (6568,1041), (6576,1042), (6580,1043), (6584,1044), (6588,1045), (6604,1046), (6612,1047), (6624,1048), (6628,1049), (6636,1050), (6640,1051), (6644,1052), (6648,1053), (6652,1054), (6668,1055), (6676,1056), (6680,1057), (6688,1058), (6692,1059), (6696,1060), (6724,1061), (6736,1063), (6744,1065), (6748,1066), (6752,1067), (6760,1068), (6772,1069), (6780,1070), (6788,1072), (6792,1073), (6796,1074), (6808,1075), (6820,1077)]
private def n65_2step : AbelStep := {n65_2 with height:=(1107287/1000000)}
theorem n65_2paid : PrimeHeightJob Block16.row job226_65 (bump n65_2) := by
  have identity : bump n65_2 = n65_2step := by
    have h : (bump n65_2).height = n65_2step.height := by decide +kernel
    simp only [bump,n65_2step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n65_2bounds.Sublist Caps127u4.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n65_2bounds) (fun c h => Caps127u4.sound c (sub h)) (.slab (.cut (.slab (.cut .leaf .leaf) (.cut .leaf (.slab .leaf .leaf))) (.slab (.cut .leaf (.slab .leaf .leaf)) (.cut .leaf .leaf))) (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab (.cut .leaf .leaf) (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf)))) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf))) (.cut (.slab (.cut (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) (.cut .leaf (.slab .leaf .leaf))) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf (.slab .leaf .leaf)))) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf))) (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) (.slab .leaf .leaf)) (.cut (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)) (.slab .leaf (.cut .leaf .leaf)))))) (.slab (.cut .leaf .leaf) (.cut (.slab .leaf (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n72_3 := job226_72.block.steps[3]
private def n72_3bounds : List (ℕ × ℕ) := [(1962,341), (1970,343), (1988,345), (1994,347), (2000,348), (2004,349), (2010,350), (2016,351), (2020,352), (2024,353), (2034,354), (2036,355), (2050,356), (2060,357), (2064,358), (2072,359), (2076,360), (2086,361), (2100,362), (2102,363), (2114,364), (2120,365), (2126,366), (2132,367), (2136,368), (2148,369), (2154,370), (2168,372)]
private def n72_3step : AbelStep := {n72_3 with height:=(15862/15625)}
theorem n72_3paid : PrimeHeightJob Block16.row job226_72 (bump n72_3) := by
  have identity : bump n72_3 = n72_3step := by
    have h : (bump n72_3).height = n72_3step.height := by decide +kernel
    simp only [bump,n72_3step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n72_3bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n72_3bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf (.cut .leaf .leaf))) .leaf) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)))) .leaf) (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf))))) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) .leaf))) (.cut (.slab (.cut .leaf .leaf) (.cut .leaf .leaf)) (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut .leaf .leaf))) (.cut .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n72_4 := job226_72.block.steps[4]
private def n72_4bounds : List (ℕ × ℕ) := [(1890,329), (1898,332), (1902,333), (1922,334), (1932,335), (1940,337), (1944,338), (1951,339), (1962,341), (1966,342), (1970,343), (1982,344), (1988,345), (1992,346), (2000,348), (2004,349), (2010,350), (2016,351), (2020,352), (2024,353), (2034,354), (2036,355), (2050,356), (2060,357), (2064,358), (2072,359), (2086,361)]
private def n72_4step : AbelStep := {n72_4 with height:=(1013867/1000000)}
theorem n72_4paid : PrimeHeightJob Block16.row job226_72 (bump n72_4) := by
  have identity : bump n72_4 = n72_4step := by
    have h : (bump n72_4).height = n72_4step.height := by decide +kernel
    simp only [bump,n72_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n72_4bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n72_4bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.cut .leaf .leaf) (.cut (.slab (.cut (.slab .leaf (.cut (.slab (.cut .leaf .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf .leaf))) .leaf) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf (.cut .leaf .leaf)))))) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n72_5 := job226_72.block.steps[5]
private def n72_5bounds : List (ℕ × ℕ) := [(1876,327), (1890,329), (1898,332), (1902,333), (1922,334), (1936,336), (1940,337), (1944,338), (1956,339), (1958,340), (1962,341), (1966,342), (1970,343), (1982,344), (1992,346), (1994,347), (2000,348), (2004,349), (2010,350)]
private def n72_5step : AbelStep := {n72_5 with height:=(1008833/1000000)}
theorem n72_5paid : PrimeHeightJob Block16.row job226_72 (bump n72_5) := by
  have identity : bump n72_5 = n72_5step := by
    have h : (bump n72_5).height = n72_5step.height := by decide +kernel
    simp only [bump,n72_5step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n72_5bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n72_5bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab (.slab .leaf (.slab .leaf .leaf)) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_0 := job226_73.block.steps[0]
private def n73_0bounds : List (ℕ × ℕ) := [(1824,319), (1830,321), (1832,322), (1850,323), (1854,324), (1866,325), (1872,326), (1876,327), (1882,328), (1890,329), (1896,331), (1898,332), (1902,333), (1922,334), (1932,335), (1936,336), (1940,337), (1944,338), (1951,339), (1962,341), (1966,342), (1970,343), (1982,344), (1992,346)]
private def n73_0step : AbelStep := {n73_0 with height:=(100689/100000)}
theorem n73_0paid : PrimeHeightJob Block16.row job226_73 (bump n73_0) := by
  have identity : bump n73_0 = n73_0step := by
    have h : (bump n73_0).height = n73_0step.height := by decide +kernel
    simp only [bump,n73_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_0bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n73_0bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.slab (.cut .leaf (.slab .leaf (.cut .leaf .leaf))) (.cut (.slab (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut .leaf .leaf))) (.cut .leaf (.slab .leaf .leaf))) (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)))) .leaf)) (.slab (.cut (.slab (.cut .leaf (.slab (.cut .leaf (.slab .leaf (.cut .leaf .leaf))) .leaf)) .leaf) (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf))) (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_1 := job226_73.block.steps[1]
private def n73_1bounds : List (ℕ × ℕ) := [(1764,308), (1776,311), (1784,313), (1802,314), (1806,315), (1816,317), (1820,318), (1824,319), (1830,321), (1832,322), (1850,323), (1866,325), (1872,326), (1876,327), (1882,328), (1890,329), (1896,331), (1898,332), (1902,333), (1922,334), (1936,336), (1940,337)]
private def n73_1step : AbelStep := {n73_1 with height:=(503013/500000)}
theorem n73_1paid : PrimeHeightJob Block16.row job226_73 (bump n73_1) := by
  have identity : bump n73_1 = n73_1step := by
    have h : (bump n73_1).height = n73_1step.height := by decide +kernel
    simp only [bump,n73_1step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_1bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n73_1bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.cut (.slab .leaf (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf)) .leaf) (.cut (.slab (.cut .leaf .leaf) (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf) (.cut .leaf (.slab .leaf .leaf))) .leaf) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf))) (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)))) (.slab (.cut (.slab .leaf .leaf) .leaf) (.cut .leaf (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_2 := job226_73.block.steps[2]
private def n73_2bounds : List (ℕ × ℕ) := [(1692,296), (1706,299), (1726,301), (1750,305), (1764,308), (1770,309), (1772,310), (1782,312), (1802,314), (1816,317), (1824,319), (1828,320), (1832,322), (1850,323), (1855,325), (1872,326)]
private def n73_2step : AbelStep := {n73_2 with height:=(501701/500000)}
theorem n73_2paid : PrimeHeightJob Block16.row job226_73 (bump n73_2) := by
  have identity : bump n73_2 = n73_2step := by
    have h : (bump n73_2).height = n73_2step.height := by decide +kernel
    simp only [bump,n73_2step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_2bounds.Sublist Caps97u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p97.wheel) (blocks:=n73_2bounds) (fun c h => Caps97u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf))) .leaf) (.cut .leaf (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf))) (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)))) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_3 := job226_73.block.steps[3]
private def n73_3bounds : List (ℕ × ℕ) := [(1630,287), (1636,288), (1652,290), (1672,292), (1688,295), (1692,296), (1696,297), (1700,298), (1706,299), (1722,300), (1726,301), (1730,302), (1734,303), (1750,305), (1756,306), (1764,308), (1770,309), (1772,310), (1776,311), (1782,312), (1784,313), (1802,314)]
private def n73_3step : AbelStep := {n73_3 with height:=(996521/1000000)}
theorem n73_3paid : PrimeHeightJob Block16.row job226_73 (bump n73_3) := by
  have identity : bump n73_3 = n73_3step := by
    have h : (bump n73_3).height = n73_3step.height := by decide +kernel
    simp only [bump,n73_3step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_3bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n73_3bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab (.cut .leaf .leaf) (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut .leaf .leaf)))) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_4 := job226_73.block.steps[4]
private def n73_4bounds : List (ℕ × ℕ) := [(1572,279), (1580,280), (1584,281), (1590,282), (1602,283), (1606,284), (1610,285), (1622,286), (1630,287), (1636,288), (1650,289), (1652,290), (1662,291), (1672,292), (1680,293), (1682,294), (1692,296), (1696,297), (1700,298), (1706,299), (1722,300), (1730,302)]
private def n73_4step : AbelStep := {n73_4 with height:=(197941/200000)}
theorem n73_4paid : PrimeHeightJob Block16.row job226_73 (bump n73_4) := by
  have identity : bump n73_4 = n73_4step := by
    have h : (bump n73_4).height = n73_4step.height := by decide +kernel
    simp only [bump,n73_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_4bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n73_4bounds) (fun c h => Caps113u1.sound c (sub h)) (.slab (.cut (.slab (.cut (.slab (.cut .leaf (.slab (.cut .leaf (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf)) .leaf)) .leaf) (.slab (.cut (.slab (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf) (.cut .leaf (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf))) .leaf) (.cut .leaf (.slab (.cut (.slab .leaf .leaf) (.slab .leaf (.cut .leaf .leaf))) .leaf)))) (.cut (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf))) (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf)) (.slab (.cut .leaf .leaf) (.cut (.slab .leaf .leaf) .leaf))) (.cut (.slab (.cut (.slab .leaf .leaf) (.slab .leaf .leaf)) .leaf) (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) (.cut (.slab (.cut .leaf .leaf) .leaf) .leaf))))) (.cut (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf)) (.slab (.cut .leaf .leaf) .leaf))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_5 := job226_73.block.steps[5]
private def n73_5bounds : List (ℕ × ℕ) := [(1535,267), (1542,273), (1546,274), (1552,275), (1562,276), (1566,277), (1568,278), (1572,279), (1580,280), (1584,281), (1590,282), (1602,283), (1606,284), (1610,285), (1622,286), (1630,287), (1636,288), (1650,289), (1652,290), (1672,292)]
private def n73_5step : AbelStep := {n73_5 with height:=(988781/1000000)}
theorem n73_5paid : PrimeHeightJob Block16.row job226_73 (bump n73_5) := by
  have identity : bump n73_5 = n73_5step := by
    have h : (bump n73_5).height = n73_5step.height := by decide +kernel
    simp only [bump,n73_5step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_5bounds.Sublist Caps97u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p97.wheel) (blocks:=n73_5bounds) (fun c h => Caps97u1.sound c (sub h)) (.slab (.cut (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut (.slab (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf) (.cut .leaf (.slab .leaf .leaf))) (.slab .leaf .leaf)) (.cut .leaf (.slab (.cut .leaf .leaf) .leaf))) (.slab .leaf (.cut (.slab .leaf (.cut .leaf .leaf)) .leaf))) (.cut (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf)) (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf))) (.slab .leaf (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf)))) .leaf) (.cut (.slab (.cut (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf))) (.cut .leaf .leaf)) (.slab (.cut .leaf (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf)) (.cut (.slab .leaf .leaf) .leaf))) (.cut .leaf (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) .leaf))) (.slab (.cut (.slab (.cut .leaf .leaf) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab .leaf (.cut .leaf .leaf)))) .leaf) (.cut (.slab .leaf (.cut .leaf (.slab .leaf .leaf))) (.slab (.cut (.slab .leaf .leaf) .leaf) .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_6 := job226_73.block.steps[6]
private def n73_6bounds : List (ℕ × ℕ) := [(1482,258), (1512,264), (1535,267), (1542,273), (1546,274), (1552,275), (1562,276), (1568,278), (1572,279), (1580,280), (1584,281), (1590,282), (1602,283), (1606,284)]
private def n73_6step : AbelStep := {n73_6 with height:=(987417/1000000)}
theorem n73_6paid : PrimeHeightJob Block16.row job226_73 (bump n73_6) := by
  have identity : bump n73_6 = n73_6step := by
    have h : (bump n73_6).height = n73_6step.height := by decide +kernel
    simp only [bump,n73_6step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_6bounds.Sublist Caps127u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p127.wheel) (blocks:=n73_6bounds) (fun c h => Caps127u1.sound c (sub h)) (.slab .leaf (.cut (.slab .leaf (.cut (.slab (.cut (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)) .leaf) (.cut (.slab (.cut (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf) (.slab .leaf (.cut .leaf .leaf))) .leaf) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)))) (.slab .leaf (.cut (.slab .leaf .leaf) .leaf)))) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n73_7 := job226_73.block.steps[7]
private def n73_7bounds : List (ℕ × ℕ) := [(1430,249), (1456,253), (1488,259), (1512,264), (1535,267), (1542,273), (1546,274), (1552,275)]
private def n73_7step : AbelStep := {n73_7 with height:=(30673/31250)}
theorem n73_7paid : PrimeHeightJob Block16.row job226_73 (bump n73_7) := by
  have identity : bump n73_7 = n73_7step := by
    have h : (bump n73_7).height = n73_7step.height := by decide +kernel
    simp only [bump,n73_7step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n73_7bounds.Sublist Caps113u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p113.wheel) (blocks:=n73_7bounds) (fun c h => Caps113u1.sound c (sub h)) .leaf _ _ rfl (by decide +kernel) (by decide +kernel)
def n91_4 := job226_91.block.steps[4]
private def n91_4bounds : List (ℕ × ℕ) := [(90,21)]
private def n91_4step : AbelStep := {n91_4 with height:=(685363/1000000)}
theorem n91_4paid : PrimeHeightJob Block16.row job226_91 (bump n91_4) := by
  have identity : bump n91_4 = n91_4step := by
    have h : (bump n91_4).height = n91_4step.height := by decide +kernel
    simp only [bump,n91_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n91_4bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n91_4bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf)) .leaf)) .leaf)) (.cut .leaf .leaf))) (.cut .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n92_0 := job226_92.block.steps[0]
private def n92_0bounds : List (ℕ × ℕ) := [(90,21)]
private def n92_0step : AbelStep := {n92_0 with height:=(172493/250000)}
theorem n92_0paid : PrimeHeightJob Block16.row job226_92 (bump n92_0) := by
  have identity : bump n92_0 = n92_0step := by
    have h : (bump n92_0).height = n92_0step.height := by decide +kernel
    simp only [bump,n92_0step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n92_0bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n92_0bounds) (fun c h => Caps109u1.sound c (sub h)) (.slab (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf) .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
def n92_1 := job226_92.block.steps[1]
private def n92_1bounds : List (ℕ × ℕ) := [(90,21)]
private def n92_1step : AbelStep := {n92_1 with height:=(705471/1000000)}
theorem n92_1paid : PrimeHeightJob Block16.row job226_92 (bump n92_1) := by
  have identity : bump n92_1 = n92_1step := by
    have h : (bump n92_1).height = n92_1step.height := by decide +kernel
    simp only [bump,n92_1step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n92_1bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n92_1bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n92_2 := job226_92.block.steps[2]
private def n92_2bounds : List (ℕ × ℕ) := [(90,21)]
private def n92_2step : AbelStep := {n92_2 with height:=(721081/1000000)}
theorem n92_2paid : PrimeHeightJob Block16.row job226_92 (bump n92_2) := by
  have identity : bump n92_2 = n92_2step := by
    have h : (bump n92_2).height = n92_2step.height := by decide +kernel
    simp only [bump,n92_2step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n92_2bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n92_2bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n92_3 := job226_92.block.steps[3]
private def n92_3bounds : List (ℕ × ℕ) := [(90,21)]
private def n92_3step : AbelStep := {n92_3 with height:=(368433/500000)}
theorem n92_3paid : PrimeHeightJob Block16.row job226_92 (bump n92_3) := by
  have identity : bump n92_3 = n92_3step := by
    have h : (bump n92_3).height = n92_3step.height := by decide +kernel
    simp only [bump,n92_3step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n92_3bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n92_3bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
def n92_4 := job226_92.block.steps[4]
private def n92_4bounds : List (ℕ × ℕ) := [(90,21)]
private def n92_4step : AbelStep := {n92_4 with height:=(150541/200000)}
theorem n92_4paid : PrimeHeightJob Block16.row job226_92 (bump n92_4) := by
  have identity : bump n92_4 = n92_4step := by
    have h : (bump n92_4).height = n92_4step.height := by decide +kernel
    simp only [bump,n92_4step] at h ⊢; rw [h]
  rw [identity]
  have sub := List.Sublist.subset (by decide +kernel : n92_4bounds.Sublist Caps109u1.bounds)
  exact SmoothWheel.cap_paid (domain:=p109.wheel) (blocks:=n92_4bounds) (fun c h => Caps109u1.sound c (sub h)) (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab (.cut .leaf .leaf) .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut (.slab .leaf .leaf) (.slab (.cut .leaf (.slab (.cut .leaf (.slab .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms n92_4paid
end ClosedCusp.Reprice
