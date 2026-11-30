import LegendreP2.Proofs.G03.ThresholdCount

/-! I1, L0b §3 step 6. Kernel checks of the additional prime counts in
successive intervals (a,b]. The first interval uses the F8 counting prefix. -/
namespace LegendreP2.Proofs.G03

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem prefix86016 : Nat.primeCounting 86016 = 8363 :=
  joinPrimeCount (d := 1457) primeCount69632 (by decide) (by decide) (by decide +kernel)

private theorem prefix102400 : Nat.primeCounting 102400 = 9805 :=
  joinPrimeCount (d := 1442) prefix86016 (by decide) (by decide) (by decide +kernel)

private theorem prefix118784 : Nat.primeCounting 118784 = 11196 :=
  joinPrimeCount (d := 1391) prefix102400 (by decide) (by decide) (by decide +kernel)

private theorem prefix135168 : Nat.primeCounting 135168 = 12589 :=
  joinPrimeCount (d := 1393) prefix118784 (by decide) (by decide) (by decide +kernel)

private theorem prefix151552 : Nat.primeCounting 151552 = 13982 :=
  joinPrimeCount (d := 1393) prefix135168 (by decide) (by decide) (by decide +kernel)

private theorem prefix167936 : Nat.primeCounting 167936 = 15334 :=
  joinPrimeCount (d := 1352) prefix151552 (by decide) (by decide) (by decide +kernel)

private theorem prefix184320 : Nat.primeCounting 184320 = 16690 :=
  joinPrimeCount (d := 1356) prefix167936 (by decide) (by decide) (by decide +kernel)

private theorem prefix200704 : Nat.primeCounting 200704 = 18038 :=
  joinPrimeCount (d := 1348) prefix184320 (by decide) (by decide) (by decide +kernel)

private theorem prefix217088 : Nat.primeCounting 217088 = 19370 :=
  joinPrimeCount (d := 1332) prefix200704 (by decide) (by decide) (by decide +kernel)

private theorem prefix233472 : Nat.primeCounting 233472 = 20709 :=
  joinPrimeCount (d := 1339) prefix217088 (by decide) (by decide) (by decide +kernel)

private theorem prefix249856 : Nat.primeCounting 249856 = 22031 :=
  joinPrimeCount (d := 1322) prefix233472 (by decide) (by decide) (by decide +kernel)

private theorem prefix266240 : Nat.primeCounting 266240 = 23332 :=
  joinPrimeCount (d := 1301) prefix249856 (by decide) (by decide) (by decide +kernel)

private theorem prefix282624 : Nat.primeCounting 282624 = 24651 :=
  joinPrimeCount (d := 1319) prefix266240 (by decide) (by decide) (by decide +kernel)

private theorem prefix299008 : Nat.primeCounting 299008 = 25919 :=
  joinPrimeCount (d := 1268) prefix282624 (by decide) (by decide) (by decide +kernel)

private theorem prefix315392 : Nat.primeCounting 315392 = 27223 :=
  joinPrimeCount (d := 1304) prefix299008 (by decide) (by decide) (by decide +kernel)

private theorem prefix331776 : Nat.primeCounting 331776 = 28546 :=
  joinPrimeCount (d := 1323) prefix315392 (by decide) (by decide) (by decide +kernel)

private theorem prefix348160 : Nat.primeCounting 348160 = 29828 :=
  joinPrimeCount (d := 1282) prefix331776 (by decide) (by decide) (by decide +kernel)

private theorem prefix364544 : Nat.primeCounting 364544 = 31107 :=
  joinPrimeCount (d := 1279) prefix348160 (by decide) (by decide) (by decide +kernel)

private theorem prefix380928 : Nat.primeCounting 380928 = 32366 :=
  joinPrimeCount (d := 1259) prefix364544 (by decide) (by decide) (by decide +kernel)

private theorem prefix397312 : Nat.primeCounting 397312 = 33647 :=
  joinPrimeCount (d := 1281) prefix380928 (by decide) (by decide) (by decide +kernel)

private theorem prefix413696 : Nat.primeCounting 413696 = 34891 :=
  joinPrimeCount (d := 1244) prefix397312 (by decide) (by decide) (by decide +kernel)

private theorem prefix430080 : Nat.primeCounting 430080 = 36168 :=
  joinPrimeCount (d := 1277) prefix413696 (by decide) (by decide) (by decide +kernel)

private theorem prefix446464 : Nat.primeCounting 446464 = 37450 :=
  joinPrimeCount (d := 1282) prefix430080 (by decide) (by decide) (by decide +kernel)

private theorem prefix462848 : Nat.primeCounting 462848 = 38666 :=
  joinPrimeCount (d := 1216) prefix446464 (by decide) (by decide) (by decide +kernel)

private theorem prefix479232 : Nat.primeCounting 479232 = 39949 :=
  joinPrimeCount (d := 1283) prefix462848 (by decide) (by decide) (by decide +kernel)

private theorem prefix495616 : Nat.primeCounting 495616 = 41202 :=
  joinPrimeCount (d := 1253) prefix479232 (by decide) (by decide) (by decide +kernel)

private theorem prefix512000 : Nat.primeCounting 512000 = 42445 :=
  joinPrimeCount (d := 1243) prefix495616 (by decide) (by decide) (by decide +kernel)

private theorem prefix528384 : Nat.primeCounting 528384 = 43703 :=
  joinPrimeCount (d := 1258) prefix512000 (by decide) (by decide) (by decide +kernel)

private theorem prefix544768 : Nat.primeCounting 544768 = 44930 :=
  joinPrimeCount (d := 1227) prefix528384 (by decide) (by decide) (by decide +kernel)

private theorem prefix561152 : Nat.primeCounting 561152 = 46170 :=
  joinPrimeCount (d := 1240) prefix544768 (by decide) (by decide) (by decide +kernel)

private theorem prefix577536 : Nat.primeCounting 577536 = 47401 :=
  joinPrimeCount (d := 1231) prefix561152 (by decide) (by decide) (by decide +kernel)

private theorem prefix593920 : Nat.primeCounting 593920 = 48640 :=
  joinPrimeCount (d := 1239) prefix577536 (by decide) (by decide) (by decide +kernel)

private theorem prefix610304 : Nat.primeCounting 610304 = 49878 :=
  joinPrimeCount (d := 1238) prefix593920 (by decide) (by decide) (by decide +kernel)

private theorem prefix626688 : Nat.primeCounting 626688 = 51101 :=
  joinPrimeCount (d := 1223) prefix610304 (by decide) (by decide) (by decide +kernel)

private theorem prefix643072 : Nat.primeCounting 643072 = 52297 :=
  joinPrimeCount (d := 1196) prefix626688 (by decide) (by decide) (by decide +kernel)

private theorem prefix659456 : Nat.primeCounting 659456 = 53520 :=
  joinPrimeCount (d := 1223) prefix643072 (by decide) (by decide) (by decide +kernel)

private theorem prefix675840 : Nat.primeCounting 675840 = 54748 :=
  joinPrimeCount (d := 1228) prefix659456 (by decide) (by decide) (by decide +kernel)

private theorem prefix692224 : Nat.primeCounting 692224 = 55969 :=
  joinPrimeCount (d := 1221) prefix675840 (by decide) (by decide) (by decide +kernel)

private theorem prefix708608 : Nat.primeCounting 708608 = 57205 :=
  joinPrimeCount (d := 1236) prefix692224 (by decide) (by decide) (by decide +kernel)

private theorem prefix724992 : Nat.primeCounting 724992 = 58417 :=
  joinPrimeCount (d := 1212) prefix708608 (by decide) (by decide) (by decide +kernel)

private theorem prefix741376 : Nat.primeCounting 741376 = 59627 :=
  joinPrimeCount (d := 1210) prefix724992 (by decide) (by decide) (by decide +kernel)

private theorem prefix757760 : Nat.primeCounting 757760 = 60807 :=
  joinPrimeCount (d := 1180) prefix741376 (by decide) (by decide) (by decide +kernel)

private theorem prefix774144 : Nat.primeCounting 774144 = 62044 :=
  joinPrimeCount (d := 1237) prefix757760 (by decide) (by decide) (by decide +kernel)

private theorem prefix790528 : Nat.primeCounting 790528 = 63247 :=
  joinPrimeCount (d := 1203) prefix774144 (by decide) (by decide) (by decide +kernel)

private theorem prefix806912 : Nat.primeCounting 806912 = 64459 :=
  joinPrimeCount (d := 1212) prefix790528 (by decide) (by decide) (by decide +kernel)

private theorem prefix823296 : Nat.primeCounting 823296 = 65668 :=
  joinPrimeCount (d := 1209) prefix806912 (by decide) (by decide) (by decide +kernel)

private theorem prefix839680 : Nat.primeCounting 839680 = 66867 :=
  joinPrimeCount (d := 1199) prefix823296 (by decide) (by decide) (by decide +kernel)

private theorem prefix856064 : Nat.primeCounting 856064 = 68052 :=
  joinPrimeCount (d := 1185) prefix839680 (by decide) (by decide) (by decide +kernel)

private theorem prefix872448 : Nat.primeCounting 872448 = 69274 :=
  joinPrimeCount (d := 1222) prefix856064 (by decide) (by decide) (by decide +kernel)

private theorem prefix888832 : Nat.primeCounting 888832 = 70474 :=
  joinPrimeCount (d := 1200) prefix872448 (by decide) (by decide) (by decide +kernel)

private theorem prefix905216 : Nat.primeCounting 905216 = 71654 :=
  joinPrimeCount (d := 1180) prefix888832 (by decide) (by decide) (by decide +kernel)

private theorem prefix921600 : Nat.primeCounting 921600 = 72848 :=
  joinPrimeCount (d := 1194) prefix905216 (by decide) (by decide) (by decide +kernel)

private theorem prefix937984 : Nat.primeCounting 937984 = 74046 :=
  joinPrimeCount (d := 1198) prefix921600 (by decide) (by decide) (by decide +kernel)

private theorem prefix954368 : Nat.primeCounting 954368 = 75224 :=
  joinPrimeCount (d := 1178) prefix937984 (by decide) (by decide) (by decide +kernel)

private theorem prefix970752 : Nat.primeCounting 970752 = 76401 :=
  joinPrimeCount (d := 1177) prefix954368 (by decide) (by decide) (by decide +kernel)

private theorem prefix987136 : Nat.primeCounting 987136 = 77584 :=
  joinPrimeCount (d := 1183) prefix970752 (by decide) (by decide) (by decide +kernel)

private theorem prefix1003520 : Nat.primeCounting 1003520 = 78769 :=
  joinPrimeCount (d := 1185) prefix987136 (by decide) (by decide) (by decide +kernel)

private theorem prefix1019904 : Nat.primeCounting 1019904 = 79968 :=
  joinPrimeCount (d := 1199) prefix1003520 (by decide) (by decide) (by decide +kernel)

private theorem prefix1036288 : Nat.primeCounting 1036288 = 81150 :=
  joinPrimeCount (d := 1182) prefix1019904 (by decide) (by decide) (by decide +kernel)

private theorem prefix1052672 : Nat.primeCounting 1052672 = 82314 :=
  joinPrimeCount (d := 1164) prefix1036288 (by decide) (by decide) (by decide +kernel)

private theorem prefix1069056 : Nat.primeCounting 1069056 = 83478 :=
  joinPrimeCount (d := 1164) prefix1052672 (by decide) (by decide) (by decide +kernel)

private theorem prefix1085440 : Nat.primeCounting 1085440 = 84665 :=
  joinPrimeCount (d := 1187) prefix1069056 (by decide) (by decide) (by decide +kernel)

private theorem prefix1101824 : Nat.primeCounting 1101824 = 85846 :=
  joinPrimeCount (d := 1181) prefix1085440 (by decide) (by decide) (by decide +kernel)

private theorem prefix1118208 : Nat.primeCounting 1118208 = 87054 :=
  joinPrimeCount (d := 1208) prefix1101824 (by decide) (by decide) (by decide +kernel)

private theorem prefix1134592 : Nat.primeCounting 1134592 = 88221 :=
  joinPrimeCount (d := 1167) prefix1118208 (by decide) (by decide) (by decide +kernel)

private theorem prefix1150976 : Nat.primeCounting 1150976 = 89378 :=
  joinPrimeCount (d := 1157) prefix1134592 (by decide) (by decide) (by decide +kernel)

private theorem prefix1167360 : Nat.primeCounting 1167360 = 90580 :=
  joinPrimeCount (d := 1202) prefix1150976 (by decide) (by decide) (by decide +kernel)

private theorem prefix1183744 : Nat.primeCounting 1183744 = 91767 :=
  joinPrimeCount (d := 1187) prefix1167360 (by decide) (by decide) (by decide +kernel)

private theorem prefix1200128 : Nat.primeCounting 1200128 = 92943 :=
  joinPrimeCount (d := 1176) prefix1183744 (by decide) (by decide) (by decide +kernel)

private theorem prefix1216512 : Nat.primeCounting 1216512 = 94092 :=
  joinPrimeCount (d := 1149) prefix1200128 (by decide) (by decide) (by decide +kernel)

private theorem prefix1232896 : Nat.primeCounting 1232896 = 95255 :=
  joinPrimeCount (d := 1163) prefix1216512 (by decide) (by decide) (by decide +kernel)

private theorem prefix1249280 : Nat.primeCounting 1249280 = 96416 :=
  joinPrimeCount (d := 1161) prefix1232896 (by decide) (by decide) (by decide +kernel)

private theorem prefix1265664 : Nat.primeCounting 1265664 = 97588 :=
  joinPrimeCount (d := 1172) prefix1249280 (by decide) (by decide) (by decide +kernel)

private theorem prefix1282048 : Nat.primeCounting 1282048 = 98751 :=
  joinPrimeCount (d := 1163) prefix1265664 (by decide) (by decide) (by decide +kernel)

private theorem prefix1298432 : Nat.primeCounting 1298432 = 99915 :=
  joinPrimeCount (d := 1164) prefix1282048 (by decide) (by decide) (by decide +kernel)

private theorem prefix1314816 : Nat.primeCounting 1314816 = 101066 :=
  joinPrimeCount (d := 1151) prefix1298432 (by decide) (by decide) (by decide +kernel)

private theorem prefix1331200 : Nat.primeCounting 1331200 = 102222 :=
  joinPrimeCount (d := 1156) prefix1314816 (by decide) (by decide) (by decide +kernel)

private theorem prefix1347584 : Nat.primeCounting 1347584 = 103388 :=
  joinPrimeCount (d := 1166) prefix1331200 (by decide) (by decide) (by decide +kernel)

private theorem prefix1363968 : Nat.primeCounting 1363968 = 104543 :=
  joinPrimeCount (d := 1155) prefix1347584 (by decide) (by decide) (by decide +kernel)

private theorem prefix1380352 : Nat.primeCounting 1380352 = 105715 :=
  joinPrimeCount (d := 1172) prefix1363968 (by decide) (by decide) (by decide +kernel)

private theorem prefix1396736 : Nat.primeCounting 1396736 = 106870 :=
  joinPrimeCount (d := 1155) prefix1380352 (by decide) (by decide) (by decide +kernel)

private theorem prefix1413120 : Nat.primeCounting 1413120 = 108040 :=
  joinPrimeCount (d := 1170) prefix1396736 (by decide) (by decide) (by decide +kernel)

private theorem prefix1429504 : Nat.primeCounting 1429504 = 109162 :=
  joinPrimeCount (d := 1122) prefix1413120 (by decide) (by decide) (by decide +kernel)

private theorem prefix1445888 : Nat.primeCounting 1445888 = 110337 :=
  joinPrimeCount (d := 1175) prefix1429504 (by decide) (by decide) (by decide +kernel)

private theorem prefix1462272 : Nat.primeCounting 1462272 = 111505 :=
  joinPrimeCount (d := 1168) prefix1445888 (by decide) (by decide) (by decide +kernel)

private theorem prefix1478656 : Nat.primeCounting 1478656 = 112648 :=
  joinPrimeCount (d := 1143) prefix1462272 (by decide) (by decide) (by decide +kernel)

private theorem prefix1495040 : Nat.primeCounting 1495040 = 113827 :=
  joinPrimeCount (d := 1179) prefix1478656 (by decide) (by decide) (by decide +kernel)

private theorem prefix1511424 : Nat.primeCounting 1511424 = 114992 :=
  joinPrimeCount (d := 1165) prefix1495040 (by decide) (by decide) (by decide +kernel)

private theorem prefix1527808 : Nat.primeCounting 1527808 = 116124 :=
  joinPrimeCount (d := 1132) prefix1511424 (by decide) (by decide) (by decide +kernel)

private theorem prefix1544192 : Nat.primeCounting 1544192 = 117251 :=
  joinPrimeCount (d := 1127) prefix1527808 (by decide) (by decide) (by decide +kernel)

private theorem prefix1560576 : Nat.primeCounting 1560576 = 118415 :=
  joinPrimeCount (d := 1164) prefix1544192 (by decide) (by decide) (by decide +kernel)

private theorem prefix1576960 : Nat.primeCounting 1576960 = 119553 :=
  joinPrimeCount (d := 1138) prefix1560576 (by decide) (by decide) (by decide +kernel)

private theorem prefix1593344 : Nat.primeCounting 1593344 = 120669 :=
  joinPrimeCount (d := 1116) prefix1576960 (by decide) (by decide) (by decide +kernel)

private theorem prefix1609728 : Nat.primeCounting 1609728 = 121827 :=
  joinPrimeCount (d := 1158) prefix1593344 (by decide) (by decide) (by decide +kernel)

private theorem prefix1626112 : Nat.primeCounting 1626112 = 122968 :=
  joinPrimeCount (d := 1141) prefix1609728 (by decide) (by decide) (by decide +kernel)

private theorem prefix1642496 : Nat.primeCounting 1642496 = 124107 :=
  joinPrimeCount (d := 1139) prefix1626112 (by decide) (by decide) (by decide +kernel)

private theorem prefix1658880 : Nat.primeCounting 1658880 = 125261 :=
  joinPrimeCount (d := 1154) prefix1642496 (by decide) (by decide) (by decide +kernel)

private theorem prefix1675264 : Nat.primeCounting 1675264 = 126411 :=
  joinPrimeCount (d := 1150) prefix1658880 (by decide) (by decide) (by decide +kernel)

private theorem prefix1691648 : Nat.primeCounting 1691648 = 127546 :=
  joinPrimeCount (d := 1135) prefix1675264 (by decide) (by decide) (by decide +kernel)

private theorem prefix1708032 : Nat.primeCounting 1708032 = 128697 :=
  joinPrimeCount (d := 1151) prefix1691648 (by decide) (by decide) (by decide +kernel)

private theorem prefix1724416 : Nat.primeCounting 1724416 = 129816 :=
  joinPrimeCount (d := 1119) prefix1708032 (by decide) (by decide) (by decide +kernel)

private theorem prefix1740800 : Nat.primeCounting 1740800 = 130960 :=
  joinPrimeCount (d := 1144) prefix1724416 (by decide) (by decide) (by decide +kernel)

private theorem prefix1757184 : Nat.primeCounting 1757184 = 132109 :=
  joinPrimeCount (d := 1149) prefix1740800 (by decide) (by decide) (by decide +kernel)

private theorem prefix1773568 : Nat.primeCounting 1773568 = 133210 :=
  joinPrimeCount (d := 1101) prefix1757184 (by decide) (by decide) (by decide +kernel)

private theorem prefix1789952 : Nat.primeCounting 1789952 = 134354 :=
  joinPrimeCount (d := 1144) prefix1773568 (by decide) (by decide) (by decide +kernel)

private theorem prefix1806336 : Nat.primeCounting 1806336 = 135510 :=
  joinPrimeCount (d := 1156) prefix1789952 (by decide) (by decide) (by decide +kernel)

private theorem prefix1822720 : Nat.primeCounting 1822720 = 136639 :=
  joinPrimeCount (d := 1129) prefix1806336 (by decide) (by decide) (by decide +kernel)

private theorem prefix1839104 : Nat.primeCounting 1839104 = 137778 :=
  joinPrimeCount (d := 1139) prefix1822720 (by decide) (by decide) (by decide +kernel)

private theorem prefix1855488 : Nat.primeCounting 1855488 = 138931 :=
  joinPrimeCount (d := 1153) prefix1839104 (by decide) (by decide) (by decide +kernel)

private theorem prefix1871872 : Nat.primeCounting 1871872 = 140085 :=
  joinPrimeCount (d := 1154) prefix1855488 (by decide) (by decide) (by decide +kernel)

private theorem prefix1888256 : Nat.primeCounting 1888256 = 141218 :=
  joinPrimeCount (d := 1133) prefix1871872 (by decide) (by decide) (by decide +kernel)

private theorem prefix1904640 : Nat.primeCounting 1904640 = 142341 :=
  joinPrimeCount (d := 1123) prefix1888256 (by decide) (by decide) (by decide +kernel)

private theorem prefix1921024 : Nat.primeCounting 1921024 = 143489 :=
  joinPrimeCount (d := 1148) prefix1904640 (by decide) (by decide) (by decide +kernel)

private theorem prefix1937408 : Nat.primeCounting 1937408 = 144622 :=
  joinPrimeCount (d := 1133) prefix1921024 (by decide) (by decide) (by decide +kernel)

private theorem prefix1953792 : Nat.primeCounting 1953792 = 145760 :=
  joinPrimeCount (d := 1138) prefix1937408 (by decide) (by decide) (by decide +kernel)

private theorem prefix1970176 : Nat.primeCounting 1970176 = 146867 :=
  joinPrimeCount (d := 1107) prefix1953792 (by decide) (by decide) (by decide +kernel)

private theorem prefix1986560 : Nat.primeCounting 1986560 = 147989 :=
  joinPrimeCount (d := 1122) prefix1970176 (by decide) (by decide) (by decide +kernel)

private theorem prefix2002944 : Nat.primeCounting 2002944 = 149135 :=
  joinPrimeCount (d := 1146) prefix1986560 (by decide) (by decide) (by decide +kernel)

private theorem prefix2019328 : Nat.primeCounting 2019328 = 150284 :=
  joinPrimeCount (d := 1149) prefix2002944 (by decide) (by decide) (by decide +kernel)

private theorem prefix2035712 : Nat.primeCounting 2035712 = 151423 :=
  joinPrimeCount (d := 1139) prefix2019328 (by decide) (by decide) (by decide +kernel)

private theorem prefix2052096 : Nat.primeCounting 2052096 = 152526 :=
  joinPrimeCount (d := 1103) prefix2035712 (by decide) (by decide) (by decide +kernel)

private theorem prefix2068480 : Nat.primeCounting 2068480 = 153659 :=
  joinPrimeCount (d := 1133) prefix2052096 (by decide) (by decide) (by decide +kernel)

private theorem prefix2084864 : Nat.primeCounting 2084864 = 154765 :=
  joinPrimeCount (d := 1106) prefix2068480 (by decide) (by decide) (by decide +kernel)

private theorem prefix2101248 : Nat.primeCounting 2101248 = 155899 :=
  joinPrimeCount (d := 1134) prefix2084864 (by decide) (by decide) (by decide +kernel)

private theorem prefix2117632 : Nat.primeCounting 2117632 = 157032 :=
  joinPrimeCount (d := 1133) prefix2101248 (by decide) (by decide) (by decide +kernel)

private theorem prefix2134016 : Nat.primeCounting 2134016 = 158150 :=
  joinPrimeCount (d := 1118) prefix2117632 (by decide) (by decide) (by decide +kernel)

private theorem prefix2150400 : Nat.primeCounting 2150400 = 159272 :=
  joinPrimeCount (d := 1122) prefix2134016 (by decide) (by decide) (by decide +kernel)

private theorem prefix2166784 : Nat.primeCounting 2166784 = 160409 :=
  joinPrimeCount (d := 1137) prefix2150400 (by decide) (by decide) (by decide +kernel)

private theorem prefix2183168 : Nat.primeCounting 2183168 = 161522 :=
  joinPrimeCount (d := 1113) prefix2166784 (by decide) (by decide) (by decide +kernel)

private theorem prefix2199552 : Nat.primeCounting 2199552 = 162636 :=
  joinPrimeCount (d := 1114) prefix2183168 (by decide) (by decide) (by decide +kernel)

private theorem prefix2215936 : Nat.primeCounting 2215936 = 163755 :=
  joinPrimeCount (d := 1119) prefix2199552 (by decide) (by decide) (by decide +kernel)

private theorem prefix2232320 : Nat.primeCounting 2232320 = 164872 :=
  joinPrimeCount (d := 1117) prefix2215936 (by decide) (by decide) (by decide +kernel)

private theorem prefix2248704 : Nat.primeCounting 2248704 = 165999 :=
  joinPrimeCount (d := 1127) prefix2232320 (by decide) (by decide) (by decide +kernel)

private theorem prefix2265088 : Nat.primeCounting 2265088 = 167127 :=
  joinPrimeCount (d := 1128) prefix2248704 (by decide) (by decide) (by decide +kernel)

theorem thresholdPrimeCount : Nat.primeCounting 2278383 = 168064 :=
  joinPrimeCount (d := 937) prefix2265088 (by decide) (by decide) (by decide +kernel)

end LegendreP2.Proofs.G03
