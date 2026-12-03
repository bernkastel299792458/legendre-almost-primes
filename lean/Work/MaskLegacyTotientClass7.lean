import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 7 64 ≤ 712145578456732160792699412 :=
  totientPrefix_step totientTable 7 0 64 0 712145578456732160792699412 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 7 128 ≤ 801798762867525004396060274 :=
  totientPrefix_step totientTable 7 64 64 712145578456732160792699412 89653184410792843603360862 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 7 192 ≤ 854678628503835020017294799 :=
  totientPrefix_step totientTable 7 128 64 801798762867525004396060274 52879865636310015621234525 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 7 256 ≤ 890021475977708274697927582 :=
  totientPrefix_step totientTable 7 192 64 854678628503835020017294799 35342847473873254680632783 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 7 320 ≤ 917683307096470425868776829 :=
  totientPrefix_step totientTable 7 256 64 890021475977708274697927582 27661831118762151170849247 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 7 384 ≤ 939336393436363166762528126 :=
  totientPrefix_step totientTable 7 320 64 917683307096470425868776829 21653086339892740893751297 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 7 448 ≤ 960641209509586402957922247 :=
  totientPrefix_step totientTable 7 384 64 939336393436363166762528126 21304816073223236195394121 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 7 512 ≤ 977298824842646223643164872 :=
  totientPrefix_step totientTable 7 448 64 960641209509586402957922247 16657615333059820685242625 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 7 576 ≤ 991129261883163948383385132 :=
  totientPrefix_step totientTable 7 512 64 977298824842646223643164872 13830437040517724740220260 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 7 640 ≤ 1004053546278261435936356606 :=
  totientPrefix_step totientTable 7 576 64 991129261883163948383385132 12924284395097487552971474 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 7 704 ≤ 1016833319603991820647228027 :=
  totientPrefix_step totientTable 7 640 64 1004053546278261435936356606 12779773325730384710871421 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 7 768 ≤ 1026612969561449853800879433 :=
  totientPrefix_step totientTable 7 704 64 1016833319603991820647228027 9779649957458033153651406 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 7 832 ≤ 1036462730401514912198766387 :=
  totientPrefix_step totientTable 7 768 64 1026612969561449853800879433 9849760840065058397886954 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 7 896 ≤ 1045480994477169178013773574 :=
  totientPrefix_step totientTable 7 832 64 1036462730401514912198766387 9018264075654265815007187 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 7 960 ≤ 1054294778037060311030438201 :=
  totientPrefix_step totientTable 7 896 64 1045480994477169178013773574 8813783559891133016664627 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 7 1024 ≤ 1061894679807551154825626727 :=
  totientPrefix_step totientTable 7 960 64 1054294778037060311030438201 7599901770490843795188526 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 7 1088 ≤ 1069162545912226228708652496 :=
  totientPrefix_step totientTable 7 1024 64 1061894679807551154825626727 7267866104675073883025769 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 7 1152 ≤ 1076818739644693068105265955 :=
  totientPrefix_step totientTable 7 1088 64 1069162545912226228708652496 7656193732466839396613459 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 7 1216 ≤ 1083384416168106569093864107 :=
  totientPrefix_step totientTable 7 1152 64 1076818739644693068105265955 6565676523413500988598152 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 7 1280 ≤ 1089675500510688634958851593 :=
  totientPrefix_step totientTable 7 1216 64 1083384416168106569093864107 6291084342582065864987486 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 7 1344 ≤ 1096078266398075580916074684 :=
  totientPrefix_step totientTable 7 1280 64 1089675500510688634958851593 6402765887386945957223091 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 7 1408 ≤ 1102126456334652599777490743 :=
  totientPrefix_step totientTable 7 1344 64 1096078266398075580916074684 6048189936577018861416059 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 7 1472 ≤ 1107410072252868684904222202 :=
  totientPrefix_step totientTable 7 1408 64 1102126456334652599777490743 5283615918216085126731459 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 7 1536 ≤ 1112819427269472614992191890 :=
  totientPrefix_step totientTable 7 1472 64 1107410072252868684904222202 5409355016603930087969688 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 7 1600 ≤ 1118133212193350476510807977 :=
  totientPrefix_step totientTable 7 1536 64 1112819427269472614992191890 5313784923877861518616087 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 7 1664 ≤ 1123066905668476065806869322 :=
  totientPrefix_step totientTable 7 1600 64 1118133212193350476510807977 4933693475125589296061345 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 7 1728 ≤ 1127117664174874556565940130 :=
  totientPrefix_step totientTable 7 1664 64 1123066905668476065806869322 4050758506398490759070808 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 7 1792 ≤ 1131433595844445794717935284 :=
  totientPrefix_step totientTable 7 1728 64 1127117664174874556565940130 4315931669571238151995154 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 7 1856 ≤ 1135637468248463025470773653 :=
  totientPrefix_step totientTable 7 1792 64 1131433595844445794717935284 4203872404017230752838369 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 7 1920 ≤ 1140109438569535357899150049 :=
  totientPrefix_step totientTable 7 1856 64 1135637468248463025470773653 4471970321072332428376396 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 7 1984 ≤ 1144015402795068267117280700 :=
  totientPrefix_step totientTable 7 1920 64 1140109438569535357899150049 3905964225532909218130651 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 7 2048 ≤ 1148212520305650172199374072 :=
  totientPrefix_step totientTable 7 1984 64 1144015402795068267117280700 4197117510581905082093372 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 7 2112 ≤ 1152028955934975278102038099 :=
  totientPrefix_step totientTable 7 2048 64 1148212520305650172199374072 3816435629325105902664027 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 7 2176 ≤ 1155583807365973651371557906 :=
  totientPrefix_step totientTable 7 2112 64 1152028955934975278102038099 3554851430998373269519807 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 7 2240 ≤ 1159318049647812419854837047 :=
  totientPrefix_step totientTable 7 2176 64 1155583807365973651371557906 3734242281838768483279141 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 7 2304 ≤ 1162848611220730673454388387 :=
  totientPrefix_step totientTable 7 2240 64 1159318049647812419854837047 3530561572918253599551340 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 7 2368 ≤ 1166126577749168693596588843 :=
  totientPrefix_step totientTable 7 2304 64 1162848611220730673454388387 3277966528438020142200456 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 7 2432 ≤ 1169683364712235112093962245 :=
  totientPrefix_step totientTable 7 2368 64 1166126577749168693596588843 3556786963066418497373402 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 7 2496 ≤ 1173351084969577344618402797 :=
  totientPrefix_step totientTable 7 2432 64 1169683364712235112093962245 3667720257342232524440552 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 7 2560 ≤ 1176241911441920882375946014 :=
  totientPrefix_step totientTable 7 2496 64 1173351084969577344618402797 2890826472343537757543217 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 7 2624 ≤ 1179323105134279365904662189 :=
  totientPrefix_step totientTable 7 2560 64 1176241911441920882375946014 3081193692358483528716175 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 7 2688 ≤ 1182253194998959102454399770 :=
  totientPrefix_step totientTable 7 2624 64 1179323105134279365904662189 2930089864679736549737581 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 7 2752 ≤ 1185164672289143882141760799 :=
  totientPrefix_step totientTable 7 2688 64 1182253194998959102454399770 2911477290184779687361029 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 7 2816 ≤ 1187958130683684714531066553 :=
  totientPrefix_step totientTable 7 2752 64 1185164672289143882141760799 2793458394540832389305754 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 7 2880 ≤ 1190543372904060748598298350 :=
  totientPrefix_step totientTable 7 2816 64 1187958130683684714531066553 2585242220376034067231797 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 7 2944 ≤ 1193363862847584501706830813 :=
  totientPrefix_step totientTable 7 2880 64 1190543372904060748598298350 2820489943523753108532463 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 7 3008 ≤ 1196136601880185183753062686 :=
  totientPrefix_step totientTable 7 2944 64 1193363862847584501706830813 2772739032600682046231873 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 7 3072 ≤ 1198738907577597539529700577 :=
  totientPrefix_step totientTable 7 3008 64 1196136601880185183753062686 2602305697412355776637891 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 7 3136 ≤ 1201426382008023073938394582 :=
  totientPrefix_step totientTable 7 3072 64 1198738907577597539529700577 2687474430425534408694005 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 7 3200 ≤ 1203811290572917473692120003 :=
  totientPrefix_step totientTable 7 3136 64 1201426382008023073938394582 2384908564894399753725421 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 7 3264 ≤ 1206174428582114511507692013 :=
  totientPrefix_step totientTable 7 3200 64 1203811290572917473692120003 2363138009197037815572010 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 7 3328 ≤ 1208749570667950999932206193 :=
  totientPrefix_step totientTable 7 3264 64 1206174428582114511507692013 2575142085836488424514180 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 7 3392 ≤ 1211218911992988526227708712 :=
  totientPrefix_step totientTable 7 3328 64 1208749570667950999932206193 2469341325037526295502519 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 7 3456 ≤ 1213554737456867371036768017 :=
  totientPrefix_step totientTable 7 3392 64 1211218911992988526227708712 2335825463878844809059305 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 7 3520 ≤ 1215740364783446718642499893 :=
  totientPrefix_step totientTable 7 3456 64 1213554737456867371036768017 2185627326579347605731876 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 7 3584 ≤ 1217862934969842408185118207 :=
  totientPrefix_step totientTable 7 3520 64 1215740364783446718642499893 2122570186395689542618314 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 7 3648 ≤ 1220038103349532049778377624 :=
  totientPrefix_step totientTable 7 3584 64 1217862934969842408185118207 2175168379689641593259417 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 7 3712 ≤ 1222220700710117616198237584 :=
  totientPrefix_step totientTable 7 3648 64 1220038103349532049778377624 2182597360585566419859960 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 7 3776 ≤ 1224025776778938872967228996 :=
  totientPrefix_step totientTable 7 3712 64 1222220700710117616198237584 1805076068821256768991412 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 7 3840 ≤ 1226284806640192565241683378 :=
  totientPrefix_step totientTable 7 3776 64 1224025776778938872967228996 2259029861253692274454382 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 7 3904 ≤ 1228458140087520961029159496 :=
  totientPrefix_step totientTable 7 3840 64 1226284806640192565241683378 2173333447328395787476118 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 7 3968 ≤ 1230559981768854976257688001 :=
  totientPrefix_step totientTable 7 3904 64 1228458140087520961029159496 2101841681334015228528505 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 7 4032 ≤ 1232492022156494938976062149 :=
  totientPrefix_step totientTable 7 3968 64 1230559981768854976257688001 1932040387639962718374148 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 7 4096 ≤ 1234499426588101211998149479 :=
  totientPrefix_step totientTable 7 4032 64 1232492022156494938976062149 2007404431606273022087330 prefix63 (by decide +kernel)
theorem coprimeCap7Bin0 : coprimePrefix 2 7 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 2 (by decide)).trans
  have h : totientPrefixCap totientTable 7 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 7 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin0
theorem coprimeCap7Bin1 : coprimePrefix 4 7 ≤ 362677745884388752411852800/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 4 (by decide)).trans
  have h : totientPrefixCap totientTable 7 4 ≤ 362677745884388752411852800 := totientPrefix_step totientTable 7 0 4 0 362677745884388752411852800 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin1
theorem coprimeCap7Bin2 : coprimePrefix 8 7 ≤ 471481069649705378135408640/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 8 (by decide)).trans
  have h : totientPrefixCap totientTable 7 8 ≤ 471481069649705378135408640 := totientPrefix_step totientTable 7 0 8 0 471481069649705378135408640 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin2
theorem coprimeCap7Bin3 : coprimePrefix 16 7 ≤ 552479099563885532840722432/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 16 (by decide)).trans
  have h : totientPrefixCap totientTable 7 16 ≤ 552479099563885532840722432 := totientPrefix_step totientTable 7 0 16 0 552479099563885532840722432 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin3
theorem coprimeCap7Bin4 : coprimePrefix 32 7 ≤ 630946758769045457217159879/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 32 (by decide)).trans
  have h : totientPrefixCap totientTable 7 32 ≤ 630946758769045457217159879 := totientPrefix_step totientTable 7 0 32 0 630946758769045457217159879 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin4
theorem coprimeCap7Bin5 : coprimePrefix 64 7 ≤ 712145578456732160792699412/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 64 (by decide)).trans
  have h : totientPrefixCap totientTable 7 64 ≤ 712145578456732160792699412 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin5
theorem coprimeCap7Bin6 : coprimePrefix 128 7 ≤ 801798762867525004396060274/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 128 (by decide)).trans
  have h : totientPrefixCap totientTable 7 128 ≤ 801798762867525004396060274 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin6
theorem coprimeCap7Bin7 : coprimePrefix 256 7 ≤ 890021475977708274697927582/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 256 (by decide)).trans
  have h : totientPrefixCap totientTable 7 256 ≤ 890021475977708274697927582 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin7
theorem coprimeCap7Bin8 : coprimePrefix 512 7 ≤ 977298824842646223643164872/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 512 (by decide)).trans
  have h : totientPrefixCap totientTable 7 512 ≤ 977298824842646223643164872 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin8
theorem coprimeCap7Bin9 : coprimePrefix 1024 7 ≤ 1061894679807551154825626727/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 7 1024 ≤ 1061894679807551154825626727 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin9
theorem coprimeCap7Bin10 : coprimePrefix 2048 7 ≤ 1148212520305650172199374072/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 7 2048 ≤ 1148212520305650172199374072 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin10
theorem coprimeCap7Bin11 : coprimePrefix 4096 7 ≤ 1234499426588101211998149479/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 7 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 7 4096 ≤ 1234499426588101211998149479 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap7Bin11
end LegendreP2.Proofs.H28
