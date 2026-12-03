import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 1 64 ≤ 790725756731683057148600852 :=
  totientPrefix_step totientTable 1 0 64 0 790725756731683057148600852 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 1 128 ≤ 895389770069357546337896733 :=
  totientPrefix_step totientTable 1 64 64 790725756731683057148600852 104664013337674489189295881 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 1 192 ≤ 955144638093981059184985573 :=
  totientPrefix_step totientTable 1 128 64 895389770069357546337896733 59754868024623512847088840 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 1 256 ≤ 997899352200015433210543126 :=
  totientPrefix_step totientTable 1 192 64 955144638093981059184985573 42754714106034374025557553 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 1 320 ≤ 1029763639739342723893466225 :=
  totientPrefix_step totientTable 1 256 64 997899352200015433210543126 31864287539327290682923099 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 1 384 ≤ 1054261919579525671219403596 :=
  totientPrefix_step totientTable 1 320 64 1029763639739342723893466225 24498279840182947325937371 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 1 448 ≤ 1079332139252375096423372155 :=
  totientPrefix_step totientTable 1 384 64 1054261919579525671219403596 25070219672849425203968559 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 1 512 ≤ 1099299472494906569636336706 :=
  totientPrefix_step totientTable 1 448 64 1079332139252375096423372155 19967333242531473212964551 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 1 576 ≤ 1115723417062973627050499277 :=
  totientPrefix_step totientTable 1 512 64 1099299472494906569636336706 16423944568067057414162571 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 1 640 ≤ 1130602544783810679194222309 :=
  totientPrefix_step totientTable 1 576 64 1115723417062973627050499277 14879127720837052143723032 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 1 704 ≤ 1144898585577741296269746346 :=
  totientPrefix_step totientTable 1 640 64 1130602544783810679194222309 14296040793930617075524037 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 1 768 ≤ 1156829589446848287941924346 :=
  totientPrefix_step totientTable 1 704 64 1144898585577741296269746346 11931003869106991672178000 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 1 832 ≤ 1169198757830753461916879409 :=
  totientPrefix_step totientTable 1 768 64 1156829589446848287941924346 12369168383905173974955063 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 1 896 ≤ 1179114121621756678746450307 :=
  totientPrefix_step totientTable 1 832 64 1169198757830753461916879409 9915363791003216829570898 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 1 960 ≤ 1189449576707873388888949411 :=
  totientPrefix_step totientTable 1 896 64 1179114121621756678746450307 10335455086116710142499104 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 1 1024 ≤ 1199135594167813737952875775 :=
  totientPrefix_step totientTable 1 960 64 1189449576707873388888949411 9686017459940349063926364 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 1 1088 ≤ 1206929506372375177503814233 :=
  totientPrefix_step totientTable 1 1024 64 1199135594167813737952875775 7793912204561439550938458 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 1 1152 ≤ 1215432407409652832680433206 :=
  totientPrefix_step totientTable 1 1088 64 1206929506372375177503814233 8502901037277655176618973 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 1 1216 ≤ 1223259191145532343798857626 :=
  totientPrefix_step totientTable 1 1152 64 1215432407409652832680433206 7826783735879511118424420 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 1 1280 ≤ 1230735385516462780710919771 :=
  totientPrefix_step totientTable 1 1216 64 1223259191145532343798857626 7476194370930436912062145 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 1 1344 ≤ 1238524704482048084252290518 :=
  totientPrefix_step totientTable 1 1280 64 1230735385516462780710919771 7789318965585303541370747 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 1 1408 ≤ 1245631187358401901444919360 :=
  totientPrefix_step totientTable 1 1344 64 1238524704482048084252290518 7106482876353817192628842 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 1 1472 ≤ 1251679073537416842826052487 :=
  totientPrefix_step totientTable 1 1408 64 1245631187358401901444919360 6047886179014941381133127 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 1 1536 ≤ 1258140068502175607192857752 :=
  totientPrefix_step totientTable 1 1472 64 1251679073537416842826052487 6460994964758764366805265 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 1 1600 ≤ 1264347372359054114701040718 :=
  totientPrefix_step totientTable 1 1536 64 1258140068502175607192857752 6207303856878507508182966 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 1 1664 ≤ 1270052481039958841306887085 :=
  totientPrefix_step totientTable 1 1600 64 1264347372359054114701040718 5705108680904726605846367 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 1 1728 ≤ 1274607805224571841161283441 :=
  totientPrefix_step totientTable 1 1664 64 1270052481039958841306887085 4555324184612999854396356 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 1 1792 ≤ 1279770508507397173834256597 :=
  totientPrefix_step totientTable 1 1728 64 1274607805224571841161283441 5162703282825332672973156 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 1 1856 ≤ 1284751183590547121174038831 :=
  totientPrefix_step totientTable 1 1792 64 1279770508507397173834256597 4980675083149947339782234 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 1 1920 ≤ 1289718083459892982925514864 :=
  totientPrefix_step totientTable 1 1856 64 1284751183590547121174038831 4966899869345861751476033 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 1 1984 ≤ 1294321758871086482608048538 :=
  totientPrefix_step totientTable 1 1920 64 1289718083459892982925514864 4603675411193499682533674 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 1 2048 ≤ 1299230079765628184416928382 :=
  totientPrefix_step totientTable 1 1984 64 1294321758871086482608048538 4908320894541701808879844 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 1 2112 ≤ 1303488489919720007644087812 :=
  totientPrefix_step totientTable 1 2048 64 1299230079765628184416928382 4258410154091823227159430 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 1 2176 ≤ 1307825192395495293049798316 :=
  totientPrefix_step totientTable 1 2112 64 1303488489919720007644087812 4336702475775285405710504 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 1 2240 ≤ 1312265267497224157499633248 :=
  totientPrefix_step totientTable 1 2176 64 1307825192395495293049798316 4440075101728864449834932 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 1 2304 ≤ 1316255019534761349999255695 :=
  totientPrefix_step totientTable 1 2240 64 1312265267497224157499633248 3989752037537192499622447 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 1 2368 ≤ 1320217684622381306103910353 :=
  totientPrefix_step totientTable 1 2304 64 1316255019534761349999255695 3962665087619956104654658 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 1 2432 ≤ 1324310837254361219246874847 :=
  totientPrefix_step totientTable 1 2368 64 1320217684622381306103910353 4093152631979913142964494 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 1 2496 ≤ 1328411512304505802453322709 :=
  totientPrefix_step totientTable 1 2432 64 1324310837254361219246874847 4100675050144583206447862 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 1 2560 ≤ 1331723989166875501112672047 :=
  totientPrefix_step totientTable 1 2496 64 1328411512304505802453322709 3312476862369698659349338 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 1 2624 ≤ 1335456750119128375494766169 :=
  totientPrefix_step totientTable 1 2560 64 1331723989166875501112672047 3732760952252874382094122 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 1 2688 ≤ 1338809260571686296914821200 :=
  totientPrefix_step totientTable 1 2624 64 1335456750119128375494766169 3352510452557921420055031 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 1 2752 ≤ 1342322526205238377929294616 :=
  totientPrefix_step totientTable 1 2688 64 1338809260571686296914821200 3513265633552081014473416 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 1 2816 ≤ 1345743627070577708783450503 :=
  totientPrefix_step totientTable 1 2752 64 1342322526205238377929294616 3421100865339330854155887 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 1 2880 ≤ 1348762462783446244654355514 :=
  totientPrefix_step totientTable 1 2816 64 1345743627070577708783450503 3018835712868535870905011 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 1 2944 ≤ 1351936439467952529230461392 :=
  totientPrefix_step totientTable 1 2880 64 1348762462783446244654355514 3173976684506284576105878 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 1 3008 ≤ 1355155329695887181567358642 :=
  totientPrefix_step totientTable 1 2944 64 1351936439467952529230461392 3218890227934652336897250 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 1 3072 ≤ 1358350656058298620915650570 :=
  totientPrefix_step totientTable 1 3008 64 1355155329695887181567358642 3195326362411439348291928 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 1 3136 ≤ 1361533250259620807764715047 :=
  totientPrefix_step totientTable 1 3072 64 1358350656058298620915650570 3182594201322186849064477 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 1 3200 ≤ 1364273177720868685506310657 :=
  totientPrefix_step totientTable 1 3136 64 1361533250259620807764715047 2739927461247877741595610 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 1 3264 ≤ 1367052219859187494275925594 :=
  totientPrefix_step totientTable 1 3200 64 1364273177720868685506310657 2779042138318808769614937 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 1 3328 ≤ 1370100705784439917953148352 :=
  totientPrefix_step totientTable 1 3264 64 1367052219859187494275925594 3048485925252423677222758 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 1 3392 ≤ 1372878932791010180498326241 :=
  totientPrefix_step totientTable 1 3328 64 1370100705784439917953148352 2778227006570262545177889 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 1 3456 ≤ 1375505412039315826072710852 :=
  totientPrefix_step totientTable 1 3392 64 1372878932791010180498326241 2626479248305645574384611 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 1 3520 ≤ 1378168499079695189690449068 :=
  totientPrefix_step totientTable 1 3456 64 1375505412039315826072710852 2663087040379363617738216 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 1 3584 ≤ 1380746072443616778792312457 :=
  totientPrefix_step totientTable 1 3520 64 1378168499079695189690449068 2577573363921589101863389 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 1 3648 ≤ 1383244294746479494108525374 :=
  totientPrefix_step totientTable 1 3584 64 1380746072443616778792312457 2498222302862715316212917 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 1 3712 ≤ 1385732110294117448627655061 :=
  totientPrefix_step totientTable 1 3648 64 1383244294746479494108525374 2487815547637954519129687 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 1 3776 ≤ 1387940096534573029451693035 :=
  totientPrefix_step totientTable 1 3712 64 1385732110294117448627655061 2207986240455580824037974 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 1 3840 ≤ 1390500865817429762565133403 :=
  totientPrefix_step totientTable 1 3776 64 1387940096534573029451693035 2560769282856733113440368 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 1 3904 ≤ 1392937215554021782441126985 :=
  totientPrefix_step totientTable 1 3840 64 1390500865817429762565133403 2436349736592019875993582 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 1 3968 ≤ 1395431671783802859221585864 :=
  totientPrefix_step totientTable 1 3904 64 1392937215554021782441126985 2494456229781076780458879 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 1 4032 ≤ 1397680232470355597039959788 :=
  totientPrefix_step totientTable 1 3968 64 1395431671783802859221585864 2248560686552737818373924 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 1 4096 ≤ 1399965005299143752129641298 :=
  totientPrefix_step totientTable 1 4032 64 1397680232470355597039959788 2284772828788155089681510 prefix63 (by decide +kernel)
theorem coprimeCap1Bin0 : coprimePrefix 2 1 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 2 (by decide)).trans
  have h : totientPrefixCap totientTable 1 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 1 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin0
theorem coprimeCap1Bin1 : coprimePrefix 4 1 ≤ 362677745884388752411852800/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 4 (by decide)).trans
  have h : totientPrefixCap totientTable 1 4 ≤ 362677745884388752411852800 := totientPrefix_step totientTable 1 0 4 0 362677745884388752411852800 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin1
theorem coprimeCap1Bin2 : coprimePrefix 8 1 ≤ 495659586041997961629532160/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 8 (by decide)).trans
  have h : totientPrefixCap totientTable 1 8 ≤ 495659586041997961629532160 := totientPrefix_step totientTable 1 0 8 0 495659586041997961629532160 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin2
theorem coprimeCap1Bin3 : coprimePrefix 16 1 ≤ 600836132348470699828969472/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 16 (by decide)).trans
  have h : totientPrefixCap totientTable 1 16 ≤ 600836132348470699828969472 := totientPrefix_step totientTable 1 0 16 0 600836132348470699828969472 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin3
theorem coprimeCap1Bin4 : coprimePrefix 32 1 ≤ 691393049749776915952468679/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 32 (by decide)).trans
  have h : totientPrefixCap totientTable 1 32 ≤ 691393049749776915952468679 := totientPrefix_step totientTable 1 0 32 0 691393049749776915952468679 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin4
theorem coprimeCap1Bin5 : coprimePrefix 64 1 ≤ 790725756731683057148600852/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 64 (by decide)).trans
  have h : totientPrefixCap totientTable 1 64 ≤ 790725756731683057148600852 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin5
theorem coprimeCap1Bin6 : coprimePrefix 128 1 ≤ 895389770069357546337896733/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 128 (by decide)).trans
  have h : totientPrefixCap totientTable 1 128 ≤ 895389770069357546337896733 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin6
theorem coprimeCap1Bin7 : coprimePrefix 256 1 ≤ 997899352200015433210543126/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 256 (by decide)).trans
  have h : totientPrefixCap totientTable 1 256 ≤ 997899352200015433210543126 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin7
theorem coprimeCap1Bin8 : coprimePrefix 512 1 ≤ 1099299472494906569636336706/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 512 (by decide)).trans
  have h : totientPrefixCap totientTable 1 512 ≤ 1099299472494906569636336706 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin8
theorem coprimeCap1Bin9 : coprimePrefix 1024 1 ≤ 1199135594167813737952875775/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 1 1024 ≤ 1199135594167813737952875775 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin9
theorem coprimeCap1Bin10 : coprimePrefix 2048 1 ≤ 1299230079765628184416928382/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 1 2048 ≤ 1299230079765628184416928382 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin10
theorem coprimeCap1Bin11 : coprimePrefix 4096 1 ≤ 1399965005299143752129641298/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 1 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 1 4096 ≤ 1399965005299143752129641298 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap1Bin11
end LegendreP2.Proofs.H28
