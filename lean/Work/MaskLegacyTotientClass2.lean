import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 2 64 ≤ 422115900819012130842681165 :=
  totientPrefix_step totientTable 2 0 64 0 422115900819012130842681165 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 2 128 ≤ 473273869250345415495215568 :=
  totientPrefix_step totientTable 2 64 64 422115900819012130842681165 51157968431333284652534403 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 2 192 ≤ 501423656664879433262603367 :=
  totientPrefix_step totientTable 2 128 64 473273869250345415495215568 28149787414534017767387799 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 2 256 ≤ 524625482949670017715327558 :=
  totientPrefix_step totientTable 2 192 64 501423656664879433262603367 23201826284790584452724191 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 2 320 ≤ 540623414878675090423309576 :=
  totientPrefix_step totientTable 2 256 64 524625482949670017715327558 15997931929005072707982018 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 2 384 ≤ 552838262914646237956800229 :=
  totientPrefix_step totientTable 2 320 64 540623414878675090423309576 12214848035971147533490653 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 2 448 ≤ 564680722759215928391721847 :=
  totientPrefix_step totientTable 2 384 64 552838262914646237956800229 11842459844569690434921618 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 2 512 ≤ 574673989545236551921009148 :=
  totientPrefix_step totientTable 2 448 64 564680722759215928391721847 9993266786020623529287301 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 2 576 ≤ 582528076175150341992415064 :=
  totientPrefix_step totientTable 2 512 64 574673989545236551921009148 7854086629913790071405916 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 2 640 ≤ 589979129905135588770912733 :=
  totientPrefix_step totientTable 2 576 64 582528076175150341992415064 7451053729985246778497669 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 2 704 ≤ 597677399883046674348576989 :=
  totientPrefix_step totientTable 2 640 64 589979129905135588770912733 7698269977911085577664256 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 2 768 ≤ 603991326532202049985124117 :=
  totientPrefix_step totientTable 2 704 64 597677399883046674348576989 6313926649155375636547128 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 2 832 ≤ 609992394533575855797165502 :=
  totientPrefix_step totientTable 2 768 64 603991326532202049985124117 6001068001373805812041385 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 2 896 ≤ 614433398862540750354728460 :=
  totientPrefix_step totientTable 2 832 64 609992394533575855797165502 4441004328964894557562958 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 2 960 ≤ 619751560029633751489515565 :=
  totientPrefix_step totientTable 2 896 64 614433398862540750354728460 5318161167093001134787105 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 2 1024 ≤ 624461604622577186031866627 :=
  totientPrefix_step totientTable 2 960 64 619751560029633751489515565 4710044592943434542351062 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 2 1088 ≤ 628580223017239738013238287 :=
  totientPrefix_step totientTable 2 1024 64 624461604622577186031866627 4118618394662551981371660 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 2 1152 ≤ 632904331234502490688018142 :=
  totientPrefix_step totientTable 2 1088 64 628580223017239738013238287 4324108217262752674779855 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 2 1216 ≤ 636928378920208945831715820 :=
  totientPrefix_step totientTable 2 1152 64 632904331234502490688018142 4024047685706455143697678 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 2 1280 ≤ 640756255611327191940007038 :=
  totientPrefix_step totientTable 2 1216 64 636928378920208945831715820 3827876691118246108291218 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 2 1344 ≤ 644324117198856769049229290 :=
  totientPrefix_step totientTable 2 1280 64 640756255611327191940007038 3567861587529577109222252 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 2 1408 ≤ 647953787475355227096342371 :=
  totientPrefix_step totientTable 2 1344 64 644324117198856769049229290 3629670276498458047113081 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 2 1472 ≤ 650978752266048371550788181 :=
  totientPrefix_step totientTable 2 1408 64 647953787475355227096342371 3024964790693144454445810 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 2 1536 ≤ 654148741969973557207733635 :=
  totientPrefix_step totientTable 2 1472 64 650978752266048371550788181 3169989703925185656945454 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 2 1600 ≤ 657111987211256602140302432 :=
  totientPrefix_step totientTable 2 1536 64 654148741969973557207733635 2963245241283044932568797 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 2 1664 ≤ 660060086506382985509721583 :=
  totientPrefix_step totientTable 2 1600 64 657111987211256602140302432 2948099295126383369419151 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 2 1728 ≤ 662545015129763278125249939 :=
  totientPrefix_step totientTable 2 1664 64 660060086506382985509721583 2484928623380292615528356 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 2 1792 ≤ 665337109644856423479528137 :=
  totientPrefix_step totientTable 2 1728 64 662545015129763278125249939 2792094515093145354278198 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 2 1856 ≤ 667654178836597612903857844 :=
  totientPrefix_step totientTable 2 1792 64 665337109644856423479528137 2317069191741189424329707 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 2 1920 ≤ 669966523430259231435999299 :=
  totientPrefix_step totientTable 2 1856 64 667654178836597612903857844 2312344593661618532141455 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 2 1984 ≤ 672441891414800270919064741 :=
  totientPrefix_step totientTable 2 1920 64 669966523430259231435999299 2475367984541039483065442 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 2 2048 ≤ 674768475143050998385061755 :=
  totientPrefix_step totientTable 2 1984 64 672441891414800270919064741 2326583728250727465997014 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 2 2112 ≤ 677067375321176047337088981 :=
  totientPrefix_step totientTable 2 2048 64 674768475143050998385061755 2298900178125048952027226 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 2 2176 ≤ 679244969378255555036560029 :=
  totientPrefix_step totientTable 2 2112 64 677067375321176047337088981 2177594057079507699471048 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 2 2240 ≤ 681364330036800317016345043 :=
  totientPrefix_step totientTable 2 2176 64 679244969378255555036560029 2119360658544761979785014 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 2 2304 ≤ 683350688300258859311237553 :=
  totientPrefix_step totientTable 2 2240 64 681364330036800317016345043 1986358263458542294892510 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 2 2368 ≤ 685409855047237746591636834 :=
  totientPrefix_step totientTable 2 2304 64 683350688300258859311237553 2059166746978887280399281 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 2 2432 ≤ 687382458334152273415159027 :=
  totientPrefix_step totientTable 2 2368 64 685409855047237746591636834 1972603286914526823522193 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 2 2496 ≤ 689409278499878439906760904 :=
  totientPrefix_step totientTable 2 2432 64 687382458334152273415159027 2026820165726166491601877 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 2 2560 ≤ 690967733555548309172665009 :=
  totientPrefix_step totientTable 2 2496 64 689409278499878439906760904 1558455055669869265904105 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 2 2624 ≤ 692734265543495093261612074 :=
  totientPrefix_step totientTable 2 2560 64 690967733555548309172665009 1766531987946784088947065 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 2 2688 ≤ 694485143372829527865591910 :=
  totientPrefix_step totientTable 2 2624 64 692734265543495093261612074 1750877829334434603979836 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 2 2752 ≤ 696188580328684412720632626 :=
  totientPrefix_step totientTable 2 2688 64 694485143372829527865591910 1703436955854884855040716 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 2 2816 ≤ 697789839595222481687108132 :=
  totientPrefix_step totientTable 2 2752 64 696188580328684412720632626 1601259266538068966475506 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 2 2880 ≤ 699371422324250022626668237 :=
  totientPrefix_step totientTable 2 2816 64 697789839595222481687108132 1581582729027540939560105 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 2 2944 ≤ 700957687201904157679673211 :=
  totientPrefix_step totientTable 2 2880 64 699371422324250022626668237 1586264877654135053004974 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 2 3008 ≤ 702607333043258331419836395 :=
  totientPrefix_step totientTable 2 2944 64 700957687201904157679673211 1649645841354173740163184 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 2 3072 ≤ 704201914088325063707916935 :=
  totientPrefix_step totientTable 2 3008 64 702607333043258331419836395 1594581045066732288080540 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 2 3136 ≤ 705774901678007373714308598 :=
  totientPrefix_step totientTable 2 3072 64 704201914088325063707916935 1572987589682310006391663 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 2 3200 ≤ 707161190509612083366008225 :=
  totientPrefix_step totientTable 2 3136 64 705774901678007373714308598 1386288831604709651699627 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 2 3264 ≤ 708668996121091287079960857 :=
  totientPrefix_step totientTable 2 3200 64 707161190509612083366008225 1507805611479203713952632 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 2 3328 ≤ 710040619278056932443426769 :=
  totientPrefix_step totientTable 2 3264 64 708668996121091287079960857 1371623156965645363465912 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 2 3392 ≤ 711500255804159096183122295 :=
  totientPrefix_step totientTable 2 3328 64 710040619278056932443426769 1459636526102163739695526 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 2 3456 ≤ 712960396909552547947460913 :=
  totientPrefix_step totientTable 2 3392 64 711500255804159096183122295 1460141105393451764338618 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 2 3520 ≤ 714200903444977340939799761 :=
  totientPrefix_step totientTable 2 3456 64 712960396909552547947460913 1240506535424792992338848 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 2 3584 ≤ 715408962798760355312784320 :=
  totientPrefix_step totientTable 2 3520 64 714200903444977340939799761 1208059353783014372984559 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 2 3648 ≤ 716761948443249570295422659 :=
  totientPrefix_step totientTable 2 3584 64 715408962798760355312784320 1352985644489214982638339 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 2 3712 ≤ 718077931457519835723797217 :=
  totientPrefix_step totientTable 2 3648 64 716761948443249570295422659 1315983014270265428374558 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 2 3776 ≤ 719144195706308058527259806 :=
  totientPrefix_step totientTable 2 3712 64 718077931457519835723797217 1066264248788222803462589 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 2 3840 ≤ 720534342387170531129134104 :=
  totientPrefix_step totientTable 2 3776 64 719144195706308058527259806 1390146680862472601874298 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 2 3904 ≤ 721706843337356691399079381 :=
  totientPrefix_step totientTable 2 3840 64 720534342387170531129134104 1172500950186160269945277 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 2 3968 ≤ 722989780369002588302521123 :=
  totientPrefix_step totientTable 2 3904 64 721706843337356691399079381 1282937031645896903441742 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 2 4032 ≤ 724032395431939774893415349 :=
  totientPrefix_step totientTable 2 3968 64 722989780369002588302521123 1042615062937186590894226 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 2 4096 ≤ 725196530156092753744579543 :=
  totientPrefix_step totientTable 2 4032 64 724032395431939774893415349 1164134724152978851164194 prefix63 (by decide +kernel)
theorem coprimeCap2Bin0 : coprimePrefix 2 2 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 2 (by decide)).trans
  have h : totientPrefixCap totientTable 2 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 2 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin0
theorem coprimeCap2Bin1 : coprimePrefix 4 2 ≤ 217606647530633251447111680/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 4 (by decide)).trans
  have h : totientPrefixCap totientTable 2 4 ≤ 217606647530633251447111680 := totientPrefix_step totientTable 2 0 4 0 217606647530633251447111680 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin1
theorem coprimeCap2Bin2 : coprimePrefix 8 2 ≤ 278052938511364710182420480/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 8 (by decide)).trans
  have h : totientPrefixCap totientTable 2 8 ≤ 278052938511364710182420480 := totientPrefix_step totientTable 2 0 8 0 278052938511364710182420480 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin2
theorem coprimeCap2Bin3 : coprimePrefix 16 2 ≤ 322783193837105989646548992/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 16 (by decide)).trans
  have h : totientPrefixCap totientTable 2 16 ≤ 322783193837105989646548992 := totientPrefix_step totientTable 2 0 16 0 322783193837105989646548992 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin3
theorem coprimeCap2Bin4 : coprimePrefix 32 2 ≤ 368609855912670926305919687/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 32 (by decide)).trans
  have h : totientPrefixCap totientTable 2 32 ≤ 368609855912670926305919687 := totientPrefix_step totientTable 2 0 32 0 368609855912670926305919687 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin4
theorem coprimeCap2Bin5 : coprimePrefix 64 2 ≤ 422115900819012130842681165/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 64 (by decide)).trans
  have h : totientPrefixCap totientTable 2 64 ≤ 422115900819012130842681165 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin5
theorem coprimeCap2Bin6 : coprimePrefix 128 2 ≤ 473273869250345415495215568/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 128 (by decide)).trans
  have h : totientPrefixCap totientTable 2 128 ≤ 473273869250345415495215568 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin6
theorem coprimeCap2Bin7 : coprimePrefix 256 2 ≤ 524625482949670017715327558/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 256 (by decide)).trans
  have h : totientPrefixCap totientTable 2 256 ≤ 524625482949670017715327558 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin7
theorem coprimeCap2Bin8 : coprimePrefix 512 2 ≤ 574673989545236551921009148/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 512 (by decide)).trans
  have h : totientPrefixCap totientTable 2 512 ≤ 574673989545236551921009148 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin8
theorem coprimeCap2Bin9 : coprimePrefix 1024 2 ≤ 624461604622577186031866627/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 2 1024 ≤ 624461604622577186031866627 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin9
theorem coprimeCap2Bin10 : coprimePrefix 2048 2 ≤ 674768475143050998385061755/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 2 2048 ≤ 674768475143050998385061755 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin10
theorem coprimeCap2Bin11 : coprimePrefix 4096 2 ≤ 725196530156092753744579543/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 2 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 2 4096 ≤ 725196530156092753744579543 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap2Bin11
end LegendreP2.Proofs.H28
