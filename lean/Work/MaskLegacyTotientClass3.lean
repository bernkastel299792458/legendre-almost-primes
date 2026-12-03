import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 3 64 ≤ 563346958825831553205947582 :=
  totientPrefix_step totientTable 3 0 64 0 563346958825831553205947582 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 3 128 ≤ 630993506563552900360652728 :=
  totientPrefix_step totientTable 3 64 64 563346958825831553205947582 67646547737721347154705146 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 3 192 ≤ 673471158681065282582011780 :=
  totientPrefix_step totientTable 3 128 64 630993506563552900360652728 42477652117512382221359052 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 3 256 ≤ 700564635499931943646580573 :=
  totientPrefix_step totientTable 3 192 64 673471158681065282582011780 27093476818866661064568793 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 3 320 ≤ 722698901047730662278577935 :=
  totientPrefix_step totientTable 3 256 64 700564635499931943646580573 22134265547798718631997362 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 3 384 ≤ 738765166297749221039077225 :=
  totientPrefix_step totientTable 3 320 64 722698901047730662278577935 16066265250018558760499290 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 3 448 ≤ 755150777339730655915267910 :=
  totientPrefix_step totientTable 3 384 64 738765166297749221039077225 16385611041981434876190685 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 3 512 ≤ 767974066114478078463162660 :=
  totientPrefix_step totientTable 3 448 64 755150777339730655915267910 12823288774747422547894750 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 3 576 ≤ 778987837722440985759493373 :=
  totientPrefix_step totientTable 3 512 64 767974066114478078463162660 11013771607962907296330713 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 3 640 ≤ 788927199616674995003509364 :=
  totientPrefix_step totientTable 3 576 64 778987837722440985759493373 9939361894234009244015991 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 3 704 ≤ 797904405003958280512331882 :=
  totientPrefix_step totientTable 3 640 64 788927199616674995003509364 8977205387283285508822518 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 3 768 ≤ 806547271696882316118634037 :=
  totientPrefix_step totientTable 3 704 64 797904405003958280512331882 8642866692924035606302155 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 3 832 ≤ 815106647499494001270460155 :=
  totientPrefix_step totientTable 3 768 64 806547271696882316118634037 8559375802611685151826118 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 3 896 ≤ 821374616673805304073291055 :=
  totientPrefix_step totientTable 3 832 64 815106647499494001270460155 6267969174311302802830900 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 3 960 ≤ 828100126184008057749660415 :=
  totientPrefix_step totientTable 3 896 64 821374616673805304073291055 6725509510202753676369360 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 3 1024 ≤ 834885025620902366701464718 :=
  totientPrefix_step totientTable 3 960 64 828100126184008057749660415 6784899436894308951804303 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 3 1088 ≤ 840360929656444676160051119 :=
  totientPrefix_step totientTable 3 1024 64 834885025620902366701464718 5475904035542309458586401 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 3 1152 ≤ 846049824260778222160894559 :=
  totientPrefix_step totientTable 3 1088 64 840360929656444676160051119 5688894604333546000843440 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 3 1216 ≤ 851268669717551379264394087 :=
  totientPrefix_step totientTable 3 1152 64 846049824260778222160894559 5218845456773157103499528 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 3 1280 ≤ 855956290025614710270775350 :=
  totientPrefix_step totientTable 3 1216 64 851268669717551379264394087 4687620308063331006381263 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 3 1344 ≤ 860949315812182756294656521 :=
  totientPrefix_step totientTable 3 1280 64 855956290025614710270775350 4993025786568046023881171 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 3 1408 ≤ 865696360421525950565202915 :=
  totientPrefix_step totientTable 3 1344 64 860949315812182756294656521 4747044609343194270546394 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 3 1472 ≤ 869912526165745847109704310 :=
  totientPrefix_step totientTable 3 1408 64 865696360421525950565202915 4216165744219896544501395 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 3 1536 ≤ 874153035444936567961276372 :=
  totientPrefix_step totientTable 3 1472 64 869912526165745847109704310 4240509279190720851572062 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 3 1600 ≤ 878199453670600077978720778 :=
  totientPrefix_step totientTable 3 1536 64 874153035444936567961276372 4046418225663510017444406 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 3 1664 ≤ 882197382089709721498955949 :=
  totientPrefix_step totientTable 3 1600 64 878199453670600077978720778 3997928419109643520235171 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 3 1728 ≤ 885113886363351348281536699 :=
  totientPrefix_step totientTable 3 1664 64 882197382089709721498955949 2916504273641626782580750 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 3 1792 ≤ 888733148993845924089363869 :=
  totientPrefix_step totientTable 3 1728 64 885113886363351348281536699 3619262630494575807827170 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 3 1856 ≤ 891882388247669278397197754 :=
  totientPrefix_step totientTable 3 1792 64 888733148993845924089363869 3149239253823354307833885 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 3 1920 ≤ 895254483651555485423760120 :=
  totientPrefix_step totientTable 3 1856 64 891882388247669278397197754 3372095403886207026562366 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 3 1984 ≤ 898408942588441312506124681 :=
  totientPrefix_step totientTable 3 1920 64 895254483651555485423760120 3154458936885827082364561 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 3 2048 ≤ 901617315998701563284596340 :=
  totientPrefix_step totientTable 3 1984 64 898408942588441312506124681 3208373410260250778471659 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 3 2112 ≤ 904536287417740867387921803 :=
  totientPrefix_step totientTable 3 2048 64 901617315998701563284596340 2918971419039304103325463 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 3 2176 ≤ 907501345615588989932451973 :=
  totientPrefix_step totientTable 3 2112 64 904536287417740867387921803 2965058197848122544530170 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 3 2240 ≤ 910328487461067744252632186 :=
  totientPrefix_step totientTable 3 2176 64 907501345615588989932451973 2827141845478754320180213 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 3 2304 ≤ 912981383686320191939938601 :=
  totientPrefix_step totientTable 3 2240 64 910328487461067744252632186 2652896225252447687306415 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 3 2368 ≤ 915647504518967693261902743 :=
  totientPrefix_step totientTable 3 2304 64 912981383686320191939938601 2666120832647501321964142 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 3 2432 ≤ 918215918435806937749262096 :=
  totientPrefix_step totientTable 3 2368 64 915647504518967693261902743 2568413916839244487359353 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 3 2496 ≤ 920858188554758801818092549 :=
  totientPrefix_step totientTable 3 2432 64 918215918435806937749262096 2642270118951864068830453 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 3 2560 ≤ 923451912576709956043546813 :=
  totientPrefix_step totientTable 3 2496 64 920858188554758801818092549 2593724021951154225454264 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 3 2624 ≤ 925919986438572061909908519 :=
  totientPrefix_step totientTable 3 2560 64 923451912576709956043546813 2468073861862105866361706 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 3 2688 ≤ 928121952234783644878175585 :=
  totientPrefix_step totientTable 3 2624 64 925919986438572061909908519 2201965796211582968267066 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 3 2752 ≤ 930265539753977891878862285 :=
  totientPrefix_step totientTable 3 2688 64 928121952234783644878175585 2143587519194247000686700 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 3 2816 ≤ 932598763074541875360354136 :=
  totientPrefix_step totientTable 3 2752 64 930265539753977891878862285 2333223320563983481491851 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 3 2880 ≤ 934712399691442215779525211 :=
  totientPrefix_step totientTable 3 2816 64 932598763074541875360354136 2113636616900340419171075 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 3 2944 ≤ 936891661154139849906192885 :=
  totientPrefix_step totientTable 3 2880 64 934712399691442215779525211 2179261462697634126667674 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 3 3008 ≤ 938898941712498848294603289 :=
  totientPrefix_step totientTable 3 2944 64 936891661154139849906192885 2007280558358998388410404 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 3 3072 ≤ 940908143247847437564918108 :=
  totientPrefix_step totientTable 3 3008 64 938898941712498848294603289 2009201535348589270314819 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 3 3136 ≤ 943069706366011441308176246 :=
  totientPrefix_step totientTable 3 3072 64 940908143247847437564918108 2161563118164003743258138 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 3 3200 ≤ 944926473039868414597177101 :=
  totientPrefix_step totientTable 3 3136 64 943069706366011441308176246 1856766673856973289000855 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 3 3264 ≤ 946871755030965156195899925 :=
  totientPrefix_step totientTable 3 3200 64 944926473039868414597177101 1945281991096741598722824 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 3 3328 ≤ 948818192825638628384295320 :=
  totientPrefix_step totientTable 3 3264 64 946871755030965156195899925 1946437794673472188395395 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 3 3392 ≤ 950613416711700805899332361 :=
  totientPrefix_step totientTable 3 3328 64 948818192825638628384295320 1795223886062177515037041 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 3 3456 ≤ 952480499908926714992263453 :=
  totientPrefix_step totientTable 3 3392 64 950613416711700805899332361 1867083197225909092931092 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 3 3520 ≤ 954256509978977727188588899 :=
  totientPrefix_step totientTable 3 3456 64 952480499908926714992263453 1776010070051012196325446 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 3 3584 ≤ 955947880282390209485343742 :=
  totientPrefix_step totientTable 3 3520 64 954256509978977727188588899 1691370303412482296754843 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 3 3648 ≤ 957609959887703804476328205 :=
  totientPrefix_step totientTable 3 3584 64 955947880282390209485343742 1662079605313594990984463 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 3 3712 ≤ 959287002666308186138807330 :=
  totientPrefix_step totientTable 3 3648 64 957609959887703804476328205 1677042778604381662479125 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 3 3776 ≤ 960726326938965415294687789 :=
  totientPrefix_step totientTable 3 3712 64 959287002666308186138807330 1439324272657229155880459 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 3 3840 ≤ 962522720804622407429745594 :=
  totientPrefix_step totientTable 3 3776 64 960726326938965415294687789 1796393865656992135057805 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 3 3904 ≤ 964059725037618403003867111 :=
  totientPrefix_step totientTable 3 3840 64 962522720804622407429745594 1537004232995995574121517 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 3 3968 ≤ 965656845938293211330205518 :=
  totientPrefix_step totientTable 3 3904 64 964059725037618403003867111 1597120900674808326338407 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 3 4032 ≤ 967205574564264218892631388 :=
  totientPrefix_step totientTable 3 3968 64 965656845938293211330205518 1548728625971007562425870 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 3 4096 ≤ 968727320195425133115248798 :=
  totientPrefix_step totientTable 3 4032 64 967205574564264218892631388 1521745631160914222617410 prefix63 (by decide +kernel)
theorem coprimeCap3Bin0 : coprimePrefix 2 3 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 2 (by decide)).trans
  have h : totientPrefixCap totientTable 3 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 3 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin0
theorem coprimeCap3Bin1 : coprimePrefix 4 3 ≤ 290142196707511001929482240/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 4 (by decide)).trans
  have h : totientPrefixCap totientTable 3 4 ≤ 290142196707511001929482240 := totientPrefix_step totientTable 3 0 4 0 290142196707511001929482240 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin1
theorem coprimeCap3Bin2 : coprimePrefix 8 3 ≤ 350588487688242460664791040/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 8 (by decide)).trans
  have h : totientPrefixCap totientTable 3 8 ≤ 350588487688242460664791040 := totientPrefix_step totientTable 3 0 8 0 350588487688242460664791040 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin2
theorem coprimeCap3Bin3 : coprimePrefix 16 3 ≤ 437631146700495761243635712/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 16 (by decide)).trans
  have h : totientPrefixCap totientTable 3 16 ≤ 437631146700495761243635712 := totientPrefix_step totientTable 3 0 16 0 437631146700495761243635712 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin3
theorem coprimeCap3Bin4 : coprimePrefix 32 3 ≤ 497964918611436247999480519/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 32 (by decide)).trans
  have h : totientPrefixCap totientTable 3 32 ≤ 497964918611436247999480519 := totientPrefix_step totientTable 3 0 32 0 497964918611436247999480519 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin4
theorem coprimeCap3Bin5 : coprimePrefix 64 3 ≤ 563346958825831553205947582/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 64 (by decide)).trans
  have h : totientPrefixCap totientTable 3 64 ≤ 563346958825831553205947582 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin5
theorem coprimeCap3Bin6 : coprimePrefix 128 3 ≤ 630993506563552900360652728/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 128 (by decide)).trans
  have h : totientPrefixCap totientTable 3 128 ≤ 630993506563552900360652728 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin6
theorem coprimeCap3Bin7 : coprimePrefix 256 3 ≤ 700564635499931943646580573/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 256 (by decide)).trans
  have h : totientPrefixCap totientTable 3 256 ≤ 700564635499931943646580573 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin7
theorem coprimeCap3Bin8 : coprimePrefix 512 3 ≤ 767974066114478078463162660/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 512 (by decide)).trans
  have h : totientPrefixCap totientTable 3 512 ≤ 767974066114478078463162660 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin8
theorem coprimeCap3Bin9 : coprimePrefix 1024 3 ≤ 834885025620902366701464718/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 3 1024 ≤ 834885025620902366701464718 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin9
theorem coprimeCap3Bin10 : coprimePrefix 2048 3 ≤ 901617315998701563284596340/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 3 2048 ≤ 901617315998701563284596340 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin10
theorem coprimeCap3Bin11 : coprimePrefix 4096 3 ≤ 968727320195425133115248798/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 3 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 3 4096 ≤ 968727320195425133115248798 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap3Bin11
end LegendreP2.Proofs.H28
