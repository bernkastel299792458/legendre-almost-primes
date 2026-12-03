import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 105 64 ≤ 432782970307451602337680574 :=
  totientPrefix_step totientTable 105 0 64 0 432782970307451602337680574 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 105 128 ≤ 475861764173080201301860589 :=
  totientPrefix_step totientTable 105 64 64 432782970307451602337680574 43078793865628598964180015 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 105 192 ≤ 500648845408941064573654714 :=
  totientPrefix_step totientTable 105 128 64 475861764173080201301860589 24787081235860863271794125 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 105 256 ≤ 520354518066082188268684615 :=
  totientPrefix_step totientTable 105 192 64 500648845408941064573654714 19705672657141123695029901 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 105 320 ≤ 534862335320988013190750781 :=
  totientPrefix_step totientTable 105 256 64 520354518066082188268684615 14507817254905824922066166 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 105 384 ≤ 546260205631719627689028220 :=
  totientPrefix_step totientTable 105 320 64 534862335320988013190750781 11397870310731614498277439 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 105 448 ≤ 556462430516894231671616000 :=
  totientPrefix_step totientTable 105 384 64 546260205631719627689028220 10202224885174603982587780 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 105 512 ≤ 566205541991101771450602847 :=
  totientPrefix_step totientTable 105 448 64 556462430516894231671616000 9743111474207539778986847 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 105 576 ≤ 573578439672858998634597199 :=
  totientPrefix_step totientTable 105 512 64 566205541991101771450602847 7372897681757227183994352 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 105 640 ≤ 580477108613555081779545904 :=
  totientPrefix_step totientTable 105 576 64 573578439672858998634597199 6898668940696083144948705 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 105 704 ≤ 586983042414268938900667587 :=
  totientPrefix_step totientTable 105 640 64 580477108613555081779545904 6505933800713857121121683 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 105 768 ≤ 592419234525918388442144779 :=
  totientPrefix_step totientTable 105 704 64 586983042414268938900667587 5436192111649449541477192 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 105 832 ≤ 598103018678292485450663180 :=
  totientPrefix_step totientTable 105 768 64 592419234525918388442144779 5683784152374097008518401 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 105 896 ≤ 602730894522991644911711323 :=
  totientPrefix_step totientTable 105 832 64 598103018678292485450663180 4627875844699159461048143 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 105 960 ≤ 607603527735899587999439015 :=
  totientPrefix_step totientTable 105 896 64 602730894522991644911711323 4872633212907943087727692 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 105 1024 ≤ 611817061211492867711420156 :=
  totientPrefix_step totientTable 105 960 64 607603527735899587999439015 4213533475593279711981141 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 105 1088 ≤ 615695012587624218386008133 :=
  totientPrefix_step totientTable 105 1024 64 611817061211492867711420156 3877951376131350674587977 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 105 1152 ≤ 619438244399231221051319794 :=
  totientPrefix_step totientTable 105 1088 64 615695012587624218386008133 3743231811607002665311661 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 105 1216 ≤ 623238386148870407636708225 :=
  totientPrefix_step totientTable 105 1152 64 619438244399231221051319794 3800141749639186585388431 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 105 1280 ≤ 626615420672110472892863718 :=
  totientPrefix_step totientTable 105 1216 64 623238386148870407636708225 3377034523240065256155493 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 105 1344 ≤ 630267275793785296161468254 :=
  totientPrefix_step totientTable 105 1280 64 626615420672110472892863718 3651855121674823268604536 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 105 1408 ≤ 633330987458928645433459903 :=
  totientPrefix_step totientTable 105 1344 64 630267275793785296161468254 3063711665143349271991649 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 105 1472 ≤ 636227837650205137601304921 :=
  totientPrefix_step totientTable 105 1408 64 633330987458928645433459903 2896850191276492167845018 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 105 1536 ≤ 639014579265441851952668368 :=
  totientPrefix_step totientTable 105 1472 64 636227837650205137601304921 2786741615236714351363447 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 105 1600 ≤ 641793270657752214618953957 :=
  totientPrefix_step totientTable 105 1536 64 639014579265441851952668368 2778691392310362666285589 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 105 1664 ≤ 644715067088882199739023538 :=
  totientPrefix_step totientTable 105 1600 64 641793270657752214618953957 2921796431129985120069581 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 105 1728 ≤ 646981924182118904312326264 :=
  totientPrefix_step totientTable 105 1664 64 644715067088882199739023538 2266857093236704573302726 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 105 1792 ≤ 649364057788084710510488338 :=
  totientPrefix_step totientTable 105 1728 64 646981924182118904312326264 2382133605965806198162074 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 105 1856 ≤ 651622447293808654739506798 :=
  totientPrefix_step totientTable 105 1792 64 649364057788084710510488338 2258389505723944229018460 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 105 1920 ≤ 653823112333192884924387371 :=
  totientPrefix_step totientTable 105 1856 64 651622447293808654739506798 2200665039384230184880573 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 105 1984 ≤ 655972228623239749742730099 :=
  totientPrefix_step totientTable 105 1920 64 653823112333192884924387371 2149116290046864818342728 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 105 2048 ≤ 658107430240700894926917288 :=
  totientPrefix_step totientTable 105 1984 64 655972228623239749742730099 2135201617461145184187189 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 105 2112 ≤ 660037118954619353619590779 :=
  totientPrefix_step totientTable 105 2048 64 658107430240700894926917288 1929688713918458692673491 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 105 2176 ≤ 662291443985078670405243014 :=
  totientPrefix_step totientTable 105 2112 64 660037118954619353619590779 2254325030459316785652235 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 105 2240 ≤ 664036533515535700705532937 :=
  totientPrefix_step totientTable 105 2176 64 662291443985078670405243014 1745089530457030300289923 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 105 2304 ≤ 665885521508323321915172071 :=
  totientPrefix_step totientTable 105 2240 64 664036533515535700705532937 1848987992787621209639134 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 105 2368 ≤ 667691324270530466455890593 :=
  totientPrefix_step totientTable 105 2304 64 665885521508323321915172071 1805802762207144540718522 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 105 2432 ≤ 669505361735526963622558580 :=
  totientPrefix_step totientTable 105 2368 64 667691324270530466455890593 1814037464996497166667987 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 105 2496 ≤ 671452783556285709436461370 :=
  totientPrefix_step totientTable 105 2432 64 669505361735526963622558580 1947421820758745813902790 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 105 2560 ≤ 673171292749011373821201883 :=
  totientPrefix_step totientTable 105 2496 64 671452783556285709436461370 1718509192725664384740513 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 105 2624 ≤ 674829548789117167433870697 :=
  totientPrefix_step totientTable 105 2560 64 673171292749011373821201883 1658256040105793612668814 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 105 2688 ≤ 676415498143052384957117654 :=
  totientPrefix_step totientTable 105 2624 64 674829548789117167433870697 1585949353935217523246957 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 105 2752 ≤ 677898911509142188153670147 :=
  totientPrefix_step totientTable 105 2688 64 676415498143052384957117654 1483413366089803196552493 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 105 2816 ≤ 679253047233274817543080475 :=
  totientPrefix_step totientTable 105 2752 64 677898911509142188153670147 1354135724132629389410328 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 105 2880 ≤ 680765893441778571868222548 :=
  totientPrefix_step totientTable 105 2816 64 679253047233274817543080475 1512846208503754325142073 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 105 2944 ≤ 682360465769138738060268834 :=
  totientPrefix_step totientTable 105 2880 64 680765893441778571868222548 1594572327360166192046286 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 105 3008 ≤ 683808144283179596813845040 :=
  totientPrefix_step totientTable 105 2944 64 682360465769138738060268834 1447678514040858753576206 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 105 3072 ≤ 685196837810871688588986406 :=
  totientPrefix_step totientTable 105 3008 64 683808144283179596813845040 1388693527692091775141366 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 105 3136 ≤ 686594167669768829484771186 :=
  totientPrefix_step totientTable 105 3072 64 685196837810871688588986406 1397329858897140895784780 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 105 3200 ≤ 687811678514344622133082992 :=
  totientPrefix_step totientTable 105 3136 64 686594167669768829484771186 1217510844575792648311806 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 105 3264 ≤ 689084037451451684732153228 :=
  totientPrefix_step totientTable 105 3200 64 687811678514344622133082992 1272358937107062599070236 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 105 3328 ≤ 690514020000783370719108490 :=
  totientPrefix_step totientTable 105 3264 64 689084037451451684732153228 1429982549331685986955262 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 105 3392 ≤ 691665475394774304417504199 :=
  totientPrefix_step totientTable 105 3328 64 690514020000783370719108490 1151455393990933698395709 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 105 3456 ≤ 693031775295297955941630494 :=
  totientPrefix_step totientTable 105 3392 64 691665475394774304417504199 1366299900523651524126295 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 105 3520 ≤ 694177096293019275737540759 :=
  totientPrefix_step totientTable 105 3456 64 693031775295297955941630494 1145320997721319795910265 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 105 3584 ≤ 695393147783743806010587291 :=
  totientPrefix_step totientTable 105 3520 64 694177096293019275737540759 1216051490724530273046532 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 105 3648 ≤ 696600685384561009860092894 :=
  totientPrefix_step totientTable 105 3584 64 695393147783743806010587291 1207537600817203849505603 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 105 3712 ≤ 697665807153387772967023467 :=
  totientPrefix_step totientTable 105 3648 64 696600685384561009860092894 1065121768826763106930573 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 105 3776 ≤ 698604847111106549291310233 :=
  totientPrefix_step totientTable 105 3712 64 697665807153387772967023467 939039957718776324286766 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 105 3840 ≤ 699827972914397458151129531 :=
  totientPrefix_step totientTable 105 3776 64 698604847111106549291310233 1223125803290908859819298 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 105 3904 ≤ 700947865837594202774303044 :=
  totientPrefix_step totientTable 105 3840 64 699827972914397458151129531 1119892923196744623173513 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 105 3968 ≤ 701976571380451483733006905 :=
  totientPrefix_step totientTable 105 3904 64 700947865837594202774303044 1028705542857280958703861 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 105 4032 ≤ 703012103894236636304142412 :=
  totientPrefix_step totientTable 105 3968 64 701976571380451483733006905 1035532513785152571135507 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 105 4096 ≤ 704118106228040447821050152 :=
  totientPrefix_step totientTable 105 4032 64 703012103894236636304142412 1106002333803811516907740 prefix63 (by decide +kernel)
theorem coprimeCap105Bin0 : coprimePrefix 2 105 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 2 (by decide)).trans
  have h : totientPrefixCap totientTable 105 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 105 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin0
theorem coprimeCap105Bin1 : coprimePrefix 4 105 ≤ 290142196707511001929482240/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 4 (by decide)).trans
  have h : totientPrefixCap totientTable 105 4 ≤ 290142196707511001929482240 := totientPrefix_step totientTable 105 0 4 0 290142196707511001929482240 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin1
theorem coprimeCap105Bin2 : coprimePrefix 8 105 ≤ 290142196707511001929482240/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 8 (by decide)).trans
  have h : totientPrefixCap totientTable 105 8 ≤ 290142196707511001929482240 := totientPrefix_step totientTable 105 0 8 0 290142196707511001929482240 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin2
theorem coprimeCap105Bin3 : coprimePrefix 16 105 ≤ 316738564739032843773018112/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 16 (by decide)).trans
  have h : totientPrefixCap totientTable 105 16 ≤ 316738564739032843773018112 := totientPrefix_step totientTable 105 0 16 0 316738564739032843773018112 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin3
theorem coprimeCap105Bin4 : coprimePrefix 32 105 ≤ 377072336649973330528862919/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 32 (by decide)).trans
  have h : totientPrefixCap totientTable 105 32 ≤ 377072336649973330528862919 := totientPrefix_step totientTable 105 0 32 0 377072336649973330528862919 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin4
theorem coprimeCap105Bin5 : coprimePrefix 64 105 ≤ 432782970307451602337680574/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 64 (by decide)).trans
  have h : totientPrefixCap totientTable 105 64 ≤ 432782970307451602337680574 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin5
theorem coprimeCap105Bin6 : coprimePrefix 128 105 ≤ 475861764173080201301860589/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 128 (by decide)).trans
  have h : totientPrefixCap totientTable 105 128 ≤ 475861764173080201301860589 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin6
theorem coprimeCap105Bin7 : coprimePrefix 256 105 ≤ 520354518066082188268684615/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 256 (by decide)).trans
  have h : totientPrefixCap totientTable 105 256 ≤ 520354518066082188268684615 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin7
theorem coprimeCap105Bin8 : coprimePrefix 512 105 ≤ 566205541991101771450602847/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 512 (by decide)).trans
  have h : totientPrefixCap totientTable 105 512 ≤ 566205541991101771450602847 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin8
theorem coprimeCap105Bin9 : coprimePrefix 1024 105 ≤ 611817061211492867711420156/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 105 1024 ≤ 611817061211492867711420156 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin9
theorem coprimeCap105Bin10 : coprimePrefix 2048 105 ≤ 658107430240700894926917288/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 105 2048 ≤ 658107430240700894926917288 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin10
theorem coprimeCap105Bin11 : coprimePrefix 4096 105 ≤ 704118106228040447821050152/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 105 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 105 4096 ≤ 704118106228040447821050152 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap105Bin11
end LegendreP2.Proofs.H28
