import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 14 64 ≤ 379803497132500109727965005 :=
  totientPrefix_step totientTable 14 0 64 0 379803497132500109727965005 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 14 128 ≤ 421995265735024894668095269 :=
  totientPrefix_step totientTable 14 64 64 379803497132500109727965005 42191768602524784940130264 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 14 192 ≤ 447702778766499055516884732 :=
  totientPrefix_step totientTable 14 128 64 421995265735024894668095269 25707513031474160848789463 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 14 256 ≤ 468026210242683380029832313 :=
  totientPrefix_step totientTable 14 192 64 447702778766499055516884732 20323431476184324512947581 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 14 320 ≤ 481164936661806234530969564 :=
  totientPrefix_step totientTable 14 256 64 468026210242683380029832313 13138726419122854501137251 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 14 384 ≤ 491633614669864111245643394 :=
  totientPrefix_step totientTable 14 320 64 481164936661806234530969564 10468678008057876714673830 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 14 448 ≤ 501380139903799243437061008 :=
  totientPrefix_step totientTable 14 384 64 491633614669864111245643394 9746525233935132191417614 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 14 512 ≤ 509272614599962843613332559 :=
  totientPrefix_step totientTable 14 448 64 501380139903799243437061008 7892474696163600176271551 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 14 576 ≤ 516816720250488267229685609 :=
  totientPrefix_step totientTable 14 512 64 509272614599962843613332559 7544105650525423616353050 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 14 640 ≤ 522888609616455201405387042 :=
  totientPrefix_step totientTable 14 576 64 516816720250488267229685609 6071889365966934175701433 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 14 704 ≤ 529596232047737632520444846 :=
  totientPrefix_step totientTable 14 640 64 522888609616455201405387042 6707622431282431115057804 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 14 768 ≤ 534979354891585742555236039 :=
  totientPrefix_step totientTable 14 704 64 529596232047737632520444846 5383122843848110034791193 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 14 832 ≤ 540153974686549114642144593 :=
  totientPrefix_step totientTable 14 768 64 534979354891585742555236039 5174619794963372086908554 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 14 896 ≤ 544100854573369934576712566 :=
  totientPrefix_step totientTable 14 832 64 540153974686549114642144593 3946879886820819934567973 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 14 960 ≤ 548767404463202432612915852 :=
  totientPrefix_step totientTable 14 896 64 544100854573369934576712566 4666549889832498036203286 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 14 1024 ≤ 552622065207588311212294168 :=
  totientPrefix_step totientTable 14 960 64 548767404463202432612915852 3854660744385878599378316 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 14 1088 ≤ 556214637502364497525753139 :=
  totientPrefix_step totientTable 14 1024 64 552622065207588311212294168 3592572294776186313458971 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 14 1152 ≤ 560002019394204800875580346 :=
  totientPrefix_step totientTable 14 1088 64 556214637502364497525753139 3787381891840303349827207 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 14 1216 ≤ 563437609142078385597939187 :=
  totientPrefix_step totientTable 14 1152 64 560002019394204800875580346 3435589747873584722358841 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 14 1280 ≤ 566786890894233433553464551 :=
  totientPrefix_step totientTable 14 1216 64 563437609142078385597939187 3349281752155047955525364 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 14 1344 ≤ 569706987404440259796415145 :=
  totientPrefix_step totientTable 14 1280 64 566786890894233433553464551 2920096510206826242950594 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 14 1408 ≤ 572530224286914967257045897 :=
  totientPrefix_step totientTable 14 1344 64 569706987404440259796415145 2823236882474707460630752 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 14 1472 ≤ 575269748259087990934130526 :=
  totientPrefix_step totientTable 14 1408 64 572530224286914967257045897 2739523972173023677084629 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 14 1536 ≤ 577840072377886872436955851 :=
  totientPrefix_step totientTable 14 1472 64 575269748259087990934130526 2570324118798881502825325 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 14 1600 ≤ 580461491024485471201748287 :=
  totientPrefix_step totientTable 14 1536 64 577840072377886872436955851 2621418646598598764792436 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 14 1664 ≤ 582912930981926951164724729 :=
  totientPrefix_step totientTable 14 1600 64 580461491024485471201748287 2451439957441479962976442 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 14 1728 ≤ 585195525381996391978604081 :=
  totientPrefix_step totientTable 14 1664 64 582912930981926951164724729 2282594400069440813879352 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 14 1792 ≤ 587332741271075860141222718 :=
  totientPrefix_step totientTable 14 1728 64 585195525381996391978604081 2137215889079468162618637 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 14 1856 ≤ 589346835852177978845617941 :=
  totientPrefix_step totientTable 14 1792 64 587332741271075860141222718 2014094581102118704395223 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 14 1920 ≤ 591342034106332925286234197 :=
  totientPrefix_step totientTable 14 1856 64 589346835852177978845617941 1995198254154946440616256 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 14 1984 ≤ 593557707506523022556601753 :=
  totientPrefix_step totientTable 14 1920 64 591342034106332925286234197 2215673400190097270367556 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 14 2048 ≤ 595590455098061860987079904 :=
  totientPrefix_step totientTable 14 1984 64 593557707506523022556601753 2032747591538838430478151 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 14 2112 ≤ 597610749105422169530112562 :=
  totientPrefix_step totientTable 14 2048 64 595590455098061860987079904 2020294007360308543032658 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 14 2176 ≤ 599369169863609153845804767 :=
  totientPrefix_step totientTable 14 2112 64 597610749105422169530112562 1758420758186984315692205 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 14 2240 ≤ 601170173926499277927850073 :=
  totientPrefix_step totientTable 14 2176 64 599369169863609153845804767 1801004062890124082045306 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 14 2304 ≤ 602846591826525872578808041 :=
  totientPrefix_step totientTable 14 2240 64 601170173926499277927850073 1676417900026594650957968 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 14 2368 ≤ 604668945182433063018707517 :=
  totientPrefix_step totientTable 14 2304 64 602846591826525872578808041 1822353355907190439899476 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 14 2432 ≤ 606245755570156726496023058 :=
  totientPrefix_step totientTable 14 2368 64 604668945182433063018707517 1576810387723663477315541 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 14 2496 ≤ 608048056429220995611601449 :=
  totientPrefix_step totientTable 14 2432 64 606245755570156726496023058 1802300859064269115578391 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 14 2560 ≤ 609455020547687448822481463 :=
  totientPrefix_step totientTable 14 2496 64 608048056429220995611601449 1406964118466453210880014 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 14 2624 ≤ 611090495003629474063826852 :=
  totientPrefix_step totientTable 14 2560 64 609455020547687448822481463 1635474455942025241345389 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 14 2688 ≤ 612546207594518842657984625 :=
  totientPrefix_step totientTable 14 2624 64 611090495003629474063826852 1455712590889368594157773 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 14 2752 ≤ 614025645525635997803008635 :=
  totientPrefix_step totientTable 14 2688 64 612546207594518842657984625 1479437931117155145024010 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 14 2816 ≤ 615427906396769747274020656 :=
  totientPrefix_step totientTable 14 2752 64 614025645525635997803008635 1402260871133749471012021 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 14 2880 ≤ 616727011360756615056745819 :=
  totientPrefix_step totientTable 14 2816 64 615427906396769747274020656 1299104963986867782725163 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 14 2944 ≤ 618094114588496510772700287 :=
  totientPrefix_step totientTable 14 2880 64 616727011360756615056745819 1367103227739895715954468 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 14 3008 ≤ 619585448715377340216175756 :=
  totientPrefix_step totientTable 14 2944 64 618094114588496510772700287 1491334126880829443475469 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 14 3072 ≤ 620898835199710667092744726 :=
  totientPrefix_step totientTable 14 3008 64 619585448715377340216175756 1313386484333326876568970 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 14 3136 ≤ 622211545027374166474798368 :=
  totientPrefix_step totientTable 14 3072 64 620898835199710667092744726 1312709827663499382053642 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 14 3200 ≤ 623349799548432002490371716 :=
  totientPrefix_step totientTable 14 3136 64 622211545027374166474798368 1138254521057836015573348 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 14 3264 ≤ 624651964898387260953686156 :=
  totientPrefix_step totientTable 14 3200 64 623349799548432002490371716 1302165349955258463314440 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 14 3328 ≤ 625836639686024048767481464 :=
  totientPrefix_step totientTable 14 3264 64 624651964898387260953686156 1184674787636787813795308 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 14 3392 ≤ 627189724753904328059150624 :=
  totientPrefix_step totientTable 14 3328 64 625836639686024048767481464 1353085067880279291669160 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 14 3456 ≤ 628359212074870979058163936 :=
  totientPrefix_step totientTable 14 3392 64 627189724753904328059150624 1169487320966650999013312 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 14 3520 ≤ 629478340515956953860271239 :=
  totientPrefix_step totientTable 14 3456 64 628359212074870979058163936 1119128441085974802107303 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 14 3584 ≤ 630530193698766548043895489 :=
  totientPrefix_step totientTable 14 3520 64 629478340515956953860271239 1051853182809594183624250 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 14 3648 ≤ 631654572749740082207854248 :=
  totientPrefix_step totientTable 14 3584 64 630530193698766548043895489 1124379050973534163958759 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 14 3712 ≤ 632873864857939637352619643 :=
  totientPrefix_step totientTable 14 3648 64 631654572749740082207854248 1219292108199555144765395 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 14 3776 ≤ 633764815213888013438878930 :=
  totientPrefix_step totientTable 14 3712 64 632873864857939637352619643 890950355948376086259287 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 14 3840 ≤ 634942772533859639955449181 :=
  totientPrefix_step totientTable 14 3776 64 633764815213888013438878930 1177957319971626516570251 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 14 3904 ≤ 635939860515044105787218022 :=
  totientPrefix_step totientTable 14 3840 64 634942772533859639955449181 997087981184465831768841 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 14 3968 ≤ 637002274262331953701086248 :=
  totientPrefix_step totientTable 14 3904 64 635939860515044105787218022 1062413747287847913868226 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 14 4032 ≤ 637896275390191730355134334 :=
  totientPrefix_step totientTable 14 3968 64 637002274262331953701086248 894001127859776654048086 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 14 4096 ≤ 638908971490039351011069575 :=
  totientPrefix_step totientTable 14 4032 64 637896275390191730355134334 1012696099847620655935241 prefix63 (by decide +kernel)
theorem coprimeCap14Bin0 : coprimePrefix 2 14 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 2 (by decide)).trans
  have h : totientPrefixCap totientTable 14 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 14 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin0
theorem coprimeCap14Bin1 : coprimePrefix 4 14 ≤ 217606647530633251447111680/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 4 (by decide)).trans
  have h : totientPrefixCap totientTable 14 4 ≤ 217606647530633251447111680 := totientPrefix_step totientTable 14 0 4 0 217606647530633251447111680 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin1
theorem coprimeCap14Bin2 : coprimePrefix 8 14 ≤ 253874422119072126688296960/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 8 (by decide)).trans
  have h : totientPrefixCap totientTable 14 8 ≤ 253874422119072126688296960 := totientPrefix_step totientTable 14 0 8 0 253874422119072126688296960 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin2
theorem coprimeCap14Bin3 : coprimePrefix 16 14 ≤ 298604677444813406152425472/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 16 (by decide)).trans
  have h : totientPrefixCap totientTable 14 16 ≤ 298604677444813406152425472 := totientPrefix_step totientTable 14 0 16 0 298604677444813406152425472 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin3
theorem coprimeCap14Bin4 : coprimePrefix 32 14 ≤ 332342081324232051064734407/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 32 (by decide)).trans
  have h : totientPrefixCap totientTable 14 32 ≤ 332342081324232051064734407 := totientPrefix_step totientTable 14 0 32 0 332342081324232051064734407 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin4
theorem coprimeCap14Bin5 : coprimePrefix 64 14 ≤ 379803497132500109727965005/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 64 (by decide)).trans
  have h : totientPrefixCap totientTable 14 64 ≤ 379803497132500109727965005 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin5
theorem coprimeCap14Bin6 : coprimePrefix 128 14 ≤ 421995265735024894668095269/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 128 (by decide)).trans
  have h : totientPrefixCap totientTable 14 128 ≤ 421995265735024894668095269 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin6
theorem coprimeCap14Bin7 : coprimePrefix 256 14 ≤ 468026210242683380029832313/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 256 (by decide)).trans
  have h : totientPrefixCap totientTable 14 256 ≤ 468026210242683380029832313 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin7
theorem coprimeCap14Bin8 : coprimePrefix 512 14 ≤ 509272614599962843613332559/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 512 (by decide)).trans
  have h : totientPrefixCap totientTable 14 512 ≤ 509272614599962843613332559 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin8
theorem coprimeCap14Bin9 : coprimePrefix 1024 14 ≤ 552622065207588311212294168/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 14 1024 ≤ 552622065207588311212294168 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin9
theorem coprimeCap14Bin10 : coprimePrefix 2048 14 ≤ 595590455098061860987079904/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 14 2048 ≤ 595590455098061860987079904 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin10
theorem coprimeCap14Bin11 : coprimePrefix 4096 14 ≤ 638908971490039351011069575/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 14 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 14 4096 ≤ 638908971490039351011069575 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap14Bin11
end LegendreP2.Proofs.H28
