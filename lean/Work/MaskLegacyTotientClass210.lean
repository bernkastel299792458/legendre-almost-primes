import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 210 64 ≤ 227378100042755614617094647 :=
  totientPrefix_step totientTable 210 0 64 0 227378100042755614617094647 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 210 128 ≤ 248483664130324586684765942 :=
  totientPrefix_step totientTable 210 64 64 227378100042755614617094647 21105564087568972067671295 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 210 192 ≤ 261707796972293678916617206 :=
  totientPrefix_step totientTable 210 128 64 248483664130324586684765942 13224132841969092231851264 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 210 256 ≤ 271870853935757601583918673 :=
  totientPrefix_step totientTable 210 192 64 261707796972293678916617206 10163056963463922667301467 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 210 320 ≤ 279058581031637714701620847 :=
  totientPrefix_step totientTable 210 256 64 271870853935757601583918673 7187727095880113117702174 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 210 384 ≤ 284552408659425948772411014 :=
  totientPrefix_step totientTable 210 320 64 279058581031637714701620847 5493827627788234070790167 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 210 448 ≤ 289620396573610965252978267 :=
  totientPrefix_step totientTable 210 384 64 284552408659425948772411014 5067987914185016480567253 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 210 512 ≤ 294334688055344169866684174 :=
  totientPrefix_step totientTable 210 448 64 289620396573610965252978267 4714291481733204613705907 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 210 576 ≤ 297950417338027813139629017 :=
  totientPrefix_step totientTable 210 512 64 294334688055344169866684174 3615729282683643272944843 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 210 640 ≤ 301418527581917367077925057 :=
  totientPrefix_step totientTable 210 576 64 297950417338027813139629017 3468110243889553938296040 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 210 704 ≤ 305229651749676438980540767 :=
  totientPrefix_step totientTable 210 640 64 301418527581917367077925057 3811124167759071902615710 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 210 768 ≤ 307866825866492439669733765 :=
  totientPrefix_step totientTable 210 704 64 305229651749676438980540767 2637174116816000689192998 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 210 832 ≤ 310874045766052383500759163 :=
  totientPrefix_step totientTable 210 768 64 307866825866492439669733765 3007219899559943831025398 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 210 896 ≤ 313110497949380679658733056 :=
  totientPrefix_step totientTable 210 832 64 310874045766052383500759163 2236452183328296157973893 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 210 960 ≤ 315388902198965703705814265 :=
  totientPrefix_step totientTable 210 896 64 313110497949380679658733056 2278404249585024047081209 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 210 1024 ≤ 317482373156148697844735982 :=
  totientPrefix_step totientTable 210 960 64 315388902198965703705814265 2093470957182994138921717 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 210 1088 ≤ 319614942624423068712171343 :=
  totientPrefix_step totientTable 210 1024 64 317482373156148697844735982 2132569468274370867435361 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 210 1152 ≤ 321487827061203407911690777 :=
  totientPrefix_step totientTable 210 1088 64 319614942624423068712171343 1872884436780339199519434 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 210 1216 ≤ 323272091843926318949410893 :=
  totientPrefix_step totientTable 210 1152 64 321487827061203407911690777 1784264782722911037720116 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 210 1280 ≤ 325196893090193105814938661 :=
  totientPrefix_step totientTable 210 1216 64 323272091843926318949410893 1924801246266786865527768 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 210 1344 ≤ 326781346964061803617882122 :=
  totientPrefix_step totientTable 210 1280 64 325196893090193105814938661 1584453873868697802943461 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 210 1408 ≤ 328101335709252206452919136 :=
  totientPrefix_step totientTable 210 1344 64 326781346964061803617882122 1319988745190402835037014 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 210 1472 ≤ 329757543020500533296275500 :=
  totientPrefix_step totientTable 210 1408 64 328101335709252206452919136 1656207311248326843356364 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 210 1536 ≤ 331147753398949412282934603 :=
  totientPrefix_step totientTable 210 1472 64 329757543020500533296275500 1390210378448878986659103 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 210 1600 ≤ 332375488080438999196489641 :=
  totientPrefix_step totientTable 210 1536 64 331147753398949412282934603 1227734681489586913555038 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 210 1664 ≤ 333841021322829816238264375 :=
  totientPrefix_step totientTable 210 1600 64 332375488080438999196489641 1465533242390817041774734 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 210 1728 ≤ 335074468671814381295862995 :=
  totientPrefix_step totientTable 210 1664 64 333841021322829816238264375 1233447348984565057598620 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 210 1792 ≤ 336253559838704030851755282 :=
  totientPrefix_step totientTable 210 1728 64 335074468671814381295862995 1179091166889649555892287 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 210 1856 ≤ 337337690759469002067233067 :=
  totientPrefix_step totientTable 210 1792 64 336253559838704030851755282 1084130920764971215477785 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 210 1920 ≤ 338434210134227181218573106 :=
  totientPrefix_step totientTable 210 1856 64 337337690759469002067233067 1096519374758179151340039 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 210 1984 ≤ 339518829470266612924273816 :=
  totientPrefix_step totientTable 210 1920 64 338434210134227181218573106 1084619336039431705700710 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 210 2048 ≤ 340625057084552197082181306 :=
  totientPrefix_step totientTable 210 1984 64 339518829470266612924273816 1106227614285584157907490 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 210 2112 ≤ 341550871303305234618818590 :=
  totientPrefix_step totientTable 210 2048 64 340625057084552197082181306 925814218753037536637284 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 210 2176 ≤ 342676501360655601693071671 :=
  totientPrefix_step totientTable 210 2112 64 341550871303305234618818590 1125630057350367074253081 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 210 2240 ≤ 343485647827248074603711912 :=
  totientPrefix_step totientTable 210 2176 64 342676501360655601693071671 809146466592472910640241 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 210 2304 ≤ 344397694447119914003481294 :=
  totientPrefix_step totientTable 210 2240 64 343485647827248074603711912 912046619871839399769382 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 210 2368 ≤ 345297224844165228141889240 :=
  totientPrefix_step totientTable 210 2304 64 344397694447119914003481294 899530397045314138407946 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 210 2432 ≤ 346233269891600644673147687 :=
  totientPrefix_step totientTable 210 2368 64 345297224844165228141889240 936045047435416531258447 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 210 2496 ≤ 347083594490288763737244566 :=
  totientPrefix_step totientTable 210 2432 64 346233269891600644673147687 850324598688119064096879 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 210 2560 ≤ 347974399658818268006263222 :=
  totientPrefix_step totientTable 210 2496 64 347083594490288763737244566 890805168529504269018656 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 210 2624 ≤ 348848371723225704679281969 :=
  totientPrefix_step totientTable 210 2560 64 347974399658818268006263222 873972064407436673018747 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 210 2688 ≤ 349634151178990581339235532 :=
  totientPrefix_step totientTable 210 2624 64 348848371723225704679281969 785779455764876659953563 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 210 2752 ≤ 350457495561919787776669666 :=
  totientPrefix_step totientTable 210 2688 64 349634151178990581339235532 823344382929206437434134 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 210 2816 ≤ 351151711524022611090161339 :=
  totientPrefix_step totientTable 210 2752 64 350457495561919787776669666 694215962102823313491673 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 210 2880 ≤ 351831481305230100054354175 :=
  totientPrefix_step totientTable 210 2816 64 351151711524022611090161339 679769781207488964192836 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 210 2944 ≤ 352602922748638204763993334 :=
  totientPrefix_step totientTable 210 2880 64 351831481305230100054354175 771441443408104709639159 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 210 3008 ≤ 353362169445211048041848807 :=
  totientPrefix_step totientTable 210 2944 64 352602922748638204763993334 759246696572843277855473 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 210 3072 ≤ 354049084411922276306051803 :=
  totientPrefix_step totientTable 210 3008 64 353362169445211048041848807 686914966711228264202996 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 210 3136 ≤ 354779845982544143732613399 :=
  totientPrefix_step totientTable 210 3072 64 354049084411922276306051803 730761570621867426561596 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 210 3200 ≤ 355436190433905622936593351 :=
  totientPrefix_step totientTable 210 3136 64 354779845982544143732613399 656344451361479203979952 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 210 3264 ≤ 356078905984151754616677103 :=
  totientPrefix_step totientTable 210 3200 64 355436190433905622936593351 642715550246131680083752 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 210 3328 ≤ 356672998677953554480844115 :=
  totientPrefix_step totientTable 210 3264 64 356078905984151754616677103 594092693801799864167012 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 210 3392 ≤ 357381493502828102494421243 :=
  totientPrefix_step totientTable 210 3328 64 356672998677953554480844115 708494824874548013577128 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 210 3456 ≤ 357957306623483574645767499 :=
  totientPrefix_step totientTable 210 3392 64 357381493502828102494421243 575813120655472151346256 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 210 3520 ≤ 358510587850153091620904309 :=
  totientPrefix_step totientTable 210 3456 64 357957306623483574645767499 553281226669516975136810 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 210 3584 ≤ 359139587945039775158832009 :=
  totientPrefix_step totientTable 210 3520 64 358510587850153091620904309 629000094886683537927700 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 210 3648 ≤ 359759527962713409875781141 :=
  totientPrefix_step totientTable 210 3584 64 359139587945039775158832009 619940017673634716949132 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 210 3712 ≤ 360328116393918770899790400 :=
  totientPrefix_step totientTable 210 3648 64 359759527962713409875781141 568588431205361024009259 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 210 3776 ≤ 360801765673472319166038724 :=
  totientPrefix_step totientTable 210 3712 64 360328116393918770899790400 473649279553548266248324 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 210 3840 ≤ 361393762780170276932556425 :=
  totientPrefix_step totientTable 210 3776 64 360801765673472319166038724 591997106697957766517701 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 210 3904 ≤ 361894549823654790088793793 :=
  totientPrefix_step totientTable 210 3840 64 361393762780170276932556425 500787043484513156237368 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 210 3968 ≤ 362457741910184870808733089 :=
  totientPrefix_step totientTable 210 3904 64 361894549823654790088793793 563192086530080719939296 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 210 4032 ≤ 362976878805185889969173871 :=
  totientPrefix_step totientTable 210 3968 64 362457741910184870808733089 519136895001019160440782 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 210 4096 ≤ 363493049143488250738868846 :=
  totientPrefix_step totientTable 210 4032 64 362976878805185889969173871 516170338302360769694975 prefix63 (by decide +kernel)
theorem coprimeCap210Bin0 : coprimePrefix 2 210 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 2 (by decide)).trans
  have h : totientPrefixCap totientTable 210 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 210 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin0
theorem coprimeCap210Bin1 : coprimePrefix 4 210 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 4 (by decide)).trans
  have h : totientPrefixCap totientTable 210 4 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 210 0 4 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin1
theorem coprimeCap210Bin2 : coprimePrefix 8 210 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 8 (by decide)).trans
  have h : totientPrefixCap totientTable 210 8 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 210 0 8 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin2
theorem coprimeCap210Bin3 : coprimePrefix 16 210 ≤ 171667466385277342808276992/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 16 (by decide)).trans
  have h : totientPrefixCap totientTable 210 16 ≤ 171667466385277342808276992 := totientPrefix_step totientTable 210 0 16 0 171667466385277342808276992 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin3
theorem coprimeCap210Bin4 : coprimePrefix 32 210 ≤ 205404870264695987720585927/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 32 (by decide)).trans
  have h : totientPrefixCap totientTable 210 32 ≤ 205404870264695987720585927 := totientPrefix_step totientTable 210 0 32 0 205404870264695987720585927 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin4
theorem coprimeCap210Bin5 : coprimePrefix 64 210 ≤ 227378100042755614617094647/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 64 (by decide)).trans
  have h : totientPrefixCap totientTable 210 64 ≤ 227378100042755614617094647 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin5
theorem coprimeCap210Bin6 : coprimePrefix 128 210 ≤ 248483664130324586684765942/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 128 (by decide)).trans
  have h : totientPrefixCap totientTable 210 128 ≤ 248483664130324586684765942 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin6
theorem coprimeCap210Bin7 : coprimePrefix 256 210 ≤ 271870853935757601583918673/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 256 (by decide)).trans
  have h : totientPrefixCap totientTable 210 256 ≤ 271870853935757601583918673 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin7
theorem coprimeCap210Bin8 : coprimePrefix 512 210 ≤ 294334688055344169866684174/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 512 (by decide)).trans
  have h : totientPrefixCap totientTable 210 512 ≤ 294334688055344169866684174 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin8
theorem coprimeCap210Bin9 : coprimePrefix 1024 210 ≤ 317482373156148697844735982/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 210 1024 ≤ 317482373156148697844735982 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin9
theorem coprimeCap210Bin10 : coprimePrefix 2048 210 ≤ 340625057084552197082181306/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 210 2048 ≤ 340625057084552197082181306 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin10
theorem coprimeCap210Bin11 : coprimePrefix 4096 210 ≤ 363493049143488250738868846/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 210 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 210 4096 ≤ 363493049143488250738868846 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap210Bin11
end LegendreP2.Proofs.H28
