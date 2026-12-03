import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 10 64 ≤ 358042832379436784583253837 :=
  totientPrefix_step totientTable 10 0 64 0 358042832379436784583253837 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 10 128 ≤ 397226024226329708281785776 :=
  totientPrefix_step totientTable 10 64 64 358042832379436784583253837 39183191846892923698531939 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 10 192 ≤ 420050781244942145160586846 :=
  totientPrefix_step totientTable 10 128 64 397226024226329708281785776 22824757018612436878801070 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 10 256 ≤ 438049439609675511577609416 :=
  totientPrefix_step totientTable 10 192 64 420050781244942145160586846 17998658364733366417022570 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 10 320 ≤ 451112706783815894277496113 :=
  totientPrefix_step totientTable 10 256 64 438049439609675511577609416 13063267174140382699886697 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 10 384 ≤ 460931945322260650015654504 :=
  totientPrefix_step totientTable 10 320 64 451112706783815894277496113 9819238538444755738158391 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 10 448 ≤ 470202908219857364702092901 :=
  totientPrefix_step totientTable 10 384 64 460931945322260650015654504 9270962897596714686438397 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 10 512 ≤ 478347525940050617785058674 :=
  totientPrefix_step totientTable 10 448 64 470202908219857364702092901 8144617720193253082965773 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 10 576 ≤ 484340546100413598473556767 :=
  totientPrefix_step totientTable 10 512 64 478347525940050617785058674 5993020160362980688498093 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 10 640 ≤ 490672623848553161700466279 :=
  totientPrefix_step totientTable 10 576 64 484340546100413598473556767 6332077748139563226909512 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 10 704 ≤ 496794854222116973352924452 :=
  totientPrefix_step totientTable 10 640 64 490672623848553161700466279 6122230373563811652458173 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 10 768 ≤ 501925496780264117061067925 :=
  totientPrefix_step totientTable 10 704 64 496794854222116973352924452 5130642558147143708143473 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 10 832 ≤ 506846719425410014982338025 :=
  totientPrefix_step totientTable 10 768 64 501925496780264117061067925 4921222645145897921270100 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 10 896 ≤ 510341979258138730815043127 :=
  totientPrefix_step totientTable 10 832 64 506846719425410014982338025 3495259832728715832705102 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 10 960 ≤ 514738864718398215199368836 :=
  totientPrefix_step totientTable 10 896 64 510341979258138730815043127 4396885460259484384325709 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 10 1024 ≤ 518401168928290125983608840 :=
  totientPrefix_step totientTable 10 960 64 514738864718398215199368836 3662304209891910784240004 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 10 1088 ≤ 521685052828456862582445282 :=
  totientPrefix_step totientTable 10 1024 64 518401168928290125983608840 3283883900166736598836442 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 10 1152 ≤ 525085492421148499685210909 :=
  totientPrefix_step totientTable 10 1088 64 521685052828456862582445282 3400439592691637102765627 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 10 1216 ≤ 528114994967838405011981020 :=
  totientPrefix_step totientTable 10 1152 64 525085492421148499685210909 3029502546689905326770111 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 10 1280 ≤ 531243895708908314045604659 :=
  totientPrefix_step totientTable 10 1216 64 528114994967838405011981020 3128900741069909033623639 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 10 1344 ≤ 534157686416479200615232052 :=
  totientPrefix_step totientTable 10 1280 64 531243895708908314045604659 2913790707570886569627393 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 10 1408 ≤ 537004911792255102035032126 :=
  totientPrefix_step totientTable 10 1344 64 534157686416479200615232052 2847225375775901419800074 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 10 1472 ≤ 539437052358940741205513659 :=
  totientPrefix_step totientTable 10 1408 64 537004911792255102035032126 2432140566685639170481533 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 10 1536 ≤ 542025883376268397716543572 :=
  totientPrefix_step totientTable 10 1472 64 539437052358940741205513659 2588831017327656511029913 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 10 1600 ≤ 544333810515302628570928371 :=
  totientPrefix_step totientTable 10 1536 64 542025883376268397716543572 2307927139034230854384799 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 10 1664 ≤ 546575691937650502437597242 :=
  totientPrefix_step totientTable 10 1600 64 544333810515302628570928371 2241881422347873866668871 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 10 1728 ≤ 548669878465762495266300922 :=
  totientPrefix_step totientTable 10 1664 64 546575691937650502437597242 2094186528111992828703680 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 10 1792 ≤ 550961006970165235892565811 :=
  totientPrefix_step totientTable 10 1728 64 548669878465762495266300922 2291128504402740626264889 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 10 1856 ≤ 552961434381410906606185835 :=
  totientPrefix_step totientTable 10 1792 64 550961006970165235892565811 2000427411245670713620024 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 10 1920 ≤ 554733537099694068932085635 :=
  totientPrefix_step totientTable 10 1856 64 552961434381410906606185835 1772102718283162325899800 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 10 1984 ≤ 556872906547128513850126018 :=
  totientPrefix_step totientTable 10 1920 64 554733537099694068932085635 2139369447434444918040383 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 10 2048 ≤ 558558949944722167518847411 :=
  totientPrefix_step totientTable 10 1984 64 556872906547128513850126018 1686043397593653668721393 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 10 2112 ≤ 560315773137573638124704746 :=
  totientPrefix_step totientTable 10 2048 64 558558949944722167518847411 1756823192851470605857335 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 10 2176 ≤ 562073210805148836718237858 :=
  totientPrefix_step totientTable 10 2112 64 560315773137573638124704746 1757437667575198593533112 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 10 2240 ≤ 563813602981835975840821772 :=
  totientPrefix_step totientTable 10 2176 64 562073210805148836718237858 1740392176687139122583914 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 10 2304 ≤ 565427909779474207681524865 :=
  totientPrefix_step totientTable 10 2240 64 563813602981835975840821772 1614306797638231840703093 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 10 2368 ≤ 566957724018260974773851789 :=
  totientPrefix_step totientTable 10 2304 64 565427909779474207681524865 1529814238786767092326924 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 10 2432 ≤ 568633122183795557973663276 :=
  totientPrefix_step totientTable 10 2368 64 566957724018260974773851789 1675398165534583199811487 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 10 2496 ≤ 570159230301677437509218889 :=
  totientPrefix_step totientTable 10 2432 64 568633122183795557973663276 1526108117881879535555613 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 10 2560 ≤ 571380852070535654726400286 :=
  totientPrefix_step totientTable 10 2496 64 570159230301677437509218889 1221621768858217217181397 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 10 2624 ≤ 572823887277212195101120593 :=
  totientPrefix_step totientTable 10 2560 64 571380852070535654726400286 1443035206676540374720307 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 10 2688 ≤ 574321773607778961521067816 :=
  totientPrefix_step totientTable 10 2624 64 572823887277212195101120593 1497886330566766419947223 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 10 2752 ≤ 575790879704215259829729280 :=
  totientPrefix_step totientTable 10 2688 64 574321773607778961521067816 1469106096436298308661464 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 10 2816 ≤ 576927623972735196973988088 :=
  totientPrefix_step totientTable 10 2752 64 575790879704215259829729280 1136744268519937144258808 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 10 2880 ≤ 578286285799146623008278983 :=
  totientPrefix_step totientTable 10 2816 64 576927623972735196973988088 1358661826411426034290895 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 10 2944 ≤ 579509787351020260699105925 :=
  totientPrefix_step totientTable 10 2880 64 578286285799146623008278983 1223501551873637690826942 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 10 3008 ≤ 580725807648121270077123836 :=
  totientPrefix_step totientTable 10 2944 64 579509787351020260699105925 1216020297101009378017911 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 10 3072 ≤ 582027637515227658604097704 :=
  totientPrefix_step totientTable 10 3008 64 580725807648121270077123836 1301829867106388526973868 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 10 3136 ≤ 583313630342737658222363403 :=
  totientPrefix_step totientTable 10 3072 64 582027637515227658604097704 1285992827509999618265699 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 10 3200 ≤ 584493034547473792940891584 :=
  totientPrefix_step totientTable 10 3136 64 583313630342737658222363403 1179404204736134718528181 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 10 3264 ≤ 585668263370359174285815418 :=
  totientPrefix_step totientTable 10 3200 64 584493034547473792940891584 1175228822885381344923834 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 10 3328 ≤ 586779744404437994516323131 :=
  totientPrefix_step totientTable 10 3264 64 585668263370359174285815418 1111481034078820230507713 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 10 3392 ≤ 587930753748323396979043900 :=
  totientPrefix_step totientTable 10 3328 64 586779744404437994516323131 1151009343885402462720769 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 10 3456 ≤ 589004294953620444741505198 :=
  totientPrefix_step totientTable 10 3392 64 587930753748323396979043900 1073541205297047762461298 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 10 3520 ≤ 590002189889448097601568569 :=
  totientPrefix_step totientTable 10 3456 64 589004294953620444741505198 997894935827652860063371 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 10 3584 ≤ 591043626108308879956560111 :=
  totientPrefix_step totientTable 10 3520 64 590002189889448097601568569 1041436218860782354991542 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 10 3648 ≤ 592085132182469970819390213 :=
  totientPrefix_step totientTable 10 3584 64 591043626108308879956560111 1041506074161090862830102 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 10 3712 ≤ 593109551472393604289803077 :=
  totientPrefix_step totientTable 10 3648 64 592085132182469970819390213 1024419289923633470412864 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 10 3776 ≤ 593949019933998058385557982 :=
  totientPrefix_step totientTable 10 3712 64 593109551472393604289803077 839468461604454095754905 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 10 3840 ≤ 595052968192104501863867036 :=
  totientPrefix_step totientTable 10 3776 64 593949019933998058385557982 1103948258106443478309054 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 10 3904 ≤ 595926105906523117376520598 :=
  totientPrefix_step totientTable 10 3840 64 595052968192104501863867036 873137714418615512653562 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 10 3968 ≤ 596937534502663324184459784 :=
  totientPrefix_step totientTable 10 3904 64 595926105906523117376520598 1011428596140206807939186 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 10 4032 ≤ 597834938257912567211104677 :=
  totientPrefix_step totientTable 10 3968 64 596937534502663324184459784 897403755249243026644893 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 10 4096 ≤ 598726612541165520974394408 :=
  totientPrefix_step totientTable 10 4032 64 597834938257912567211104677 891674283252953763289731 prefix63 (by decide +kernel)
theorem coprimeCap10Bin0 : coprimePrefix 2 10 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 2 (by decide)).trans
  have h : totientPrefixCap totientTable 10 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 10 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin0
theorem coprimeCap10Bin1 : coprimePrefix 4 10 ≤ 217606647530633251447111680/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 4 (by decide)).trans
  have h : totientPrefixCap totientTable 10 4 ≤ 217606647530633251447111680 := totientPrefix_step totientTable 10 0 4 0 217606647530633251447111680 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin1
theorem coprimeCap10Bin2 : coprimePrefix 8 10 ≤ 241785163922925834941235200/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 8 (by decide)).trans
  have h : totientPrefixCap totientTable 10 8 ≤ 241785163922925834941235200 := totientPrefix_step totientTable 10 0 8 0 241785163922925834941235200 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin2
theorem coprimeCap10Bin3 : coprimePrefix 16 10 ≤ 268381531954447676784771072/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 16 (by decide)).trans
  have h : totientPrefixCap totientTable 10 16 ≤ 268381531954447676784771072 := totientPrefix_step totientTable 10 0 16 0 268381531954447676784771072 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin3
theorem coprimeCap10Bin4 : coprimePrefix 32 10 ≤ 314208194030012613444141767/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 32 (by decide)).trans
  have h : totientPrefixCap totientTable 10 32 ≤ 314208194030012613444141767 := totientPrefix_step totientTable 10 0 32 0 314208194030012613444141767 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin4
theorem coprimeCap10Bin5 : coprimePrefix 64 10 ≤ 358042832379436784583253837/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 64 (by decide)).trans
  have h : totientPrefixCap totientTable 10 64 ≤ 358042832379436784583253837 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin5
theorem coprimeCap10Bin6 : coprimePrefix 128 10 ≤ 397226024226329708281785776/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 128 (by decide)).trans
  have h : totientPrefixCap totientTable 10 128 ≤ 397226024226329708281785776 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin6
theorem coprimeCap10Bin7 : coprimePrefix 256 10 ≤ 438049439609675511577609416/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 256 (by decide)).trans
  have h : totientPrefixCap totientTable 10 256 ≤ 438049439609675511577609416 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin7
theorem coprimeCap10Bin8 : coprimePrefix 512 10 ≤ 478347525940050617785058674/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 512 (by decide)).trans
  have h : totientPrefixCap totientTable 10 512 ≤ 478347525940050617785058674 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin8
theorem coprimeCap10Bin9 : coprimePrefix 1024 10 ≤ 518401168928290125983608840/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 10 1024 ≤ 518401168928290125983608840 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin9
theorem coprimeCap10Bin10 : coprimePrefix 2048 10 ≤ 558558949944722167518847411/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 10 2048 ≤ 558558949944722167518847411 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin10
theorem coprimeCap10Bin11 : coprimePrefix 4096 10 ≤ 598726612541165520974394408/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 10 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 10 4096 ≤ 598726612541165520974394408 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap10Bin11
end LegendreP2.Proofs.H28
