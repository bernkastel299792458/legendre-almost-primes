import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 5 64 ≤ 672251026409449398027395604 :=
  totientPrefix_step totientTable 5 0 64 0 672251026409449398027395604 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 5 128 ≤ 755268856605766492865039613 :=
  totientPrefix_step totientTable 5 64 64 672251026409449398027395604 83017830196317094837644009 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 5 192 ≤ 802394767407630040226358577 :=
  totientPrefix_step totientTable 5 128 64 755268856605766492865039613 47125910801863547361318964 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 5 256 ≤ 835275463836005219859395192 :=
  totientPrefix_step totientTable 5 192 64 802394767407630040226358577 32880696428375179633036615 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 5 320 ≤ 861700883136980374386617319 :=
  totientPrefix_step totientTable 5 256 64 835275463836005219859395192 26425419300975154527222127 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 5 384 ≤ 880982726567202795176241350 :=
  totientPrefix_step totientTable 5 320 64 861700883136980374386617319 19281843430222420789624031 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 5 448 ≤ 900200079211268108300381353 :=
  totientPrefix_step totientTable 5 384 64 880982726567202795176241350 19217352644065313124140003 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 5 512 ≤ 916396965549726129362668090 :=
  totientPrefix_step totientTable 5 448 64 900200079211268108300381353 16196886338458021062286737 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 5 576 ≤ 929254948261606361891132076 :=
  totientPrefix_step totientTable 5 512 64 916396965549726129362668090 12857982711880232528463986 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 5 640 ≤ 941785330632369055977962392 :=
  totientPrefix_step totientTable 5 576 64 929254948261606361891132076 12530382370762694086830316 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 5 704 ≤ 953131552481481229611568781 :=
  totientPrefix_step totientTable 5 640 64 941785330632369055977962392 11346221849112173633606389 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 5 768 ≤ 962857442102524767076722429 :=
  totientPrefix_step totientTable 5 704 64 953131552481481229611568781 9725889621043537465153648 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 5 832 ≤ 972635040817306816753886194 :=
  totientPrefix_step totientTable 5 768 64 962857442102524767076722429 9777598714782049677163765 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 5 896 ≤ 980544887477996095517136028 :=
  totientPrefix_step totientTable 5 832 64 972635040817306816753886194 7909846660689278763249834 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 5 960 ≤ 988850884855965878832359741 :=
  totientPrefix_step totientTable 5 896 64 980544887477996095517136028 8305997377969783315223713 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 5 1024 ≤ 996748694868340743768667514 :=
  totientPrefix_step totientTable 5 960 64 988850884855965878832359741 7897810012374864936307773 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 5 1088 ≤ 1003010157344000588613155979 :=
  totientPrefix_step totientTable 5 1024 64 996748694868340743768667514 6261462475659844844488465 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 5 1152 ≤ 1009426038521562098158767676 :=
  totientPrefix_step totientTable 5 1088 64 1003010157344000588613155979 6415881177561509545611697 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 5 1216 ≤ 1015880487799795487843168849 :=
  totientPrefix_step totientTable 5 1152 64 1009426038521562098158767676 6454449278233389684401173 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 5 1280 ≤ 1021916519557461475746070938 :=
  totientPrefix_step totientTable 5 1216 64 1015880487799795487843168849 6036031757665987902902089 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 5 1344 ≤ 1028005212812676889621025482 :=
  totientPrefix_step totientTable 5 1280 64 1021916519557461475746070938 6088693255215413874954544 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 5 1408 ≤ 1033799766014372075387956578 :=
  totientPrefix_step totientTable 5 1344 64 1028005212812676889621025482 5794553201695185766931096 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 5 1472 ≤ 1038558381573297170764914261 :=
  totientPrefix_step totientTable 5 1408 64 1033799766014372075387956578 4758615558925095376957683 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 5 1536 ≤ 1043951380156532514777611497 :=
  totientPrefix_step totientTable 5 1472 64 1038558381573297170764914261 5392998583235344012697236 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 5 1600 ≤ 1048922151574809021104386341 :=
  totientPrefix_step totientTable 5 1536 64 1043951380156532514777611497 4970771418276506326774844 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 5 1664 ≤ 1053422411363060517419935267 :=
  totientPrefix_step totientTable 5 1600 64 1048922151574809021104386341 4500259788251496315548926 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 5 1728 ≤ 1057368512882595344745090168 :=
  totientPrefix_step totientTable 5 1664 64 1053422411363060517419935267 3946101519534827325154901 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 5 1792 ≤ 1061302986228303966707608938 :=
  totientPrefix_step totientTable 5 1728 64 1057368512882595344745090168 3934473345708621962518770 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 5 1856 ≤ 1065463300439452299847220582 :=
  totientPrefix_step totientTable 5 1792 64 1061302986228303966707608938 4160314211148333139611644 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 5 1920 ≤ 1069472401818092284131454471 :=
  totientPrefix_step totientTable 5 1856 64 1065463300439452299847220582 4009101378639984284233889 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 5 1984 ≤ 1073366144366596858158572463 :=
  totientPrefix_step totientTable 5 1920 64 1069472401818092284131454471 3893742548504574027117992 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 5 2048 ≤ 1076960118873012293502456251 :=
  totientPrefix_step totientTable 5 1984 64 1073366144366596858158572463 3593974506415435343883788 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 5 2112 ≤ 1080302260716711724591274830 :=
  totientPrefix_step totientTable 5 2048 64 1076960118873012293502456251 3342141843699431088818579 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 5 2176 ≤ 1083758263633605699300683140 :=
  totientPrefix_step totientTable 5 2112 64 1080302260716711724591274830 3456002916893974709408310 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 5 2240 ≤ 1087215247694407130424537843 :=
  totientPrefix_step totientTable 5 2176 64 1083758263633605699300683140 3456984060801431123854703 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 5 2304 ≤ 1090513402200622707366735774 :=
  totientPrefix_step totientTable 5 2240 64 1087215247694407130424537843 3298154506215576942197931 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 5 2368 ≤ 1093488156710541546010153663 :=
  totientPrefix_step totientTable 5 2304 64 1090513402200622707366735774 2974754509918838643417889 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 5 2432 ≤ 1096748117151633962985644296 :=
  totientPrefix_step totientTable 5 2368 64 1093488156710541546010153663 3259960441092416975490633 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 5 2496 ≤ 1099959028823096218004348445 :=
  totientPrefix_step totientTable 5 2432 64 1096748117151633962985644296 3210911671462255018704149 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 5 2560 ≤ 1102624747779443968772004945 :=
  totientPrefix_step totientTable 5 2496 64 1099959028823096218004348445 2665718956347750767656500 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 5 2624 ≤ 1105724434592105144920307793 :=
  totientPrefix_step totientTable 5 2560 64 1102624747779443968772004945 3099686812661176148302848 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 5 2688 ≤ 1108479460024258162136299868 :=
  totientPrefix_step totientTable 5 2624 64 1105724434592105144920307793 2755025432153017215992075 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 5 2752 ≤ 1111236882644449276149882514 :=
  totientPrefix_step totientTable 5 2688 64 1108479460024258162136299868 2757422620191114013582646 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 5 2816 ≤ 1113932535764990299009020214 :=
  totientPrefix_step totientTable 5 2752 64 1111236882644449276149882514 2695653120541022859137700 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 5 2880 ≤ 1116448725718044654181572405 :=
  totientPrefix_step totientTable 5 2816 64 1113932535764990299009020214 2516189953054355172552191 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 5 2944 ≤ 1118946839709961001904619584 :=
  totientPrefix_step totientTable 5 2880 64 1116448725718044654181572405 2498113991916347723047179 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 5 3008 ≤ 1121594726459595372927700404 :=
  totientPrefix_step totientTable 5 2944 64 1118946839709961001904619584 2647886749634371023080820 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 5 3072 ≤ 1124053520891496056320641276 :=
  totientPrefix_step totientTable 5 3008 64 1121594726459595372927700404 2458794431900683392940872 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 5 3136 ≤ 1126538101433355409499550250 :=
  totientPrefix_step totientTable 5 3072 64 1124053520891496056320641276 2484580541859353178908974 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 5 3200 ≤ 1128826845062776421511819955 :=
  totientPrefix_step totientTable 5 3136 64 1126538101433355409499550250 2288743629421012012269705 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 5 3264 ≤ 1130976306231188851609657917 :=
  totientPrefix_step totientTable 5 3200 64 1128826845062776421511819955 2149461168412430097837962 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 5 3328 ≤ 1133355436342088496953920373 :=
  totientPrefix_step totientTable 5 3264 64 1130976306231188851609657917 2379130110899645344262456 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 5 3392 ≤ 1135555186653135161352769447 :=
  totientPrefix_step totientTable 5 3328 64 1133355436342088496953920373 2199750311046664398849074 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 5 3456 ≤ 1137674173419382940007806120 :=
  totientPrefix_step totientTable 5 3392 64 1135555186653135161352769447 2118986766247778655036673 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 5 3520 ≤ 1139885610959324882287556758 :=
  totientPrefix_step totientTable 5 3456 64 1137674173419382940007806120 2211437539941942279750638 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 5 3584 ≤ 1142004633078474115849125922 :=
  totientPrefix_step totientTable 5 3520 64 1139885610959324882287556758 2119022119149233561569164 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 5 3648 ≤ 1144090069178080106835359693 :=
  totientPrefix_step totientTable 5 3584 64 1142004633078474115849125922 2085436099605990986233771 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 5 3712 ≤ 1146070985853804510895988912 :=
  totientPrefix_step totientTable 5 3648 64 1144090069178080106835359693 1980916675724404060629219 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 5 3776 ≤ 1147846742484042731073069016 :=
  totientPrefix_step totientTable 5 3712 64 1146070985853804510895988912 1775756630238220177080104 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 5 3840 ≤ 1149786505291798570795952671 :=
  totientPrefix_step totientTable 5 3776 64 1147846742484042731073069016 1939762807755839722883655 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 5 3904 ≤ 1151830018146776553968156637 :=
  totientPrefix_step totientTable 5 3840 64 1149786505291798570795952671 2043512854977983172203966 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 5 3968 ≤ 1153810441049791838034585802 :=
  totientPrefix_step totientTable 5 3904 64 1151830018146776553968156637 1980422903015284066429165 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 5 4032 ≤ 1155462885520684206205114173 :=
  totientPrefix_step totientTable 5 3968 64 1153810441049791838034585802 1652444470892368170528371 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 5 4096 ≤ 1157285562485887688493241819 :=
  totientPrefix_step totientTable 5 4032 64 1155462885520684206205114173 1822676965203482288127646 prefix63 (by decide +kernel)
theorem coprimeCap5Bin0 : coprimePrefix 2 5 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 2 (by decide)).trans
  have h : totientPrefixCap totientTable 5 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 5 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin0
theorem coprimeCap5Bin1 : coprimePrefix 4 5 ≤ 362677745884388752411852800/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 4 (by decide)).trans
  have h : totientPrefixCap totientTable 5 4 ≤ 362677745884388752411852800 := totientPrefix_step totientTable 5 0 4 0 362677745884388752411852800 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin1
theorem coprimeCap5Bin2 : coprimePrefix 8 5 ≤ 459391811453559086388346880/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 8 (by decide)).trans
  have h : totientPrefixCap totientTable 5 8 ≤ 459391811453559086388346880 := totientPrefix_step totientTable 5 0 8 0 459391811453559086388346880 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin2
theorem coprimeCap5Bin3 : coprimePrefix 16 5 ≤ 510166695877373511726006272/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 16 (by decide)).trans
  have h : totientPrefixCap totientTable 5 16 ≤ 510166695877373511726006272 := totientPrefix_step totientTable 5 0 16 0 510166695877373511726006272 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin3
theorem coprimeCap5Bin4 : coprimePrefix 32 5 ≤ 582589725984460290228912839/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 32 (by decide)).trans
  have h : totientPrefixCap totientTable 5 32 ≤ 582589725984460290228912839 := totientPrefix_step totientTable 5 0 32 0 582589725984460290228912839 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin4
theorem coprimeCap5Bin5 : coprimePrefix 64 5 ≤ 672251026409449398027395604/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 64 (by decide)).trans
  have h : totientPrefixCap totientTable 5 64 ≤ 672251026409449398027395604 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin5
theorem coprimeCap5Bin6 : coprimePrefix 128 5 ≤ 755268856605766492865039613/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 128 (by decide)).trans
  have h : totientPrefixCap totientTable 5 128 ≤ 755268856605766492865039613 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin6
theorem coprimeCap5Bin7 : coprimePrefix 256 5 ≤ 835275463836005219859395192/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 256 (by decide)).trans
  have h : totientPrefixCap totientTable 5 256 ≤ 835275463836005219859395192 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin7
theorem coprimeCap5Bin8 : coprimePrefix 512 5 ≤ 916396965549726129362668090/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 512 (by decide)).trans
  have h : totientPrefixCap totientTable 5 512 ≤ 916396965549726129362668090 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin8
theorem coprimeCap5Bin9 : coprimePrefix 1024 5 ≤ 996748694868340743768667514/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 5 1024 ≤ 996748694868340743768667514 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin9
theorem coprimeCap5Bin10 : coprimePrefix 2048 5 ≤ 1076960118873012293502456251/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 5 2048 ≤ 1076960118873012293502456251 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin10
theorem coprimeCap5Bin11 : coprimePrefix 4096 5 ≤ 1157285562485887688493241819/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 5 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 5 4096 ≤ 1157285562485887688493241819 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap5Bin11
end LegendreP2.Proofs.H28
