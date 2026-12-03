import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 35 64 ≤ 599715477232571647545025044 :=
  totientPrefix_step totientTable 35 0 64 0 599715477232571647545025044 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 35 128 ≤ 676789422149116815607030354 :=
  totientPrefix_step totientTable 35 64 64 599715477232571647545025044 77073944916545168062005310 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 35 192 ≤ 717040330562666865742495003 :=
  totientPrefix_step totientTable 35 128 64 676789422149116815607030354 40250908413550050135464649 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 35 256 ≤ 745531474907917498967372288 :=
  totientPrefix_step totientTable 35 192 64 717040330562666865742495003 28491144345250633224877285 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 35 320 ≤ 767754437788327513982520563 :=
  totientPrefix_step totientTable 35 256 64 745531474907917498967372288 22222962880410015015148275 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 35 384 ≤ 784191087718259728339958520 :=
  totientPrefix_step totientTable 35 320 64 767754437788327513982520563 16436649929932214357437957 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 35 448 ≤ 800247499672506167042877173 :=
  totientPrefix_step totientTable 35 384 64 784191087718259728339958520 16056411954246438702918653 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 35 512 ≤ 813638387192998631066902891 :=
  totientPrefix_step totientTable 35 448 64 800247499672506167042877173 13390887520492464024025718 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 35 576 ≤ 823902862377329530921424566 :=
  totientPrefix_step totientTable 35 512 64 813638387192998631066902891 10264475184330899854521675 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 35 640 ≤ 834856190740982232034599004 :=
  totientPrefix_step totientTable 35 576 64 823902862377329530921424566 10953328363652701113174438 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 35 704 ≤ 845021957849564903629860049 :=
  totientPrefix_step totientTable 35 640 64 834856190740982232034599004 10165767108582671595261045 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 35 768 ≤ 852596493558959482576487103 :=
  totientPrefix_step totientTable 35 704 64 845021957849564903629860049 7574535709394578946627054 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 35 832 ≤ 860733903507802965167278160 :=
  totientPrefix_step totientTable 35 768 64 852596493558959482576487103 8137409948843482590791057 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 35 896 ≤ 867746650453143292915964283 :=
  totientPrefix_step totientTable 35 832 64 860733903507802965167278160 7012746945340327748686123 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 35 960 ≤ 875034695396393594594814426 :=
  totientPrefix_step totientTable 35 896 64 867746650453143292915964283 7288044943250301678850143 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 35 1024 ≤ 881062269329964423757867607 :=
  totientPrefix_step totientTable 35 960 64 875034695396393594594814426 6027573933570829163053181 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 35 1088 ≤ 886999173342340341130227746 :=
  totientPrefix_step totientTable 35 1024 64 881062269329964423757867607 5936904012375917372360139 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 35 1152 ≤ 892568347215091034895833929 :=
  totientPrefix_step totientTable 35 1088 64 886999173342340341130227746 5569173872750693765606183 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 35 1216 ≤ 898441710054391643361181058 :=
  totientPrefix_step totientTable 35 1152 64 892568347215091034895833929 5873362839300608465347129 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 35 1280 ≤ 903292631783709260217008488 :=
  totientPrefix_step totientTable 35 1216 64 898441710054391643361181058 4850921729317616855827430 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 35 1344 ≤ 908498491052232411997276284 :=
  totientPrefix_step totientTable 35 1280 64 903292631783709260217008488 5205859268523151780267796 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 35 1408 ≤ 913486610859903847177725051 :=
  totientPrefix_step totientTable 35 1344 64 908498491052232411997276284 4988119807671435180448767 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 35 1472 ≤ 917632071885481914947119338 :=
  totientPrefix_step totientTable 35 1408 64 913486610859903847177725051 4145461025578067769394287 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 35 1536 ≤ 922117350260992737677969828 :=
  totientPrefix_step totientTable 35 1472 64 917632071885481914947119338 4485278375510822730850490 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 35 1600 ≤ 926194602746268598015177793 :=
  totientPrefix_step totientTable 35 1536 64 922117350260992737677969828 4077252485275860337207965 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 35 1664 ≤ 930329608177228085399795551 :=
  totientPrefix_step totientTable 35 1600 64 926194602746268598015177793 4135005430959487384617758 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 35 1728 ≤ 933771144018548403629624904 :=
  totientPrefix_step totientTable 35 1664 64 930329608177228085399795551 3441535841320318229829353 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 35 1792 ≤ 937047740410317716879713512 :=
  totientPrefix_step totientTable 35 1728 64 933771144018548403629624904 3276596391769313250088608 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 35 1856 ≤ 940547494809603970853026116 :=
  totientPrefix_step totientTable 35 1792 64 937047740410317716879713512 3499754399286253973312604 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 35 1920 ≤ 944061666639970425814160368 :=
  totientPrefix_step totientTable 35 1856 64 940547494809603970853026116 3514171830366454961134252 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 35 1984 ≤ 947257698002814409376875337 :=
  totientPrefix_step totientTable 35 1920 64 944061666639970425814160368 3196031362843983562714969 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 35 2048 ≤ 950524255099750882652609535 :=
  totientPrefix_step totientTable 35 1984 64 947257698002814409376875337 3266557096936473275734198 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 35 2112 ≤ 953528640161753823069924623 :=
  totientPrefix_step totientTable 35 2048 64 950524255099750882652609535 3004385062002940417315088 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 35 2176 ≤ 956505023488774542936818781 :=
  totientPrefix_step totientTable 35 2112 64 953528640161753823069924623 2976383327020719866894158 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 35 2240 ≤ 959256174729685878094117693 :=
  totientPrefix_step totientTable 35 2176 64 956505023488774542936818781 2751151240911335157298912 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 35 2304 ≤ 962095138771282516136244517 :=
  totientPrefix_step totientTable 35 2240 64 959256174729685878094117693 2838964041596638042126824 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 35 2368 ≤ 964779011466287820745332186 :=
  totientPrefix_step totientTable 35 2304 64 962095138771282516136244517 2683872695005304609087669 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 35 2432 ≤ 967639984172513860026902884 :=
  totientPrefix_step totientTable 35 2368 64 964779011466287820745332186 2860972706226039281570698 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 35 2496 ≤ 970504292895431952161793022 :=
  totientPrefix_step totientTable 35 2432 64 967639984172513860026902884 2864308722918092134890138 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 35 2560 ≤ 972832314643671224609220219 :=
  totientPrefix_step totientTable 35 2496 64 970504292895431952161793022 2328021748239272447427197 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 35 2624 ≤ 975448340560273375067298756 :=
  totientPrefix_step totientTable 35 2560 64 972832314643671224609220219 2616025916602150458078537 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 35 2688 ≤ 977780945404548207412973381 :=
  totientPrefix_step totientTable 35 2624 64 975448340560273375067298756 2332604844274832345674625 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 35 2752 ≤ 980188439227125067844174094 :=
  totientPrefix_step totientTable 35 2688 64 977780945404548207412973381 2407493822576860431200713 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 35 2816 ≤ 982333945121714683852224878 :=
  totientPrefix_step totientTable 35 2752 64 980188439227125067844174094 2145505894589616008050784 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 35 2880 ≤ 984567657309728365867942127 :=
  totientPrefix_step totientTable 35 2816 64 982333945121714683852224878 2233712188013682015717249 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 35 2944 ≤ 986785999549663074146263829 :=
  totientPrefix_step totientTable 35 2880 64 984567657309728365867942127 2218342239934708278321702 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 35 3008 ≤ 988987735103963474878679272 :=
  totientPrefix_step totientTable 35 2944 64 986785999549663074146263829 2201735554300400732415443 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 35 3072 ≤ 991105368416618122444696561 :=
  totientPrefix_step totientTable 35 3008 64 988987735103963474878679272 2117633312654647566017289 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 35 3136 ≤ 993163518154604381659070642 :=
  totientPrefix_step totientTable 35 3072 64 991105368416618122444696561 2058149737986259214374081 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 35 3200 ≤ 995097242887671915683470158 :=
  totientPrefix_step totientTable 35 3136 64 993163518154604381659070642 1933724733067534024399516 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 35 3264 ≤ 996931543745263793925157375 :=
  totientPrefix_step totientTable 35 3200 64 995097242887671915683470158 1834300857591878241687217 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 35 3328 ≤ 998968734997140398492222794 :=
  totientPrefix_step totientTable 35 3264 64 996931543745263793925157375 2037191251876604567065419 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 35 3392 ≤ 1000859599626654326641396498 :=
  totientPrefix_step totientTable 35 3328 64 998968734997140398492222794 1890864629513928149173704 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 35 3456 ≤ 1002750897494913566467290479 :=
  totientPrefix_step totientTable 35 3392 64 1000859599626654326641396498 1891297868259239825893981 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 35 3520 ≤ 1004484875321055492735034777 :=
  totientPrefix_step totientTable 35 3456 64 1002750897494913566467290479 1733977826141926267744298 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 35 3584 ≤ 1006398235212974344004642015 :=
  totientPrefix_step totientTable 35 3520 64 1004484875321055492735034777 1913359891918851269607238 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 35 3648 ≤ 1008219878458996213678447099 :=
  totientPrefix_step totientTable 35 3584 64 1006398235212974344004642015 1821643246021869673805084 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 35 3712 ≤ 1010011819814938867060451416 :=
  totientPrefix_step totientTable 35 3648 64 1008219878458996213678447099 1791941355942653382004317 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 35 3776 ≤ 1011441691076354773992612608 :=
  totientPrefix_step totientTable 35 3712 64 1010011819814938867060451416 1429871261415906932161192 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 35 3840 ≤ 1013135683250452694597561489 :=
  totientPrefix_step totientTable 35 3776 64 1011441691076354773992612608 1693992174097920604948881 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 35 3904 ≤ 1015000132998084736262824809 :=
  totientPrefix_step totientTable 35 3840 64 1013135683250452694597561489 1864449747632041665263320 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 35 3968 ≤ 1016641911255314326151194412 :=
  totientPrefix_step totientTable 35 3904 64 1015000132998084736262824809 1641778257229589888369603 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 35 4032 ≤ 1018145741791129284384876643 :=
  totientPrefix_step totientTable 35 3968 64 1016641911255314326151194412 1503830535814958233682231 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 35 4096 ≤ 1019691050359150884605410109 :=
  totientPrefix_step totientTable 35 4032 64 1018145741791129284384876643 1545308568021600220533466 prefix63 (by decide +kernel)
theorem coprimeCap35Bin0 : coprimePrefix 2 35 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 2 (by decide)).trans
  have h : totientPrefixCap totientTable 35 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 35 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin0
theorem coprimeCap35Bin1 : coprimePrefix 4 35 ≤ 362677745884388752411852800/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 4 (by decide)).trans
  have h : totientPrefixCap totientTable 35 4 ≤ 362677745884388752411852800 := totientPrefix_step totientTable 35 0 4 0 362677745884388752411852800 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin1
theorem coprimeCap35Bin2 : coprimePrefix 8 35 ≤ 435213295061266502894223360/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 8 (by decide)).trans
  have h : totientPrefixCap totientTable 35 8 ≤ 435213295061266502894223360 := totientPrefix_step totientTable 35 0 8 0 435213295061266502894223360 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin2
theorem coprimeCap35Bin3 : coprimePrefix 16 35 ≤ 461809663092788344737759232/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 16 (by decide)).trans
  have h : totientPrefixCap totientTable 35 16 ≤ 461809663092788344737759232 := totientPrefix_step totientTable 35 0 16 0 461809663092788344737759232 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin3
theorem coprimeCap35Bin4 : coprimePrefix 32 35 ≤ 522143435003728831493604039/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 32 (by decide)).trans
  have h : totientPrefixCap totientTable 35 32 ≤ 522143435003728831493604039 := totientPrefix_step totientTable 35 0 32 0 522143435003728831493604039 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin4
theorem coprimeCap35Bin5 : coprimePrefix 64 35 ≤ 599715477232571647545025044/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 64 (by decide)).trans
  have h : totientPrefixCap totientTable 35 64 ≤ 599715477232571647545025044 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin5
theorem coprimeCap35Bin6 : coprimePrefix 128 35 ≤ 676789422149116815607030354/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 128 (by decide)).trans
  have h : totientPrefixCap totientTable 35 128 ≤ 676789422149116815607030354 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin6
theorem coprimeCap35Bin7 : coprimePrefix 256 35 ≤ 745531474907917498967372288/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 256 (by decide)).trans
  have h : totientPrefixCap totientTable 35 256 ≤ 745531474907917498967372288 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin7
theorem coprimeCap35Bin8 : coprimePrefix 512 35 ≤ 813638387192998631066902891/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 512 (by decide)).trans
  have h : totientPrefixCap totientTable 35 512 ≤ 813638387192998631066902891 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin8
theorem coprimeCap35Bin9 : coprimePrefix 1024 35 ≤ 881062269329964423757867607/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 35 1024 ≤ 881062269329964423757867607 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin9
theorem coprimeCap35Bin10 : coprimePrefix 2048 35 ≤ 950524255099750882652609535/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 35 2048 ≤ 950524255099750882652609535 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin10
theorem coprimeCap35Bin11 : coprimePrefix 4096 35 ≤ 1019691050359150884605410109/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 35 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 35 4096 ≤ 1019691050359150884605410109 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap35Bin11
end LegendreP2.Proofs.H28
