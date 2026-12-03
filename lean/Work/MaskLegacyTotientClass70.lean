import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 70 64 ≤ 321775057790997909342068557 :=
  totientPrefix_step totientTable 70 0 64 0 321775057790997909342068557 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 70 128 ≤ 355014364358118906264961797 :=
  totientPrefix_step totientTable 70 64 64 321775057790997909342068557 33239306567120996922893240 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 70 192 ≤ 375396846993671486225164531 :=
  totientPrefix_step totientTable 70 128 64 355014364358118906264961797 20382482635552579960202734 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 70 256 ≤ 390517110549798592702410491 :=
  totientPrefix_step totientTable 70 192 64 375396846993671486225164531 15120263556127106477245960 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 70 320 ≤ 400721172214056757195452421 :=
  totientPrefix_step totientTable 70 256 64 390517110549798592702410491 10204061664258164493041930 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 70 384 ≤ 408794240724588242114793989 :=
  totientPrefix_step totientTable 70 320 64 400721172214056757195452421 8073068510531484919341568 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 70 448 ≤ 416573731921357713145081470 :=
  totientPrefix_step totientTable 70 384 64 408794240724588242114793989 7779491196769471030287481 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 70 512 ≤ 423121276643200038364492400 :=
  totientPrefix_step totientTable 70 448 64 416573731921357713145081470 6547544721842325219410930 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 70 576 ≤ 428804315824174652597937627 :=
  totientPrefix_step totientTable 70 512 64 423121276643200038364492400 5683039180974614233445227 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 70 640 ≤ 434135018526925474839146583 :=
  totientPrefix_step totientTable 70 576 64 428804315824174652597937627 5330702702750822241208956 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 70 704 ≤ 439602414081531362355305576 :=
  totientPrefix_step totientTable 70 640 64 434135018526925474839146583 5467395554605887516158993 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 70 768 ≤ 443802252834371240461693114 :=
  totientPrefix_step totientTable 70 704 64 439602414081531362355305576 4199838752839878106387538 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 70 832 ≤ 448171783141200938561172696 :=
  totientPrefix_step totientTable 70 768 64 443802252834371240461693114 4369530306829698099479582 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 70 896 ≤ 451172918531785579770882813 :=
  totientPrefix_step totientTable 70 832 64 448171783141200938561172696 3001135390584641209710117 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 70 960 ≤ 454918192714784561056624703 :=
  totientPrefix_step totientTable 70 896 64 451172918531785579770882813 3745274182998981285741890 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 70 1024 ≤ 457940992686764385393375207 :=
  totientPrefix_step totientTable 70 960 64 454918192714784561056624703 3022799971979824336750504 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 70 1088 ≤ 460900318123647194520083323 :=
  totientPrefix_step totientTable 70 1024 64 457940992686764385393375207 2959325436882809126708116 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 70 1152 ≤ 463764031390916382297896302 :=
  totientPrefix_step totientTable 70 1088 64 460900318123647194520083323 2863713267269187777812979 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 70 1216 ≤ 466507307454677074497004120 :=
  totientPrefix_step totientTable 70 1152 64 463764031390916382297896302 2743276063760692199107818 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 70 1280 ≤ 469157613256783785377861905 :=
  totientPrefix_step totientTable 70 1216 64 466507307454677074497004120 2650305802106710880857785 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 70 1344 ≤ 471591545250867286244371276 :=
  totientPrefix_step totientTable 70 1280 64 469157613256783785377861905 2433931994083500866509371 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 70 1408 ≤ 473884196778372484822419475 :=
  totientPrefix_step totientTable 70 1344 64 471591545250867286244371276 2292651527505198578048199 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 70 1472 ≤ 476182012253989831862378099 :=
  totientPrefix_step totientTable 70 1408 64 473884196778372484822419475 2297815475617347039958624 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 70 1536 ≤ 478315097426621497216276714 :=
  totientPrefix_step totientTable 70 1472 64 476182012253989831862378099 2133085172631665353898615 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 70 1600 ≤ 480281197970971281902885152 :=
  totientPrefix_step totientTable 70 1536 64 478315097426621497216276714 1966100544349784686608438 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 70 1664 ≤ 482157825036027146838622855 :=
  totientPrefix_step totientTable 70 1600 64 480281197970971281902885152 1876627065055864935737703 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 70 1728 ≤ 484049677340828287865677531 :=
  totientPrefix_step totientTable 70 1664 64 482157825036027146838622855 1891852304801141027054676 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 70 1792 ≤ 485874821878532137108830699 :=
  totientPrefix_step totientTable 70 1728 64 484049677340828287865677531 1825144537703849243153168 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 70 1856 ≤ 487688517546409374523161064 :=
  totientPrefix_step totientTable 70 1792 64 485874821878532137108830699 1813695667877237414330365 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 70 1920 ≤ 489143473925185864757535665 :=
  totientPrefix_step totientTable 70 1856 64 487688517546409374523161064 1454956378776490234374601 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 70 1984 ≤ 491023148788269367462878162 :=
  totientPrefix_step totientTable 70 1920 64 489143473925185864757535665 1879674863083502705342497 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 70 2048 ≤ 492583262412986497259234328 :=
  totientPrefix_step totientTable 70 1984 64 491023148788269367462878162 1560113624717129796356166 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 70 2112 ≤ 494165697178143454109089007 :=
  totientPrefix_step totientTable 70 2048 64 492583262412986497259234328 1582434765156956849854679 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 70 2176 ≤ 495604705365127348416735458 :=
  totientPrefix_step totientTable 70 2112 64 494165697178143454109089007 1439008186983894307646451 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 70 2240 ≤ 497026740946159849641579664 :=
  totientPrefix_step totientTable 70 2176 64 495604705365127348416735458 1422035581032501224844206 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 70 2304 ≤ 498331107380366133838348215 :=
  totientPrefix_step totientTable 70 2240 64 497026740946159849641579664 1304366434206284196768551 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 70 2368 ≤ 499715693517445948724622772 :=
  totientPrefix_step totientTable 70 2304 64 498331107380366133838348215 1384586137079814886274557 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 70 2432 ≤ 501132676717836785529898764 :=
  totientPrefix_step totientTable 70 2368 64 499715693517445948724622772 1416983200390836805275992 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 70 2496 ≤ 502520617373314955487624190 :=
  totientPrefix_step totientTable 70 2432 64 501132676717836785529898764 1387940655478169957725426 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 70 2560 ≤ 503674701386887439231358314 :=
  totientPrefix_step totientTable 70 2496 64 502520617373314955487624190 1154084013572483743734124 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 70 2624 ≤ 504986679061559220758476945 :=
  totientPrefix_step totientTable 70 2560 64 503674701386887439231358314 1311977674671781527118631 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 70 2688 ≤ 506189400153680921168602105 :=
  totientPrefix_step totientTable 70 2624 64 504986679061559220758476945 1202721092121700410125160 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 70 2752 ≤ 507434507225379489767246863 :=
  totientPrefix_step totientTable 70 2688 64 506189400153680921168602105 1245107071698568598644758 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 70 2816 ≤ 508449748343342199029805403 :=
  totientPrefix_step totientTable 70 2752 64 507434507225379489767246863 1015241117962709262558540 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 70 2880 ≤ 509525932404712951907261356 :=
  totientPrefix_step totientTable 70 2816 64 508449748343342199029805403 1076184061370752877455953 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 70 2944 ≤ 510603987295673242283885730 :=
  totientPrefix_step totientTable 70 2880 64 509525932404712951907261356 1078054890960290376624374 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 70 3008 ≤ 511661695878300907365215926 :=
  totientPrefix_step totientTable 70 2944 64 510603987295673242283885730 1057708582627665081330196 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 70 3072 ≤ 512790270989996625228419847 :=
  totientPrefix_step totientTable 70 3008 64 511661695878300907365215926 1128575111695717863203921 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 70 3136 ≤ 513884675022511372698183104 :=
  totientPrefix_step totientTable 70 3072 64 512790270989996625228419847 1094404032514747469763257 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 70 3200 ≤ 514816044916700633780585006 :=
  totientPrefix_step totientTable 70 3136 64 513884675022511372698183104 931369894189261082401902 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 70 3264 ≤ 515886377296363288972762830 :=
  totientPrefix_step totientTable 70 3200 64 514816044916700633780585006 1070332379662655192177824 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 70 3328 ≤ 516810909961113251653599939 :=
  totientPrefix_step totientTable 70 3264 64 515886377296363288972762830 924532664749962680837109 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 70 3392 ≤ 517855367846776769668294342 :=
  totientPrefix_step totientTable 70 3328 64 516810909961113251653599939 1044457885663518014694403 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 70 3456 ≤ 518701220154085278601612948 :=
  totientPrefix_step totientTable 70 3392 64 517855367846776769668294342 845852307308508933318606 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 70 3520 ≤ 519577736995574113271444774 :=
  totientPrefix_step totientTable 70 3456 64 518701220154085278601612948 876516841488834669831826 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 70 3584 ≤ 520523413334442206895811316 :=
  totientPrefix_step totientTable 70 3520 64 519577736995574113271444774 945676338868093624366542 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 70 3648 ≤ 521395573884676569350486651 :=
  totientPrefix_step totientTable 70 3584 64 520523413334442206895811316 872160550234362454675335 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 70 3712 ≤ 522323302268529492537290352 :=
  totientPrefix_step totientTable 70 3648 64 521395573884676569350486651 927728383852923186803701 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 70 3776 ≤ 523044481640106110725969605 :=
  totientPrefix_step totientTable 70 3712 64 522323302268529492537290352 721179371576618188679253 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 70 3840 ≤ 523992209325266829840025824 :=
  totientPrefix_step totientTable 70 3776 64 523044481640106110725969605 947727685160719114056219 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 70 3904 ≤ 524773887252601433496079768 :=
  totientPrefix_step totientTable 70 3840 64 523992209325266829840025824 781677927334603656053944 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 70 3968 ≤ 525618762467044958688316250 :=
  totientPrefix_step totientTable 70 3904 64 524773887252601433496079768 844875214443525192236482 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 70 4032 ≤ 526367552287216791778115003 :=
  totientPrefix_step totientTable 70 3968 64 525618762467044958688316250 748789820171833089798753 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 70 4096 ≤ 527107787946164387346175781 :=
  totientPrefix_step totientTable 70 4032 64 526367552287216791778115003 740235658947595568060778 prefix63 (by decide +kernel)
theorem coprimeCap70Bin0 : coprimePrefix 2 70 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 2 (by decide)).trans
  have h : totientPrefixCap totientTable 70 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 70 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin0
theorem coprimeCap70Bin1 : coprimePrefix 4 70 ≤ 217606647530633251447111680/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 4 (by decide)).trans
  have h : totientPrefixCap totientTable 70 4 ≤ 217606647530633251447111680 := totientPrefix_step totientTable 70 0 4 0 217606647530633251447111680 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin1
theorem coprimeCap70Bin2 : coprimePrefix 8 70 ≤ 217606647530633251447111680/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 8 (by decide)).trans
  have h : totientPrefixCap totientTable 70 8 ≤ 217606647530633251447111680 := totientPrefix_step totientTable 70 0 8 0 217606647530633251447111680 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin2
theorem coprimeCap70Bin3 : coprimePrefix 16 70 ≤ 244203015562155093290647552/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 16 (by decide)).trans
  have h : totientPrefixCap totientTable 70 16 ≤ 244203015562155093290647552 := totientPrefix_step totientTable 70 0 16 0 244203015562155093290647552 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin3
theorem coprimeCap70Bin4 : coprimePrefix 32 70 ≤ 277940419441573738202956487/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 32 (by decide)).trans
  have h : totientPrefixCap totientTable 70 32 ≤ 277940419441573738202956487 := totientPrefix_step totientTable 70 0 32 0 277940419441573738202956487 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin4
theorem coprimeCap70Bin5 : coprimePrefix 64 70 ≤ 321775057790997909342068557/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 64 (by decide)).trans
  have h : totientPrefixCap totientTable 70 64 ≤ 321775057790997909342068557 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin5
theorem coprimeCap70Bin6 : coprimePrefix 128 70 ≤ 355014364358118906264961797/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 128 (by decide)).trans
  have h : totientPrefixCap totientTable 70 128 ≤ 355014364358118906264961797 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin6
theorem coprimeCap70Bin7 : coprimePrefix 256 70 ≤ 390517110549798592702410491/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 256 (by decide)).trans
  have h : totientPrefixCap totientTable 70 256 ≤ 390517110549798592702410491 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin7
theorem coprimeCap70Bin8 : coprimePrefix 512 70 ≤ 423121276643200038364492400/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 512 (by decide)).trans
  have h : totientPrefixCap totientTable 70 512 ≤ 423121276643200038364492400 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin8
theorem coprimeCap70Bin9 : coprimePrefix 1024 70 ≤ 457940992686764385393375207/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 70 1024 ≤ 457940992686764385393375207 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin9
theorem coprimeCap70Bin10 : coprimePrefix 2048 70 ≤ 492583262412986497259234328/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 70 2048 ≤ 492583262412986497259234328 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin10
theorem coprimeCap70Bin11 : coprimePrefix 4096 70 ≤ 527107787946164387346175781/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 70 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 70 4096 ≤ 527107787946164387346175781 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap70Bin11
end LegendreP2.Proofs.H28
