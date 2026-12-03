import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 15 64 ≤ 481140003092036769325927614 :=
  totientPrefix_step totientTable 15 0 64 0 481140003092036769325927614 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 15 128 ≤ 530162682237437295065746328 :=
  totientPrefix_step totientTable 15 64 64 481140003092036769325927614 49022679145400525739818714 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 15 192 ≤ 561824765861611655563394768 :=
  totientPrefix_step totientTable 15 128 64 530162682237437295065746328 31662083624174360497648440 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 15 256 ≤ 584711064782262696491877823 :=
  totientPrefix_step totientTable 15 192 64 561824765861611655563394768 22886298920651040928483055 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 15 320 ≤ 602413900274721469947096027 :=
  totientPrefix_step totientTable 15 256 64 584711064782262696491877823 17702835492458773455218204 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 15 384 ≤ 615901385448484147643368180 :=
  totientPrefix_step totientTable 15 320 64 602413900274721469947096027 13487485173762677696272153 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 15 448 ≤ 628592925568136165394562767 :=
  totientPrefix_step totientTable 15 384 64 615901385448484147643368180 12691540119652017751194587 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 15 512 ≤ 639383598304506165230419831 :=
  totientPrefix_step totientTable 15 448 64 628592925568136165394562767 10790672736369999835857064 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 15 576 ≤ 648342565330800534109434680 :=
  totientPrefix_step totientTable 15 512 64 639383598304506165230419831 8958967026294368879014849 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 15 640 ≤ 656386529057315671237072771 :=
  totientPrefix_step totientTable 15 576 64 648342565330800534109434680 8043963726515137127638091 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 15 704 ≤ 663669942325354154004971072 :=
  totientPrefix_step totientTable 15 640 64 656386529057315671237072771 7283413268038482767898301 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 15 768 ≤ 670501909711393418830783498 :=
  totientPrefix_step totientTable 15 704 64 663669942325354154004971072 6831967386039264825812426 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 15 832 ≤ 676818444446693891946752792 :=
  totientPrefix_step totientTable 15 768 64 670501909711393418830783498 6316534735300473115969294 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 15 896 ≤ 682041188551838345128688102 :=
  totientPrefix_step totientTable 15 832 64 676818444446693891946752792 5222744105144453181935310 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 15 960 ≤ 687643934718605143858811703 :=
  totientPrefix_step totientTable 15 896 64 682041188551838345128688102 5602746166766798730123601 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 15 1024 ≤ 692915382576028202586339728 :=
  totientPrefix_step totientTable 15 960 64 687643934718605143858811703 5271447857423058727528025 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 15 1088 ≤ 697117892415443480733056031 :=
  totientPrefix_step totientTable 15 1024 64 692915382576028202586339728 4202509839415278146716303 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 15 1152 ≤ 701475345797320024337083556 :=
  totientPrefix_step totientTable 15 1088 64 697117892415443480733056031 4357453381876543604027525 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 15 1216 ≤ 705856573985891992141526031 :=
  totientPrefix_step totientTable 15 1152 64 701475345797320024337083556 4381228188571967804442475 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 15 1280 ≤ 709778523830049036147805867 :=
  totientPrefix_step totientTable 15 1216 64 705856573985891992141526031 3921949844157044006279836 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 15 1344 ≤ 713708750028608806923744062 :=
  totientPrefix_step totientTable 15 1280 64 709778523830049036147805867 3930226198559770775938195 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 15 1408 ≤ 717395724509046417513323164 :=
  totientPrefix_step totientTable 15 1344 64 713708750028608806923744062 3686974480437610589579102 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 15 1472 ≤ 720905729233669937288731578 :=
  totientPrefix_step totientTable 15 1408 64 717395724509046417513323164 3510004724623519775408414 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 15 1536 ≤ 724259581004279432162401538 :=
  totientPrefix_step totientTable 15 1472 64 720905729233669937288731578 3353851770609494873669960 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 15 1600 ≤ 727595978601919710491946734 :=
  totientPrefix_step totientTable 15 1536 64 724259581004279432162401538 3336397597640278329545196 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 15 1664 ≤ 730728038900647521315421050 :=
  totientPrefix_step totientTable 15 1600 64 727595978601919710491946734 3132060298727810823474316 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 15 1728 ≤ 733197230217195077690372780 :=
  totientPrefix_step totientTable 15 1664 64 730728038900647521315421050 2469191316547556374951730 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 15 1792 ≤ 736089810799098408555269140 :=
  totientPrefix_step totientTable 15 1728 64 733197230217195077690372780 2892580581903330864896360 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 15 1856 ≤ 738720920635823805956608979 :=
  totientPrefix_step totientTable 15 1792 64 736089810799098408555269140 2631109836725397401339839 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 15 1920 ≤ 741279137289434448512918032 :=
  totientPrefix_step totientTable 15 1856 64 738720920635823805956608979 2558216653610642556309053 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 15 1984 ≤ 743863154804356114844640701 :=
  totientPrefix_step totientTable 15 1920 64 741279137289434448512918032 2584017514921666331722669 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 15 2048 ≤ 746199844058419698224612253 :=
  totientPrefix_step totientTable 15 1984 64 743863154804356114844640701 2336689254063583379971552 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 15 2112 ≤ 748467289554034647588789235 :=
  totientPrefix_step totientTable 15 2048 64 746199844058419698224612253 2267445495614949364176982 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 15 2176 ≤ 750961819453227851478435378 :=
  totientPrefix_step totientTable 15 2112 64 748467289554034647588789235 2494529899193203889646143 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 15 2240 ≤ 753180256069033702903991442 :=
  totientPrefix_step totientTable 15 2176 64 750961819453227851478435378 2218436615805851425556064 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 15 2304 ≤ 755262447344925997951343959 :=
  totientPrefix_step totientTable 15 2240 64 753180256069033702903991442 2082191275892295047352517 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 15 2368 ≤ 757359131922046676526392701 :=
  totientPrefix_step totientTable 15 2304 64 755262447344925997951343959 2096684577120678575048742 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 15 2432 ≤ 759464217316586816639239000 :=
  totientPrefix_step totientTable 15 2368 64 757359131922046676526392701 2105085394540140112846299 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 15 2496 ≤ 761549806599749272030971977 :=
  totientPrefix_step totientTable 15 2432 64 759464217316586816639239000 2085589283162455391732977 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 15 2560 ≤ 763606013000583414735941793 :=
  totientPrefix_step totientTable 15 2496 64 761549806599749272030971977 2056206400834142704969816 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 15 2624 ≤ 765546442300145795843050555 :=
  totientPrefix_step totientTable 15 2560 64 763606013000583414735941793 1940429299562381107108762 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 15 2688 ≤ 767458865748338989571955741 :=
  totientPrefix_step totientTable 15 2624 64 765546442300145795843050555 1912423448193193728905186 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 15 2752 ≤ 769199213618226536414374307 :=
  totientPrefix_step totientTable 15 2688 64 767458865748338989571955741 1740347869887546842418566 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 15 2816 ≤ 770920325989581083385976675 :=
  totientPrefix_step totientTable 15 2752 64 769199213618226536414374307 1721112371354546971602368 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 15 2880 ≤ 772626758358742082252166471 :=
  totientPrefix_step totientTable 15 2816 64 770920325989581083385976675 1706432369160998866189796 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 15 2944 ≤ 774413499117821958238597206 :=
  totientPrefix_step totientTable 15 2880 64 772626758358742082252166471 1786740759079875986430735 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 15 3008 ≤ 776033881320379192588560010 :=
  totientPrefix_step totientTable 15 2944 64 774413499117821958238597206 1620382202557234349962804 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 15 3072 ≤ 777595829603481955027471323 :=
  totientPrefix_step totientTable 15 3008 64 776033881320379192588560010 1561948283102762438911313 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 15 3136 ≤ 779337906089251201430040578 :=
  totientPrefix_step totientTable 15 3072 64 777595829603481955027471323 1742076485769246402569255 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 15 3200 ≤ 780829840775539496787908827 :=
  totientPrefix_step totientTable 15 3136 64 779337906089251201430040578 1491934686288295357868249 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 15 3264 ≤ 782417360023467111243129808 :=
  totientPrefix_step totientTable 15 3200 64 780829840775539496787908827 1587519247927614455220981 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 15 3328 ≤ 783956795697280563165992457 :=
  totientPrefix_step totientTable 15 3264 64 782417360023467111243129808 1539435673813451922862649 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 15 3392 ≤ 785417136772804233114063536 :=
  totientPrefix_step totientTable 15 3328 64 783956795697280563165992457 1460341075523669948071079 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 15 3456 ≤ 786936500520722927839264240 :=
  totientPrefix_step totientTable 15 3392 64 785417136772804233114063536 1519363747918694725200704 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 15 3520 ≤ 788339024397639188687346042 :=
  totientPrefix_step totientTable 15 3456 64 786936500520722927839264240 1402523876916260848081802 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 15 3584 ≤ 789760738115594101252354500 :=
  totientPrefix_step totientTable 15 3520 64 788339024397639188687346042 1421713717954912565008458 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 15 3648 ≤ 791161782185134110764596570 :=
  totientPrefix_step totientTable 15 3584 64 789760738115594101252354500 1401044069540009512242070 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 15 3712 ≤ 792415879273742624550152045 :=
  totientPrefix_step totientTable 15 3648 64 791161782185134110764596570 1254097088608513785555475 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 15 3776 ≤ 793495509485359370809557005 :=
  totientPrefix_step totientTable 15 3712 64 792415879273742624550152045 1079630211616746259404960 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 15 3840 ≤ 794897243376774052722049622 :=
  totientPrefix_step totientTable 15 3776 64 793495509485359370809557005 1401733891414681912492617 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 15 3904 ≤ 796196199407316738852163781 :=
  totientPrefix_step totientTable 15 3840 64 794897243376774052722049622 1298956030542686130114159 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 15 3968 ≤ 797487991732233799665508068 :=
  totientPrefix_step totientTable 15 3904 64 796196199407316738852163781 1291792324917060813344287 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 15 4032 ≤ 798608510506379802743242021 :=
  totientPrefix_step totientTable 15 3968 64 797487991732233799665508068 1120518774146003077733953 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 15 4096 ≤ 799802986578050710519196100 :=
  totientPrefix_step totientTable 15 4032 64 798608510506379802743242021 1194476071670907775954079 prefix63 (by decide +kernel)
theorem coprimeCap15Bin0 : coprimePrefix 2 15 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 2 (by decide)).trans
  have h : totientPrefixCap totientTable 15 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 15 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin0
theorem coprimeCap15Bin1 : coprimePrefix 4 15 ≤ 290142196707511001929482240/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 4 (by decide)).trans
  have h : totientPrefixCap totientTable 15 4 ≤ 290142196707511001929482240 := totientPrefix_step totientTable 15 0 4 0 290142196707511001929482240 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin1
theorem coprimeCap15Bin2 : coprimePrefix 8 15 ≤ 314320713099803585423605760/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 8 (by decide)).trans
  have h : totientPrefixCap totientTable 15 8 ≤ 314320713099803585423605760 := totientPrefix_step totientTable 15 0 8 0 314320713099803585423605760 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin2
theorem coprimeCap15Bin3 : coprimePrefix 16 15 ≤ 365095597523618010761265152/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 16 (by decide)).trans
  have h : totientPrefixCap totientTable 15 16 ≤ 365095597523618010761265152 := totientPrefix_step totientTable 15 0 16 0 365095597523618010761265152 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin3
theorem coprimeCap15Bin4 : coprimePrefix 32 15 ≤ 425429369434558497517109959/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 32 (by decide)).trans
  have h : totientPrefixCap totientTable 15 32 ≤ 425429369434558497517109959 := totientPrefix_step totientTable 15 0 32 0 425429369434558497517109959 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin4
theorem coprimeCap15Bin5 : coprimePrefix 64 15 ≤ 481140003092036769325927614/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 64 (by decide)).trans
  have h : totientPrefixCap totientTable 15 64 ≤ 481140003092036769325927614 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin5
theorem coprimeCap15Bin6 : coprimePrefix 128 15 ≤ 530162682237437295065746328/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 128 (by decide)).trans
  have h : totientPrefixCap totientTable 15 128 ≤ 530162682237437295065746328 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin6
theorem coprimeCap15Bin7 : coprimePrefix 256 15 ≤ 584711064782262696491877823/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 256 (by decide)).trans
  have h : totientPrefixCap totientTable 15 256 ≤ 584711064782262696491877823 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin7
theorem coprimeCap15Bin8 : coprimePrefix 512 15 ≤ 639383598304506165230419831/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 512 (by decide)).trans
  have h : totientPrefixCap totientTable 15 512 ≤ 639383598304506165230419831 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin8
theorem coprimeCap15Bin9 : coprimePrefix 1024 15 ≤ 692915382576028202586339728/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 15 1024 ≤ 692915382576028202586339728 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin9
theorem coprimeCap15Bin10 : coprimePrefix 2048 15 ≤ 746199844058419698224612253/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 15 2048 ≤ 746199844058419698224612253 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin10
theorem coprimeCap15Bin11 : coprimePrefix 4096 15 ≤ 799802986578050710519196100/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 15 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 15 4096 ≤ 799802986578050710519196100 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap15Bin11
end LegendreP2.Proofs.H28
