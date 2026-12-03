import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 42 64 ≤ 267272652090038377382398455 :=
  totientPrefix_step totientTable 42 0 64 0 267272652090038377382398455 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 42 128 ≤ 297330678213011137467306774 :=
  totientPrefix_step totientTable 42 64 64 267272652090038377382398455 30058026122972760084908319 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 42 192 ≤ 314066452721479866825685503 :=
  totientPrefix_step totientTable 42 128 64 297330678213011137467306774 16735774508468729358378729 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 42 256 ≤ 326788152374594006209018831 :=
  totientPrefix_step totientTable 42 192 64 314066452721479866825685503 12721699653114139383333328 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 42 320 ≤ 335903106042326618355894512 :=
  totientPrefix_step totientTable 42 256 64 326788152374594006209018831 9114953667732612146875681 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 42 384 ≤ 342968275563358542511990002 :=
  totientPrefix_step totientTable 42 320 64 335903106042326618355894512 7065169521031924156095490 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 42 448 ≤ 349355658682772811667237650 :=
  totientPrefix_step totientTable 42 384 64 342968275563358542511990002 6387383119414269155247648 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 42 512 ≤ 354810417229019976650451090 :=
  totientPrefix_step totientTable 42 448 64 349355658682772811667237650 5454758546247164983213440 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 42 576 ≤ 359783493889748333816842849 :=
  totientPrefix_step totientTable 42 512 64 354810417229019976650451090 4973076660728357166391759 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 42 640 ≤ 363539443614498513749116550 :=
  totientPrefix_step totientTable 42 576 64 359783493889748333816842849 3755949724750179932273701 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 42 704 ≤ 368159035437643190259664579 :=
  totientPrefix_step totientTable 42 640 64 363539443614498513749116550 4619591823144676510548029 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 42 768 ≤ 371585278704288739450726609 :=
  totientPrefix_step totientTable 42 704 64 368159035437643190259664579 3426243266645549191062030 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 42 832 ≤ 375048859490170445007246505 :=
  totientPrefix_step totientTable 42 768 64 371585278704288739450726609 3463580785881705556519896 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 42 896 ≤ 377918402940524239931102518 :=
  totientPrefix_step totientTable 42 832 64 375048859490170445007246505 2869543450353794923856013 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 42 960 ≤ 380815851442039123434968579 :=
  totientPrefix_step totientTable 42 896 64 377918402940524239931102518 2897448501514883503866061 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 42 1024 ≤ 383466427303533937933175795 :=
  totientPrefix_step totientTable 42 960 64 380815851442039123434968579 2650575861494814498207216 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 42 1088 ≤ 385973188096927122592782116 :=
  totientPrefix_step totientTable 42 1024 64 383466427303533937933175795 2506760793393184659606321 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 42 1152 ≤ 388517881612525529619585324 :=
  totientPrefix_step totientTable 42 1088 64 385973188096927122592782116 2544693515598407026803208 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 42 1216 ≤ 390761974344820058339266813 :=
  totientPrefix_step totientTable 42 1152 64 388517881612525529619585324 2244092732294528719681489 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 42 1280 ≤ 393164606574132506210918347 :=
  totientPrefix_step totientTable 42 1216 64 390761974344820058339266813 2402632229312447871651534 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 42 1344 ≤ 395029158063053853962796296 :=
  totientPrefix_step totientTable 42 1280 64 393164606574132506210918347 1864551488921347751877949 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 42 1408 ≤ 396879732163213765680415863 :=
  totientPrefix_step totientTable 42 1344 64 395029158063053853962796296 1850574100159911717619567 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 42 1472 ≤ 398788753311702983352350392 :=
  totientPrefix_step totientTable 42 1408 64 396879732163213765680415863 1909021148489217671934529 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 42 1536 ≤ 400434863763376884111730278 :=
  totientPrefix_step totientTable 42 1472 64 398788753311702983352350392 1646110451673900759379886 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 42 1600 ≤ 402140133338348427871894876 :=
  totientPrefix_step totientTable 42 1536 64 400434863763376884111730278 1705269574971543760164598 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 42 1664 ≤ 403841498700853462347371763 :=
  totientPrefix_step totientTable 42 1600 64 402140133338348427871894876 1701365362505034475476887 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 42 1728 ≤ 405303778437122225070182624 :=
  totientPrefix_step totientTable 42 1664 64 403841498700853462347371763 1462279736268762722810861 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 42 1792 ≤ 406794940955387493545540380 :=
  totientPrefix_step totientTable 42 1728 64 405303778437122225070182624 1491162518265268475357756 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 42 1856 ≤ 408079470789377346051083023 :=
  totientPrefix_step totientTable 42 1792 64 406794940955387493545540380 1284529833989852505542643 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 42 1920 ≤ 409572312299083668411675886 :=
  totientPrefix_step totientTable 42 1856 64 408079470789377346051083023 1492841509706322360592863 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 42 1984 ≤ 410853438731504929777627865 :=
  totientPrefix_step totientTable 42 1920 64 409572312299083668411675886 1281126432421261365951979 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 42 2048 ≤ 412432300312612222569657340 :=
  totientPrefix_step totientTable 42 1984 64 410853438731504929777627865 1578861581107292792029475 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 42 2112 ≤ 413531231386600574400280233 :=
  totientPrefix_step totientTable 42 2048 64 412432300312612222569657340 1098931073988351830622893 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 42 2176 ≤ 414825158287702202835740796 :=
  totientPrefix_step totientTable 42 2112 64 413531231386600574400280233 1293926901101628435460563 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 42 2240 ≤ 415890746970650815916956511 :=
  totientPrefix_step totientTable 42 2176 64 414825158287702202835740796 1065588682948613081215715 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 42 2304 ≤ 417053952474381502853444692 :=
  totientPrefix_step totientTable 42 2240 64 415890746970650815916956511 1163205503730686936488181 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 42 2368 ≤ 418275007222983555124832732 :=
  totientPrefix_step totientTable 42 2304 64 417053952474381502853444692 1221054748602052271388040 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 42 2432 ≤ 419370879457751798328130728 :=
  totientPrefix_step totientTable 42 2368 64 418275007222983555124832732 1095872234768243203297996 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 42 2496 ≤ 420523626684135773107978148 :=
  totientPrefix_step totientTable 42 2432 64 419370879457751798328130728 1152747226383974779847420 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 42 2560 ≤ 421558071672654310472934304 :=
  totientPrefix_step totientTable 42 2496 64 420523626684135773107978148 1034444988518537364956156 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 42 2624 ≤ 422650110941040017385641479 :=
  totientPrefix_step totientTable 42 2560 64 421558071672654310472934304 1092039268385706912707175 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 42 2688 ≤ 423587006124256722692433314 :=
  totientPrefix_step totientTable 42 2624 64 422650110941040017385641479 936895183216705306791835 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 42 2752 ≤ 424543937548303296578354518 :=
  totientPrefix_step totientTable 42 2688 64 423587006124256722692433314 956931424046573885921204 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 42 2816 ≤ 425511836467988288615170968 :=
  totientPrefix_step totientTable 42 2752 64 424543937548303296578354518 967898919684992036816450 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 42 2880 ≤ 426319085639737053339261473 :=
  totientPrefix_step totientTable 42 2816 64 425511836467988288615170968 807249171748764724090505 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 42 2944 ≤ 427285128090267370483956806 :=
  totientPrefix_step totientTable 42 2880 64 426319085639737053339261473 966042450530317144695333 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 42 3008 ≤ 428293895208594860848588722 :=
  totientPrefix_step totientTable 42 2944 64 427285128090267370483956806 1008767118327490364631916 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 42 3072 ≤ 429165621547943698126156767 :=
  totientPrefix_step totientTable 42 3008 64 428293895208594860848588722 871726339348837277568045 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 42 3136 ≤ 430013945095413098367116566 :=
  totientPrefix_step totientTable 42 3072 64 429165621547943698126156767 848323547469400240959799 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 42 3200 ≤ 430790822329384964706074665 :=
  totientPrefix_step totientTable 42 3136 64 430013945095413098367116566 776877233971866338958099 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 42 3264 ≤ 431665370849923699657295033 :=
  totientPrefix_step totientTable 42 3200 64 430790822329384964706074665 874548520538734951220368 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 42 3328 ≤ 432425158336954931750146324 :=
  totientPrefix_step totientTable 42 3264 64 431665370849923699657295033 759787487031232092851291 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 42 3392 ≤ 433360596167045252582947791 :=
  totientPrefix_step totientTable 42 3328 64 432425158336954931750146324 935437830090320832801467 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 42 3456 ≤ 434100271268608214248371203 :=
  totientPrefix_step totientTable 42 3392 64 433360596167045252582947791 739675101562961665423412 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 42 3520 ≤ 434818000787572201366039556 :=
  totientPrefix_step totientTable 42 3456 64 434100271268608214248371203 717729518963987117668353 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 42 3584 ≤ 435553177726400385463224964 :=
  totientPrefix_step totientTable 42 3520 64 434818000787572201366039556 735176938828184097185408 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 42 3648 ≤ 436273585577330053038220767 :=
  totientPrefix_step totientTable 42 3584 64 435553177726400385463224964 720407850929667574995803 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 42 3712 ≤ 437049784550964363438614902 :=
  totientPrefix_step totientTable 42 3648 64 436273585577330053038220767 776198973634310400394135 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 42 3776 ≤ 437620669265712791851960889 :=
  totientPrefix_step totientTable 42 3712 64 437049784550964363438614902 570884714748428413345987 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 42 3840 ≤ 438360469246793386849989928 :=
  totientPrefix_step totientTable 42 3776 64 437620669265712791851960889 739799981080594998029039 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 42 3904 ≤ 439005830846884717503736753 :=
  totientPrefix_step totientTable 42 3840 64 438360469246793386849989928 645361600091330653746825 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 42 3968 ≤ 439717348155975840649045989 :=
  totientPrefix_step totientTable 42 3904 64 439005830846884717503736753 711517309091123145309236 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 42 4032 ≤ 440381696358664803373736104 :=
  totientPrefix_step totientTable 42 3968 64 439717348155975840649045989 664348202688962724690115 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 42 4096 ≤ 441035500833772522876415009 :=
  totientPrefix_step totientTable 42 4032 64 440381696358664803373736104 653804475107719502678905 prefix63 (by decide +kernel)
theorem coprimeCap42Bin0 : coprimePrefix 2 42 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 2 (by decide)).trans
  have h : totientPrefixCap totientTable 42 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 42 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin0
theorem coprimeCap42Bin1 : coprimePrefix 4 42 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 4 (by decide)).trans
  have h : totientPrefixCap totientTable 42 4 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 42 0 4 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin1
theorem coprimeCap42Bin2 : coprimePrefix 8 42 ≤ 181338872942194376205926400/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 8 (by decide)).trans
  have h : totientPrefixCap totientTable 42 8 ≤ 181338872942194376205926400 := totientPrefix_step totientTable 42 0 8 0 181338872942194376205926400 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin2
theorem coprimeCap42Bin3 : coprimePrefix 16 42 ≤ 207935240973716218049462272/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 16 (by decide)).trans
  have h : totientPrefixCap totientTable 42 16 ≤ 207935240973716218049462272 := totientPrefix_step totientTable 42 0 16 0 207935240973716218049462272 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin3
theorem coprimeCap42Bin4 : coprimePrefix 32 42 ≤ 241672644853134862961771207/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 32 (by decide)).trans
  have h : totientPrefixCap totientTable 42 32 ≤ 241672644853134862961771207 := totientPrefix_step totientTable 42 0 32 0 241672644853134862961771207 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin4
theorem coprimeCap42Bin5 : coprimePrefix 64 42 ≤ 267272652090038377382398455/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 64 (by decide)).trans
  have h : totientPrefixCap totientTable 42 64 ≤ 267272652090038377382398455 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin5
theorem coprimeCap42Bin6 : coprimePrefix 128 42 ≤ 297330678213011137467306774/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 128 (by decide)).trans
  have h : totientPrefixCap totientTable 42 128 ≤ 297330678213011137467306774 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin6
theorem coprimeCap42Bin7 : coprimePrefix 256 42 ≤ 326788152374594006209018831/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 256 (by decide)).trans
  have h : totientPrefixCap totientTable 42 256 ≤ 326788152374594006209018831 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin7
theorem coprimeCap42Bin8 : coprimePrefix 512 42 ≤ 354810417229019976650451090/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 512 (by decide)).trans
  have h : totientPrefixCap totientTable 42 512 ≤ 354810417229019976650451090 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin8
theorem coprimeCap42Bin9 : coprimePrefix 1024 42 ≤ 383466427303533937933175795/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 42 1024 ≤ 383466427303533937933175795 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin9
theorem coprimeCap42Bin10 : coprimePrefix 2048 42 ≤ 412432300312612222569657340/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 42 2048 ≤ 412432300312612222569657340 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin10
theorem coprimeCap42Bin11 : coprimePrefix 4096 42 ≤ 441035500833772522876415009/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 42 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 42 4096 ≤ 441035500833772522876415009 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap42Bin11
end LegendreP2.Proofs.H28
