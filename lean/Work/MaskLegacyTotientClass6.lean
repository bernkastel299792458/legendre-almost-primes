import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 6 64 ≤ 297495797580404106750052855 :=
  totientPrefix_step totientTable 6 0 64 0 297495797580404106750052855 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 6 128 ≤ 333497708983148793610599873 :=
  totientPrefix_step totientTable 6 64 64 297495797580404106750052855 36001911402744686860547018 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 6 192 ≤ 352675757874677379887576938 :=
  totientPrefix_step totientTable 6 128 64 333497708983148793610599873 19178048891528586276977065 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 6 256 ≤ 367066926516783150035980700 :=
  totientPrefix_step totientTable 6 192 64 352675757874677379887576938 14391168642105770148403762 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 6 320 ≤ 378033647511385789410779334 :=
  totientPrefix_step totientTable 6 256 64 367066926516783150035980700 10966720994602639374798634 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 6 384 ≤ 386089408423071841151500287 :=
  totientPrefix_step totientTable 6 320 64 378033647511385789410779334 8055760911686051740720953 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 6 448 ≤ 393901100697779207897637396 :=
  totientPrefix_step totientTable 6 384 64 386089408423071841151500287 7811692274707366746137109 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 6 512 ≤ 400907139597694928427181960 :=
  totientPrefix_step totientTable 6 448 64 393901100697779207897637396 7006038899915720529544564 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 6 576 ≤ 406190197237811652048626585 :=
  totientPrefix_step totientTable 6 512 64 400907139597694928427181960 5283057640116723621444625 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 6 640 ≤ 410893552105289205592730030 :=
  totientPrefix_step totientTable 6 576 64 406190197237811652048626585 4703354867477553544103445 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 6 704 ≤ 416100816201857660174315785 :=
  totientPrefix_step totientTable 6 640 64 410893552105289205592730030 5207264096568454581585755 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 6 768 ≤ 420457863273810474967133750 :=
  totientPrefix_step totientTable 6 704 64 416100816201857660174315785 4357047071952814792817965 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 6 832 ≤ 424412079538431883922479205 :=
  totientPrefix_step totientTable 6 768 64 420457863273810474967133750 3954216264621408955345455 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 6 896 ≤ 427473515976026096175653659 :=
  totientPrefix_step totientTable 6 832 64 424412079538431883922479205 3061436437594212253174454 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 6 960 ≤ 430734736273940856784125878 :=
  totientPrefix_step totientTable 6 896 64 427473515976026096175653659 3261220297914760608472219 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 6 1024 ≤ 433977886023207438274282758 :=
  totientPrefix_step totientTable 6 960 64 430734736273940856784125878 3243149749266581490156880 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 6 1088 ≤ 437010692916486988601801768 :=
  totientPrefix_step totientTable 6 1024 64 433977886023207438274282758 3032806893279550327519010 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 6 1152 ≤ 439859627022966570112267974 :=
  totientPrefix_step totientTable 6 1088 64 437010692916486988601801768 2848934106479581510466206 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 6 1216 ≤ 442389946238190311959611756 :=
  totientPrefix_step totientTable 6 1152 64 439859627022966570112267974 2530319215223741847343782 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 6 1280 ≤ 445062737920325504678045320 :=
  totientPrefix_step totientTable 6 1216 64 442389946238190311959611756 2672791682135192718433564 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 6 1344 ≤ 447373566849967165100410564 :=
  totientPrefix_step totientTable 6 1280 64 445062737920325504678045320 2310828929641660422365244 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 6 1408 ≤ 449595544219668290390887130 :=
  totientPrefix_step totientTable 6 1344 64 447373566849967165100410564 2221977369701125290476566 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 6 1472 ≤ 451790006186677628840182840 :=
  totientPrefix_step totientTable 6 1408 64 449595544219668290390887130 2194461967009338449295710 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 6 1536 ≤ 453695172171126092994142622 :=
  totientPrefix_step totientTable 6 1472 64 451790006186677628840182840 1905165984448464153959782 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 6 1600 ≤ 455742268340782082922083581 :=
  totientPrefix_step totientTable 6 1536 64 453695172171126092994142622 2047096169655989927940959 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 6 1664 ≤ 457785302551277837576476744 :=
  totientPrefix_step totientTable 6 1600 64 455742268340782082922083581 2043034210495754654393163 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 6 1728 ≤ 459449916510857452100936609 :=
  totientPrefix_step totientTable 6 1664 64 457785302551277837576476744 1664613959579614524459865 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 6 1792 ≤ 461259633017819827913710210 :=
  totientPrefix_step totientTable 6 1728 64 459449916510857452100936609 1809716506962375812773601 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 6 1856 ≤ 462847137462448751139187337 :=
  totientPrefix_step totientTable 6 1792 64 461259633017819827913710210 1587504444628923225477127 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 6 1920 ≤ 464519747377614628639634242 :=
  totientPrefix_step totientTable 6 1856 64 462847137462448751139187337 1672609915165877500446905 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 6 1984 ≤ 466060568394386832218284107 :=
  totientPrefix_step totientTable 6 1920 64 464519747377614628639634242 1540821016772203578649865 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 6 2048 ≤ 467639429975494125010313582 :=
  totientPrefix_step totientTable 6 1984 64 466060568394386832218284107 1578861581107292792029475 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 6 2112 ≤ 469016967220247217249931043 :=
  totientPrefix_step totientTable 6 2048 64 467639429975494125010313582 1377537244753092239617461 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 6 2176 ≤ 470490652699102001330650205 :=
  totientPrefix_step totientTable 6 2112 64 469016967220247217249931043 1473685478854784080719162 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 6 2240 ≤ 471874597977705252309605628 :=
  totientPrefix_step totientTable 6 2176 64 470490652699102001330650205 1383945278603250978955423 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 6 2304 ≤ 473121756663353621827670627 :=
  totientPrefix_step totientTable 6 2240 64 471874597977705252309605628 1247158685648369518064999 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 6 2368 ≤ 474579624803027370939558472 :=
  totientPrefix_step totientTable 6 2304 64 473121756663353621827670627 1457868139673749111887845 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 6 2432 ≤ 475825972197616625789650340 :=
  totientPrefix_step totientTable 6 2368 64 474579624803027370939558472 1246347394589254850091868 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 6 2496 ≤ 477203238730662497945521246 :=
  totientPrefix_step totientTable 6 2432 64 475825972197616625789650340 1377266533045872155870906 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 6 2560 ≤ 478389174656384451365501493 :=
  totientPrefix_step totientTable 6 2496 64 477203238730662497945521246 1185935925721953419980247 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 6 2624 ≤ 479612271456774917125810344 :=
  totientPrefix_step totientTable 6 2560 64 478389174656384451365501493 1223096800390465760308851 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 6 2688 ≤ 480748385384816479777765021 :=
  totientPrefix_step totientTable 6 2624 64 479612271456774917125810344 1136113928041562651954677 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 6 2752 ≤ 481836321539784273437187071 :=
  totientPrefix_step totientTable 6 2688 64 480748385384816479777765021 1087936154967793659422050 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 6 2816 ≤ 483003218854873584969467006 :=
  totientPrefix_step totientTable 6 2752 64 481836321539784273437187071 1166897315089311532279935 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 6 2880 ≤ 484004054187279594234605234 :=
  totientPrefix_step totientTable 6 2816 64 483003218854873584969467006 1000835332406009265138228 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 6 2944 ≤ 485101654967462221066010045 :=
  totientPrefix_step totientTable 6 2880 64 484004054187279594234605234 1097600780182626831404811 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 6 3008 ≤ 486167989981961836629437494 :=
  totientPrefix_step totientTable 6 2944 64 485101654967462221066010045 1066335014499615563427449 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 6 3072 ≤ 487212971076721344570775486 :=
  totientPrefix_step totientTable 6 3008 64 486167989981961836629437494 1044981094759507941337992 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 6 3136 ≤ 488239888209208566978322888 :=
  totientPrefix_step totientTable 6 3072 64 487212971076721344570775486 1026917132487222407547402 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 6 3200 ≤ 489184204699086331675093520 :=
  totientPrefix_step totientTable 6 3136 64 488239888209208566978322888 944316489877764696770632 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 6 3264 ≤ 490163649662847792779059898 :=
  totientPrefix_step totientTable 6 3200 64 489184204699086331675093520 979444963761461103966378 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 6 3328 ≤ 491032890274360790807818576 :=
  totientPrefix_step totientTable 6 3264 64 490163649662847792779059898 869240611512998028758678 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 6 3392 ≤ 492074879562672996088646409 :=
  totientPrefix_step totientTable 6 3328 64 491032890274360790807818576 1041989288312205280827833 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 6 3456 ≤ 493030583398069262891326844 :=
  totientPrefix_step totientTable 6 3392 64 492074879562672996088646409 955703835396266802680435 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 6 3520 ≤ 493796864154768777285087815 :=
  totientPrefix_step totientTable 6 3456 64 493030583398069262891326844 766280756699514393760971 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 6 3584 ≤ 494688247264570381571633532 :=
  totientPrefix_step totientTable 6 3520 64 493796864154768777285087815 891383109801604286545717 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 6 3648 ≤ 495566975324154414315616695 :=
  totientPrefix_step totientTable 6 3584 64 494688247264570381571633532 878728059584032743983163 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 6 3712 ≤ 496439865203859434999619993 :=
  totientPrefix_step totientTable 6 3648 64 495566975324154414315616695 872889879705020684003298 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 6 3776 ≤ 497118146630570483772039721 :=
  totientPrefix_step totientTable 6 3712 64 496439865203859434999619993 678281426711048772419728 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 6 3840 ≤ 498002973427007778790111352 :=
  totientPrefix_step totientTable 6 3776 64 497118146630570483772039721 884826796437295018071631 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 6 3904 ≤ 498739794814183121300457795 :=
  totientPrefix_step totientTable 6 3840 64 498002973427007778790111352 736821387175342510346443 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 6 3968 ≤ 499596277543906379111921411 :=
  totientPrefix_step totientTable 6 3904 64 498739794814183121300457795 856482729723257811463616 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 6 4032 ≤ 500345612006956192343209972 :=
  totientPrefix_step totientTable 6 3968 64 499596277543906379111921411 749334463049813231288561 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 6 4096 ≤ 501087890219931008104935216 :=
  totientPrefix_step totientTable 6 4032 64 500345612006956192343209972 742278212974815761725244 prefix63 (by decide +kernel)
theorem coprimeCap6Bin0 : coprimePrefix 2 6 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 2 (by decide)).trans
  have h : totientPrefixCap totientTable 6 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 6 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin0
theorem coprimeCap6Bin1 : coprimePrefix 4 6 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 4 (by decide)).trans
  have h : totientPrefixCap totientTable 6 4 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 6 0 4 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin1
theorem coprimeCap6Bin2 : coprimePrefix 8 6 ≤ 205517389334486959700049920/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 8 (by decide)).trans
  have h : totientPrefixCap totientTable 6 8 ≤ 205517389334486959700049920 := totientPrefix_step totientTable 6 0 8 0 205517389334486959700049920 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin2
theorem coprimeCap6Bin3 : coprimePrefix 16 6 ≤ 232113757366008801543585792/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 16 (by decide)).trans
  have h : totientPrefixCap totientTable 6 16 ≤ 232113757366008801543585792 := totientPrefix_step totientTable 6 0 16 0 232113757366008801543585792 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin3
theorem coprimeCap6Bin4 : coprimePrefix 32 6 ≤ 265851161245427446455894727/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 32 (by decide)).trans
  have h : totientPrefixCap totientTable 6 32 ≤ 265851161245427446455894727 := totientPrefix_step totientTable 6 0 32 0 265851161245427446455894727 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin4
theorem coprimeCap6Bin5 : coprimePrefix 64 6 ≤ 297495797580404106750052855/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 64 (by decide)).trans
  have h : totientPrefixCap totientTable 6 64 ≤ 297495797580404106750052855 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin5
theorem coprimeCap6Bin6 : coprimePrefix 128 6 ≤ 333497708983148793610599873/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 128 (by decide)).trans
  have h : totientPrefixCap totientTable 6 128 ≤ 333497708983148793610599873 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin6
theorem coprimeCap6Bin7 : coprimePrefix 256 6 ≤ 367066926516783150035980700/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 256 (by decide)).trans
  have h : totientPrefixCap totientTable 6 256 ≤ 367066926516783150035980700 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin7
theorem coprimeCap6Bin8 : coprimePrefix 512 6 ≤ 400907139597694928427181960/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 512 (by decide)).trans
  have h : totientPrefixCap totientTable 6 512 ≤ 400907139597694928427181960 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin8
theorem coprimeCap6Bin9 : coprimePrefix 1024 6 ≤ 433977886023207438274282758/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 6 1024 ≤ 433977886023207438274282758 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin9
theorem coprimeCap6Bin10 : coprimePrefix 2048 6 ≤ 467639429975494125010313582/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 6 2048 ≤ 467639429975494125010313582 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin10
theorem coprimeCap6Bin11 : coprimePrefix 4096 6 ≤ 501087890219931008104935216/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 6 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 6 4096 ≤ 501087890219931008104935216 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap6Bin11
end LegendreP2.Proofs.H28
