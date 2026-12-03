import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 21 64 ≤ 508945296943173240344169662 :=
  totientPrefix_step totientTable 21 0 64 0 508945296943173240344169662 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 21 128 ≤ 564603330303049514849705229 :=
  totientPrefix_step totientTable 21 64 64 508945296943173240344169662 55658033359876274505535567 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 21 192 ≤ 600205980032248399845209966 :=
  totientPrefix_step totientTable 21 128 64 564603330303049514849705229 35602649729198884995504737 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 21 256 ≤ 624118830587605143676325605 :=
  totientPrefix_step totientTable 21 192 64 600205980032248399845209966 23912850555356743831115639 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 21 320 ≤ 643058077897850913775170929 :=
  totientPrefix_step totientTable 21 256 64 624118830587605143676325605 18939247310245770098845324 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 21 384 ≤ 657034728284838409337675505 :=
  totientPrefix_step totientTable 21 320 64 643058077897850913775170929 13976650386987495562504576 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 21 448 ≤ 670326561182535115857906295 :=
  totientPrefix_step totientTable 21 384 64 657034728284838409337675505 13291832897696706520230790 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 21 512 ≤ 681598569603613982859469921 :=
  totientPrefix_step totientTable 21 448 64 670326561182535115857906295 11272008421078867001563626 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 21 576 ≤ 691026271867039748460780137 :=
  totientPrefix_step totientTable 21 512 64 681598569603613982859469921 9427702263425765601310216 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 21 640 ≤ 699442549656825132105011062 :=
  totientPrefix_step totientTable 21 576 64 691026271867039748460780137 8416277789785383644230925 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 21 704 ≤ 707306462849113061640749690 :=
  totientPrefix_step totientTable 21 640 64 699442549656825132105011062 7863913192287929535738628 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 21 768 ≤ 714553554267647281962716611 :=
  totientPrefix_step totientTable 21 704 64 707306462849113061640749690 7247091418534220321966921 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 21 832 ≤ 721600960709431042516396435 :=
  totientPrefix_step totientTable 21 768 64 714553554267647281962716611 7047406441783760553679824 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 21 896 ≤ 727274061623297051598340168 :=
  totientPrefix_step totientTable 21 832 64 721600960709431042516396435 5673100913866009081943733 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 21 960 ≤ 732765739088134854142852712 :=
  totientPrefix_step totientTable 21 896 64 727274061623297051598340168 5491677464837802544512544 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 21 1024 ≤ 738276844532553914583626885 :=
  totientPrefix_step totientTable 21 960 64 732765739088134854142852712 5511105444419060440774173 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 21 1088 ≤ 743226702468209858374300597 :=
  totientPrefix_step totientTable 21 1024 64 738276844532553914583626885 4949857935655943790673712 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 21 1152 ≤ 748301375502273863436428173 :=
  totientPrefix_step totientTable 21 1088 64 743226702468209858374300597 5074673034064005062127576 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 21 1216 ≤ 752561345201484667703777977 :=
  totientPrefix_step totientTable 21 1152 64 748301375502273863436428173 4259969699210804267349804 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 21 1280 ≤ 756704050188631019960034897 :=
  totientPrefix_step totientTable 21 1216 64 752561345201484667703777977 4142704987146352256256920 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 21 1344 ≤ 760914985806808022987121501 :=
  totientPrefix_step totientTable 21 1280 64 756704050188631019960034897 4210935618177003027086604 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 21 1408 ≤ 765038767600856955940080442 :=
  totientPrefix_step totientTable 21 1344 64 760914985806808022987121501 4123781794048932952958941 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 21 1472 ≤ 768490663084277996230180169 :=
  totientPrefix_step totientTable 21 1408 64 765038767600856955940080442 3451895483421040290099727 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 21 1536 ≤ 772020142467665623562456887 :=
  totientPrefix_step totientTable 21 1472 64 768490663084277996230180169 3529479383387627332276718 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 21 1600 ≤ 775508854487999217916641686 :=
  totientPrefix_step totientTable 21 1536 64 772020142467665623562456887 3488712020333594354184799 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 21 1664 ≤ 778890358191023907354618268 :=
  totientPrefix_step totientTable 21 1600 64 775508854487999217916641686 3381503703024689437976582 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 21 1728 ≤ 781604528241354682335550014 :=
  totientPrefix_step totientTable 21 1664 64 778890358191023907354618268 2714170050330774980931746 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 21 1792 ≤ 784713343895911733476642898 :=
  totientPrefix_step totientTable 21 1728 64 781604528241354682335550014 3108815654557051141092884 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 21 1856 ≤ 787373619951462997191510579 :=
  totientPrefix_step totientTable 21 1792 64 784713343895911733476642898 2660276055551263714867681 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 21 1920 ≤ 790388163741122791846644465 :=
  totientPrefix_step totientTable 21 1856 64 787373619951462997191510579 3014543789659794655133886 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 21 1984 ≤ 793107721453133817415629085 :=
  totientPrefix_step totientTable 21 1920 64 790388163741122791846644465 2719557712011025568984620 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 21 2048 ≤ 795898727616146160502833135 :=
  totientPrefix_step totientTable 21 1984 64 793107721453133817415629085 2791006163012343087204050 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 21 2112 ≤ 798375724510418747281663195 :=
  totientPrefix_step totientTable 21 2048 64 795898727616146160502833135 2476996894272586778830060 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 21 2176 ≤ 800798346384629325428522912 :=
  totientPrefix_step totientTable 21 2112 64 798375724510418747281663195 2422621874210578146859717 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 21 2240 ≤ 803152141144759258623436984 :=
  totientPrefix_step totientTable 21 2176 64 800798346384629325428522912 2353794760129933194914072 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 21 2304 ≤ 805571834086907032473030016 :=
  totientPrefix_step totientTable 21 2240 64 803152141144759258623436984 2419692942147773849593032 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 21 2368 ≤ 807855487815276255126216500 :=
  totientPrefix_step totientTable 21 2304 64 805571834086907032473030016 2283653728369222653186484 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 21 2432 ≤ 810132853802571856667397541 :=
  totientPrefix_step totientTable 21 2368 64 807855487815276255126216500 2277365987295601541181041 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 21 2496 ≤ 812550604614861823360204508 :=
  totientPrefix_step totientTable 21 2432 64 810132853802571856667397541 2417750812289966692806967 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 21 2560 ≤ 814722678246786816683852651 :=
  totientPrefix_step totientTable 21 2496 64 812550604614861823360204508 2172073631924993323648143 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 21 2624 ≤ 816740672485356969892620773 :=
  totientPrefix_step totientTable 21 2560 64 814722678246786816683852651 2017994238570153208768122 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 21 2688 ≤ 818616164187310576655229610 :=
  totientPrefix_step totientTable 21 2624 64 816740672485356969892620773 1875491701953606762608837 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 21 2752 ≤ 820502817202707080010050237 :=
  totientPrefix_step totientTable 21 2688 64 818616164187310576655229610 1886653015396503354820627 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 21 2816 ≤ 822391568631202054295586831 :=
  totientPrefix_step totientTable 21 2752 64 820502817202707080010050237 1888751428494974285536594 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 21 2880 ≤ 824160503359993321526871911 :=
  totientPrefix_step totientTable 21 2816 64 822391568631202054295586831 1768934728791267231285080 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 21 2944 ≤ 826073881401970353836307198 :=
  totientPrefix_step totientTable 21 2880 64 824160503359993321526871911 1913378041977032309435287 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 21 3008 ≤ 827908458271812976628331004 :=
  totientPrefix_step totientTable 21 2944 64 826073881401970353836307198 1834576869842622792023806 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 21 3072 ≤ 829600485311320582237887045 :=
  totientPrefix_step totientTable 21 3008 64 827908458271812976628331004 1692027039507605609556041 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 21 3136 ≤ 831348612835588921998525129 :=
  totientPrefix_step totientTable 21 3072 64 829600485311320582237887045 1748127524268339760638084 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 21 3200 ≤ 832930955667733392577969541 :=
  totientPrefix_step totientTable 21 3136 64 831348612835588921998525129 1582342832144470579444412 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 21 3264 ≤ 834561077348009582320541620 :=
  totientPrefix_step totientTable 21 3200 64 832930955667733392577969541 1630121680276189742572079 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 21 3328 ≤ 836266657037808394097518087 :=
  totientPrefix_step totientTable 21 3264 64 834561077348009582320541620 1705579689798811776976467 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 21 3392 ≤ 837752995242337835362879758 :=
  totientPrefix_step totientTable 21 3328 64 836266657037808394097518087 1486338204529441265361671 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 21 3456 ≤ 839404049705730439318553827 :=
  totientPrefix_step totientTable 21 3392 64 837752995242337835362879758 1651054463392603955674069 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 21 3520 ≤ 840922856896586510462707736 :=
  totientPrefix_step totientTable 21 3456 64 839404049705730439318553827 1518807190856071144153909 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 21 3584 ≤ 842348118681787879008765344 :=
  totientPrefix_step totientTable 21 3520 64 840922856896586510462707736 1425261785201368546057608 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 21 3648 ≤ 843757430748789715926488527 :=
  totientPrefix_step totientTable 21 3584 64 842348118681787879008765344 1409312067001836917723183 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 21 3712 ≤ 845129255340341709489697925 :=
  totientPrefix_step totientTable 21 3648 64 843757430748789715926488527 1371824591551993563209398 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 21 3776 ≤ 846370964556288957900332540 :=
  totientPrefix_step totientTable 21 3712 64 845129255340341709489697925 1241709215947248410634615 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 21 3840 ≤ 847932781545877055261665814 :=
  totientPrefix_step totientTable 21 3776 64 846370964556288957900332540 1561816989588097361333274 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 21 3904 ≤ 849290722671527109328846685 :=
  totientPrefix_step totientTable 21 3840 64 847932781545877055261665814 1357941125650054067180871 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 21 3968 ≤ 850570786887480770426673854 :=
  totientPrefix_step totientTable 21 3904 64 849290722671527109328846685 1280064215953661097827169 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 21 4032 ≤ 852034529253090927482501278 :=
  totientPrefix_step totientTable 21 3968 64 850570786887480770426673854 1463742365610157055827424 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 21 4096 ≤ 853467801146384745446072349 :=
  totientPrefix_step totientTable 21 4032 64 852034529253090927482501278 1433271893293817963571071 prefix63 (by decide +kernel)
theorem coprimeCap21Bin0 : coprimePrefix 2 21 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 2 (by decide)).trans
  have h : totientPrefixCap totientTable 21 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 21 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin0
theorem coprimeCap21Bin1 : coprimePrefix 4 21 ≤ 290142196707511001929482240/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 4 (by decide)).trans
  have h : totientPrefixCap totientTable 21 4 ≤ 290142196707511001929482240 := totientPrefix_step totientTable 21 0 4 0 290142196707511001929482240 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin1
theorem coprimeCap21Bin2 : coprimePrefix 8 21 ≤ 326409971295949877170667520/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 8 (by decide)).trans
  have h : totientPrefixCap totientTable 21 8 ≤ 326409971295949877170667520 := totientPrefix_step totientTable 21 0 8 0 326409971295949877170667520 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin2
theorem coprimeCap21Bin3 : coprimePrefix 16 21 ≤ 389274113915910594255388672/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 16 (by decide)).trans
  have h : totientPrefixCap totientTable 21 16 ≤ 389274113915910594255388672 := totientPrefix_step totientTable 21 0 16 0 389274113915910594255388672 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin3
theorem coprimeCap21Bin4 : coprimePrefix 32 21 ≤ 449607885826851081011233479/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 32 (by decide)).trans
  have h : totientPrefixCap totientTable 21 32 ≤ 449607885826851081011233479 := totientPrefix_step totientTable 21 0 32 0 449607885826851081011233479 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin4
theorem coprimeCap21Bin5 : coprimePrefix 64 21 ≤ 508945296943173240344169662/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 64 (by decide)).trans
  have h : totientPrefixCap totientTable 21 64 ≤ 508945296943173240344169662 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin5
theorem coprimeCap21Bin6 : coprimePrefix 128 21 ≤ 564603330303049514849705229/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 128 (by decide)).trans
  have h : totientPrefixCap totientTable 21 128 ≤ 564603330303049514849705229 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin6
theorem coprimeCap21Bin7 : coprimePrefix 256 21 ≤ 624118830587605143676325605/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 256 (by decide)).trans
  have h : totientPrefixCap totientTable 21 256 ≤ 624118830587605143676325605 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin7
theorem coprimeCap21Bin8 : coprimePrefix 512 21 ≤ 681598569603613982859469921/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 512 (by decide)).trans
  have h : totientPrefixCap totientTable 21 512 ≤ 681598569603613982859469921 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin8
theorem coprimeCap21Bin9 : coprimePrefix 1024 21 ≤ 738276844532553914583626885/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 21 1024 ≤ 738276844532553914583626885 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin9
theorem coprimeCap21Bin10 : coprimePrefix 2048 21 ≤ 795898727616146160502833135/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 21 2048 ≤ 795898727616146160502833135 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin10
theorem coprimeCap21Bin11 : coprimePrefix 4096 21 ≤ 853467801146384745446072349/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 21 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 21 4096 ≤ 853467801146384745446072349 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap21Bin11
end LegendreP2.Proofs.H28
