import MaskLegacyTotientChecked

namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem prefix1 : totientPrefixCap totientTable 30 64 ≤ 251556616435048198111218167 :=
  totientPrefix_step totientTable 30 0 64 0 251556616435048198111218167 (by decide +kernel) (by decide +kernel)
private theorem prefix2 : totientPrefixCap totientTable 30 128 ≤ 278606065802389096954528161 :=
  totientPrefix_step totientTable 30 64 64 251556616435048198111218167 27049449367340898843309994 prefix1 (by decide +kernel)
private theorem prefix3 : totientPrefixCap totientTable 30 192 ≤ 294272473027418046104977761 :=
  totientPrefix_step totientTable 30 128 64 278606065802389096954528161 15666407225028949150449600 prefix2 (by decide +kernel)
private theorem prefix4 : totientPrefixCap totientTable 30 256 ≤ 306104998979873599537349662 :=
  totientPrefix_step totientTable 30 192 64 294272473027418046104977761 11832525952455553432371901 prefix3 (by decide +kernel)
private theorem prefix5 : totientPrefixCap totientTable 30 320 ≤ 315144493402623739882974789 :=
  totientPrefix_step totientTable 30 256 64 306104998979873599537349662 9039494422750140345625127 prefix4 (by decide +kernel)
private theorem prefix6 : totientPrefixCap totientTable 30 384 ≤ 321628912421066101538390419 :=
  totientPrefix_step totientTable 30 320 64 315144493402623739882974789 6484419018442361655415630 prefix5 (by decide +kernel)
private theorem prefix7 : totientPrefixCap totientTable 30 448 ≤ 327516746580736901022494045 :=
  totientPrefix_step totientTable 30 384 64 321628912421066101538390419 5887834159670799484103626 prefix6 (by decide +kernel)
private theorem prefix8 : totientPrefixCap totientTable 30 512 ≤ 333278599324632565693070169 :=
  totientPrefix_step totientTable 30 448 64 327516746580736901022494045 5761852743895664670576124 prefix7 (by decide +kernel)
private theorem prefix9 : totientPrefixCap totientTable 30 576 ≤ 337204309586704575421067878 :=
  totientPrefix_step totientTable 30 512 64 333278599324632565693070169 3925710262072009727997709 prefix8 (by decide +kernel)
private theorem prefix10 : totientPrefixCap totientTable 30 640 ≤ 341242035654691931354097982 :=
  totientPrefix_step totientTable 30 576 64 337204309586704575421067878 4037726067987355933030104 prefix9 (by decide +kernel)
private theorem prefix11 : totientPrefixCap totientTable 30 704 ≤ 345305019368204051001444146 :=
  totientPrefix_step totientTable 30 640 64 341242035654691931354097982 4062983713512119647346164 prefix10 (by decide +kernel)
private theorem prefix12 : totientPrefixCap totientTable 30 768 ≤ 348872997290327317292393079 :=
  totientPrefix_step totientTable 30 704 64 345305019368204051001444146 3567977922123266290948933 prefix11 (by decide +kernel)
private theorem prefix13 : totientPrefixCap totientTable 30 832 ≤ 352096096800532730618901723 :=
  totientPrefix_step totientTable 30 768 64 348872997290327317292393079 3223099510205413326508644 prefix12 (by decide +kernel)
private theorem prefix14 : totientPrefixCap totientTable 30 896 ≤ 354524441971101444106194057 :=
  totientPrefix_step totientTable 30 832 64 352096096800532730618901723 2428345170568713487292334 prefix13 (by decide +kernel)
private theorem prefix15 : totientPrefixCap totientTable 30 960 ≤ 357166618017086345257881424 :=
  totientPrefix_step totientTable 30 896 64 354524441971101444106194057 2642176045984901151687367 prefix14 (by decide +kernel)
private theorem prefix16 : totientPrefixCap totientTable 30 1024 ≤ 359636783251395636893269559 :=
  totientPrefix_step totientTable 30 960 64 357166618017086345257881424 2470165234309291635388135 prefix15 (by decide +kernel)
private theorem prefix17 : totientPrefixCap totientTable 30 1088 ≤ 362093911182953935232833246 :=
  totientPrefix_step totientTable 30 1024 64 359636783251395636893269559 2457127931558298339563687 prefix16 (by decide +kernel)
private theorem prefix18 : totientPrefixCap totientTable 30 1152 ≤ 364271036210615448916015678 :=
  totientPrefix_step totientTable 30 1088 64 362093911182953935232833246 2177125027661513683182432 prefix17 (by decide +kernel)
private theorem prefix19 : totientPrefixCap totientTable 30 1216 ≤ 366341527476267573081398087 :=
  totientPrefix_step totientTable 30 1152 64 364271036210615448916015678 2070491265652124165382409 prefix18 (by decide +kernel)
private theorem prefix20 : totientPrefixCap totientTable 30 1280 ≤ 368536488175357104793707885 :=
  totientPrefix_step totientTable 30 1216 64 366341527476267573081398087 2194960699089531712309798 prefix19 (by decide +kernel)
private theorem prefix21 : totientPrefixCap totientTable 30 1344 ≤ 370399313126110750103985005 :=
  totientPrefix_step totientTable 30 1280 64 368536488175357104793707885 1862824950753645310277120 prefix20 (by decide +kernel)
private theorem prefix22 : totientPrefixCap totientTable 30 1408 ≤ 372090705140842366511879018 :=
  totientPrefix_step totientTable 30 1344 64 370399313126110750103985005 1691392014731616407894013 prefix21 (by decide +kernel)
private theorem prefix23 : totientPrefixCap totientTable 30 1472 ≤ 373881237543158985485758291 :=
  totientPrefix_step totientTable 30 1408 64 372090705140842366511879018 1790532402316618973879273 prefix22 (by decide +kernel)
private theorem prefix24 : totientPrefixCap totientTable 30 1536 ≤ 375386583713952114870008459 :=
  totientPrefix_step totientTable 30 1472 64 373881237543158985485758291 1505346170793129384250168 prefix23 (by decide +kernel)
private theorem prefix25 : totientPrefixCap totientTable 30 1600 ≤ 376956144990126147951339858 :=
  totientPrefix_step totientTable 30 1536 64 375386583713952114870008459 1569561276174033081331399 prefix24 (by decide +kernel)
private theorem prefix26 : totientPrefixCap totientTable 30 1664 ≤ 378631942100114790696519327 :=
  totientPrefix_step totientTable 30 1600 64 376956144990126147951339858 1675797109988642745179469 prefix25 (by decide +kernel)
private theorem prefix27 : totientPrefixCap totientTable 30 1728 ≤ 380067723672410207555766951 :=
  totientPrefix_step totientTable 30 1664 64 378631942100114790696519327 1435781572295416859247624 prefix26 (by decide +kernel)
private theorem prefix28 : totientPrefixCap totientTable 30 1792 ≤ 381565368827996964449075083 :=
  totientPrefix_step totientTable 30 1728 64 380067723672410207555766951 1497645155586756893308132 prefix27 (by decide +kernel)
private theorem prefix29 : totientPrefixCap totientTable 30 1856 ≤ 382836231492130368963842527 :=
  totientPrefix_step totientTable 30 1792 64 381565368827996964449075083 1270862664133404514767444 prefix28 (by decide +kernel)
private theorem prefix30 : totientPrefixCap totientTable 30 1920 ≤ 384112519272348103255036608 :=
  totientPrefix_step totientTable 30 1856 64 382836231492130368963842527 1276287780217734291194081 prefix29 (by decide +kernel)
private theorem prefix31 : totientPrefixCap totientTable 30 1984 ≤ 385456833192738477173435204 :=
  totientPrefix_step totientTable 30 1920 64 384112519272348103255036608 1344313920390373918398596 prefix30 (by decide +kernel)
private theorem prefix32 : totientPrefixCap totientTable 30 2048 ≤ 386563060807024061331342694 :=
  totientPrefix_step totientTable 30 1984 64 385456833192738477173435204 1106227614285584157907490 prefix31 (by decide +kernel)
private theorem prefix33 : totientPrefixCap totientTable 30 2112 ≤ 387663263453471612623982634 :=
  totientPrefix_step totientTable 30 2048 64 386563060807024061331342694 1100202646447551292639940 prefix32 (by decide +kernel)
private theorem prefix34 : totientPrefixCap totientTable 30 2176 ≤ 388867908270273916245602132 :=
  totientPrefix_step totientTable 30 2112 64 387663263453471612623982634 1204644816802303621619498 prefix33 (by decide +kernel)
private theorem prefix35 : totientPrefixCap totientTable 30 2240 ≤ 389995411332521027053982081 :=
  totientPrefix_step totientTable 30 2176 64 388867908270273916245602132 1127503062247110808379949 prefix34 (by decide +kernel)
private theorem prefix36 : totientPrefixCap totientTable 30 2304 ≤ 390991411134310549035328281 :=
  totientPrefix_step totientTable 30 2240 64 389995411332521027053982081 995999801789521981346200 prefix35 (by decide +kernel)
private theorem prefix37 : totientPrefixCap totientTable 30 2368 ≤ 392036169633062815379788594 :=
  totientPrefix_step totientTable 30 2304 64 390991411134310549035328281 1044758498752266344460313 prefix36 (by decide +kernel)
private theorem prefix38 : totientPrefixCap totientTable 30 2432 ≤ 393122689840319243557840913 :=
  totientPrefix_step totientTable 30 2368 64 392036169633062815379788594 1086520207256428178052319 prefix37 (by decide +kernel)
private theorem prefix39 : totientPrefixCap totientTable 30 2496 ≤ 394111181901411072199767979 :=
  totientPrefix_step totientTable 30 2432 64 393122689840319243557840913 988492061091828641927066 prefix38 (by decide +kernel)
private theorem prefix40 : totientPrefixCap totientTable 30 2560 ≤ 395069524825226309942233908 :=
  totientPrefix_step totientTable 30 2496 64 394111181901411072199767979 958342923815237742465929 prefix39 (by decide +kernel)
private theorem prefix41 : totientPrefixCap totientTable 30 2624 ≤ 396074554421638505462854331 :=
  totientPrefix_step totientTable 30 2560 64 395069524825226309942233908 1005029596412195520620423 prefix40 (by decide +kernel)
private theorem prefix42 : totientPrefixCap totientTable 30 2688 ≤ 397059552622228239467970736 :=
  totientPrefix_step totientTable 30 2624 64 396074554421638505462854331 984998200589734005116405 prefix41 (by decide +kernel)
private theorem prefix43 : totientPrefixCap totientTable 30 2752 ≤ 398013901736078665678905716 :=
  totientPrefix_step totientTable 30 2688 64 397059552622228239467970736 954349113850426210934980 prefix42 (by decide +kernel)
private theorem prefix44 : totientPrefixCap totientTable 30 2816 ≤ 398829620848738716874097657 :=
  totientPrefix_step totientTable 30 2752 64 398013901736078665678905716 815719112660051195191941 prefix43 (by decide +kernel)
private theorem prefix45 : totientPrefixCap totientTable 30 2880 ≤ 399702976790603450379338216 :=
  totientPrefix_step totientTable 30 2816 64 398829620848738716874097657 873355941864733505240559 prefix44 (by decide +kernel)
private theorem prefix46 : totientPrefixCap totientTable 30 2944 ≤ 400532261574662972752838915 :=
  totientPrefix_step totientTable 30 2880 64 399702976790603450379338216 829284784059522373500699 prefix45 (by decide +kernel)
private theorem prefix47 : totientPrefixCap totientTable 30 3008 ≤ 401349076167407941229489921 :=
  totientPrefix_step totientTable 30 2944 64 400532261574662972752838915 816814592744968476651006 prefix46 (by decide +kernel)
private theorem prefix48 : totientPrefixCap totientTable 30 3072 ≤ 402209245889529840157462864 :=
  totientPrefix_step totientTable 30 3008 64 401349076167407941229489921 860169722121898927972943 prefix47 (by decide +kernel)
private theorem prefix49 : totientPrefixCap totientTable 30 3136 ≤ 403049912078145971274776484 :=
  totientPrefix_step totientTable 30 3072 64 402209245889529840157462864 840666188616131117313620 prefix48 (by decide +kernel)
private theorem prefix50 : totientPrefixCap totientTable 30 3200 ≤ 403873695785413348836568969 :=
  totientPrefix_step totientTable 30 3136 64 403049912078145971274776484 823783707267377561792485 prefix49 (by decide +kernel)
private theorem prefix51 : totientPrefixCap totientTable 30 3264 ≤ 404621307778882206669398731 :=
  totientPrefix_step totientTable 30 3200 64 403873695785413348836568969 747611993468857832829762 prefix50 (by decide +kernel)
private theorem prefix52 : totientPrefixCap totientTable 30 3328 ≤ 405324853597165772469473130 :=
  totientPrefix_step totientTable 30 3264 64 404621307778882206669398731 703545818283565800074399 prefix51 (by decide +kernel)
private theorem prefix53 : totientPrefixCap totientTable 30 3392 ≤ 406139899880262204931076624 :=
  totientPrefix_step totientTable 30 3328 64 405324853597165772469473130 815046283096432461603494 prefix52 (by decide +kernel)
private theorem prefix54 : totientPrefixCap totientTable 30 3456 ≤ 406868776848312720283497289 :=
  totientPrefix_step totientTable 30 3392 64 406139899880262204931076624 728876968050515352420665 prefix53 (by decide +kernel)
private theorem prefix55 : totientPrefixCap totientTable 30 3520 ≤ 407470609312717764534726717 :=
  totientPrefix_step totientTable 30 3456 64 406868776848312720283497289 601832464405044251229428 prefix54 (by decide +kernel)
private theorem prefix56 : totientPrefixCap totientTable 30 3584 ≤ 408195369287597136803279417 :=
  totientPrefix_step totientTable 30 3520 64 407470609312717764534726717 724759974879372268552700 prefix55 (by decide +kernel)
private theorem prefix57 : totientPrefixCap totientTable 30 3648 ≤ 408914368444336184278691096 :=
  totientPrefix_step totientTable 30 3584 64 408195369287597136803279417 718999156739047475411679 prefix56 (by decide +kernel)
private theorem prefix58 : totientPrefixCap totientTable 30 3712 ≤ 409579647781612255586309518 :=
  totientPrefix_step totientTable 30 3648 64 408914368444336184278691096 665279337276071307618422 prefix57 (by decide +kernel)
private theorem prefix59 : totientPrefixCap totientTable 30 3776 ≤ 410103668970316413401503933 :=
  totientPrefix_step totientTable 30 3712 64 409579647781612255586309518 524021188704157815194415 prefix58 (by decide +kernel)
private theorem prefix60 : totientPrefixCap totientTable 30 3840 ≤ 410784724104425949467013014 :=
  totientPrefix_step totientTable 30 3776 64 410103668970316413401503933 681055134109536065509081 prefix59 (by decide +kernel)
private theorem prefix61 : totientPrefixCap totientTable 30 3904 ≤ 411376970934994474479850000 :=
  totientPrefix_step totientTable 30 3840 64 410784724104425949467013014 592246830568525012836986 prefix60 (by decide +kernel)
private theorem prefix62 : totientPrefixCap totientTable 30 3968 ≤ 412031158539495322492072864 :=
  totientPrefix_step totientTable 30 3904 64 411376970934994474479850000 654187604500848012222864 prefix61 (by decide +kernel)
private theorem prefix63 : totientPrefixCap totientTable 30 4032 ≤ 412635281694857192159112092 :=
  totientPrefix_step totientTable 30 3968 64 412031158539495322492072864 604123155361869667039228 prefix62 (by decide +kernel)
private theorem prefix64 : totientPrefixCap totientTable 30 4096 ≤ 413239925771026649187853406 :=
  totientPrefix_step totientTable 30 4032 64 412635281694857192159112092 604644076169457028741314 prefix63 (by decide +kernel)
theorem coprimeCap30Bin0 : coprimePrefix 2 30 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 2 (by decide)).trans
  have h : totientPrefixCap totientTable 30 2 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 30 0 2 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin0
theorem coprimeCap30Bin1 : coprimePrefix 4 30 ≤ 145071098353755500964741120/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 4 (by decide)).trans
  have h : totientPrefixCap totientTable 30 4 ≤ 145071098353755500964741120 := totientPrefix_step totientTable 30 0 4 0 145071098353755500964741120 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin1
theorem coprimeCap30Bin2 : coprimePrefix 8 30 ≤ 169249614746048084458864640/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 8 (by decide)).trans
  have h : totientPrefixCap totientTable 30 8 ≤ 169249614746048084458864640 := totientPrefix_step totientTable 30 0 8 0 169249614746048084458864640 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin2
theorem coprimeCap30Bin3 : coprimePrefix 16 30 ≤ 195845982777569926302400512/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 16 (by decide)).trans
  have h : totientPrefixCap totientTable 30 16 ≤ 195845982777569926302400512 := totientPrefix_step totientTable 30 0 16 0 195845982777569926302400512 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin3
theorem coprimeCap30Bin4 : coprimePrefix 32 30 ≤ 229583386656988571214709447/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 32 (by decide)).trans
  have h : totientPrefixCap totientTable 30 32 ≤ 229583386656988571214709447 := totientPrefix_step totientTable 30 0 32 0 229583386656988571214709447 (by decide +kernel) (by decide +kernel)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin4
theorem coprimeCap30Bin5 : coprimePrefix 64 30 ≤ 251556616435048198111218167/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 64 (by decide)).trans
  have h : totientPrefixCap totientTable 30 64 ≤ 251556616435048198111218167 := prefix1
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin5
theorem coprimeCap30Bin6 : coprimePrefix 128 30 ≤ 278606065802389096954528161/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 128 (by decide)).trans
  have h : totientPrefixCap totientTable 30 128 ≤ 278606065802389096954528161 := prefix2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin6
theorem coprimeCap30Bin7 : coprimePrefix 256 30 ≤ 306104998979873599537349662/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 256 (by decide)).trans
  have h : totientPrefixCap totientTable 30 256 ≤ 306104998979873599537349662 := prefix4
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin7
theorem coprimeCap30Bin8 : coprimePrefix 512 30 ≤ 333278599324632565693070169/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 512 (by decide)).trans
  have h : totientPrefixCap totientTable 30 512 ≤ 333278599324632565693070169 := prefix8
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin8
theorem coprimeCap30Bin9 : coprimePrefix 1024 30 ≤ 359636783251395636893269559/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 1024 (by decide)).trans
  have h : totientPrefixCap totientTable 30 1024 ≤ 359636783251395636893269559 := prefix16
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin9
theorem coprimeCap30Bin10 : coprimePrefix 2048 30 ≤ 386563060807024061331342694/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 2048 (by decide)).trans
  have h : totientPrefixCap totientTable 30 2048 ≤ 386563060807024061331342694 := prefix32
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin10
theorem coprimeCap30Bin11 : coprimePrefix 4096 30 ≤ 413239925771026649187853406/(totientUnit:ℚ) := by
  apply (totientPrefix_sound totientTable totientUnit 4096 (by decide +kernel) totientTable_checked 30 4096 (by decide)).trans
  have h : totientPrefixCap totientTable 30 4096 ≤ 413239925771026649187853406 := prefix64
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
#print axioms coprimeCap30Bin11
end LegendreP2.Proofs.H28
