import MaskBasis
import MaskLegacyTotientCheckedPart00
import MaskLegacyTotientCheckedPart01
import LegendreP2.Proofs.H28.MeanPrefixData0
import LegendreP2.Proofs.H28.MeanPrefixData1
import LegendreP2.Proofs.H28.MeanPrefixData2
import LegendreP2.Proofs.H28.MeanPrefixData3

namespace ClosedCusp.Early
open LegendreP2.Proofs.H28 Finset
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem all512 (n : ℕ) (hn : n<512) : totientRowOK totientTable totientUnit n := by
  by_cases h0 : n < 64
  · have h := totientSlice0 (n-0) (by omega)
    simpa only [show 0+(n-0)=n by omega] using h
  by_cases h64 : n < 128
  · have h := totientSlice64 (n-64) (by omega)
    simpa only [show 64+(n-64)=n by omega] using h
  by_cases h128 : n < 192
  · have h := totientSlice128 (n-128) (by omega)
    simpa only [show 128+(n-128)=n by omega] using h
  by_cases h192 : n < 256
  · have h := totientSlice192 (n-192) (by omega)
    simpa only [show 192+(n-192)=n by omega] using h
  by_cases h256 : n < 320
  · have h := totientSlice256 (n-256) (by omega)
    simpa only [show 256+(n-256)=n by omega] using h
  by_cases h320 : n < 384
  · have h := totientSlice320 (n-320) (by omega)
    simpa only [show 320+(n-320)=n by omega] using h
  by_cases h384 : n < 448
  · have h := totientSlice384 (n-384) (by omega)
    simpa only [show 384+(n-384)=n by omega] using h
  · have h := totientSlice448 (n-448) (by omega)
    simpa only [show 448+(n-448)=n by omega] using h

def upperNum : ℕ → ℕ → ℕ
  | 1, 0 => 145071098353755500964741120
  | 1, 1 => 362677745884388752411852800
  | 1, 2 => 495659586041997961629532160
  | 1, 3 => 600836132348470699828969472
  | 1, 4 => 691393049749776915952468679
  | 1, 5 => 790725756731683057148600852
  | 1, 6 => 895389770069357546337896733
  | 1, 7 => 997899352200015433210543126
  | 1, 8 => 1099299472494906569636336706
  | 2, 0 => 145071098353755500964741120
  | 2, 1 => 217606647530633251447111680
  | 2, 2 => 278052938511364710182420480
  | 2, 3 => 322783193837105989646548992
  | 2, 4 => 368609855912670926305919687
  | 2, 5 => 422115900819012130842681165
  | 2, 6 => 473273869250345415495215568
  | 2, 7 => 524625482949670017715327558
  | 2, 8 => 574673989545236551921009148
  | 3, 0 => 145071098353755500964741120
  | 3, 1 => 290142196707511001929482240
  | 3, 2 => 350588487688242460664791040
  | 3, 3 => 437631146700495761243635712
  | 3, 4 => 497964918611436247999480519
  | 3, 5 => 563346958825831553205947582
  | 3, 6 => 630993506563552900360652728
  | 3, 7 => 700564635499931943646580573
  | 3, 8 => 767974066114478078463162660
  | 5, 0 => 145071098353755500964741120
  | 5, 1 => 362677745884388752411852800
  | 5, 2 => 459391811453559086388346880
  | 5, 3 => 510166695877373511726006272
  | 5, 4 => 582589725984460290228912839
  | 5, 5 => 672251026409449398027395604
  | 5, 6 => 755268856605766492865039613
  | 5, 7 => 835275463836005219859395192
  | 5, 8 => 916396965549726129362668090
  | 6, 0 => 145071098353755500964741120
  | 6, 1 => 145071098353755500964741120
  | 6, 2 => 205517389334486959700049920
  | 6, 3 => 232113757366008801543585792
  | 6, 4 => 265851161245427446455894727
  | 6, 5 => 297495797580404106750052855
  | 6, 6 => 333497708983148793610599873
  | 6, 7 => 367066926516783150035980700
  | 6, 8 => 400907139597694928427181960
  | 7, 0 => 145071098353755500964741120
  | 7, 1 => 362677745884388752411852800
  | 7, 2 => 471481069649705378135408640
  | 7, 3 => 552479099563885532840722432
  | 7, 4 => 630946758769045457217159879
  | 7, 5 => 712145578456732160792699412
  | 7, 6 => 801798762867525004396060274
  | 7, 7 => 890021475977708274697927582
  | 7, 8 => 977298824842646223643164872
  | 10, 0 => 145071098353755500964741120
  | 10, 1 => 217606647530633251447111680
  | 10, 2 => 241785163922925834941235200
  | 10, 3 => 268381531954447676784771072
  | 10, 4 => 314208194030012613444141767
  | 10, 5 => 358042832379436784583253837
  | 10, 6 => 397226024226329708281785776
  | 10, 7 => 438049439609675511577609416
  | 10, 8 => 478347525940050617785058674
  | 14, 0 => 145071098353755500964741120
  | 14, 1 => 217606647530633251447111680
  | 14, 2 => 253874422119072126688296960
  | 14, 3 => 298604677444813406152425472
  | 14, 4 => 332342081324232051064734407
  | 14, 5 => 379803497132500109727965005
  | 14, 6 => 421995265735024894668095269
  | 14, 7 => 468026210242683380029832313
  | 14, 8 => 509272614599962843613332559
  | 15, 0 => 145071098353755500964741120
  | 15, 1 => 290142196707511001929482240
  | 15, 2 => 314320713099803585423605760
  | 15, 3 => 365095597523618010761265152
  | 15, 4 => 425429369434558497517109959
  | 15, 5 => 481140003092036769325927614
  | 15, 6 => 530162682237437295065746328
  | 15, 7 => 584711064782262696491877823
  | 15, 8 => 639383598304506165230419831
  | 21, 0 => 145071098353755500964741120
  | 21, 1 => 290142196707511001929482240
  | 21, 2 => 326409971295949877170667520
  | 21, 3 => 389274113915910594255388672
  | 21, 4 => 449607885826851081011233479
  | 21, 5 => 508945296943173240344169662
  | 21, 6 => 564603330303049514849705229
  | 21, 7 => 624118830587605143676325605
  | 21, 8 => 681598569603613982859469921
  | 30, 0 => 145071098353755500964741120
  | 30, 1 => 145071098353755500964741120
  | 30, 2 => 169249614746048084458864640
  | 30, 3 => 195845982777569926302400512
  | 30, 4 => 229583386656988571214709447
  | 30, 5 => 251556616435048198111218167
  | 30, 6 => 278606065802389096954528161
  | 30, 7 => 306104998979873599537349662
  | 30, 8 => 333278599324632565693070169
  | 35, 0 => 145071098353755500964741120
  | 35, 1 => 362677745884388752411852800
  | 35, 2 => 435213295061266502894223360
  | 35, 3 => 461809663092788344737759232
  | 35, 4 => 522143435003728831493604039
  | 35, 5 => 599715477232571647545025044
  | 35, 6 => 676789422149116815607030354
  | 35, 7 => 745531474907917498967372288
  | 35, 8 => 813638387192998631066902891
  | 42, 0 => 145071098353755500964741120
  | 42, 1 => 145071098353755500964741120
  | 42, 2 => 181338872942194376205926400
  | 42, 3 => 207935240973716218049462272
  | 42, 4 => 241672644853134862961771207
  | 42, 5 => 267272652090038377382398455
  | 42, 6 => 297330678213011137467306774
  | 42, 7 => 326788152374594006209018831
  | 42, 8 => 354810417229019976650451090
  | 70, 0 => 145071098353755500964741120
  | 70, 1 => 217606647530633251447111680
  | 70, 2 => 217606647530633251447111680
  | 70, 3 => 244203015562155093290647552
  | 70, 4 => 277940419441573738202956487
  | 70, 5 => 321775057790997909342068557
  | 70, 6 => 355014364358118906264961797
  | 70, 7 => 390517110549798592702410491
  | 70, 8 => 423121276643200038364492400
  | 105, 0 => 145071098353755500964741120
  | 105, 1 => 290142196707511001929482240
  | 105, 2 => 290142196707511001929482240
  | 105, 3 => 316738564739032843773018112
  | 105, 4 => 377072336649973330528862919
  | 105, 5 => 432782970307451602337680574
  | 105, 6 => 475861764173080201301860589
  | 105, 7 => 520354518066082188268684615
  | 105, 8 => 566205541991101771450602847
  | 210, 0 => 145071098353755500964741120
  | 210, 1 => 145071098353755500964741120
  | 210, 2 => 145071098353755500964741120
  | 210, 3 => 171667466385277342808276992
  | 210, 4 => 205404870264695987720585927
  | 210, 5 => 227378100042755614617094647
  | 210, 6 => 248483664130324586684765942
  | 210, 7 => 271870853935757601583918673
  | 210, 8 => 294334688055344169866684174
  | _, _ => 0

def upper (d j : ℕ) : ℚ := (upperNum d j:ℚ)/totientUnit

private theorem sum1 : ∀ j∈range 9, totientPrefixCap totientTable 1 (2^(j+1)) ≤ upperNum 1 j := by decide +kernel
private theorem sum2 : ∀ j∈range 9, totientPrefixCap totientTable 2 (2^(j+1)) ≤ upperNum 2 j := by decide +kernel
private theorem sum3 : ∀ j∈range 9, totientPrefixCap totientTable 3 (2^(j+1)) ≤ upperNum 3 j := by decide +kernel
private theorem sum5 : ∀ j∈range 9, totientPrefixCap totientTable 5 (2^(j+1)) ≤ upperNum 5 j := by decide +kernel
private theorem sum6 : ∀ j∈range 9, totientPrefixCap totientTable 6 (2^(j+1)) ≤ upperNum 6 j := by decide +kernel
private theorem sum7 : ∀ j∈range 9, totientPrefixCap totientTable 7 (2^(j+1)) ≤ upperNum 7 j := by decide +kernel
private theorem sum10 : ∀ j∈range 9, totientPrefixCap totientTable 10 (2^(j+1)) ≤ upperNum 10 j := by decide +kernel
private theorem sum14 : ∀ j∈range 9, totientPrefixCap totientTable 14 (2^(j+1)) ≤ upperNum 14 j := by decide +kernel
private theorem sum15 : ∀ j∈range 9, totientPrefixCap totientTable 15 (2^(j+1)) ≤ upperNum 15 j := by decide +kernel
private theorem sum21 : ∀ j∈range 9, totientPrefixCap totientTable 21 (2^(j+1)) ≤ upperNum 21 j := by decide +kernel
private theorem sum30 : ∀ j∈range 9, totientPrefixCap totientTable 30 (2^(j+1)) ≤ upperNum 30 j := by decide +kernel
private theorem sum35 : ∀ j∈range 9, totientPrefixCap totientTable 35 (2^(j+1)) ≤ upperNum 35 j := by decide +kernel
private theorem sum42 : ∀ j∈range 9, totientPrefixCap totientTable 42 (2^(j+1)) ≤ upperNum 42 j := by decide +kernel
private theorem sum70 : ∀ j∈range 9, totientPrefixCap totientTable 70 (2^(j+1)) ≤ upperNum 70 j := by decide +kernel
private theorem sum105 : ∀ j∈range 9, totientPrefixCap totientTable 105 (2^(j+1)) ≤ upperNum 105 j := by decide +kernel
private theorem sum210 : ∀ j∈range 9, totientPrefixCap totientTable 210 (2^(j+1)) ≤ upperNum 210 j := by decide +kernel

private theorem checkedPrefix (d j : ℕ) (dvd : d∣210) (bin : j<9) :
    coprimePrefix (2^(j+1)) d ≤ upper d j := by
  have mem : d ∈ (210:ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  have limit : 2^(j+1) ≤ 512 := (by decide +kernel : ∀ j∈range 9, 2^(j+1)≤512) j (mem_range.mpr bin)
  apply (totientPrefix_sound totientTable totientUnit 512 (by decide +kernel) all512 d _ limit).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  have ds := (by decide +kernel : ∀ d∈(210:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=10 ∨ d=14 ∨ d=15 ∨ d=21 ∨ d=30 ∨ d=35 ∨ d=42 ∨ d=70 ∨ d=105 ∨ d=210) d mem
  rcases ds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum1 j (mem_range.mpr bin)
  · exact sum2 j (mem_range.mpr bin)
  · exact sum3 j (mem_range.mpr bin)
  · exact sum5 j (mem_range.mpr bin)
  · exact sum6 j (mem_range.mpr bin)
  · exact sum7 j (mem_range.mpr bin)
  · exact sum10 j (mem_range.mpr bin)
  · exact sum14 j (mem_range.mpr bin)
  · exact sum15 j (mem_range.mpr bin)
  · exact sum21 j (mem_range.mpr bin)
  · exact sum30 j (mem_range.mpr bin)
  · exact sum35 j (mem_range.mpr bin)
  · exact sum42 j (mem_range.mpr bin)
  · exact sum70 j (mem_range.mpr bin)
  · exact sum105 j (mem_range.mpr bin)
  · exact sum210 j (mem_range.mpr bin)

private theorem lift (d s j : ℕ) (hd : d∣210) (hs : s∈(210:ℕ).divisors) (cp : s.Coprime d)
    (hj : j<9) (w : ℕ → ℚ) (h : (((s:ℚ)/s.totient)*upper (d*s) j)^2 ≤ scaleClass w s) :
    (((s:ℚ)/s.totient)*coprimePrefix (2^(j+1)) (d*s))^2 ≤ scaleClass w s := by
  have cap := checkedPrefix (d*s) j (cp.symm.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_divisors hs)) hj
  apply (pow_le_pow_left₀ _ (mul_le_mul_of_nonneg_left cap (by positivity : 0≤(s:ℚ)/s.totient)) 2).trans h
  unfold coprimePrefix; positivity

def capNum : ℕ → ℕ → ℚ
  | 1, 0 => 102005473280
  | 1, 1 => 277741218475
  | 1, 2 => 452999745082
  | 1, 3 => 657777422841
  | 1, 4 => 859551748165
  | 1, 5 => 1116738189928
  | 1, 6 => 1411420025395
  | 1, 7 => 1742022778776
  | 1, 8 => 2098733317975
  | 2, 0 => 37223049899
  | 2, 1 => 77309411328
  | 2, 2 => 126224316644
  | 2, 3 => 170102179759
  | 2, 4 => 221830846452
  | 2, 5 => 290905193003
  | 2, 6 => 365690015590
  | 2, 7 => 449352139602
  | 2, 8 => 539176719043
  | 3, 0 => 85899345920
  | 3, 1 => 137438953472
  | 3, 2 => 238251380281
  | 3, 3 => 332263442205
  | 3, 4 => 433199398416
  | 3, 5 => 548053665292
  | 3, 6 => 688183121224
  | 3, 7 => 840595457369
  | 3, 8 => 1006264228687
  | 5, 0 => 93057624747
  | 5, 1 => 277741218475
  | 5, 2 => 363163345807
  | 5, 3 => 461652513454
  | 5, 4 => 621241025443
  | 5, 5 => 808460091334
  | 5, 6 => 998080776012
  | 5, 7 => 1216027225965
  | 5, 8 => 1455694348117
  | 6, 0 => 34359738368
  | 6, 1 => 34359738368
  | 6, 2 => 68958086031
  | 6, 3 => 87960930223
  | 6, 4 => 115389202887
  | 6, 5 => 144493968967
  | 6, 6 => 181582403173
  | 6, 7 => 219977651309
  | 6, 8 => 262407129760
  | 7, 0 => 102005473280
  | 7, 1 => 277741218475
  | 7, 2 => 391915765760
  | 7, 3 => 545758312847
  | 7, 4 => 704605552180
  | 7, 5 => 907177463364
  | 7, 6 => 1127848378255
  | 7, 7 => 1384885850497
  | 7, 8 => 1653226547176
  | 10, 0 => 37223049899
  | 10, 1 => 77309411328
  | 10, 2 => 95443717689
  | 10, 3 => 117596204565
  | 10, 4 => 161184420798
  | 10, 5 => 209294597468
  | 10, 6 => 257610426682
  | 10, 7 => 313281181546
  | 10, 8 => 373572685211
  | 14, 0 => 37223049899
  | 14, 1 => 77309411328
  | 14, 2 => 105226698752
  | 14, 3 => 145573144313
  | 14, 4 => 180326154192
  | 14, 5 => 235508164946
  | 14, 6 => 290738943129
  | 14, 7 => 357625435632
  | 14, 8 => 423436895019
  | 15, 0 => 85899345920
  | 15, 1 => 137438953472
  | 15, 2 => 174184784783
  | 15, 3 => 234051856703
  | 15, 4 => 319852236606
  | 15, 5 => 395601707725
  | 15, 6 => 482897837821
  | 15, 7 => 585043628919
  | 15, 8 => 696406840469
  | 21, 0 => 85899345920
  | 21, 1 => 137438953472
  | 21, 2 => 194347270144
  | 21, 3 => 264880177517
  | 21, 4 => 355725749522
  | 21, 5 => 444699306664
  | 21, 6 => 548889780617
  | 21, 7 => 666673703482
  | 21, 8 => 790306352816
  | 30, 0 => 34359738368
  | 30, 1 => 34359738368
  | 30, 2 => 46767421668
  | 30, 3 => 62620623176
  | 30, 4 => 86053584632
  | 30, 5 => 103314086287
  | 30, 6 => 126727009109
  | 30, 7 => 152977970176
  | 30, 8 => 181343880465
  | 35, 0 => 93057624747
  | 35, 1 => 277741218475
  | 35, 2 => 309237645312
  | 35, 3 => 368818386080
  | 35, 4 => 490632977468
  | 35, 5 => 650463542391
  | 35, 6 => 800906020049
  | 35, 7 => 966006830310
  | 35, 8 => 1142547037133
  | 42, 0 => 34359738368
  | 42, 1 => 34359738368
  | 42, 2 => 53687091200
  | 42, 3 => 70590173603
  | 42, 4 => 95354905462
  | 42, 5 => 116626460682
  | 42, 6 => 144333616237
  | 42, 7 => 174349479716
  | 42, 8 => 205532627561
  | 70, 0 => 37223049899
  | 70, 1 => 77309411328
  | 70, 2 => 77309411328
  | 70, 3 => 97362136415
  | 70, 4 => 126122179482
  | 70, 5 => 169041292177
  | 70, 6 => 205768978212
  | 70, 7 => 248982133757
  | 70, 8 => 292292571883
  | 105, 0 => 85899345920
  | 105, 1 => 137438953472
  | 105, 2 => 137438953472
  | 105, 3 => 178121838137
  | 105, 4 => 253831833834
  | 105, 5 => 321713457881
  | 105, 6 => 386460864714
  | 105, 7 => 462380596246
  | 105, 8 => 544580696474
  | 210, 0 => 34359738368
  | 210, 1 => 34359738368
  | 210, 2 => 34359738368
  | 210, 3 => 48113178087
  | 210, 4 => 68882598738
  | 210, 5 => 84408331637
  | 210, 6 => 100805385537
  | 210, 7 => 120673901059
  | 210, 8 => 141439575898
  | _, _ => 0

private theorem paid1b0 : AxisReceipt 1 2 (102005473280/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin0 102005473280 1 2 (by norm_num) (by decide +kernel) axisClass1Bin0_bound
  intro s hs cp
  apply lift 1 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 0)^2 ≤ scaleClass axisClass1Bin0 s) s hs cp

private theorem paid1b1 : AxisReceipt 1 4 (277741218475/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin1 277741218475 1 4 (by norm_num) (by decide +kernel) axisClass1Bin1_bound
  intro s hs cp
  apply lift 1 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 1)^2 ≤ scaleClass axisClass1Bin1 s) s hs cp

private theorem paid1b2 : AxisReceipt 1 8 (452999745082/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin2 452999745082 1 8 (by norm_num) (by decide +kernel) axisClass1Bin2_bound
  intro s hs cp
  apply lift 1 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 2)^2 ≤ scaleClass axisClass1Bin2 s) s hs cp

private theorem paid1b3 : AxisReceipt 1 16 (657777422841/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin3 657777422841 1 16 (by norm_num) (by decide +kernel) axisClass1Bin3_bound
  intro s hs cp
  apply lift 1 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 3)^2 ≤ scaleClass axisClass1Bin3 s) s hs cp

private theorem paid1b4 : AxisReceipt 1 32 (859551748165/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin4 859551748165 1 32 (by norm_num) (by decide +kernel) axisClass1Bin4_bound
  intro s hs cp
  apply lift 1 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 4)^2 ≤ scaleClass axisClass1Bin4 s) s hs cp

private theorem paid1b5 : AxisReceipt 1 64 (1116738189928/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin5 1116738189928 1 64 (by norm_num) (by decide +kernel) axisClass1Bin5_bound
  intro s hs cp
  apply lift 1 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 5)^2 ≤ scaleClass axisClass1Bin5 s) s hs cp

private theorem paid1b6 : AxisReceipt 1 128 (1411420025395/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin6 1411420025395 1 128 (by norm_num) (by decide +kernel) axisClass1Bin6_bound
  intro s hs cp
  apply lift 1 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 6)^2 ≤ scaleClass axisClass1Bin6 s) s hs cp

private theorem paid1b7 : AxisReceipt 1 256 (1742022778776/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin7 1742022778776 1 256 (by norm_num) (by decide +kernel) axisClass1Bin7_bound
  intro s hs cp
  apply lift 1 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 7)^2 ≤ scaleClass axisClass1Bin7 s) s hs cp

private theorem paid1b8 : AxisReceipt 1 512 (2098733317975/axisScale) := by
  apply axisReceiptOfClass axisClass1Bin8 2098733317975 1 512 (by norm_num) (by decide +kernel) axisClass1Bin8_bound
  intro s hs cp
  apply lift 1 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 1 →
    (((s:ℚ)/s.totient)*upper (1*s) 8)^2 ≤ scaleClass axisClass1Bin8 s) s hs cp

private theorem paid2b0 : AxisReceipt 2 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin0 37223049899 2 2 (by norm_num) (by decide +kernel) axisClass2Bin0_bound
  intro s hs cp
  apply lift 2 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 0)^2 ≤ scaleClass axisClass2Bin0 s) s hs cp

private theorem paid2b1 : AxisReceipt 2 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin1 77309411328 2 4 (by norm_num) (by decide +kernel) axisClass2Bin1_bound
  intro s hs cp
  apply lift 2 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 1)^2 ≤ scaleClass axisClass2Bin1 s) s hs cp

private theorem paid2b2 : AxisReceipt 2 8 (126224316644/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin2 126224316644 2 8 (by norm_num) (by decide +kernel) axisClass2Bin2_bound
  intro s hs cp
  apply lift 2 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 2)^2 ≤ scaleClass axisClass2Bin2 s) s hs cp

private theorem paid2b3 : AxisReceipt 2 16 (170102179759/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin3 170102179759 2 16 (by norm_num) (by decide +kernel) axisClass2Bin3_bound
  intro s hs cp
  apply lift 2 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 3)^2 ≤ scaleClass axisClass2Bin3 s) s hs cp

private theorem paid2b4 : AxisReceipt 2 32 (221830846452/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin4 221830846452 2 32 (by norm_num) (by decide +kernel) axisClass2Bin4_bound
  intro s hs cp
  apply lift 2 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 4)^2 ≤ scaleClass axisClass2Bin4 s) s hs cp

private theorem paid2b5 : AxisReceipt 2 64 (290905193003/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin5 290905193003 2 64 (by norm_num) (by decide +kernel) axisClass2Bin5_bound
  intro s hs cp
  apply lift 2 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 5)^2 ≤ scaleClass axisClass2Bin5 s) s hs cp

private theorem paid2b6 : AxisReceipt 2 128 (365690015590/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin6 365690015590 2 128 (by norm_num) (by decide +kernel) axisClass2Bin6_bound
  intro s hs cp
  apply lift 2 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 6)^2 ≤ scaleClass axisClass2Bin6 s) s hs cp

private theorem paid2b7 : AxisReceipt 2 256 (449352139602/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin7 449352139602 2 256 (by norm_num) (by decide +kernel) axisClass2Bin7_bound
  intro s hs cp
  apply lift 2 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 7)^2 ≤ scaleClass axisClass2Bin7 s) s hs cp

private theorem paid2b8 : AxisReceipt 2 512 (539176719043/axisScale) := by
  apply axisReceiptOfClass axisClass2Bin8 539176719043 2 512 (by norm_num) (by decide +kernel) axisClass2Bin8_bound
  intro s hs cp
  apply lift 2 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 2 →
    (((s:ℚ)/s.totient)*upper (2*s) 8)^2 ≤ scaleClass axisClass2Bin8 s) s hs cp

private theorem paid3b0 : AxisReceipt 3 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin0 85899345920 3 2 (by norm_num) (by decide +kernel) axisClass3Bin0_bound
  intro s hs cp
  apply lift 3 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 0)^2 ≤ scaleClass axisClass3Bin0 s) s hs cp

private theorem paid3b1 : AxisReceipt 3 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin1 137438953472 3 4 (by norm_num) (by decide +kernel) axisClass3Bin1_bound
  intro s hs cp
  apply lift 3 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 1)^2 ≤ scaleClass axisClass3Bin1 s) s hs cp

private theorem paid3b2 : AxisReceipt 3 8 (238251380281/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin2 238251380281 3 8 (by norm_num) (by decide +kernel) axisClass3Bin2_bound
  intro s hs cp
  apply lift 3 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 2)^2 ≤ scaleClass axisClass3Bin2 s) s hs cp

private theorem paid3b3 : AxisReceipt 3 16 (332263442205/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin3 332263442205 3 16 (by norm_num) (by decide +kernel) axisClass3Bin3_bound
  intro s hs cp
  apply lift 3 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 3)^2 ≤ scaleClass axisClass3Bin3 s) s hs cp

private theorem paid3b4 : AxisReceipt 3 32 (433199398416/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin4 433199398416 3 32 (by norm_num) (by decide +kernel) axisClass3Bin4_bound
  intro s hs cp
  apply lift 3 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 4)^2 ≤ scaleClass axisClass3Bin4 s) s hs cp

private theorem paid3b5 : AxisReceipt 3 64 (548053665292/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin5 548053665292 3 64 (by norm_num) (by decide +kernel) axisClass3Bin5_bound
  intro s hs cp
  apply lift 3 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 5)^2 ≤ scaleClass axisClass3Bin5 s) s hs cp

private theorem paid3b6 : AxisReceipt 3 128 (688183121224/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin6 688183121224 3 128 (by norm_num) (by decide +kernel) axisClass3Bin6_bound
  intro s hs cp
  apply lift 3 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 6)^2 ≤ scaleClass axisClass3Bin6 s) s hs cp

private theorem paid3b7 : AxisReceipt 3 256 (840595457369/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin7 840595457369 3 256 (by norm_num) (by decide +kernel) axisClass3Bin7_bound
  intro s hs cp
  apply lift 3 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 7)^2 ≤ scaleClass axisClass3Bin7 s) s hs cp

private theorem paid3b8 : AxisReceipt 3 512 (1006264228687/axisScale) := by
  apply axisReceiptOfClass axisClass3Bin8 1006264228687 3 512 (by norm_num) (by decide +kernel) axisClass3Bin8_bound
  intro s hs cp
  apply lift 3 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 3 →
    (((s:ℚ)/s.totient)*upper (3*s) 8)^2 ≤ scaleClass axisClass3Bin8 s) s hs cp

private theorem paid5b0 : AxisReceipt 5 2 (93057624747/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin0 93057624747 5 2 (by norm_num) (by decide +kernel) axisClass5Bin0_bound
  intro s hs cp
  apply lift 5 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 0)^2 ≤ scaleClass axisClass5Bin0 s) s hs cp

private theorem paid5b1 : AxisReceipt 5 4 (277741218475/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin1 277741218475 5 4 (by norm_num) (by decide +kernel) axisClass5Bin1_bound
  intro s hs cp
  apply lift 5 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 1)^2 ≤ scaleClass axisClass5Bin1 s) s hs cp

private theorem paid5b2 : AxisReceipt 5 8 (363163345807/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin2 363163345807 5 8 (by norm_num) (by decide +kernel) axisClass5Bin2_bound
  intro s hs cp
  apply lift 5 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 2)^2 ≤ scaleClass axisClass5Bin2 s) s hs cp

private theorem paid5b3 : AxisReceipt 5 16 (461652513454/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin3 461652513454 5 16 (by norm_num) (by decide +kernel) axisClass5Bin3_bound
  intro s hs cp
  apply lift 5 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 3)^2 ≤ scaleClass axisClass5Bin3 s) s hs cp

private theorem paid5b4 : AxisReceipt 5 32 (621241025443/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin4 621241025443 5 32 (by norm_num) (by decide +kernel) axisClass5Bin4_bound
  intro s hs cp
  apply lift 5 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 4)^2 ≤ scaleClass axisClass5Bin4 s) s hs cp

private theorem paid5b5 : AxisReceipt 5 64 (808460091334/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin5 808460091334 5 64 (by norm_num) (by decide +kernel) axisClass5Bin5_bound
  intro s hs cp
  apply lift 5 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 5)^2 ≤ scaleClass axisClass5Bin5 s) s hs cp

private theorem paid5b6 : AxisReceipt 5 128 (998080776012/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin6 998080776012 5 128 (by norm_num) (by decide +kernel) axisClass5Bin6_bound
  intro s hs cp
  apply lift 5 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 6)^2 ≤ scaleClass axisClass5Bin6 s) s hs cp

private theorem paid5b7 : AxisReceipt 5 256 (1216027225965/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin7 1216027225965 5 256 (by norm_num) (by decide +kernel) axisClass5Bin7_bound
  intro s hs cp
  apply lift 5 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 7)^2 ≤ scaleClass axisClass5Bin7 s) s hs cp

private theorem paid5b8 : AxisReceipt 5 512 (1455694348117/axisScale) := by
  apply axisReceiptOfClass axisClass5Bin8 1455694348117 5 512 (by norm_num) (by decide +kernel) axisClass5Bin8_bound
  intro s hs cp
  apply lift 5 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 5 →
    (((s:ℚ)/s.totient)*upper (5*s) 8)^2 ≤ scaleClass axisClass5Bin8 s) s hs cp

private theorem paid6b0 : AxisReceipt 6 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin0 34359738368 6 2 (by norm_num) (by decide +kernel) axisClass6Bin0_bound
  intro s hs cp
  apply lift 6 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 0)^2 ≤ scaleClass axisClass6Bin0 s) s hs cp

private theorem paid6b1 : AxisReceipt 6 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin1 34359738368 6 4 (by norm_num) (by decide +kernel) axisClass6Bin1_bound
  intro s hs cp
  apply lift 6 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 1)^2 ≤ scaleClass axisClass6Bin1 s) s hs cp

private theorem paid6b2 : AxisReceipt 6 8 (68958086031/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin2 68958086031 6 8 (by norm_num) (by decide +kernel) axisClass6Bin2_bound
  intro s hs cp
  apply lift 6 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 2)^2 ≤ scaleClass axisClass6Bin2 s) s hs cp

private theorem paid6b3 : AxisReceipt 6 16 (87960930223/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin3 87960930223 6 16 (by norm_num) (by decide +kernel) axisClass6Bin3_bound
  intro s hs cp
  apply lift 6 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 3)^2 ≤ scaleClass axisClass6Bin3 s) s hs cp

private theorem paid6b4 : AxisReceipt 6 32 (115389202887/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin4 115389202887 6 32 (by norm_num) (by decide +kernel) axisClass6Bin4_bound
  intro s hs cp
  apply lift 6 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 4)^2 ≤ scaleClass axisClass6Bin4 s) s hs cp

private theorem paid6b5 : AxisReceipt 6 64 (144493968967/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin5 144493968967 6 64 (by norm_num) (by decide +kernel) axisClass6Bin5_bound
  intro s hs cp
  apply lift 6 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 5)^2 ≤ scaleClass axisClass6Bin5 s) s hs cp

private theorem paid6b6 : AxisReceipt 6 128 (181582403173/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin6 181582403173 6 128 (by norm_num) (by decide +kernel) axisClass6Bin6_bound
  intro s hs cp
  apply lift 6 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 6)^2 ≤ scaleClass axisClass6Bin6 s) s hs cp

private theorem paid6b7 : AxisReceipt 6 256 (219977651309/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin7 219977651309 6 256 (by norm_num) (by decide +kernel) axisClass6Bin7_bound
  intro s hs cp
  apply lift 6 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 7)^2 ≤ scaleClass axisClass6Bin7 s) s hs cp

private theorem paid6b8 : AxisReceipt 6 512 (262407129760/axisScale) := by
  apply axisReceiptOfClass axisClass6Bin8 262407129760 6 512 (by norm_num) (by decide +kernel) axisClass6Bin8_bound
  intro s hs cp
  apply lift 6 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 6 →
    (((s:ℚ)/s.totient)*upper (6*s) 8)^2 ≤ scaleClass axisClass6Bin8 s) s hs cp

private theorem paid7b0 : AxisReceipt 7 2 (102005473280/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin0 102005473280 7 2 (by norm_num) (by decide +kernel) axisClass7Bin0_bound
  intro s hs cp
  apply lift 7 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 0)^2 ≤ scaleClass axisClass7Bin0 s) s hs cp

private theorem paid7b1 : AxisReceipt 7 4 (277741218475/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin1 277741218475 7 4 (by norm_num) (by decide +kernel) axisClass7Bin1_bound
  intro s hs cp
  apply lift 7 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 1)^2 ≤ scaleClass axisClass7Bin1 s) s hs cp

private theorem paid7b2 : AxisReceipt 7 8 (391915765760/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin2 391915765760 7 8 (by norm_num) (by decide +kernel) axisClass7Bin2_bound
  intro s hs cp
  apply lift 7 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 2)^2 ≤ scaleClass axisClass7Bin2 s) s hs cp

private theorem paid7b3 : AxisReceipt 7 16 (545758312847/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin3 545758312847 7 16 (by norm_num) (by decide +kernel) axisClass7Bin3_bound
  intro s hs cp
  apply lift 7 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 3)^2 ≤ scaleClass axisClass7Bin3 s) s hs cp

private theorem paid7b4 : AxisReceipt 7 32 (704605552180/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin4 704605552180 7 32 (by norm_num) (by decide +kernel) axisClass7Bin4_bound
  intro s hs cp
  apply lift 7 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 4)^2 ≤ scaleClass axisClass7Bin4 s) s hs cp

private theorem paid7b5 : AxisReceipt 7 64 (907177463364/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin5 907177463364 7 64 (by norm_num) (by decide +kernel) axisClass7Bin5_bound
  intro s hs cp
  apply lift 7 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 5)^2 ≤ scaleClass axisClass7Bin5 s) s hs cp

private theorem paid7b6 : AxisReceipt 7 128 (1127848378255/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin6 1127848378255 7 128 (by norm_num) (by decide +kernel) axisClass7Bin6_bound
  intro s hs cp
  apply lift 7 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 6)^2 ≤ scaleClass axisClass7Bin6 s) s hs cp

private theorem paid7b7 : AxisReceipt 7 256 (1384885850497/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin7 1384885850497 7 256 (by norm_num) (by decide +kernel) axisClass7Bin7_bound
  intro s hs cp
  apply lift 7 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 7)^2 ≤ scaleClass axisClass7Bin7 s) s hs cp

private theorem paid7b8 : AxisReceipt 7 512 (1653226547176/axisScale) := by
  apply axisReceiptOfClass axisClass7Bin8 1653226547176 7 512 (by norm_num) (by decide +kernel) axisClass7Bin8_bound
  intro s hs cp
  apply lift 7 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 7 →
    (((s:ℚ)/s.totient)*upper (7*s) 8)^2 ≤ scaleClass axisClass7Bin8 s) s hs cp

private theorem paid10b0 : AxisReceipt 10 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin0 37223049899 10 2 (by norm_num) (by decide +kernel) axisClass10Bin0_bound
  intro s hs cp
  apply lift 10 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 0)^2 ≤ scaleClass axisClass10Bin0 s) s hs cp

private theorem paid10b1 : AxisReceipt 10 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin1 77309411328 10 4 (by norm_num) (by decide +kernel) axisClass10Bin1_bound
  intro s hs cp
  apply lift 10 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 1)^2 ≤ scaleClass axisClass10Bin1 s) s hs cp

private theorem paid10b2 : AxisReceipt 10 8 (95443717689/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin2 95443717689 10 8 (by norm_num) (by decide +kernel) axisClass10Bin2_bound
  intro s hs cp
  apply lift 10 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 2)^2 ≤ scaleClass axisClass10Bin2 s) s hs cp

private theorem paid10b3 : AxisReceipt 10 16 (117596204565/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin3 117596204565 10 16 (by norm_num) (by decide +kernel) axisClass10Bin3_bound
  intro s hs cp
  apply lift 10 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 3)^2 ≤ scaleClass axisClass10Bin3 s) s hs cp

private theorem paid10b4 : AxisReceipt 10 32 (161184420798/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin4 161184420798 10 32 (by norm_num) (by decide +kernel) axisClass10Bin4_bound
  intro s hs cp
  apply lift 10 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 4)^2 ≤ scaleClass axisClass10Bin4 s) s hs cp

private theorem paid10b5 : AxisReceipt 10 64 (209294597468/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin5 209294597468 10 64 (by norm_num) (by decide +kernel) axisClass10Bin5_bound
  intro s hs cp
  apply lift 10 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 5)^2 ≤ scaleClass axisClass10Bin5 s) s hs cp

private theorem paid10b6 : AxisReceipt 10 128 (257610426682/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin6 257610426682 10 128 (by norm_num) (by decide +kernel) axisClass10Bin6_bound
  intro s hs cp
  apply lift 10 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 6)^2 ≤ scaleClass axisClass10Bin6 s) s hs cp

private theorem paid10b7 : AxisReceipt 10 256 (313281181546/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin7 313281181546 10 256 (by norm_num) (by decide +kernel) axisClass10Bin7_bound
  intro s hs cp
  apply lift 10 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 7)^2 ≤ scaleClass axisClass10Bin7 s) s hs cp

private theorem paid10b8 : AxisReceipt 10 512 (373572685211/axisScale) := by
  apply axisReceiptOfClass axisClass10Bin8 373572685211 10 512 (by norm_num) (by decide +kernel) axisClass10Bin8_bound
  intro s hs cp
  apply lift 10 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 10 →
    (((s:ℚ)/s.totient)*upper (10*s) 8)^2 ≤ scaleClass axisClass10Bin8 s) s hs cp

private theorem paid14b0 : AxisReceipt 14 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin0 37223049899 14 2 (by norm_num) (by decide +kernel) axisClass14Bin0_bound
  intro s hs cp
  apply lift 14 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 0)^2 ≤ scaleClass axisClass14Bin0 s) s hs cp

private theorem paid14b1 : AxisReceipt 14 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin1 77309411328 14 4 (by norm_num) (by decide +kernel) axisClass14Bin1_bound
  intro s hs cp
  apply lift 14 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 1)^2 ≤ scaleClass axisClass14Bin1 s) s hs cp

private theorem paid14b2 : AxisReceipt 14 8 (105226698752/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin2 105226698752 14 8 (by norm_num) (by decide +kernel) axisClass14Bin2_bound
  intro s hs cp
  apply lift 14 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 2)^2 ≤ scaleClass axisClass14Bin2 s) s hs cp

private theorem paid14b3 : AxisReceipt 14 16 (145573144313/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin3 145573144313 14 16 (by norm_num) (by decide +kernel) axisClass14Bin3_bound
  intro s hs cp
  apply lift 14 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 3)^2 ≤ scaleClass axisClass14Bin3 s) s hs cp

private theorem paid14b4 : AxisReceipt 14 32 (180326154192/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin4 180326154192 14 32 (by norm_num) (by decide +kernel) axisClass14Bin4_bound
  intro s hs cp
  apply lift 14 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 4)^2 ≤ scaleClass axisClass14Bin4 s) s hs cp

private theorem paid14b5 : AxisReceipt 14 64 (235508164946/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin5 235508164946 14 64 (by norm_num) (by decide +kernel) axisClass14Bin5_bound
  intro s hs cp
  apply lift 14 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 5)^2 ≤ scaleClass axisClass14Bin5 s) s hs cp

private theorem paid14b6 : AxisReceipt 14 128 (290738943129/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin6 290738943129 14 128 (by norm_num) (by decide +kernel) axisClass14Bin6_bound
  intro s hs cp
  apply lift 14 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 6)^2 ≤ scaleClass axisClass14Bin6 s) s hs cp

private theorem paid14b7 : AxisReceipt 14 256 (357625435632/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin7 357625435632 14 256 (by norm_num) (by decide +kernel) axisClass14Bin7_bound
  intro s hs cp
  apply lift 14 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 7)^2 ≤ scaleClass axisClass14Bin7 s) s hs cp

private theorem paid14b8 : AxisReceipt 14 512 (423436895019/axisScale) := by
  apply axisReceiptOfClass axisClass14Bin8 423436895019 14 512 (by norm_num) (by decide +kernel) axisClass14Bin8_bound
  intro s hs cp
  apply lift 14 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 14 →
    (((s:ℚ)/s.totient)*upper (14*s) 8)^2 ≤ scaleClass axisClass14Bin8 s) s hs cp

private theorem paid15b0 : AxisReceipt 15 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin0 85899345920 15 2 (by norm_num) (by decide +kernel) axisClass15Bin0_bound
  intro s hs cp
  apply lift 15 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 0)^2 ≤ scaleClass axisClass15Bin0 s) s hs cp

private theorem paid15b1 : AxisReceipt 15 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin1 137438953472 15 4 (by norm_num) (by decide +kernel) axisClass15Bin1_bound
  intro s hs cp
  apply lift 15 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 1)^2 ≤ scaleClass axisClass15Bin1 s) s hs cp

private theorem paid15b2 : AxisReceipt 15 8 (174184784783/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin2 174184784783 15 8 (by norm_num) (by decide +kernel) axisClass15Bin2_bound
  intro s hs cp
  apply lift 15 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 2)^2 ≤ scaleClass axisClass15Bin2 s) s hs cp

private theorem paid15b3 : AxisReceipt 15 16 (234051856703/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin3 234051856703 15 16 (by norm_num) (by decide +kernel) axisClass15Bin3_bound
  intro s hs cp
  apply lift 15 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 3)^2 ≤ scaleClass axisClass15Bin3 s) s hs cp

private theorem paid15b4 : AxisReceipt 15 32 (319852236606/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin4 319852236606 15 32 (by norm_num) (by decide +kernel) axisClass15Bin4_bound
  intro s hs cp
  apply lift 15 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 4)^2 ≤ scaleClass axisClass15Bin4 s) s hs cp

private theorem paid15b5 : AxisReceipt 15 64 (395601707725/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin5 395601707725 15 64 (by norm_num) (by decide +kernel) axisClass15Bin5_bound
  intro s hs cp
  apply lift 15 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 5)^2 ≤ scaleClass axisClass15Bin5 s) s hs cp

private theorem paid15b6 : AxisReceipt 15 128 (482897837821/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin6 482897837821 15 128 (by norm_num) (by decide +kernel) axisClass15Bin6_bound
  intro s hs cp
  apply lift 15 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 6)^2 ≤ scaleClass axisClass15Bin6 s) s hs cp

private theorem paid15b7 : AxisReceipt 15 256 (585043628919/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin7 585043628919 15 256 (by norm_num) (by decide +kernel) axisClass15Bin7_bound
  intro s hs cp
  apply lift 15 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 7)^2 ≤ scaleClass axisClass15Bin7 s) s hs cp

private theorem paid15b8 : AxisReceipt 15 512 (696406840469/axisScale) := by
  apply axisReceiptOfClass axisClass15Bin8 696406840469 15 512 (by norm_num) (by decide +kernel) axisClass15Bin8_bound
  intro s hs cp
  apply lift 15 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 15 →
    (((s:ℚ)/s.totient)*upper (15*s) 8)^2 ≤ scaleClass axisClass15Bin8 s) s hs cp

private theorem paid21b0 : AxisReceipt 21 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin0 85899345920 21 2 (by norm_num) (by decide +kernel) axisClass21Bin0_bound
  intro s hs cp
  apply lift 21 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 0)^2 ≤ scaleClass axisClass21Bin0 s) s hs cp

private theorem paid21b1 : AxisReceipt 21 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin1 137438953472 21 4 (by norm_num) (by decide +kernel) axisClass21Bin1_bound
  intro s hs cp
  apply lift 21 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 1)^2 ≤ scaleClass axisClass21Bin1 s) s hs cp

private theorem paid21b2 : AxisReceipt 21 8 (194347270144/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin2 194347270144 21 8 (by norm_num) (by decide +kernel) axisClass21Bin2_bound
  intro s hs cp
  apply lift 21 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 2)^2 ≤ scaleClass axisClass21Bin2 s) s hs cp

private theorem paid21b3 : AxisReceipt 21 16 (264880177517/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin3 264880177517 21 16 (by norm_num) (by decide +kernel) axisClass21Bin3_bound
  intro s hs cp
  apply lift 21 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 3)^2 ≤ scaleClass axisClass21Bin3 s) s hs cp

private theorem paid21b4 : AxisReceipt 21 32 (355725749522/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin4 355725749522 21 32 (by norm_num) (by decide +kernel) axisClass21Bin4_bound
  intro s hs cp
  apply lift 21 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 4)^2 ≤ scaleClass axisClass21Bin4 s) s hs cp

private theorem paid21b5 : AxisReceipt 21 64 (444699306664/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin5 444699306664 21 64 (by norm_num) (by decide +kernel) axisClass21Bin5_bound
  intro s hs cp
  apply lift 21 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 5)^2 ≤ scaleClass axisClass21Bin5 s) s hs cp

private theorem paid21b6 : AxisReceipt 21 128 (548889780617/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin6 548889780617 21 128 (by norm_num) (by decide +kernel) axisClass21Bin6_bound
  intro s hs cp
  apply lift 21 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 6)^2 ≤ scaleClass axisClass21Bin6 s) s hs cp

private theorem paid21b7 : AxisReceipt 21 256 (666673703482/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin7 666673703482 21 256 (by norm_num) (by decide +kernel) axisClass21Bin7_bound
  intro s hs cp
  apply lift 21 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 7)^2 ≤ scaleClass axisClass21Bin7 s) s hs cp

private theorem paid21b8 : AxisReceipt 21 512 (790306352816/axisScale) := by
  apply axisReceiptOfClass axisClass21Bin8 790306352816 21 512 (by norm_num) (by decide +kernel) axisClass21Bin8_bound
  intro s hs cp
  apply lift 21 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 21 →
    (((s:ℚ)/s.totient)*upper (21*s) 8)^2 ≤ scaleClass axisClass21Bin8 s) s hs cp

private theorem paid30b0 : AxisReceipt 30 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin0 34359738368 30 2 (by norm_num) (by decide +kernel) axisClass30Bin0_bound
  intro s hs cp
  apply lift 30 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 0)^2 ≤ scaleClass axisClass30Bin0 s) s hs cp

private theorem paid30b1 : AxisReceipt 30 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin1 34359738368 30 4 (by norm_num) (by decide +kernel) axisClass30Bin1_bound
  intro s hs cp
  apply lift 30 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 1)^2 ≤ scaleClass axisClass30Bin1 s) s hs cp

private theorem paid30b2 : AxisReceipt 30 8 (46767421668/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin2 46767421668 30 8 (by norm_num) (by decide +kernel) axisClass30Bin2_bound
  intro s hs cp
  apply lift 30 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 2)^2 ≤ scaleClass axisClass30Bin2 s) s hs cp

private theorem paid30b3 : AxisReceipt 30 16 (62620623176/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin3 62620623176 30 16 (by norm_num) (by decide +kernel) axisClass30Bin3_bound
  intro s hs cp
  apply lift 30 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 3)^2 ≤ scaleClass axisClass30Bin3 s) s hs cp

private theorem paid30b4 : AxisReceipt 30 32 (86053584632/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin4 86053584632 30 32 (by norm_num) (by decide +kernel) axisClass30Bin4_bound
  intro s hs cp
  apply lift 30 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 4)^2 ≤ scaleClass axisClass30Bin4 s) s hs cp

private theorem paid30b5 : AxisReceipt 30 64 (103314086287/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin5 103314086287 30 64 (by norm_num) (by decide +kernel) axisClass30Bin5_bound
  intro s hs cp
  apply lift 30 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 5)^2 ≤ scaleClass axisClass30Bin5 s) s hs cp

private theorem paid30b6 : AxisReceipt 30 128 (126727009109/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin6 126727009109 30 128 (by norm_num) (by decide +kernel) axisClass30Bin6_bound
  intro s hs cp
  apply lift 30 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 6)^2 ≤ scaleClass axisClass30Bin6 s) s hs cp

private theorem paid30b7 : AxisReceipt 30 256 (152977970176/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin7 152977970176 30 256 (by norm_num) (by decide +kernel) axisClass30Bin7_bound
  intro s hs cp
  apply lift 30 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 7)^2 ≤ scaleClass axisClass30Bin7 s) s hs cp

private theorem paid30b8 : AxisReceipt 30 512 (181343880465/axisScale) := by
  apply axisReceiptOfClass axisClass30Bin8 181343880465 30 512 (by norm_num) (by decide +kernel) axisClass30Bin8_bound
  intro s hs cp
  apply lift 30 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 30 →
    (((s:ℚ)/s.totient)*upper (30*s) 8)^2 ≤ scaleClass axisClass30Bin8 s) s hs cp

private theorem paid35b0 : AxisReceipt 35 2 (93057624747/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin0 93057624747 35 2 (by norm_num) (by decide +kernel) axisClass35Bin0_bound
  intro s hs cp
  apply lift 35 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 0)^2 ≤ scaleClass axisClass35Bin0 s) s hs cp

private theorem paid35b1 : AxisReceipt 35 4 (277741218475/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin1 277741218475 35 4 (by norm_num) (by decide +kernel) axisClass35Bin1_bound
  intro s hs cp
  apply lift 35 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 1)^2 ≤ scaleClass axisClass35Bin1 s) s hs cp

private theorem paid35b2 : AxisReceipt 35 8 (309237645312/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin2 309237645312 35 8 (by norm_num) (by decide +kernel) axisClass35Bin2_bound
  intro s hs cp
  apply lift 35 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 2)^2 ≤ scaleClass axisClass35Bin2 s) s hs cp

private theorem paid35b3 : AxisReceipt 35 16 (368818386080/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin3 368818386080 35 16 (by norm_num) (by decide +kernel) axisClass35Bin3_bound
  intro s hs cp
  apply lift 35 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 3)^2 ≤ scaleClass axisClass35Bin3 s) s hs cp

private theorem paid35b4 : AxisReceipt 35 32 (490632977468/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin4 490632977468 35 32 (by norm_num) (by decide +kernel) axisClass35Bin4_bound
  intro s hs cp
  apply lift 35 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 4)^2 ≤ scaleClass axisClass35Bin4 s) s hs cp

private theorem paid35b5 : AxisReceipt 35 64 (650463542391/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin5 650463542391 35 64 (by norm_num) (by decide +kernel) axisClass35Bin5_bound
  intro s hs cp
  apply lift 35 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 5)^2 ≤ scaleClass axisClass35Bin5 s) s hs cp

private theorem paid35b6 : AxisReceipt 35 128 (800906020049/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin6 800906020049 35 128 (by norm_num) (by decide +kernel) axisClass35Bin6_bound
  intro s hs cp
  apply lift 35 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 6)^2 ≤ scaleClass axisClass35Bin6 s) s hs cp

private theorem paid35b7 : AxisReceipt 35 256 (966006830310/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin7 966006830310 35 256 (by norm_num) (by decide +kernel) axisClass35Bin7_bound
  intro s hs cp
  apply lift 35 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 7)^2 ≤ scaleClass axisClass35Bin7 s) s hs cp

private theorem paid35b8 : AxisReceipt 35 512 (1142547037133/axisScale) := by
  apply axisReceiptOfClass axisClass35Bin8 1142547037133 35 512 (by norm_num) (by decide +kernel) axisClass35Bin8_bound
  intro s hs cp
  apply lift 35 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 35 →
    (((s:ℚ)/s.totient)*upper (35*s) 8)^2 ≤ scaleClass axisClass35Bin8 s) s hs cp

private theorem paid42b0 : AxisReceipt 42 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin0 34359738368 42 2 (by norm_num) (by decide +kernel) axisClass42Bin0_bound
  intro s hs cp
  apply lift 42 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 0)^2 ≤ scaleClass axisClass42Bin0 s) s hs cp

private theorem paid42b1 : AxisReceipt 42 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin1 34359738368 42 4 (by norm_num) (by decide +kernel) axisClass42Bin1_bound
  intro s hs cp
  apply lift 42 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 1)^2 ≤ scaleClass axisClass42Bin1 s) s hs cp

private theorem paid42b2 : AxisReceipt 42 8 (53687091200/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin2 53687091200 42 8 (by norm_num) (by decide +kernel) axisClass42Bin2_bound
  intro s hs cp
  apply lift 42 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 2)^2 ≤ scaleClass axisClass42Bin2 s) s hs cp

private theorem paid42b3 : AxisReceipt 42 16 (70590173603/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin3 70590173603 42 16 (by norm_num) (by decide +kernel) axisClass42Bin3_bound
  intro s hs cp
  apply lift 42 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 3)^2 ≤ scaleClass axisClass42Bin3 s) s hs cp

private theorem paid42b4 : AxisReceipt 42 32 (95354905462/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin4 95354905462 42 32 (by norm_num) (by decide +kernel) axisClass42Bin4_bound
  intro s hs cp
  apply lift 42 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 4)^2 ≤ scaleClass axisClass42Bin4 s) s hs cp

private theorem paid42b5 : AxisReceipt 42 64 (116626460682/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin5 116626460682 42 64 (by norm_num) (by decide +kernel) axisClass42Bin5_bound
  intro s hs cp
  apply lift 42 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 5)^2 ≤ scaleClass axisClass42Bin5 s) s hs cp

private theorem paid42b6 : AxisReceipt 42 128 (144333616237/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin6 144333616237 42 128 (by norm_num) (by decide +kernel) axisClass42Bin6_bound
  intro s hs cp
  apply lift 42 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 6)^2 ≤ scaleClass axisClass42Bin6 s) s hs cp

private theorem paid42b7 : AxisReceipt 42 256 (174349479716/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin7 174349479716 42 256 (by norm_num) (by decide +kernel) axisClass42Bin7_bound
  intro s hs cp
  apply lift 42 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 7)^2 ≤ scaleClass axisClass42Bin7 s) s hs cp

private theorem paid42b8 : AxisReceipt 42 512 (205532627561/axisScale) := by
  apply axisReceiptOfClass axisClass42Bin8 205532627561 42 512 (by norm_num) (by decide +kernel) axisClass42Bin8_bound
  intro s hs cp
  apply lift 42 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 42 →
    (((s:ℚ)/s.totient)*upper (42*s) 8)^2 ≤ scaleClass axisClass42Bin8 s) s hs cp

private theorem paid70b0 : AxisReceipt 70 2 (37223049899/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin0 37223049899 70 2 (by norm_num) (by decide +kernel) axisClass70Bin0_bound
  intro s hs cp
  apply lift 70 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 0)^2 ≤ scaleClass axisClass70Bin0 s) s hs cp

private theorem paid70b1 : AxisReceipt 70 4 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin1 77309411328 70 4 (by norm_num) (by decide +kernel) axisClass70Bin1_bound
  intro s hs cp
  apply lift 70 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 1)^2 ≤ scaleClass axisClass70Bin1 s) s hs cp

private theorem paid70b2 : AxisReceipt 70 8 (77309411328/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin2 77309411328 70 8 (by norm_num) (by decide +kernel) axisClass70Bin2_bound
  intro s hs cp
  apply lift 70 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 2)^2 ≤ scaleClass axisClass70Bin2 s) s hs cp

private theorem paid70b3 : AxisReceipt 70 16 (97362136415/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin3 97362136415 70 16 (by norm_num) (by decide +kernel) axisClass70Bin3_bound
  intro s hs cp
  apply lift 70 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 3)^2 ≤ scaleClass axisClass70Bin3 s) s hs cp

private theorem paid70b4 : AxisReceipt 70 32 (126122179482/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin4 126122179482 70 32 (by norm_num) (by decide +kernel) axisClass70Bin4_bound
  intro s hs cp
  apply lift 70 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 4)^2 ≤ scaleClass axisClass70Bin4 s) s hs cp

private theorem paid70b5 : AxisReceipt 70 64 (169041292177/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin5 169041292177 70 64 (by norm_num) (by decide +kernel) axisClass70Bin5_bound
  intro s hs cp
  apply lift 70 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 5)^2 ≤ scaleClass axisClass70Bin5 s) s hs cp

private theorem paid70b6 : AxisReceipt 70 128 (205768978212/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin6 205768978212 70 128 (by norm_num) (by decide +kernel) axisClass70Bin6_bound
  intro s hs cp
  apply lift 70 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 6)^2 ≤ scaleClass axisClass70Bin6 s) s hs cp

private theorem paid70b7 : AxisReceipt 70 256 (248982133757/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin7 248982133757 70 256 (by norm_num) (by decide +kernel) axisClass70Bin7_bound
  intro s hs cp
  apply lift 70 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 7)^2 ≤ scaleClass axisClass70Bin7 s) s hs cp

private theorem paid70b8 : AxisReceipt 70 512 (292292571883/axisScale) := by
  apply axisReceiptOfClass axisClass70Bin8 292292571883 70 512 (by norm_num) (by decide +kernel) axisClass70Bin8_bound
  intro s hs cp
  apply lift 70 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 70 →
    (((s:ℚ)/s.totient)*upper (70*s) 8)^2 ≤ scaleClass axisClass70Bin8 s) s hs cp

private theorem paid105b0 : AxisReceipt 105 2 (85899345920/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin0 85899345920 105 2 (by norm_num) (by decide +kernel) axisClass105Bin0_bound
  intro s hs cp
  apply lift 105 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 0)^2 ≤ scaleClass axisClass105Bin0 s) s hs cp

private theorem paid105b1 : AxisReceipt 105 4 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin1 137438953472 105 4 (by norm_num) (by decide +kernel) axisClass105Bin1_bound
  intro s hs cp
  apply lift 105 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 1)^2 ≤ scaleClass axisClass105Bin1 s) s hs cp

private theorem paid105b2 : AxisReceipt 105 8 (137438953472/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin2 137438953472 105 8 (by norm_num) (by decide +kernel) axisClass105Bin2_bound
  intro s hs cp
  apply lift 105 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 2)^2 ≤ scaleClass axisClass105Bin2 s) s hs cp

private theorem paid105b3 : AxisReceipt 105 16 (178121838137/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin3 178121838137 105 16 (by norm_num) (by decide +kernel) axisClass105Bin3_bound
  intro s hs cp
  apply lift 105 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 3)^2 ≤ scaleClass axisClass105Bin3 s) s hs cp

private theorem paid105b4 : AxisReceipt 105 32 (253831833834/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin4 253831833834 105 32 (by norm_num) (by decide +kernel) axisClass105Bin4_bound
  intro s hs cp
  apply lift 105 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 4)^2 ≤ scaleClass axisClass105Bin4 s) s hs cp

private theorem paid105b5 : AxisReceipt 105 64 (321713457881/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin5 321713457881 105 64 (by norm_num) (by decide +kernel) axisClass105Bin5_bound
  intro s hs cp
  apply lift 105 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 5)^2 ≤ scaleClass axisClass105Bin5 s) s hs cp

private theorem paid105b6 : AxisReceipt 105 128 (386460864714/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin6 386460864714 105 128 (by norm_num) (by decide +kernel) axisClass105Bin6_bound
  intro s hs cp
  apply lift 105 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 6)^2 ≤ scaleClass axisClass105Bin6 s) s hs cp

private theorem paid105b7 : AxisReceipt 105 256 (462380596246/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin7 462380596246 105 256 (by norm_num) (by decide +kernel) axisClass105Bin7_bound
  intro s hs cp
  apply lift 105 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 7)^2 ≤ scaleClass axisClass105Bin7 s) s hs cp

private theorem paid105b8 : AxisReceipt 105 512 (544580696474/axisScale) := by
  apply axisReceiptOfClass axisClass105Bin8 544580696474 105 512 (by norm_num) (by decide +kernel) axisClass105Bin8_bound
  intro s hs cp
  apply lift 105 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 105 →
    (((s:ℚ)/s.totient)*upper (105*s) 8)^2 ≤ scaleClass axisClass105Bin8 s) s hs cp

private theorem paid210b0 : AxisReceipt 210 2 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin0 34359738368 210 2 (by norm_num) (by decide +kernel) axisClass210Bin0_bound
  intro s hs cp
  apply lift 210 s 0 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 0)^2 ≤ scaleClass axisClass210Bin0 s) s hs cp

private theorem paid210b1 : AxisReceipt 210 4 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin1 34359738368 210 4 (by norm_num) (by decide +kernel) axisClass210Bin1_bound
  intro s hs cp
  apply lift 210 s 1 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 1)^2 ≤ scaleClass axisClass210Bin1 s) s hs cp

private theorem paid210b2 : AxisReceipt 210 8 (34359738368/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin2 34359738368 210 8 (by norm_num) (by decide +kernel) axisClass210Bin2_bound
  intro s hs cp
  apply lift 210 s 2 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 2)^2 ≤ scaleClass axisClass210Bin2 s) s hs cp

private theorem paid210b3 : AxisReceipt 210 16 (48113178087/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin3 48113178087 210 16 (by norm_num) (by decide +kernel) axisClass210Bin3_bound
  intro s hs cp
  apply lift 210 s 3 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 3)^2 ≤ scaleClass axisClass210Bin3 s) s hs cp

private theorem paid210b4 : AxisReceipt 210 32 (68882598738/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin4 68882598738 210 32 (by norm_num) (by decide +kernel) axisClass210Bin4_bound
  intro s hs cp
  apply lift 210 s 4 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 4)^2 ≤ scaleClass axisClass210Bin4 s) s hs cp

private theorem paid210b5 : AxisReceipt 210 64 (84408331637/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin5 84408331637 210 64 (by norm_num) (by decide +kernel) axisClass210Bin5_bound
  intro s hs cp
  apply lift 210 s 5 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 5)^2 ≤ scaleClass axisClass210Bin5 s) s hs cp

private theorem paid210b6 : AxisReceipt 210 128 (100805385537/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin6 100805385537 210 128 (by norm_num) (by decide +kernel) axisClass210Bin6_bound
  intro s hs cp
  apply lift 210 s 6 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 6)^2 ≤ scaleClass axisClass210Bin6 s) s hs cp

private theorem paid210b7 : AxisReceipt 210 256 (120673901059/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin7 120673901059 210 256 (by norm_num) (by decide +kernel) axisClass210Bin7_bound
  intro s hs cp
  apply lift 210 s 7 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 7)^2 ≤ scaleClass axisClass210Bin7 s) s hs cp

private theorem paid210b8 : AxisReceipt 210 512 (141439575898/axisScale) := by
  apply axisReceiptOfClass axisClass210Bin8 141439575898 210 512 (by norm_num) (by decide +kernel) axisClass210Bin8_bound
  intro s hs cp
  apply lift 210 s 8 (by decide) hs cp (by decide)
  exact (by decide +kernel : ∀ s∈(210:ℕ).divisors, s.Coprime 210 →
    (((s:ℚ)/s.totient)*upper (210*s) 8)^2 ≤ scaleClass axisClass210Bin8 s) s hs cp

theorem receipt (d j : ℕ) (hd : d∣210) (hj : j<9) : AxisReceipt d (2^(j+1)) (capNum d j/axisScale) := by
  have mem : d∈(210:ℕ).divisors := Nat.mem_divisors.mpr ⟨hd,by decide⟩
  have ds := (by decide +kernel : ∀ d∈(210:ℕ).divisors, d=1 ∨ d=2 ∨ d=3 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=10 ∨ d=14 ∨ d=15 ∨ d=21 ∨ d=30 ∨ d=35 ∨ d=42 ∨ d=70 ∨ d=105 ∨ d=210) d mem
  rcases ds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · interval_cases j
    · exact paid1b0
    · exact paid1b1
    · exact paid1b2
    · exact paid1b3
    · exact paid1b4
    · exact paid1b5
    · exact paid1b6
    · exact paid1b7
    · exact paid1b8
  · interval_cases j
    · exact paid2b0
    · exact paid2b1
    · exact paid2b2
    · exact paid2b3
    · exact paid2b4
    · exact paid2b5
    · exact paid2b6
    · exact paid2b7
    · exact paid2b8
  · interval_cases j
    · exact paid3b0
    · exact paid3b1
    · exact paid3b2
    · exact paid3b3
    · exact paid3b4
    · exact paid3b5
    · exact paid3b6
    · exact paid3b7
    · exact paid3b8
  · interval_cases j
    · exact paid5b0
    · exact paid5b1
    · exact paid5b2
    · exact paid5b3
    · exact paid5b4
    · exact paid5b5
    · exact paid5b6
    · exact paid5b7
    · exact paid5b8
  · interval_cases j
    · exact paid6b0
    · exact paid6b1
    · exact paid6b2
    · exact paid6b3
    · exact paid6b4
    · exact paid6b5
    · exact paid6b6
    · exact paid6b7
    · exact paid6b8
  · interval_cases j
    · exact paid7b0
    · exact paid7b1
    · exact paid7b2
    · exact paid7b3
    · exact paid7b4
    · exact paid7b5
    · exact paid7b6
    · exact paid7b7
    · exact paid7b8
  · interval_cases j
    · exact paid10b0
    · exact paid10b1
    · exact paid10b2
    · exact paid10b3
    · exact paid10b4
    · exact paid10b5
    · exact paid10b6
    · exact paid10b7
    · exact paid10b8
  · interval_cases j
    · exact paid14b0
    · exact paid14b1
    · exact paid14b2
    · exact paid14b3
    · exact paid14b4
    · exact paid14b5
    · exact paid14b6
    · exact paid14b7
    · exact paid14b8
  · interval_cases j
    · exact paid15b0
    · exact paid15b1
    · exact paid15b2
    · exact paid15b3
    · exact paid15b4
    · exact paid15b5
    · exact paid15b6
    · exact paid15b7
    · exact paid15b8
  · interval_cases j
    · exact paid21b0
    · exact paid21b1
    · exact paid21b2
    · exact paid21b3
    · exact paid21b4
    · exact paid21b5
    · exact paid21b6
    · exact paid21b7
    · exact paid21b8
  · interval_cases j
    · exact paid30b0
    · exact paid30b1
    · exact paid30b2
    · exact paid30b3
    · exact paid30b4
    · exact paid30b5
    · exact paid30b6
    · exact paid30b7
    · exact paid30b8
  · interval_cases j
    · exact paid35b0
    · exact paid35b1
    · exact paid35b2
    · exact paid35b3
    · exact paid35b4
    · exact paid35b5
    · exact paid35b6
    · exact paid35b7
    · exact paid35b8
  · interval_cases j
    · exact paid42b0
    · exact paid42b1
    · exact paid42b2
    · exact paid42b3
    · exact paid42b4
    · exact paid42b5
    · exact paid42b6
    · exact paid42b7
    · exact paid42b8
  · interval_cases j
    · exact paid70b0
    · exact paid70b1
    · exact paid70b2
    · exact paid70b3
    · exact paid70b4
    · exact paid70b5
    · exact paid70b6
    · exact paid70b7
    · exact paid70b8
  · interval_cases j
    · exact paid105b0
    · exact paid105b1
    · exact paid105b2
    · exact paid105b3
    · exact paid105b4
    · exact paid105b5
    · exact paid105b6
    · exact paid105b7
    · exact paid105b8
  · interval_cases j
    · exact paid210b0
    · exact paid210b1
    · exact paid210b2
    · exact paid210b3
    · exact paid210b4
    · exact paid210b5
    · exact paid210b6
    · exact paid210b7
    · exact paid210b8

#print axioms receipt
end ClosedCusp.Early
