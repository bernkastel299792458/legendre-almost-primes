import LegendreP2.Proofs.H28.MeanPrefix
namespace LegendreP2.Proofs.H28
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def rankWeight2Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 372061922944
  | 3 => 199253432098
  | 5 => 131383779488
  | 6 => 2157601268820
  | 7 => 111211267220
  | 10 => 1422679681555
  | 14 => 1204243102540
  | 15 => 761899543716
  | 21 => 644918376388
  | 30 => 8250173685506
  | 35 => 425246445489
  | 42 => 6983451640125
  | 70 => 4604750145034
  | 105 => 2466020341694
  | 210 => 26703121558172
  | _ => 0
theorem rankWeight2Bin0_bound (n : ℕ) : classPrefix rankWeight2Bin0 n ≤ 592725621085*n :=
  classPrefix_all rankWeight2Bin0 592725621085 405 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin0_bound
def rankWeight2Bin1 : ℕ → ℚ
  | 1 => 214748364800
  | 2 => 837139326623
  | 3 => 797013728389
  | 5 => 821148621797
  | 6 => 2157601268820
  | 7 => 695070420124
  | 10 => 3201029283497
  | 14 => 2709546980714
  | 15 => 3047598174864
  | 21 => 2579673505551
  | 30 => 8250173685506
  | 35 => 2657790284306
  | 42 => 6983451640125
  | 70 => 10360687826325
  | 105 => 9864081366775
  | 210 => 26703121558172
  | _ => 0
theorem rankWeight2Bin1_bound (n : ℕ) : classPrefix rankWeight2Bin1 n ≤ 995888222181*n :=
  classPrefix_all rankWeight2Bin1 995888222181 490 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin1_bound
def rankWeight2Bin2 : ℕ → ℚ
  | 1 => 401102223588
  | 2 => 1366810814146
  | 3 => 1163695391623
  | 5 => 1317487344306
  | 6 => 4330185879784
  | 7 => 1174669010009
  | 10 => 3951888004318
  | 14 => 3687994501527
  | 15 => 3576695080223
  | 21 => 3264899280463
  | 30 => 11229403071939
  | 35 => 3827218009400
  | 42 => 10911643187694
  | 70 => 10360687826325
  | 105 => 9864081366775
  | 210 => 26703121558172
  | _ => 0
theorem rankWeight2Bin2_bound (n : ℕ) : classPrefix rankWeight2Bin2 n ≤ 1466862996456*n :=
  classPrefix_all rankWeight2Bin2 1466862996456 396 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin2_bound
def rankWeight2Bin3 : ℕ → ℚ
  | 1 => 589386431566
  | 2 => 1841939057271
  | 3 => 1813261580260
  | 5 => 1624815901824
  | 6 => 5523459248179
  | 7 => 1612941801915
  | 10 => 4869121210120
  | 14 => 5102060239085
  | 15 => 4825575415630
  | 21 => 4643591453985
  | 30 => 15035941541835
  | 35 => 4309282104966
  | 42 => 14347113425100
  | 70 => 13048071174857
  | 105 => 11755381967724
  | 210 => 37391787715207
  | _ => 0
theorem rankWeight2Bin3_bound (n : ℕ) : classPrefix rankWeight2Bin3 n ≤ 1962791587749*n :=
  classPrefix_all rankWeight2Bin3 1962791587749 394 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin3_bound
def rankWeight2Bin4 : ℕ → ℚ
  | 1 => 780437391792
  | 2 => 2402079154823
  | 3 => 2347694099451
  | 5 => 2118876262802
  | 6 => 7245802860584
  | 7 => 2103644835530
  | 10 => 6673909969739
  | 14 => 6320086755809
  | 15 => 6552255910008
  | 21 => 6194564700076
  | 30 => 20662468726271
  | 35 => 5508819436476
  | 42 => 19380426119860
  | 70 => 16902373296309
  | 105 => 16660353067150
  | 210 => 53533015520308
  | _ => 0
theorem rankWeight2Bin4_bound (n : ℕ) : classPrefix rankWeight2Bin4 n ≤ 2609969227799*n :=
  classPrefix_all rankWeight2Bin4 2609969227799 400 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin4_bound
def rankWeight2Bin5 : ℕ → ℚ
  | 1 => 1020798024654
  | 2 => 3150045682642
  | 3 => 3004664049666
  | 5 => 2821258630299
  | 6 => 9073420974247
  | 7 => 2679936819555
  | 10 => 8665932437776
  | 14 => 8254110674221
  | 15 => 8380672091486
  | 21 => 7937526068467
  | 30 => 24806916365188
  | 35 => 7267238411005
  | 42 => 23703767456077
  | 70 => 22654215417140
  | 105 => 21947000971979
  | 210 => 65599042579491
  | _ => 0
theorem rankWeight2Bin5_bound (n : ℕ) : classPrefix rankWeight2Bin5 n ≤ 3299118588978*n :=
  classPrefix_all rankWeight2Bin5 3299118588978 414 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin5_bound
def rankWeight2Bin6 : ℕ → ℚ
  | 1 => 1308917596876
  | 2 => 3959847684054
  | 3 => 3769587186039
  | 5 => 3561091285918
  | 6 => 11402369228909
  | 7 => 3397173711825
  | 10 => 10666470037447
  | 14 => 10189843797757
  | 15 => 10175464061611
  | 21 => 9768543721151
  | 30 => 30428632039913
  | 35 => 9255204482864
  | 42 => 29335113621552
  | 70 => 27576308123058
  | 105 => 26533618283023
  | 210 => 78342228187694
  | _ => 0
theorem rankWeight2Bin6_bound (n : ℕ) : classPrefix rankWeight2Bin6 n ≤ 4104216236574*n :=
  classPrefix_all rankWeight2Bin6 4104216236574 409 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin6_bound
def rankWeight2Bin7 : ℕ → ℚ
  | 1 => 1625779081538
  | 2 => 4865776897023
  | 3 => 4646655048142
  | 5 => 4355513869960
  | 6 => 13813378160557
  | 7 => 4185891465329
  | 10 => 12971541483351
  | 14 => 12534087411825
  | 15 => 12377089737916
  | 21 => 11936514386003
  | 30 => 36731793778105
  | 35 => 11230804318952
  | 42 => 35435693573550
  | 70 => 33367556651512
  | 105 => 31727329275037
  | 210 => 93783305749938
  | _ => 0
theorem rankWeight2Bin7_bound (n : ℕ) : classPrefix rankWeight2Bin7 n ≤ 5002355919774*n :=
  classPrefix_all rankWeight2Bin7 5002355919774 407 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin7_bound
def rankWeight2Bin8 : ℕ → ℚ
  | 1 => 1972968216502
  | 2 => 5838435809509
  | 3 => 5583893434360
  | 5 => 5242606209079
  | 6 => 16477714412480
  | 7 => 5047098077297
  | 10 => 15467937012233
  | 14 => 14840653171613
  | 15 => 14799903986895
  | 21 => 14236403686492
  | 30 => 43542779476657
  | 35 => 13376477222421
  | 42 => 41773518461114
  | 70 => 39171842589450
  | 105 => 37564973616520
  | 210 => 109921622448538
  | _ => 0
theorem rankWeight2Bin8_bound (n : ℕ) : classPrefix rankWeight2Bin8 n ≤ 5963776981713*n :=
  classPrefix_all rankWeight2Bin8 5963776981713 406 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin8_bound
def rankWeight2Bin9 : ℕ → ℚ
  | 1 => 2347602907634
  | 2 => 6893898887821
  | 3 => 6599292162564
  | 5 => 6202279079518
  | 6 => 19308324561538
  | 7 => 5958677502104
  | 10 => 18166751475160
  | 14 => 17474663126081
  | 15 => 17381862917455
  | 21 => 16702498764212
  | 30 => 50702515001104
  | 35 => 15685273673963
  | 42 => 48793618487141
  | 70 => 45884215876672
  | 105 => 43860948948339
  | 210 => 127890848978011
  | _ => 0
theorem rankWeight2Bin9_bound (n : ℕ) : classPrefix rankWeight2Bin9 n ≤ 7002853918844*n :=
  classPrefix_all rankWeight2Bin9 7002853918844 407 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin9_bound
def rankWeight2Bin10 : ℕ → ℚ
  | 1 => 2755879241378
  | 2 => 8049390497881
  | 3 => 7696415407482
  | 5 => 7240677341739
  | 6 => 22419794907850
  | 7 => 6966771193950
  | 10 => 21090329299215
  | 14 => 20297746650569
  | 15 => 20157943474194
  | 21 => 19411476676239
  | 30 => 58579005715570
  | 35 => 18255986285579
  | 42 => 56443465756054
  | 70 => 53088881246049
  | 105 => 50749111674203
  | 210 => 147215459628876
  | _ => 0
theorem rankWeight2Bin10_bound (n : ℕ) : classPrefix rankWeight2Bin10 n ≤ 8145780433135*n :=
  classPrefix_all rankWeight2Bin10 8145780433135 405 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin10_bound
def rankWeight2Bin11 : ℕ → ℚ
  | 1 => 3199796872287
  | 2 => 9297471652895
  | 3 => 8884788793058
  | 5 => 8361053897468
  | 6 => 25741698841057
  | 7 => 8053205402091
  | 10 => 24232736246560
  | 14 => 23357714305634
  | 15 => 23158048449193
  | 21 => 22321184427371
  | 30 => 66943103570874
  | 35 => 21009518971202
  | 42 => 64543933621533
  | 70 => 60791538941517
  | 105 => 58093277725203
  | 210 => 167645714256776
  | _ => 0
theorem rankWeight2Bin11_bound (n : ℕ) : classPrefix rankWeight2Bin11 n ≤ 9379073880322*n :=
  classPrefix_all rankWeight2Bin11 9379073880322 402 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin11_bound
def rankWeight2Bin12 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 93015480736
  | 3 => 88557080933
  | 5 => 84085618872
  | 6 => 239733474314
  | 7 => 81706237141
  | 10 => 227628749049
  | 14 => 221187508630
  | 15 => 216718092435
  | 21 => 210585592290
  | 30 => 586679017636
  | 35 => 199952614369
  | 42 => 570077684909
  | 70 => 541293078274
  | 105 => 515347924469
  | 210 => 1395101860999
  | _ => 0
theorem rankWeight2Bin12_bound (n : ℕ) : classPrefix rankWeight2Bin12 n ≤ 90380763815*n :=
  classPrefix_all rankWeight2Bin12 90380763815 369 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight2Bin12_bound
end LegendreP2.Proofs.H28
