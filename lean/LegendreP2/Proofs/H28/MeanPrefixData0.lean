import LegendreP2.Proofs.H28.MeanPrefix
namespace LegendreP2.Proofs.H28
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def axisClass1Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | 3 => 77309411328
  | 5 => 53687091200
  | 6 => 309237645312
  | 7 => 46767421668
  | 10 => 214748364800
  | 14 => 187069686671
  | 15 => 120795955200
  | 21 => 105226698752
  | 30 => 483183820800
  | 35 => 73074096356
  | 42 => 420906795008
  | 70 => 292296385423
  | 105 => 164416716800
  | 210 => 657666867200
  | _ => 0
theorem axisClass1Bin0_bound (N : ℕ) : classPrefix axisClass1Bin0 N ≤ 102005473280*N :=
  classPrefix_all axisClass1Bin0 102005473280 137 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin0_bound
def axisClass1Bin1 : ℕ → ℚ
  | 1 => 214748364800
  | 2 => 309237645312
  | 3 => 309237645312
  | 5 => 335544320000
  | 6 => 309237645312
  | 7 => 292296385423
  | 10 => 483183820800
  | 14 => 420906795008
  | 15 => 483183820800
  | 21 => 420906795008
  | 30 => 483183820800
  | 35 => 456713102223
  | 42 => 420906795008
  | 70 => 657666867200
  | 105 => 657666867200
  | 210 => 657666867200
  | _ => 0
theorem axisClass1Bin1_bound (N : ℕ) : classPrefix axisClass1Bin1 N ≤ 277741218475*N :=
  classPrefix_all axisClass1Bin1 277741218475 117 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin1_bound
def axisClass1Bin2 : ℕ → ℚ
  | 1 => 401102223588
  | 2 => 504897266575
  | 3 => 451508436992
  | 5 => 538362220089
  | 6 => 620622774272
  | 7 => 493980891364
  | 10 => 596523235556
  | 14 => 572900915428
  | 15 => 567069900800
  | 21 => 532710162432
  | 30 => 657666867200
  | 35 => 657666867200
  | 42 => 657666867200
  | 70 => 657666867200
  | 105 => 657666867200
  | 210 => 657666867200
  | _ => 0
theorem axisClass1Bin2_bound (N : ℕ) : classPrefix axisClass1Bin2 N ≤ 452999745082*N :=
  classPrefix_all axisClass1Bin2 452999745082 93 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin2_bound
def axisClass1Bin3 : ℕ → ℚ
  | 1 => 589386431566
  | 2 => 680408719033
  | 3 => 703537117922
  | 5 => 663945274255
  | 6 => 791648371999
  | 7 => 678286753323
  | 10 => 734976278528
  | 14 => 792564896810
  | 15 => 765074604032
  | 21 => 757661460653
  | 30 => 880602513408
  | 35 => 740504474764
  | 42 => 864729626634
  | 70 => 828254285471
  | 105 => 783765354724
  | 210 => 920916299321
  | _ => 0
theorem axisClass1Bin3_bound (N : ℕ) : classPrefix axisClass1Bin3 N ≤ 657777422841*N :=
  classPrefix_all axisClass1Bin3 657777422841 78 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin3_bound
def axisClass1Bin4 : ℕ → ℚ
  | 1 => 780437391792
  | 2 => 887323385807
  | 3 => 910894466894
  | 5 => 865832172026
  | 6 => 1038502825978
  | 7 => 884640985771
  | 10 => 1007402629985
  | 14 => 981775728377
  | 15 => 1038832504748
  | 21 => 1010722623917
  | 30 => 1210128533883
  | 35 => 946632256606
  | 42 => 1168097591903
  | 70 => 1072914374062
  | 105 => 1110793980779
  | 210 => 1318455991459
  | _ => 0
theorem axisClass1Bin4_bound (N : ℕ) : classPrefix axisClass1Bin4 N ≤ 859551748165*N :=
  classPrefix_all axisClass1Bin4 859551748165 80 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin4_bound
def axisClass1Bin5 : ℕ → ℚ
  | 1 => 1020798024654
  | 2 => 1163620772012
  | 3 => 1165795773118
  | 5 => 1152845274923
  | 6 => 1300445720695
  | 7 => 1126987745180
  | 10 => 1308091234175
  | 14 => 1282211120257
  | 15 => 1328720169029
  | 21 => 1295109109964
  | 30 => 1452854338407
  | 35 => 1248797927692
  | 42 => 1428674143346
  | 70 => 1438024881361
  | 105 => 1463270104634
  | 210 => 1615628222738
  | _ => 0
theorem axisClass1Bin5_bound (N : ℕ) : classPrefix axisClass1Bin5 N ≤ 1116738189928*N :=
  classPrefix_all axisClass1Bin5 1116738189928 79 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin5_bound
def axisClass1Bin6 : ℕ → ℚ
  | 1 => 1308917596876
  | 2 => 1462760062357
  | 3 => 1462582416951
  | 5 => 1455161614199
  | 6 => 1634241628554
  | 7 => 1428605746799
  | 10 => 1610065166762
  | 14 => 1582912023699
  | 15 => 1613276856593
  | 21 => 1593863107373
  | 30 => 1782098565585
  | 35 => 1590408835502
  | 42 => 1768086798898
  | 70 => 1750465266037
  | 105 => 1769073161791
  | 210 => 1929478082532
  | _ => 0
theorem axisClass1Bin6_bound (N : ℕ) : classPrefix axisClass1Bin6 N ≤ 1411420025395*N :=
  classPrefix_all axisClass1Bin6 1411420025395 77 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin6_bound
def axisClass1Bin7 : ℕ → ℚ
  | 1 => 1625779081538
  | 2 => 1797408558406
  | 3 => 1802880696384
  | 5 => 1779784926812
  | 6 => 1979798861776
  | 7 => 1760283432676
  | 10 => 1958007384658
  | 14 => 1947071816217
  | 15 => 1962335310238
  | 21 => 1947595307302
  | 30 => 2151252705592
  | 35 => 1929894736710
  | 42 => 2135781126519
  | 70 => 2118077179525
  | 105 => 2115352912561
  | 210 => 2309773887441
  | _ => 0
theorem axisClass1Bin7_bound (N : ℕ) : classPrefix axisClass1Bin7 N ≤ 1742022778776*N :=
  classPrefix_all axisClass1Bin7 1742022778776 76 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin7_bound
def axisClass1Bin8 : ℕ → ℚ
  | 1 => 1972968216502
  | 2 => 2156706876169
  | 3 => 2166524861254
  | 5 => 2142275696212
  | 6 => 2361664167832
  | 7 => 2122444693596
  | 10 => 2334829282568
  | 14 => 2305378650658
  | 15 => 2346462278014
  | 21 => 2322851723379
  | 30 => 2550148319029
  | 35 => 2298605892698
  | 42 => 2517774687614
  | 70 => 2486516670525
  | 105 => 2504565564316
  | 210 => 2707241882407
  | _ => 0
theorem axisClass1Bin8_bound (N : ℕ) : classPrefix axisClass1Bin8 N ≤ 2098733317975*N :=
  classPrefix_all axisClass1Bin8 2098733317975 75 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin8_bound
def axisClass1Bin9 : ℕ → ℚ
  | 1 => 2347602907634
  | 2 => 2546592892357
  | 3 => 2560494877803
  | 5 => 2534424903050
  | 6 => 2767360637305
  | 7 => 2505789119113
  | 10 => 2742205588230
  | 14 => 2714551363235
  | 15 => 2755820962996
  | 21 => 2725226742200
  | 30 => 2969468990143
  | 35 => 2695348102198
  | 42 => 2940890355175
  | 70 => 2912598952443
  | 105 => 2924336470342
  | 210 => 3149803059830
  | _ => 0
theorem axisClass1Bin9_bound (N : ℕ) : classPrefix axisClass1Bin9 N ≤ 2484896892598*N :=
  classPrefix_all axisClass1Bin9 2484896892598 74 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin9_bound
def axisClass1Bin10 : ℕ → ℚ
  | 1 => 2755879241378
  | 2 => 2973429254369
  | 3 => 2986173629362
  | 5 => 2958743509374
  | 6 => 3213311322103
  | 7 => 2929720470186
  | 10 => 3183509112292
  | 14 => 3153095166605
  | 15 => 3195956812045
  | 21 => 3167231208364
  | 30 => 3430767506149
  | 35 => 3137097828918
  | 42 => 3401962166392
  | 70 => 3369930529471
  | 105 => 3383590224669
  | 210 => 3625745773828
  | _ => 0
theorem axisClass1Bin10_bound (N : ℕ) : classPrefix axisClass1Bin10 N ≤ 2905160708370*N :=
  classPrefix_all axisClass1Bin10 2905160708370 73 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin10_bound
def axisClass1Bin11 : ℕ → ℚ
  | 1 => 3199796872287
  | 2 => 3434468014897
  | 3 => 3447257014023
  | 5 => 3416560741916
  | 6 => 3689422346463
  | 7 => 3386596180682
  | 10 => 3657844102964
  | 14 => 3628437055006
  | 15 => 3671610786568
  | 21 => 3641987320447
  | 30 => 3920623467166
  | 35 => 3610263248458
  | 42 => 3890193794965
  | 70 => 3858873236809
  | 105 => 3873247041089
  | 210 => 4128919214729
  | _ => 0
theorem axisClass1Bin11_bound (N : ℕ) : classPrefix axisClass1Bin11 N ≤ 3360507300403*N :=
  classPrefix_all axisClass1Bin11 3360507300403 73 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass1Bin11_bound
def axisClass2Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 3 => 77309411328
  | 5 => 53687091200
  | 7 => 46767421668
  | 15 => 120795955200
  | 21 => 105226698752
  | 35 => 73074096356
  | 105 => 164416716800
  | _ => 0
theorem axisClass2Bin0_bound (N : ℕ) : classPrefix axisClass2Bin0 N ≤ 37223049899*N :=
  classPrefix_all axisClass2Bin0 37223049899 66 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin0_bound
def axisClass2Bin1 : ℕ → ℚ
  | 1 => 77309411328
  | 3 => 77309411328
  | 5 => 120795955200
  | 7 => 105226698752
  | 15 => 120795955200
  | 21 => 105226698752
  | 35 => 164416716800
  | 105 => 164416716800
  | _ => 0
theorem axisClass2Bin1_bound (N : ℕ) : classPrefix axisClass2Bin1 N ≤ 77309411328*N :=
  classPrefix_all axisClass2Bin1 77309411328 36 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin1_bound
def axisClass2Bin2 : ℕ → ℚ
  | 1 => 126224316644
  | 3 => 155155693568
  | 5 => 149130808889
  | 7 => 143225228857
  | 15 => 164416716800
  | 21 => 164416716800
  | 35 => 164416716800
  | 105 => 164416716800
  | _ => 0
theorem axisClass2Bin2_bound (N : ℕ) : classPrefix axisClass2Bin2 N ≤ 126224316644*N :=
  classPrefix_all axisClass2Bin2 126224316644 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin2_bound
def axisClass2Bin3 : ℕ → ℚ
  | 1 => 170102179759
  | 3 => 197912093000
  | 5 => 183744069632
  | 7 => 198141224203
  | 15 => 220150628352
  | 21 => 216182406659
  | 35 => 207063571368
  | 105 => 230229074831
  | _ => 0
theorem axisClass2Bin3_bound (N : ℕ) : classPrefix axisClass2Bin3 N ≤ 170102179759*N :=
  classPrefix_all axisClass2Bin3 170102179759 27 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin3_bound
def axisClass2Bin4 : ℕ → ℚ
  | 1 => 221830846452
  | 3 => 259625706495
  | 5 => 251850657497
  | 7 => 245443932095
  | 15 => 302532133471
  | 21 => 292024397976
  | 35 => 268228593516
  | 105 => 329613997865
  | _ => 0
theorem axisClass2Bin4_bound (N : ℕ) : classPrefix axisClass2Bin4 N ≤ 221830846452*N :=
  classPrefix_all axisClass2Bin4 221830846452 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin4_bound
def axisClass2Bin5 : ℕ → ℚ
  | 1 => 290905193003
  | 3 => 325111430174
  | 5 => 327022808544
  | 7 => 320552780065
  | 15 => 363213584602
  | 21 => 357168535837
  | 35 => 359506220341
  | 105 => 403907055685
  | _ => 0
theorem axisClass2Bin5_bound (N : ℕ) : classPrefix axisClass2Bin5 N ≤ 290905193003*N :=
  classPrefix_all axisClass2Bin5 290905193003 26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin5_bound
def axisClass2Bin6 : ℕ → ℚ
  | 1 => 365690015590
  | 3 => 408560407139
  | 5 => 402516291691
  | 7 => 395728005925
  | 15 => 445524641397
  | 21 => 442021699725
  | 35 => 437616316510
  | 105 => 482369520633
  | _ => 0
theorem axisClass2Bin6_bound (N : ℕ) : classPrefix axisClass2Bin6 N ≤ 365690015590*N :=
  classPrefix_all axisClass2Bin6 365690015590 26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin6_bound
def axisClass2Bin7 : ℕ → ℚ
  | 1 => 449352139602
  | 3 => 494949715444
  | 5 => 489501846165
  | 7 => 486767954055
  | 15 => 537813176398
  | 21 => 533945281630
  | 35 => 529519294882
  | 105 => 577443471861
  | _ => 0
theorem axisClass2Bin7_bound (N : ℕ) : classPrefix axisClass2Bin7 N ≤ 449352139602*N :=
  classPrefix_all axisClass2Bin7 449352139602 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin7_bound
def axisClass2Bin8 : ℕ → ℚ
  | 1 => 539176719043
  | 3 => 590416041958
  | 5 => 583707320642
  | 7 => 576344662665
  | 15 => 637537079758
  | 21 => 629443671904
  | 35 => 621629167632
  | 105 => 676810470602
  | _ => 0
theorem axisClass2Bin8_bound (N : ℕ) : classPrefix axisClass2Bin8 N ≤ 539176719043*N :=
  classPrefix_all axisClass2Bin8 539176719043 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin8_bound
def axisClass2Bin9 : ℕ → ℚ
  | 1 => 636648223090
  | 3 => 691840159327
  | 5 => 685551397058
  | 7 => 678637840809
  | 15 => 742367247536
  | 21 => 735222588794
  | 35 => 728149738111
  | 105 => 787450764958
  | _ => 0
theorem axisClass2Bin9_bound (N : ℕ) : classPrefix axisClass2Bin9 N ≤ 636648223090*N :=
  classPrefix_all axisClass2Bin9 636648223090 24 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin9_bound
def axisClass2Bin10 : ℕ → ℚ
  | 1 => 743357313593
  | 3 => 803327830526
  | 5 => 795877278073
  | 7 => 788273791652
  | 15 => 857691876538
  | 21 => 850490541598
  | 35 => 842482632368
  | 105 => 906436443457
  | _ => 0
theorem axisClass2Bin10_bound (N : ℕ) : classPrefix axisClass2Bin10 N ≤ 743357313593*N :=
  classPrefix_all axisClass2Bin10 743357313593 24 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin10_bound
def axisClass2Bin11 : ℕ → ℚ
  | 1 => 858617003725
  | 3 => 922355586616
  | 5 => 914461025741
  | 7 => 907109263752
  | 15 => 980155866792
  | 21 => 972548448742
  | 35 => 964718309203
  | 105 => 1032229803683
  | _ => 0
theorem axisClass2Bin11_bound (N : ℕ) : classPrefix axisClass2Bin11 N ≤ 858617003725*N :=
  classPrefix_all axisClass2Bin11 858617003725 24 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass2Bin11_bound
def axisClass3Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | 5 => 53687091200
  | 7 => 46767421668
  | 10 => 214748364800
  | 14 => 187069686671
  | 35 => 73074096356
  | 70 => 292296385423
  | _ => 0
theorem axisClass3Bin0_bound (N : ℕ) : classPrefix axisClass3Bin0 N ≤ 85899345920*N :=
  classPrefix_all axisClass3Bin0 85899345920 33 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin0_bound
def axisClass3Bin1 : ℕ → ℚ
  | 1 => 137438953472
  | 2 => 137438953472
  | 5 => 214748364800
  | 7 => 187069686671
  | 10 => 214748364800
  | 14 => 187069686671
  | 35 => 292296385423
  | 70 => 292296385423
  | _ => 0
theorem axisClass3Bin1_bound (N : ℕ) : classPrefix axisClass3Bin1 N ≤ 137438953472*N :=
  classPrefix_all axisClass3Bin1 137438953472 40 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin1_bound
def axisClass3Bin2 : ℕ → ℚ
  | 1 => 200670416441
  | 2 => 275832344121
  | 5 => 252031067023
  | 7 => 236760072192
  | 10 => 292296385423
  | 14 => 292296385423
  | 35 => 292296385423
  | 70 => 292296385423
  | _ => 0
theorem axisClass3Bin2_bound (N : ℕ) : classPrefix axisClass3Bin2 N ≤ 238251380281*N :=
  classPrefix_all axisClass3Bin2 238251380281 26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin2_bound
def axisClass3Bin3 : ℕ → ℚ
  | 1 => 312683163521
  | 2 => 351843720889
  | 5 => 340033157348
  | 7 => 336738426957
  | 10 => 391378894848
  | 14 => 384324278504
  | 35 => 348340157655
  | 70 => 409296133032
  | _ => 0
theorem axisClass3Bin3_bound (N : ℕ) : classPrefix axisClass3Bin3 N ≤ 332263442205*N :=
  classPrefix_all axisClass3Bin3 332263442205 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin3_bound
def axisClass3Bin4 : ℕ → ℚ
  | 1 => 404841985286
  | 2 => 461556811546
  | 5 => 461703335444
  | 7 => 449210055075
  | 10 => 537834903948
  | 14 => 519154485291
  | 35 => 493686213680
  | 70 => 585980440649
  | _ => 0
theorem axisClass3Bin4_bound (N : ℕ) : classPrefix axisClass3Bin4 N ≤ 433199398416*N :=
  classPrefix_all axisClass3Bin4 433199398416 27 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin4_bound
def axisClass3Bin5 : ℕ → ℚ
  | 1 => 518131454719
  | 2 => 577975875865
  | 5 => 590542297346
  | 7 => 575604048873
  | 10 => 645713039292
  | 14 => 634966285932
  | 35 => 650342268727
  | 70 => 718056987884
  | _ => 0
theorem axisClass3Bin5_bound (N : ℕ) : classPrefix axisClass3Bin5 N ≤ 548053665292*N :=
  classPrefix_all axisClass3Bin5 548053665292 26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin5_bound
def axisClass3Bin6 : ℕ → ℚ
  | 1 => 650036629756
  | 2 => 726329612691
  | 5 => 717011936264
  | 7 => 708383603277
  | 10 => 792043806927
  | 14 => 785816355066
  | 35 => 786254738574
  | 70 => 857545814459
  | _ => 0
theorem axisClass3Bin6_bound (N : ℕ) : classPrefix axisClass3Bin6 N ≤ 688183121224*N :=
  classPrefix_all axisClass3Bin6 688183121224 26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin6_bound
def axisClass3Bin7 : ℕ → ℚ
  | 1 => 801280309504
  | 2 => 879910605234
  | 5 => 872149026773
  | 7 => 865597914357
  | 10 => 956112313597
  | 14 => 949236056231
  | 35 => 940156850027
  | 70 => 1026566172196
  | _ => 0
theorem axisClass3Bin7_bound (N : ℕ) : classPrefix axisClass3Bin7 N ≤ 840595457369*N :=
  classPrefix_all axisClass3Bin7 840595457369 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin7_bound
def axisClass3Bin8 : ℕ → ℚ
  | 1 => 962899938336
  | 2 => 1049628519037
  | 5 => 1042872123562
  | 7 => 1032378543724
  | 10 => 1133399252902
  | 14 => 1119010972273
  | 35 => 1113140250807
  | 70 => 1203218614403
  | _ => 0
theorem axisClass3Bin8_bound (N : ℕ) : classPrefix axisClass3Bin8 N ≤ 1006264228687*N :=
  classPrefix_all axisClass3Bin8 1006264228687 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin8_bound
def axisClass3Bin9 : ℕ → ℚ
  | 1 => 1137997723468
  | 2 => 1229938061025
  | 5 => 1224809316888
  | 7 => 1211211885422
  | 10 => 1319763995620
  | 14 => 1307062380078
  | 35 => 1299705097930
  | 70 => 1399912471036
  | _ => 0
theorem axisClass3Bin9_bound (N : ℕ) : classPrefix axisClass3Bin9 N ≤ 1183967892247*N :=
  classPrefix_all axisClass3Bin9 1183967892247 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin9_bound
def axisClass3Bin10 : ℕ → ℚ
  | 1 => 1327188279717
  | 2 => 1428138365380
  | 5 => 1420425249798
  | 7 => 1407658314829
  | 10 => 1524785558289
  | 14 => 1511983185063
  | 35 => 1503817877631
  | 70 => 1611442566146
  | _ => 0
theorem axisClass3Bin10_bound (N : ℕ) : classPrefix axisClass3Bin10 N ≤ 1377663322549*N :=
  classPrefix_all axisClass3Bin10 1377663322549 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin10_bound
def axisClass3Bin11 : ℕ → ℚ
  | 1 => 1532114228455
  | 2 => 1639743265095
  | 5 => 1631827016253
  | 7 => 1618661031310
  | 10 => 1742499318741
  | 14 => 1728975019985
  | 35 => 1721443129373
  | 70 => 1835075206546
  | _ => 0
theorem axisClass3Bin11_bound (N : ℕ) : classPrefix axisClass3Bin11 N ≤ 1585928746775*N :=
  classPrefix_all axisClass3Bin11 1585928746775 25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass3Bin11_bound
def axisClass5Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | 3 => 77309411328
  | 6 => 309237645312
  | 7 => 46767421668
  | 14 => 187069686671
  | 21 => 105226698752
  | 42 => 420906795008
  | _ => 0
theorem axisClass5Bin0_bound (N : ℕ) : classPrefix axisClass5Bin0 N ≤ 93057624747*N :=
  classPrefix_all axisClass5Bin0 93057624747 46 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin0_bound
def axisClass5Bin1 : ℕ → ℚ
  | 1 => 214748364800
  | 2 => 309237645312
  | 3 => 309237645312
  | 6 => 309237645312
  | 7 => 292296385423
  | 14 => 420906795008
  | 21 => 420906795008
  | 42 => 420906795008
  | _ => 0
theorem axisClass5Bin1_bound (N : ℕ) : classPrefix axisClass5Bin1 N ≤ 277741218475*N :=
  classPrefix_all axisClass5Bin1 277741218475 31 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin1_bound
def axisClass5Bin2 : ℕ → ℚ
  | 1 => 344551820857
  | 2 => 381774870756
  | 3 => 362924736512
  | 6 => 420906795008
  | 7 => 420906795008
  | 14 => 420906795008
  | 21 => 420906795008
  | 42 => 420906795008
  | _ => 0
theorem axisClass5Bin2_bound (N : ℕ) : classPrefix axisClass5Bin2 N ≤ 363163345807*N :=
  classPrefix_all axisClass5Bin2 363163345807 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin2_bound
def axisClass5Bin3 : ℕ → ℚ
  | 1 => 424924975523
  | 2 => 470384818258
  | 3 => 489647746581
  | 6 => 563585608582
  | 7 => 473922863849
  | 14 => 530082742701
  | 21 => 501609827024
  | 42 => 589386431566
  | _ => 0
theorem axisClass5Bin3_bound (N : ℕ) : classPrefix axisClass5Bin3 N ≤ 461652513454*N :=
  classPrefix_all axisClass5Bin3 461652513454 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin3_bound
def axisClass5Bin4 : ℕ → ℚ
  | 1 => 554132590097
  | 2 => 644737683191
  | 3 => 664852803039
  | 6 => 774482261686
  | 7 => 605844644228
  | 14 => 686665199400
  | 21 => 710908147698
  | 42 => 843811834534
  | _ => 0
theorem axisClass5Bin4_bound (N : ℕ) : classPrefix axisClass5Bin4 N ≤ 621241025443*N :=
  classPrefix_all axisClass5Bin4 621241025443 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin4_bound
def axisClass5Bin5 : ℕ → ℚ
  | 1 => 737820975951
  | 2 => 837178389872
  | 3 => 850380908179
  | 6 => 929826776581
  | 7 => 799230673723
  | 14 => 920335924071
  | 21 => 936492866966
  | 42 => 1034002062553
  | _ => 0
theorem axisClass5Bin5_bound (N : ℕ) : classPrefix axisClass5Bin5 N ≤ 808460091334*N :=
  classPrefix_all axisClass5Bin5 808460091334 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin5_bound
def axisClass5Bin6 : ℕ → ℚ
  | 1 => 931303433088
  | 2 => 1030441706728
  | 3 => 1032497188220
  | 6 => 1140543081975
  | 7 => 1017861654722
  | 14 => 1120297770264
  | 21 => 1132206823546
  | 42 => 1234865972821
  | _ => 0
theorem axisClass5Bin6_bound (N : ℕ) : classPrefix axisClass5Bin6 N ≤ 998080776012*N :=
  classPrefix_all axisClass5Bin6 998080776012 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin6_bound
def axisClass5Bin7 : ℕ → ℚ
  | 1 => 1139062353160
  | 2 => 1253124726181
  | 3 => 1255894598553
  | 6 => 1376801731579
  | 7 => 1235132631495
  | 14 => 1355569394896
  | 21 => 1353825864039
  | 42 => 1478255287963
  | _ => 0
theorem axisClass5Bin7_bound (N : ℕ) : classPrefix axisClass5Bin7 N ≤ 1216027225965*N :=
  classPrefix_all axisClass5Bin7 1216027225965 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin7_bound
def axisClass5Bin8 : ℕ → ℚ
  | 1 => 1371056445576
  | 2 => 1494290740844
  | 3 => 1501735857929
  | 6 => 1632094924179
  | 7 => 1471107771327
  | 14 => 1591370669136
  | 21 => 1602921961162
  | 42 => 1732634804741
  | _ => 0
theorem axisClass5Bin8_bound (N : ℕ) : classPrefix axisClass5Bin8 N ≤ 1455694348117*N :=
  classPrefix_all axisClass5Bin8 1455694348117 28 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin8_bound
def axisClass5Bin9 : ℕ → ℚ
  | 1 => 1622031937952
  | 2 => 1755011576467
  | 3 => 1763725416318
  | 6 => 1900460153692
  | 7 => 1725022785407
  | 14 => 1864063329564
  | 21 => 1871575341019
  | 42 => 2015873958291
  | _ => 0
theorem axisClass5Bin9_bound (N : ℕ) : classPrefix axisClass5Bin9 N ≤ 1713589643579*N :=
  classPrefix_all axisClass5Bin9 1713589643579 27 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin9_bound
def axisClass5Bin10 : ℕ → ℚ
  | 1 => 1893595846000
  | 2 => 2037445831867
  | 3 => 2045412359709
  | 6 => 2195691203935
  | 7 => 2007742610508
  | 14 => 2156755538861
  | 21 => 2165497743789
  | 42 => 2320477295250
  | _ => 0
theorem axisClass5Bin10_bound (N : ℕ) : classPrefix axisClass5Bin10 N ≤ 1992151345859*N :=
  classPrefix_all axisClass5Bin10 1992151345859 27 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin10_bound
def axisClass5Bin11 : ℕ → ℚ
  | 1 => 2186598874826
  | 2 => 2341020225897
  | 3 => 2349830903404
  | 6 => 2509199018986
  | 7 => 2310568479013
  | 14 => 2469678871558
  | 21 => 2478878106297
  | 42 => 2642508297427
  | _ => 0
theorem axisClass5Bin11_bound (N : ℕ) : classPrefix axisClass5Bin11 N ≤ 2292483334709*N :=
  classPrefix_all axisClass5Bin11 2292483334709 27 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass5Bin11_bound
end LegendreP2.Proofs.H28
