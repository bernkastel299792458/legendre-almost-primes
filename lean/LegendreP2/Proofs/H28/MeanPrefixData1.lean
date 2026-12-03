import LegendreP2.Proofs.H28.MeanPrefix
namespace LegendreP2.Proofs.H28
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def axisClass6Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 5 => 53687091200
  | 7 => 46767421668
  | 35 => 73074096356
  | _ => 0
theorem axisClass6Bin0_bound (N : ℕ) : classPrefix axisClass6Bin0 N ≤ 34359738368*N :=
  classPrefix_all axisClass6Bin0 34359738368 15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin0_bound
def axisClass6Bin1 : ℕ → ℚ
  | 1 => 34359738368
  | 5 => 53687091200
  | 7 => 46767421668
  | 35 => 73074096356
  | _ => 0
theorem axisClass6Bin1_bound (N : ℕ) : classPrefix axisClass6Bin1 N ≤ 34359738368*N :=
  classPrefix_all axisClass6Bin1 34359738368 15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin1_bound
def axisClass6Bin2 : ℕ → ℚ
  | 1 => 68958086031
  | 5 => 73074096356
  | 7 => 73074096356
  | 35 => 73074096356
  | _ => 0
theorem axisClass6Bin2_bound (N : ℕ) : classPrefix axisClass6Bin2 N ≤ 68958086031*N :=
  classPrefix_all axisClass6Bin2 68958086031 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin2_bound
def axisClass6Bin3 : ℕ → ℚ
  | 1 => 87960930223
  | 5 => 97844723712
  | 7 => 96081069626
  | 35 => 102324033258
  | _ => 0
theorem axisClass6Bin3_bound (N : ℕ) : classPrefix axisClass6Bin3 N ≤ 87960930223*N :=
  classPrefix_all axisClass6Bin3 87960930223 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin3_bound
def axisClass6Bin4 : ℕ → ℚ
  | 1 => 115389202887
  | 5 => 134458725987
  | 7 => 129788621323
  | 35 => 146495110163
  | _ => 0
theorem axisClass6Bin4_bound (N : ℕ) : classPrefix axisClass6Bin4 N ≤ 115389202887*N :=
  classPrefix_all axisClass6Bin4 115389202887 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin4_bound
def axisClass6Bin5 : ℕ → ℚ
  | 1 => 144493968967
  | 5 => 161428259823
  | 7 => 158741571483
  | 35 => 179514246971
  | _ => 0
theorem axisClass6Bin5_bound (N : ℕ) : classPrefix axisClass6Bin5 N ≤ 144493968967*N :=
  classPrefix_all axisClass6Bin5 144493968967 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin5_bound
def axisClass6Bin6 : ℕ → ℚ
  | 1 => 181582403173
  | 5 => 198010951732
  | 7 => 196454088767
  | 35 => 214386453615
  | _ => 0
theorem axisClass6Bin6_bound (N : ℕ) : classPrefix axisClass6Bin6 N ≤ 181582403173*N :=
  classPrefix_all axisClass6Bin6 181582403173 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin6_bound
def axisClass6Bin7 : ℕ → ℚ
  | 1 => 219977651309
  | 5 => 239028078400
  | 7 => 237309014058
  | 35 => 256641543049
  | _ => 0
theorem axisClass6Bin7_bound (N : ℕ) : classPrefix axisClass6Bin7 N ≤ 219977651309*N :=
  classPrefix_all axisClass6Bin7 219977651309 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin7_bound
def axisClass6Bin8 : ℕ → ℚ
  | 1 => 262407129760
  | 5 => 283349813226
  | 7 => 279752743069
  | 35 => 300804653601
  | _ => 0
theorem axisClass6Bin8_bound (N : ℕ) : classPrefix axisClass6Bin8 N ≤ 262407129760*N :=
  classPrefix_all axisClass6Bin8 262407129760 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin8_bound
def axisClass6Bin9 : ℕ → ℚ
  | 1 => 307484515257
  | 5 => 329940998905
  | 7 => 326765595020
  | 35 => 349978117759
  | _ => 0
theorem axisClass6Bin9_bound (N : ℕ) : classPrefix axisClass6Bin9 N ≤ 307484515257*N :=
  classPrefix_all axisClass6Bin9 307484515257 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin9_bound
def axisClass6Bin10 : ℕ → ℚ
  | 1 => 357034591345
  | 5 => 381196389573
  | 7 => 377995796266
  | 35 => 402860641537
  | _ => 0
theorem axisClass6Bin10_bound (N : ℕ) : classPrefix axisClass6Bin10 N ≤ 357034591345*N :=
  classPrefix_all axisClass6Bin10 357034591345 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin10_bound
def axisClass6Bin11 : ℕ → ℚ
  | 1 => 409935816274
  | 5 => 435624829686
  | 7 => 432243754997
  | 35 => 458768801637
  | _ => 0
theorem axisClass6Bin11_bound (N : ℕ) : classPrefix axisClass6Bin11 N ≤ 409935816274*N :=
  classPrefix_all axisClass6Bin11 409935816274 10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass6Bin11_bound
def axisClass7Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | 3 => 77309411328
  | 5 => 53687091200
  | 6 => 309237645312
  | 10 => 214748364800
  | 15 => 120795955200
  | 30 => 483183820800
  | _ => 0
theorem axisClass7Bin0_bound (N : ℕ) : classPrefix axisClass7Bin0 N ≤ 102005473280*N :=
  classPrefix_all axisClass7Bin0 102005473280 46 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin0_bound
def axisClass7Bin1 : ℕ → ℚ
  | 1 => 214748364800
  | 2 => 309237645312
  | 3 => 309237645312
  | 5 => 335544320000
  | 6 => 309237645312
  | 10 => 483183820800
  | 15 => 483183820800
  | 30 => 483183820800
  | _ => 0
theorem axisClass7Bin1_bound (N : ℕ) : classPrefix axisClass7Bin1 N ≤ 277741218475*N :=
  classPrefix_all axisClass7Bin1 277741218475 37 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin1_bound
def axisClass7Bin2 : ℕ → ℚ
  | 1 => 362924736512
  | 2 => 420906795008
  | 3 => 391378894848
  | 5 => 483183820800
  | 6 => 483183820800
  | 10 => 483183820800
  | 15 => 483183820800
  | 30 => 483183820800
  | _ => 0
theorem axisClass7Bin2_bound (N : ℕ) : classPrefix axisClass7Bin2 N ≤ 391915765760*N :=
  classPrefix_all axisClass7Bin2 391915765760 33 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin2_bound
def axisClass7Bin3 : ℕ → ℚ
  | 1 => 498333124891
  | 2 => 582292577249
  | 3 => 556649236399
  | 5 => 544044103908
  | 6 => 635311562425
  | 10 => 608513352591
  | 15 => 575827607552
  | 30 => 676591566848
  | _ => 0
theorem axisClass7Bin3_bound (N : ℕ) : classPrefix axisClass7Bin3 N ≤ 545758312847*N :=
  classPrefix_all axisClass7Bin3 545758312847 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin3_bound
def axisClass7Bin4 : ℕ → ℚ
  | 1 => 649940316077
  | 2 => 721304616767
  | 3 => 742571723694
  | 5 => 695484923221
  | 6 => 858194149154
  | 10 => 788263621760
  | 15 => 816093536899
  | 30 => 968661544745
  | _ => 0
theorem axisClass7Bin4_bound (N : ℕ) : classPrefix axisClass7Bin4 N ≤ 704605552180*N :=
  classPrefix_all axisClass7Bin4 704605552180 31 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin4_bound
def axisClass7Bin5 : ℕ → ℚ
  | 1 => 827990996459
  | 2 => 942032659781
  | 3 => 951508733851
  | 5 => 917484191774
  | 6 => 1049638146132
  | 10 => 1056508076102
  | 15 => 1075055587078
  | 30 => 1186992163644
  | _ => 0
theorem axisClass7Bin5_bound (N : ℕ) : classPrefix axisClass7Bin5 N ≤ 907177463364*N :=
  classPrefix_all axisClass7Bin5 907177463364 30 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin5_bound
def axisClass7Bin6 : ℕ → ℚ
  | 1 => 1049587895608
  | 2 => 1162955772513
  | 3 => 1171001466642
  | 5 => 1168463634247
  | 6 => 1299002546129
  | 10 => 1286056113824
  | 15 => 1299727220908
  | 30 => 1417575734105
  | _ => 0
theorem axisClass7Bin6_bound (N : ℕ) : classPrefix axisClass7Bin6 N ≤ 1127848378255*N :=
  classPrefix_all axisClass7Bin6 1127848378255 30 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin6_bound
def axisClass7Bin7 : ℕ → ℚ
  | 1 => 1293269460742
  | 2 => 1430501742527
  | 3 => 1430886348222
  | 5 => 1417881847379
  | 6 => 1569145317442
  | 10 => 1556138335978
  | 15 => 1554136833718
  | 30 => 1696976733630
  | _ => 0
theorem axisClass7Bin7_bound (N : ℕ) : classPrefix axisClass7Bin7 N ≤ 1384885850497*N :=
  classPrefix_all axisClass7Bin7 1384885850497 30 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin7_bound
def axisClass7Bin8 : ℕ → ℚ
  | 1 => 1559347121826
  | 2 => 1693747580075
  | 3 => 1706584939625
  | 5 => 1688771676268
  | 6 => 1849793648043
  | 10 => 1826828574263
  | 15 => 1840088986028
  | 30 => 1988994036054
  | _ => 0
theorem axisClass7Bin8_bound (N : ℕ) : classPrefix axisClass7Bin8 N ≤ 1653226547176*N :=
  classPrefix_all axisClass7Bin8 1653226547176 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin8_bound
def axisClass7Bin9 : ℕ → ℚ
  | 1 => 1840987924247
  | 2 => 1994364266867
  | 3 => 2002207402432
  | 5 => 1980255748554
  | 6 => 2160654138496
  | 10 => 2139868618122
  | 15 => 2148492100659
  | 30 => 2314141023548
  | _ => 0
theorem axisClass7Bin9_bound (N : ℕ) : classPrefix axisClass7Bin9 N ≤ 1945853197849*N :=
  classPrefix_all axisClass7Bin9 1945853197849 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin9_bound
def axisClass7Bin10 : ℕ → ℚ
  | 1 => 2152447692382
  | 2 => 2316559714241
  | 3 => 2326945377573
  | 5 => 2304806568185
  | 6 => 2499400775308
  | 10 => 2475867327775
  | 15 => 2485903022206
  | 30 => 2663813221588
  | _ => 0
theorem axisClass7Bin10_bound (N : ℕ) : classPrefix axisClass7Bin10 N ≤ 2265317594732*N :=
  classPrefix_all axisClass7Bin10 2265317594732 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin10_bound
def axisClass7Bin11 : ℕ → ℚ
  | 1 => 2488111479685
  | 2 => 2665790489392
  | 3 => 2675745786451
  | 5 => 2652438304990
  | 6 => 2858101563648
  | 10 => 2835090541329
  | 15 => 2845650887331
  | 30 => 3033491667964
  | _ => 0
theorem axisClass7Bin11_bound (N : ℕ) : classPrefix axisClass7Bin11 N ≤ 2609882585176*N :=
  classPrefix_all axisClass7Bin11 2609882585176 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass7Bin11_bound
def axisClass10Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 3 => 77309411328
  | 7 => 46767421668
  | 21 => 105226698752
  | _ => 0
theorem axisClass10Bin0_bound (N : ℕ) : classPrefix axisClass10Bin0 N ≤ 37223049899*N :=
  classPrefix_all axisClass10Bin0 37223049899 20 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin0_bound
def axisClass10Bin1 : ℕ → ℚ
  | 1 => 77309411328
  | 3 => 77309411328
  | 7 => 105226698752
  | 21 => 105226698752
  | _ => 0
theorem axisClass10Bin1_bound (N : ℕ) : classPrefix axisClass10Bin1 N ≤ 77309411328*N :=
  classPrefix_all axisClass10Bin1 77309411328 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin1_bound
def axisClass10Bin2 : ℕ → ℚ
  | 1 => 95443717689
  | 3 => 105226698752
  | 7 => 105226698752
  | 21 => 105226698752
  | _ => 0
theorem axisClass10Bin2_bound (N : ℕ) : classPrefix axisClass10Bin2 N ≤ 95443717689*N :=
  classPrefix_all axisClass10Bin2 95443717689 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin2_bound
def axisClass10Bin3 : ℕ → ℚ
  | 1 => 117596204565
  | 3 => 140896402146
  | 7 => 132520685676
  | 21 => 147346607892
  | _ => 0
theorem axisClass10Bin3_bound (N : ℕ) : classPrefix axisClass10Bin3 N ≤ 117596204565*N :=
  classPrefix_all axisClass10Bin3 117596204565 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin3_bound
def axisClass10Bin4 : ℕ → ℚ
  | 1 => 161184420798
  | 3 => 193620565422
  | 7 => 171666299850
  | 21 => 210952958634
  | _ => 0
theorem axisClass10Bin4_bound (N : ℕ) : classPrefix axisClass10Bin4 N ≤ 161184420798*N :=
  classPrefix_all axisClass10Bin4 161184420798 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin4_bound
def axisClass10Bin5 : ℕ → ℚ
  | 1 => 209294597468
  | 3 => 232456694146
  | 7 => 230083981018
  | 21 => 258500515639
  | _ => 0
theorem axisClass10Bin5_bound (N : ℕ) : classPrefix axisClass10Bin5 N ≤ 209294597468*N :=
  classPrefix_all axisClass10Bin5 209294597468 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin5_bound
def axisClass10Bin6 : ℕ → ℚ
  | 1 => 257610426682
  | 3 => 285135770494
  | 7 => 280074442566
  | 21 => 308716493206
  | _ => 0
theorem axisClass10Bin6_bound (N : ℕ) : classPrefix axisClass10Bin6 N ≤ 257610426682*N :=
  classPrefix_all axisClass10Bin6 257610426682 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin6_bound
def axisClass10Bin7 : ℕ → ℚ
  | 1 => 313281181546
  | 3 => 344200432895
  | 7 => 338892348724
  | 21 => 369563821991
  | _ => 0
theorem axisClass10Bin7_bound (N : ℕ) : classPrefix axisClass10Bin7 N ≤ 313281181546*N :=
  classPrefix_all axisClass10Bin7 313281181546 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin7_bound
def axisClass10Bin8 : ℕ → ℚ
  | 1 => 373572685211
  | 3 => 408023731045
  | 7 => 397842667284
  | 21 => 433158701186
  | _ => 0
theorem axisClass10Bin8_bound (N : ℕ) : classPrefix axisClass10Bin8 N ≤ 373572685211*N :=
  classPrefix_all axisClass10Bin8 373572685211 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin8_bound
def axisClass10Bin9 : ℕ → ℚ
  | 1 => 438752894117
  | 3 => 475115038423
  | 7 => 466015832391
  | 21 => 503968489573
  | _ => 0
theorem axisClass10Bin9_bound (N : ℕ) : classPrefix axisClass10Bin9 N ≤ 438752894117*N :=
  classPrefix_all axisClass10Bin9 438752894117 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin9_bound
def axisClass10Bin10 : ℕ → ℚ
  | 1 => 509361457967
  | 3 => 548922800984
  | 7 => 539188884716
  | 21 => 580119323813
  | _ => 0
theorem axisClass10Bin10_bound (N : ℕ) : classPrefix axisClass10Bin10 N ≤ 509361457967*N :=
  classPrefix_all axisClass10Bin10 509361457967 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin10_bound
def axisClass10Bin11 : ℕ → ℚ
  | 1 => 585255056475
  | 3 => 627299754747
  | 7 => 617419717890
  | 21 => 660627074357
  | _ => 0
theorem axisClass10Bin11_bound (N : ℕ) : classPrefix axisClass10Bin11 N ≤ 585255056475*N :=
  classPrefix_all axisClass10Bin11 585255056475 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass10Bin11_bound
def axisClass14Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 3 => 77309411328
  | 5 => 53687091200
  | 15 => 120795955200
  | _ => 0
theorem axisClass14Bin0_bound (N : ℕ) : classPrefix axisClass14Bin0 N ≤ 37223049899*N :=
  classPrefix_all axisClass14Bin0 37223049899 23 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin0_bound
def axisClass14Bin1 : ℕ → ℚ
  | 1 => 77309411328
  | 3 => 77309411328
  | 5 => 120795955200
  | 15 => 120795955200
  | _ => 0
theorem axisClass14Bin1_bound (N : ℕ) : classPrefix axisClass14Bin1 N ≤ 77309411328*N :=
  classPrefix_all axisClass14Bin1 77309411328 13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin1_bound
def axisClass14Bin2 : ℕ → ℚ
  | 1 => 105226698752
  | 3 => 120795955200
  | 5 => 120795955200
  | 15 => 120795955200
  | _ => 0
theorem axisClass14Bin2_bound (N : ℕ) : classPrefix axisClass14Bin2 N ≤ 105226698752*N :=
  classPrefix_all axisClass14Bin2 105226698752 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin2_bound
def axisClass14Bin3 : ℕ → ℚ
  | 1 => 145573144313
  | 3 => 158827890607
  | 5 => 152128338148
  | 15 => 169147891712
  | _ => 0
theorem axisClass14Bin3_bound (N : ℕ) : classPrefix axisClass14Bin3 N ≤ 145573144313*N :=
  classPrefix_all axisClass14Bin3 145573144313 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin3_bound
def axisClass14Bin4 : ℕ → ℚ
  | 1 => 180326154192
  | 3 => 214548537289
  | 5 => 197065905440
  | 15 => 242165386187
  | _ => 0
theorem axisClass14Bin4_bound (N : ℕ) : classPrefix axisClass14Bin4 N ≤ 180326154192*N :=
  classPrefix_all axisClass14Bin4 180326154192 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin4_bound
def axisClass14Bin5 : ℕ → ℚ
  | 1 => 235508164946
  | 3 => 262409536533
  | 5 => 264127019026
  | 15 => 296748040911
  | _ => 0
theorem axisClass14Bin5_bound (N : ℕ) : classPrefix axisClass14Bin5 N ≤ 235508164946*N :=
  classPrefix_all axisClass14Bin5 235508164946 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin5_bound
def axisClass14Bin6 : ℕ → ℚ
  | 1 => 290738943129
  | 3 => 324750636533
  | 5 => 321514028456
  | 15 => 354393933527
  | _ => 0
theorem axisClass14Bin6_bound (N : ℕ) : classPrefix axisClass14Bin6 N ≤ 290738943129*N :=
  classPrefix_all axisClass14Bin6 290738943129 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin6_bound
def axisClass14Bin7 : ℕ → ℚ
  | 1 => 357625435632
  | 3 => 392286329361
  | 5 => 389034583995
  | 15 => 424244183408
  | _ => 0
theorem axisClass14Bin7_bound (N : ℕ) : classPrefix axisClass14Bin7 N ≤ 357625435632*N :=
  classPrefix_all axisClass14Bin7 357625435632 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin7_bound
def axisClass14Bin8 : ℕ → ℚ
  | 1 => 423436895019
  | 3 => 462448412011
  | 5 => 456707143566
  | 15 => 497248509014
  | _ => 0
theorem axisClass14Bin8_bound (N : ℕ) : classPrefix axisClass14Bin8 N ≤ 423436895019*N :=
  classPrefix_all axisClass14Bin8 423436895019 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin8_bound
def axisClass14Bin9 : ℕ → ℚ
  | 1 => 498591066717
  | 3 => 540163534624
  | 5 => 534967154531
  | 15 => 578535255887
  | _ => 0
theorem axisClass14Bin9_bound (N : ℕ) : classPrefix axisClass14Bin9 N ≤ 498591066717*N :=
  classPrefix_all axisClass14Bin9 498591066717 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin9_bound
def axisClass14Bin10 : ℕ → ℚ
  | 1 => 579139928561
  | 3 => 624850193827
  | 5 => 618966831944
  | 15 => 665953305397
  | _ => 0
theorem axisClass14Bin10_bound (N : ℕ) : classPrefix axisClass14Bin10 N ≤ 579139928561*N :=
  classPrefix_all axisClass14Bin10 579139928561 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin10_bound
def axisClass14Bin11 : ℕ → ℚ
  | 1 => 666447622348
  | 3 => 714525390912
  | 5 => 708772635333
  | 15 => 758372916991
  | _ => 0
theorem axisClass14Bin11_bound (N : ℕ) : classPrefix axisClass14Bin11 N ≤ 666447622348*N :=
  classPrefix_all axisClass14Bin11 666447622348 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass14Bin11_bound
end LegendreP2.Proofs.H28
