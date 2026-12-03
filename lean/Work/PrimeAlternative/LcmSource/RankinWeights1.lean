import LegendreP2.Proofs.H28.MeanPrefix
namespace LegendreP2.Proofs.H28
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def rankWeight1Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 343597383680
  | 3 => 180388626433
  | 5 => 118111600641
  | 6 => 1803886264321
  | 7 => 100215903574
  | 10 => 1181116006401
  | 14 => 1002159035734
  | 15 => 620085903361
  | 21 => 526133493761
  | 30 => 6200859033604
  | 35 => 344492168534
  | 42 => 5261334937603
  | 70 => 3444921685336
  | 105 => 1808583884802
  | 210 => 18085838848017
  | _ => 0
theorem rankWeight1Bin0_bound (n : ℕ) : classPrefix rankWeight1Bin0 n ≤ 470503441165*n :=
  classPrefix_all rankWeight1Bin0 470503441165 387 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin0_bound
def rankWeight1Bin1 : ℕ → ℚ
  | 1 => 214748364800
  | 2 => 773094113280
  | 3 => 721554505729
  | 5 => 738197504001
  | 6 => 1803886264321
  | 7 => 626349397334
  | 10 => 2657511014401
  | 14 => 2254857830401
  | 15 => 2480343613442
  | 21 => 2104533975042
  | 30 => 6200859033604
  | 35 => 2153076053335
  | 42 => 5261334937603
  | 70 => 7751073792005
  | 105 => 7234335539207
  | 210 => 18085838848017
  | _ => 0
theorem rankWeight1Bin1_bound (n : ℕ) : classPrefix rankWeight1Bin1 n ≤ 846669289154*n :=
  classPrefix_all rankWeight1Bin1 846669289154 416 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin1_bound
def rankWeight1Bin2 : ℕ → ℚ
  | 1 => 401102223588
  | 2 => 1262243166436
  | 3 => 1053519686315
  | 5 => 1184396884196
  | 6 => 3620299516588
  | 7 => 1058530481494
  | 10 => 3280877795557
  | 14 => 3069112046935
  | 15 => 2910958824109
  | 21 => 2663550812162
  | 30 => 8440058129072
  | 35 => 3100429516802
  | 42 => 8220835840005
  | 70 => 7751073792005
  | 105 => 7234335539207
  | 210 => 18085838848017
  | _ => 0
theorem rankWeight1Bin2_bound (n : ℕ) : classPrefix rankWeight1Bin2 n ≤ 1253593579521*n :=
  classPrefix_all rankWeight1Bin2 1253593579521 345 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin2_bound
def rankWeight1Bin3 : ℕ → ℚ
  | 1 => 589386431566
  | 2 => 1701021797581
  | 3 => 1641586608484
  | 5 => 1460679603360
  | 6 => 4617948836661
  | 7 => 1453471614264
  | 10 => 4042369531906
  | 14 => 4245883375769
  | 15 => 3927382967367
  | 21 => 3788307303267
  | 30 => 11301065588743
  | 35 => 3490949666743
  | 42 => 10809120332920
  | 70 => 9761568364475
  | 105 => 8621418901967
  | 210 => 25325198231348
  | _ => 0
theorem rankWeight1Bin3_bound (n : ℕ) : classPrefix rankWeight1Bin3 n ≤ 1668437212942*n :=
  classPrefix_all rankWeight1Bin3 1668437212942 353 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin3_bound
def rankWeight1Bin4 : ℕ → ℚ
  | 1 => 780437391792
  | 2 => 2218308464517
  | 3 => 2125420422752
  | 5 => 1904830778456
  | 6 => 6057933151538
  | 7 => 1895659255223
  | 10 => 5540714464919
  | 14 => 5259512830590
  | 15 => 5332673524373
  | 21 => 5053613119587
  | 30 => 15529982851506
  | 35 => 4462694923999
  | 42 => 14601219898796
  | 70 => 12645062265734
  | 105 => 12218733788570
  | 210 => 36257539765135
  | _ => 0
theorem rankWeight1Bin4_bound (n : ℕ) : classPrefix rankWeight1Bin4 n ≤ 2181155034843*n :=
  classPrefix_all rankWeight1Bin4 2181155034843 381 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin4_bound
def rankWeight1Bin5 : ℕ → ℚ
  | 1 => 1020798024654
  | 2 => 2909051930028
  | 3 => 2720190137276
  | 5 => 2536259604831
  | 6 => 7585933370718
  | 7 => 2414973739672
  | 10 => 7194501787964
  | 14 => 6868988144233
  | 15 => 6820763534351
  | 21 => 6475545549823
  | 30 => 18644964009567
  | 35 => 5887190230549
  | 42 => 17858426791835
  | 70 => 16948150387475
  | 105 => 16095971150987
  | 210 => 44429776125323
  | _ => 0
theorem rankWeight1Bin5_bound (n : ℕ) : classPrefix rankWeight1Bin5 n ≤ 2807537088203*n :=
  classPrefix_all rankWeight1Bin5 2807537088203 369 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin5_bound
def rankWeight1Bin6 : ℕ → ℚ
  | 1 => 1308917596876
  | 2 => 3656900155891
  | 3 => 3412692306218
  | 5 => 3201355551239
  | 6 => 9533076166567
  | 7 => 3061298028856
  | 10 => 8855358417192
  | 14 => 8479885841243
  | 15 => 8281487863848
  | 21 => 7969315536870
  | 30 => 22870264925014
  | 35 => 7497641653085
  | 42 => 22101084986233
  | 70 => 20630483492592
  | 105 => 19459804779711
  | 210 => 53060647269666
  | _ => 0
theorem rankWeight1Bin6_bound (n : ℕ) : classPrefix rankWeight1Bin6 n ≤ 3518823629466*n :=
  classPrefix_all rankWeight1Bin6 3518823629466 356 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin6_bound
def rankWeight1Bin7 : ℕ → ℚ
  | 1 => 1625779081538
  | 2 => 4493521396014
  | 3 => 4206721624896
  | 5 => 3915526838987
  | 6 => 11548826693695
  | 7 => 3772035927163
  | 10 => 10769040615619
  | 14 => 10430741872592
  | 15 => 10073321259226
  | 21 => 9737976536511
  | 30 => 27607743055104
  | 35 => 9098075187353
  | 42 => 26697264081491
  | 70 => 24963052472987
  | 105 => 23268882038183
  | 210 => 63518781904678
  | _ => 0
theorem rankWeight1Bin7_bound (n : ℕ) : classPrefix rankWeight1Bin7 n ≤ 4298395939189*n :=
  classPrefix_all rankWeight1Bin7 4298395939189 352 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin7_bound
def rankWeight1Bin8 : ℕ → ℚ
  | 1 => 1972968216502
  | 2 => 5391767190423
  | 3 => 5055224676261
  | 5 => 4713006531668
  | 6 => 13776374312354
  | 7 => 4548095771992
  | 10 => 12841561054126
  | 14 => 12350242771382
  | 15 => 12045173027144
  | 21 => 11614258616897
  | 30 => 32726903427548
  | 35 => 10836284922722
  | 42 => 31472183595183
  | 70 => 29305375045484
  | 105 => 27550221207494
  | 210 => 74449151766243
  | _ => 0
theorem rankWeight1Bin8_bound (n : ℕ) : classPrefix rankWeight1Bin8 n ≤ 5151556821202*n :=
  classPrefix_all rankWeight1Bin8 5151556821202 345 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin8_bound
def rankWeight1Bin9 : ℕ → ℚ
  | 1 => 2347602907634
  | 2 => 6366482230892
  | 3 => 5974488048208
  | 5 => 5575734786712
  | 6 => 16142937050948
  | 7 => 5369548112387
  | 10 => 15082130735268
  | 14 => 14542239445904
  | 15 => 14146547610055
  | 21 => 13626133711004
  | 30 => 38108185373523
  | 35 => 12706641053224
  | 42 => 36761129439697
  | 70 => 34327059082382
  | 105 => 32167701173785
  | 210 => 86619584145377
  | _ => 0
theorem rankWeight1Bin9_bound (n : ℕ) : classPrefix rankWeight1Bin9 n ≤ 6067874170733*n :=
  classPrefix_all rankWeight1Bin9 6067874170733 342 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin9_bound
def rankWeight1Bin10 : ℕ → ℚ
  | 1 => 2755879241378
  | 2 => 7433573135923
  | 3 => 6967738468512
  | 5 => 6509235720625
  | 6 => 18744316045606
  | 7 => 6277972436115
  | 10 => 17509300117610
  | 14 => 16891581249674
  | 15 => 16405911635174
  | 21 => 15836156041825
  | 30 => 44028182995597
  | 35 => 14789175479194
  | 42 => 42524527079914
  | 70 => 39717038383067
  | 105 => 37219492471391
  | 210 => 99708008780333
  | _ => 0
theorem rankWeight1Bin10_bound (n : ℕ) : classPrefix rankWeight1Bin10 n ≤ 7068457102008*n :=
  classPrefix_all rankWeight1Bin10 7068457102008 339 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin10_bound
def rankWeight1Bin11 : ℕ → ℚ
  | 1 => 3199796872287
  | 2 => 8586170037241
  | 3 => 8043599699388
  | 5 => 7516433632217
  | 6 => 21521630354371
  | 7 => 7256991815749
  | 10 => 20118142566304
  | 14 => 19438055651819
  | 15 => 18847602037724
  | 21 => 18209936602242
  | 30 => 50314667828654
  | 35 => 17019812457025
  | 42 => 48627422437090
  | 70 => 45479577433846
  | 105 => 42605717452011
  | 210 => 113545278405130
  | _ => 0
theorem rankWeight1Bin11_bound (n : ℕ) : classPrefix rankWeight1Bin11 n ≤ 8144605099251*n :=
  classPrefix_all rankWeight1Bin11 8144605099251 336 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin11_bound
def rankWeight1Bin12 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 85899345920
  | 3 => 80172722859
  | 5 => 75591424410
  | 6 => 200431807147
  | 7 => 73628010789
  | 10 => 188978561025
  | 14 => 184070026972
  | 15 => 176379990290
  | 21 => 171798691841
  | 30 => 440949975723
  | 35 => 161981623735
  | 42 => 429496729601
  | 70 => 404954059338
  | 105 => 377957122049
  | 210 => 944892805121
  | _ => 0
theorem rankWeight1Bin12_bound (n : ℕ) : classPrefix rankWeight1Bin12 n ≤ 79409173118*n :=
  classPrefix_all rankWeight1Bin12 79409173118 301 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight1Bin12_bound
end LegendreP2.Proofs.H28
