import LegendreP2.Proofs.H28.MeanPrefix
namespace LegendreP2.Proofs.H28
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def rankWeight4Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 390449830235
  | 3 => 213361272220
  | 5 => 143276904143
  | 6 => 2424549093614
  | 7 => 122286900121
  | 10 => 1628139373468
  | 14 => 1389617664739
  | 15 => 889696604210
  | 21 => 759356439391
  | 30 => 10110143574253
  | 35 => 509924967379
  | 42 => 8629011946256
  | 70 => 5794576047494
  | 105 => 3166445524446
  | 210 => 35982174957973
  | _ => 0
theorem rankWeight4Bin0_bound (n : ℕ) : classPrefix rankWeight4Bin0 n ≤ 703379376645*n :=
  classPrefix_all rankWeight4Bin0 703379376645 425 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin0_bound
def rankWeight4Bin1 : ℕ → ℚ
  | 1 => 214748364800
  | 2 => 878512118029
  | 3 => 853445088880
  | 5 => 895480650891
  | 6 => 2424549093614
  | 7 => 764293125753
  | 10 => 3663313590303
  | 14 => 3126639745662
  | 15 => 3558786416839
  | 21 => 3037425757562
  | 30 => 10110143574253
  | 35 => 3187031046114
  | 42 => 8629011946256
  | 70 => 13037796106861
  | 105 => 12665782097781
  | 210 => 35982174957973
  | _ => 0
theorem rankWeight4Bin1_bound (n : ℕ) : classPrefix rankWeight4Bin1 n ≤ 1154691772668*n :=
  classPrefix_all rankWeight4Bin1 1154691772668 511 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin1_bound
def rankWeight4Bin2 : ℕ → ℚ
  | 1 => 401102223588
  | 2 => 1434360834683
  | 3 => 1246089096784
  | 5 => 1436748955429
  | 6 => 4865935333710
  | 7 => 1291655382522
  | 10 => 4522609370744
  | 14 => 4255704098262
  | 15 => 4176631280874
  | 21 => 3844241974414
  | 30 => 13761028753844
  | 35 => 4589324706405
  | 42 => 13482831166025
  | 70 => 13037796106861
  | 105 => 12665782097781
  | 210 => 35982174957973
  | _ => 0
theorem rankWeight4Bin2_bound (n : ℕ) : classPrefix rankWeight4Bin2 n ≤ 1693995350521*n :=
  classPrefix_all rankWeight4Bin2 1693995350521 404 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin2_bound
def rankWeight4Bin3 : ℕ → ℚ
  | 1 => 589386431566
  | 2 => 1932970690807
  | 3 => 1941646844221
  | 5 => 1771897513702
  | 6 => 6206845679650
  | 7 => 1773576166893
  | 10 => 5572307005694
  | 14 => 5887443340836
  | 15 => 5634992297941
  | 21 => 5467577295955
  | 30 => 18425736664075
  | 35 => 5167381315257
  | 42 => 17727825654030
  | 70 => 16419575072356
  | 105 => 15094269901390
  | 210 => 50385039989762
  | _ => 0
theorem rankWeight4Bin3_bound (n : ℕ) : classPrefix rankWeight4Bin3 n ≤ 2262362886581*n :=
  classPrefix_all rankWeight4Bin3 2262362886581 403 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin3_bound
def rankWeight4Bin4 : ℕ → ℚ
  | 1 => 780437391792
  | 2 => 2520793825910
  | 3 => 2513919055596
  | 5 => 2310681214830
  | 6 => 8142285144159
  | 7 => 2313148769208
  | 10 => 7637738654452
  | 14 => 7292966162757
  | 15 => 7651297183635
  | 21 => 7293764244353
  | 30 => 25320742736374
  | 35 => 6605780251046
  | 42 => 23947173565424
  | 70 => 21269794096044
  | 105 => 21392402776743
  | 210 => 72135174394625
  | _ => 0
theorem rankWeight4Bin4_bound (n : ℕ) : classPrefix rankWeight4Bin4 n ≤ 3011087574774*n :=
  classPrefix_all rankWeight4Bin4 3011087574774 410 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin4_bound
def rankWeight4Bin5 : ℕ → ℚ
  | 1 => 1020798024654
  | 2 => 3305726079922
  | 3 => 3217404776833
  | 5 => 3076644650589
  | 6 => 10196024129666
  | 7 => 2946834204618
  | 10 => 9917443815842
  | 14 => 9524703089782
  | 15 => 9786402370612
  | 21 => 9346006802720
  | 30 => 30399540136608
  | 35 => 8714349876345
  | 42 => 29289254524876
  | 70 => 28507860339069
  | 105 => 28180620341108
  | 210 => 88394018730310
  | _ => 0
theorem rankWeight4Bin5_bound (n : ℕ) : classPrefix rankWeight4Bin5 n ≤ 3799667347103*n :=
  classPrefix_all rankWeight4Bin5 3799667347103 424 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin5_bound
def rankWeight4Bin6 : ℕ → ℚ
  | 1 => 1308917596876
  | 2 => 4155549817525
  | 3 => 4036487147507
  | 5 => 3883448450069
  | 6 => 12813120004382
  | 7 => 3735501381968
  | 10 => 12206893841985
  | 14 => 11758412327570
  | 15 => 11882243396182
  | 21 => 11501930863979
  | 30 => 37288649962858
  | 35 => 11098175879115
  | 42 => 36247554780897
  | 70 => 34701777402738
  | 105 => 34069977217590
  | 210 => 105565327076317
  | _ => 0
theorem rankWeight4Bin6_bound (n : ℕ) : classPrefix rankWeight4Bin6 n ≤ 4723626604475*n :=
  classPrefix_all rankWeight4Bin6 4723626604475 418 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin6_bound
def rankWeight4Bin7 : ℕ → ℚ
  | 1 => 1625779081538
  | 2 => 5106251530322
  | 3 => 4975654482854
  | 5 => 4749783768373
  | 6 => 15522429460396
  | 7 => 4602768265596
  | 10 => 14844857698777
  | 14 => 14463515914786
  | 15 => 14453158294486
  | 21 => 14054598837229
  | 30 => 45012835243564
  | 35 => 13467173180930
  | 42 => 43785657713036
  | 70 => 41989432313669
  | 105 => 40738860944083
  | 210 => 126372016405649
  | _ => 0
theorem rankWeight4Bin7_bound (n : ℕ) : classPrefix rankWeight4Bin7 n ≤ 5754114054589*n :=
  classPrefix_all rankWeight4Bin7 5754114054589 416 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin7_bound
def rankWeight4Bin8 : ℕ → ℚ
  | 1 => 1972968216502
  | 2 => 6126980833263
  | 3 => 5979252625942
  | 5 => 5717177494854
  | 6 => 18516408995926
  | 7 => 5549743240108
  | 10 => 17701776163995
  | 14 => 17125141725989
  | 15 => 17282362784403
  | 21 => 16762593855130
  | 30 => 53359331441034
  | 35 => 16040109878962
  | 42 => 51616909289813
  | 70 => 49293493383096
  | 105 => 48234574781422
  | 210 => 148118228125175
  | _ => 0
theorem rankWeight4Bin8_bound (n : ℕ) : classPrefix rankWeight4Bin8 n ≤ 6856521406652*n :=
  classPrefix_all rankWeight4Bin8 6856521406652 415 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin8_bound
def rankWeight4Bin9 : ℕ → ℚ
  | 1 => 2347602907634
  | 2 => 7234606619008
  | 3 => 7066545136690
  | 5 => 6763721888708
  | 6 => 21697234559227
  | 7 => 6552107702451
  | 10 => 20790346378181
  | 14 => 20164616690893
  | 15 => 20297406055757
  | 21 => 19666287168855
  | 30 => 62133201769728
  | 35 => 18808652609242
  | 42 => 60291205341417
  | 70 => 57740283381881
  | 105 => 56318799625149
  | 210 => 172331571551500
  | _ => 0
theorem rankWeight4Bin9_bound (n : ℕ) : classPrefix rankWeight4Bin9 n ≤ 8047939946332*n :=
  classPrefix_all rankWeight4Bin9 8047939946332 415 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin9_bound
def rankWeight4Bin10 : ℕ → ℚ
  | 1 => 2755879241378
  | 2 => 8447204509749
  | 3 => 8241348545865
  | 5 => 7896118055557
  | 6 => 25193669566462
  | 7 => 7660598376901
  | 10 => 24136139692345
  | 14 => 23422270171647
  | 15 => 23539131903625
  | 21 => 22855961857899
  | 30 => 71785416986047
  | 35 => 21891266370093
  | 42 => 69743640451185
  | 70 => 66806569296358
  | 105 => 65163411190673
  | 210 => 198371280801198
  | _ => 0
theorem rankWeight4Bin10_bound (n : ℕ) : classPrefix rankWeight4Bin10 n ≤ 9348644619807*n :=
  classPrefix_all rankWeight4Bin10 9348644619807 415 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin10_bound
def rankWeight4Bin11 : ℕ → ℚ
  | 1 => 3199796872287
  | 2 => 9756967871824
  | 3 => 9513862924914
  | 5 => 9117913356353
  | 6 => 28926573920348
  | 7 => 8855231572077
  | 10 => 27732364861486
  | 14 => 26953272423635
  | 15 => 27042458858661
  | 21 => 26281985054730
  | 30 => 82035168495495
  | 35 => 25193104821152
  | 42 => 79752879088977
  | 70 => 76499524262078
  | 105 => 74593544969294
  | 210 => 225900833660986
  | _ => 0
theorem rankWeight4Bin11_bound (n : ℕ) : classPrefix rankWeight4Bin11 n ≤ 10743222602611*n :=
  classPrefix_all rankWeight4Bin11 10743222602611 415 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin11_bound
def rankWeight4Bin12 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 97612457559
  | 3 => 94827232098
  | 5 => 91697218652
  | 6 => 269394343735
  | 7 => 89843436824
  | 10 => 260502299755
  | 14 => 255235897606
  | 15 => 253069256309
  | 21 => 247953123067
  | 30 => 718943543058
  | 35 => 239768800988
  | 42 => 704409138470
  | 70 => 681158327216
  | 105 => 661722493272
  | 210 => 1879885059029
  | _ => 0
theorem rankWeight4Bin12_bound (n : ℕ) : classPrefix rankWeight4Bin12 n ≤ 101118057768*n :=
  classPrefix_all rankWeight4Bin12 101118057768 412 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n
#print axioms rankWeight4Bin12_bound
end LegendreP2.Proofs.H28
