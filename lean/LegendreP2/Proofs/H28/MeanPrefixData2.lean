import LegendreP2.Proofs.H28.MeanPrefix
namespace LegendreP2.Proofs.H28
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def axisClass15Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | 7 => 46767421668
  | 14 => 187069686671
  | _ => 0
theorem axisClass15Bin0_bound (N : ℕ) : classPrefix axisClass15Bin0 N ≤ 85899345920*N :=
  classPrefix_all axisClass15Bin0 85899345920 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin0_bound
def axisClass15Bin1 : ℕ → ℚ
  | 1 => 137438953472
  | 2 => 137438953472
  | 7 => 187069686671
  | 14 => 187069686671
  | _ => 0
theorem axisClass15Bin1_bound (N : ℕ) : classPrefix axisClass15Bin1 N ≤ 137438953472*N :=
  classPrefix_all axisClass15Bin1 137438953472 13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin1_bound
def axisClass15Bin2 : ℕ → ℚ
  | 1 => 161299882895
  | 2 => 187069686671
  | 7 => 187069686671
  | 14 => 187069686671
  | _ => 0
theorem axisClass15Bin2_bound (N : ℕ) : classPrefix axisClass15Bin2 N ≤ 174184784783*N :=
  classPrefix_all axisClass15Bin2 174184784783 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin2_bound
def axisClass15Bin3 : ℕ → ℚ
  | 1 => 217621220703
  | 2 => 250482492703
  | 7 => 222937700900
  | 14 => 261949525141
  | _ => 0
theorem axisClass15Bin3_bound (N : ℕ) : classPrefix axisClass15Bin3 N ≤ 234051856703*N :=
  classPrefix_all axisClass15Bin3 234051856703 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin3_bound
def axisClass15Bin4 : ℕ → ℚ
  | 1 => 295490134684
  | 2 => 344214338527
  | 7 => 315959176755
  | 14 => 375027482015
  | _ => 0
theorem axisClass15Bin4_bound (N : ℕ) : classPrefix axisClass15Bin4 N ≤ 319852236606*N :=
  classPrefix_all axisClass15Bin4 319852236606 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin4_bound
def axisClass15Bin5 : ℕ → ℚ
  | 1 => 377947070302
  | 2 => 413256345147
  | 7 => 416219051985
  | 14 => 459556472246
  | _ => 0
theorem axisClass15Bin5_bound (N : ℕ) : classPrefix axisClass15Bin5 N ≤ 395601707725*N :=
  classPrefix_all axisClass15Bin5 395601707725 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin5_bound
def axisClass15Bin6 : ℕ → ℚ
  | 1 => 458887639209
  | 2 => 506908036433
  | 7 => 503203032688
  | 14 => 548829321254
  | _ => 0
theorem axisClass15Bin6_bound (N : ℕ) : classPrefix axisClass15Bin6 N ≤ 482897837821*N :=
  classPrefix_all axisClass15Bin6 482897837821 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin6_bound
def axisClass15Bin7 : ℕ → ℚ
  | 1 => 558175377135
  | 2 => 611911880702
  | 7 => 601700384018
  | 14 => 657002350206
  | _ => 0
theorem axisClass15Bin7_bound (N : ℕ) : classPrefix axisClass15Bin7 N ≤ 585043628919*N :=
  classPrefix_all axisClass15Bin7 585043628919 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin7_bound
def axisClass15Bin8 : ℕ → ℚ
  | 1 => 667438159080
  | 2 => 725375521857
  | 7 => 712409760517
  | 14 => 770059913218
  | _ => 0
theorem axisClass15Bin8_bound (N : ℕ) : classPrefix axisClass15Bin8 N ≤ 696406840469*N :=
  classPrefix_all axisClass15Bin8 696406840469 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin8_bound
def axisClass15Bin9 : ℕ → ℚ
  | 1 => 783877962808
  | 2 => 844648957197
  | 7 => 831811262675
  | 14 => 895943981463
  | _ => 0
theorem axisClass15Bin9_bound (N : ℕ) : classPrefix axisClass15Bin9 N ≤ 814263460003*N :=
  classPrefix_all axisClass15Bin9 814263460003 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin9_bound
def axisClass15Bin10 : ℕ → ℚ
  | 1 => 909072159871
  | 2 => 975862757305
  | 7 => 962443441684
  | 14 => 1031323242334
  | _ => 0
theorem axisClass15Bin10_bound (N : ℕ) : classPrefix axisClass15Bin10 N ≤ 942467458588*N :=
  classPrefix_all axisClass15Bin10 942467458588 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin10_bound
def axisClass15Bin11 : ℕ → ℚ
  | 1 => 1044369290402
  | 2 => 1115199563994
  | 7 => 1101723602799
  | 14 => 1174448132190
  | _ => 0
theorem axisClass15Bin11_bound (N : ℕ) : classPrefix axisClass15Bin11 N ≤ 1079784427198*N :=
  classPrefix_all axisClass15Bin11 1079784427198 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass15Bin11_bound
def axisClass21Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | 5 => 53687091200
  | 10 => 214748364800
  | _ => 0
theorem axisClass21Bin0_bound (N : ℕ) : classPrefix axisClass21Bin0 N ≤ 85899345920*N :=
  classPrefix_all axisClass21Bin0 85899345920 13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin0_bound
def axisClass21Bin1 : ℕ → ℚ
  | 1 => 137438953472
  | 2 => 137438953472
  | 5 => 214748364800
  | 10 => 214748364800
  | _ => 0
theorem axisClass21Bin1_bound (N : ℕ) : classPrefix axisClass21Bin1 N ≤ 137438953472*N :=
  classPrefix_all axisClass21Bin1 137438953472 15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin1_bound
def axisClass21Bin2 : ℕ → ℚ
  | 1 => 173946175488
  | 2 => 214748364800
  | 5 => 214748364800
  | 10 => 214748364800
  | _ => 0
theorem axisClass21Bin2_bound (N : ℕ) : classPrefix axisClass21Bin2 N ≤ 194347270144*N :=
  classPrefix_all axisClass21Bin2 194347270144 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin2_bound
def axisClass21Bin3 : ℕ → ℚ
  | 1 => 247399660622
  | 2 => 282360694411
  | 5 => 255923381135
  | 10 => 300707363044
  | _ => 0
theorem axisClass21Bin3_bound (N : ℕ) : classPrefix axisClass21Bin3 N ≤ 264880177517*N :=
  classPrefix_all axisClass21Bin3 264880177517 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin3_bound
def axisClass21Bin4 : ℕ → ℚ
  | 1 => 330031877198
  | 2 => 381419621846
  | 5 => 362708238622
  | 10 => 430516242109
  | _ => 0
theorem axisClass21Bin4_bound (N : ℕ) : classPrefix axisClass21Bin4 N ≤ 355725749522*N :=
  classPrefix_all axisClass21Bin4 355725749522 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin4_bound
def axisClass21Bin5 : ℕ → ℚ
  | 1 => 422892770601
  | 2 => 466505842726
  | 5 => 477802483146
  | 10 => 527552072731
  | _ => 0
theorem axisClass21Bin5_bound (N : ℕ) : classPrefix axisClass21Bin5 N ≤ 444699306664*N :=
  classPrefix_all axisClass21Bin5 444699306664 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin5_bound
def axisClass21Bin6 : ℕ → ℚ
  | 1 => 520445096286
  | 2 => 577334464947
  | 5 => 577656542626
  | 10 => 630033659603
  | _ => 0
theorem axisClass21Bin6_bound (N : ℕ) : classPrefix axisClass21Bin6 N ≤ 548889780617*N :=
  classPrefix_all axisClass21Bin6 548889780617 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin6_bound
def axisClass21Bin7 : ℕ → ℚ
  | 1 => 635949488099
  | 2 => 697397918864
  | 5 => 690727481653
  | 10 => 754211881614
  | _ => 0
theorem axisClass21Bin7_bound (N : ℕ) : classPrefix axisClass21Bin7 N ≤ 666673703482*N :=
  classPrefix_all axisClass21Bin7 666673703482 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin7_bound
def axisClass21Bin8 : ℕ → ℚ
  | 1 => 758482195389
  | 2 => 822130510242
  | 5 => 817817327124
  | 10 => 883997349358
  | _ => 0
theorem axisClass21Bin8_bound (N : ℕ) : classPrefix axisClass21Bin8 N ≤ 790306352816*N :=
  classPrefix_all axisClass21Bin8 790306352816 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin8_bound
def axisClass21Bin9 : ℕ → ℚ
  | 1 => 889869956637
  | 2 => 960290728221
  | 5 => 954885378071
  | 10 => 1028507121577
  | _ => 0
theorem axisClass21Bin9_bound (N : ℕ) : classPrefix axisClass21Bin9 N ≤ 925080342429*N :=
  classPrefix_all axisClass21Bin9 925080342429 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin9_bound
def axisClass21Bin10 : ℕ → ℚ
  | 1 => 1034197945588
  | 2 => 1110844789026
  | 5 => 1104845787647
  | 10 => 1183916987373
  | _ => 0
theorem axisClass21Bin10_bound (N : ℕ) : classPrefix axisClass21Bin10 N ≤ 1072521367307*N :=
  classPrefix_all axisClass21Bin10 1072521367307 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin10_bound
def axisClass21Bin11 : ℕ → ℚ
  | 1 => 1189220349534
  | 2 => 1270267361622
  | 5 => 1264733727703
  | 10 => 1348218519095
  | _ => 0
theorem axisClass21Bin11_bound (N : ℕ) : classPrefix axisClass21Bin11 N ≤ 1229743855578*N :=
  classPrefix_all axisClass21Bin11 1229743855578 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass21Bin11_bound
def axisClass30Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 7 => 46767421668
  | _ => 0
theorem axisClass30Bin0_bound (N : ℕ) : classPrefix axisClass30Bin0 N ≤ 34359738368*N :=
  classPrefix_all axisClass30Bin0 34359738368 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin0_bound
def axisClass30Bin1 : ℕ → ℚ
  | 1 => 34359738368
  | 7 => 46767421668
  | _ => 0
theorem axisClass30Bin1_bound (N : ℕ) : classPrefix axisClass30Bin1 N ≤ 34359738368*N :=
  classPrefix_all axisClass30Bin1 34359738368 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin1_bound
def axisClass30Bin2 : ℕ → ℚ
  | 1 => 46767421668
  | 7 => 46767421668
  | _ => 0
theorem axisClass30Bin2_bound (N : ℕ) : classPrefix axisClass30Bin2 N ≤ 46767421668*N :=
  classPrefix_all axisClass30Bin2 46767421668 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin2_bound
def axisClass30Bin3 : ℕ → ℚ
  | 1 => 62620623176
  | 7 => 65487381286
  | _ => 0
theorem axisClass30Bin3_bound (N : ℕ) : classPrefix axisClass30Bin3 N ≤ 62620623176*N :=
  classPrefix_all axisClass30Bin3 62620623176 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin3_bound
def axisClass30Bin4 : ℕ → ℚ
  | 1 => 86053584632
  | 7 => 93756870504
  | _ => 0
theorem axisClass30Bin4_bound (N : ℕ) : classPrefix axisClass30Bin4 N ≤ 86053584632*N :=
  classPrefix_all axisClass30Bin4 86053584632 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin4_bound
def axisClass30Bin5 : ℕ → ℚ
  | 1 => 103314086287
  | 7 => 114889118062
  | _ => 0
theorem axisClass30Bin5_bound (N : ℕ) : classPrefix axisClass30Bin5 N ≤ 103314086287*N :=
  classPrefix_all axisClass30Bin5 103314086287 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin5_bound
def axisClass30Bin6 : ℕ → ℚ
  | 1 => 126727009109
  | 7 => 137207330314
  | _ => 0
theorem axisClass30Bin6_bound (N : ℕ) : classPrefix axisClass30Bin6 N ≤ 126727009109*N :=
  classPrefix_all axisClass30Bin6 126727009109 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin6_bound
def axisClass30Bin7 : ℕ → ℚ
  | 1 => 152977970176
  | 7 => 164250587552
  | _ => 0
theorem axisClass30Bin7_bound (N : ℕ) : classPrefix axisClass30Bin7 N ≤ 152977970176*N :=
  classPrefix_all axisClass30Bin7 152977970176 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin7_bound
def axisClass30Bin8 : ℕ → ℚ
  | 1 => 181343880465
  | 7 => 192514978305
  | _ => 0
theorem axisClass30Bin8_bound (N : ℕ) : classPrefix axisClass30Bin8 N ≤ 181343880465*N :=
  classPrefix_all axisClass30Bin8 181343880465 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin8_bound
def axisClass30Bin9 : ℕ → ℚ
  | 1 => 211162239300
  | 7 => 223985995366
  | _ => 0
theorem axisClass30Bin9_bound (N : ℕ) : classPrefix axisClass30Bin9 N ≤ 211162239300*N :=
  classPrefix_all axisClass30Bin9 211162239300 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin9_bound
def axisClass30Bin10 : ℕ → ℚ
  | 1 => 243965689327
  | 7 => 257830810584
  | _ => 0
theorem axisClass30Bin10_bound (N : ℕ) : classPrefix axisClass30Bin10 N ≤ 243965689327*N :=
  classPrefix_all axisClass30Bin10 243965689327 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin10_bound
def axisClass30Bin11 : ℕ → ℚ
  | 1 => 278799890999
  | 7 => 293612033048
  | _ => 0
theorem axisClass30Bin11_bound (N : ℕ) : classPrefix axisClass30Bin11 N ≤ 278799890999*N :=
  classPrefix_all axisClass30Bin11 278799890999 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass30Bin11_bound
def axisClass35Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | 3 => 77309411328
  | 6 => 309237645312
  | _ => 0
theorem axisClass35Bin0_bound (N : ℕ) : classPrefix axisClass35Bin0 N ≤ 93057624747*N :=
  classPrefix_all axisClass35Bin0 93057624747 17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin0_bound
def axisClass35Bin1 : ℕ → ℚ
  | 1 => 214748364800
  | 2 => 309237645312
  | 3 => 309237645312
  | 6 => 309237645312
  | _ => 0
theorem axisClass35Bin1_bound (N : ℕ) : classPrefix axisClass35Bin1 N ≤ 277741218475*N :=
  classPrefix_all axisClass35Bin1 277741218475 11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin1_bound
def axisClass35Bin2 : ℕ → ℚ
  | 1 => 309237645312
  | 2 => 309237645312
  | 3 => 309237645312
  | 6 => 309237645312
  | _ => 0
theorem axisClass35Bin2_bound (N : ℕ) : classPrefix axisClass35Bin2 N ≤ 309237645312*N :=
  classPrefix_all axisClass35Bin2 309237645312 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin2_bound
def axisClass35Bin3 : ℕ → ℚ
  | 1 => 348188226501
  | 2 => 389448545658
  | 3 => 368529668834
  | 6 => 433018602783
  | _ => 0
theorem axisClass35Bin3_bound (N : ℕ) : classPrefix axisClass35Bin3 N ≤ 368818386080*N :=
  classPrefix_all axisClass35Bin3 368818386080 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin3_bound
def axisClass35Bin4 : ℕ → ℚ
  | 1 => 445110350861
  | 2 => 504488717927
  | 3 => 522299863615
  | 6 => 619943388637
  | _ => 0
theorem axisClass35Bin4_bound (N : ℕ) : classPrefix axisClass35Bin4 N ≤ 490632977468*N :=
  classPrefix_all axisClass35Bin4 490632977468 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin4_bound
def axisClass35Bin5 : ℕ → ℚ
  | 1 => 587189882735
  | 2 => 676165168706
  | 3 => 688035575730
  | 6 => 759674984733
  | _ => 0
theorem axisClass35Bin5_bound (N : ℕ) : classPrefix axisClass35Bin5 N ≤ 650463542391*N :=
  classPrefix_all axisClass35Bin5 650463542391 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin5_bound
def axisClass35Bin6 : ℕ → ℚ
  | 1 => 747816725918
  | 2 => 823075912847
  | 3 => 831825421381
  | 6 => 907248469828
  | _ => 0
theorem axisClass35Bin6_bound (N : ℕ) : classPrefix axisClass35Bin6 N ≤ 800906020049*N :=
  classPrefix_all axisClass35Bin6 800906020049 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin6_bound
def axisClass35Bin7 : ℕ → ℚ
  | 1 => 907444382323
  | 2 => 995928535026
  | 3 => 994647573580
  | 6 => 1086065109524
  | _ => 0
theorem axisClass35Bin7_bound (N : ℕ) : classPrefix axisClass35Bin7 N ≤ 966006830310*N :=
  classPrefix_all axisClass35Bin7 966006830310 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin7_bound
def axisClass35Bin8 : ℕ → ℚ
  | 1 => 1080813872812
  | 2 => 1169170287529
  | 3 => 1177656951058
  | 6 => 1272956183075
  | _ => 0
theorem axisClass35Bin8_bound (N : ℕ) : classPrefix axisClass35Bin8 N ≤ 1142547037133*N :=
  classPrefix_all axisClass35Bin8 1142547037133 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin8_bound
def axisClass35Bin9 : ℕ → ℚ
  | 1 => 1267363679074
  | 2 => 1369515915598
  | 3 => 1375034944422
  | 6 => 1481050255071
  | _ => 0
theorem axisClass35Bin9_bound (N : ℕ) : classPrefix axisClass35Bin9 N ≤ 1337304846365*N :=
  classPrefix_all axisClass35Bin9 1337304846365 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin9_bound
def axisClass35Bin10 : ℕ → ℚ
  | 1 => 1475076203639
  | 2 => 1584555089776
  | 3 => 1590977934212
  | 6 => 1704840461816
  | _ => 0
theorem axisClass35Bin10_bound (N : ℕ) : classPrefix axisClass35Bin10 N ≤ 1550203075876*N :=
  classPrefix_all axisClass35Bin10 1550203075876 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin10_bound
def axisClass35Bin11 : ℕ → ℚ
  | 1 => 1697560515194
  | 2 => 1814457946451
  | 3 => 1821216567892
  | 6 => 1941434667497
  | _ => 0
theorem axisClass35Bin11_bound (N : ℕ) : classPrefix axisClass35Bin11 N ≤ 1777745009846*N :=
  classPrefix_all axisClass35Bin11 1777745009846 12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass35Bin11_bound
end LegendreP2.Proofs.H28
