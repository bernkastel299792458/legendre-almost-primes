import LegendreP2.Proofs.H28.MeanPrefix
namespace LegendreP2.Proofs.H28
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def axisClass42Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 5 => 53687091200
  | _ => 0
theorem axisClass42Bin0_bound (N : ℕ) : classPrefix axisClass42Bin0 N ≤ 34359738368*N :=
  classPrefix_all axisClass42Bin0 34359738368 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin0_bound
def axisClass42Bin1 : ℕ → ℚ
  | 1 => 34359738368
  | 5 => 53687091200
  | _ => 0
theorem axisClass42Bin1_bound (N : ℕ) : classPrefix axisClass42Bin1 N ≤ 34359738368*N :=
  classPrefix_all axisClass42Bin1 34359738368 6 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin1_bound
def axisClass42Bin2 : ℕ → ℚ
  | 1 => 53687091200
  | 5 => 53687091200
  | _ => 0
theorem axisClass42Bin2_bound (N : ℕ) : classPrefix axisClass42Bin2 N ≤ 53687091200*N :=
  classPrefix_all axisClass42Bin2 53687091200 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin2_bound
def axisClass42Bin3 : ℕ → ℚ
  | 1 => 70590173603
  | 5 => 75176840761
  | _ => 0
theorem axisClass42Bin3_bound (N : ℕ) : classPrefix axisClass42Bin3 N ≤ 70590173603*N :=
  classPrefix_all axisClass42Bin3 70590173603 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin3_bound
def axisClass42Bin4 : ℕ → ℚ
  | 1 => 95354905462
  | 5 => 107629060528
  | _ => 0
theorem axisClass42Bin4_bound (N : ℕ) : classPrefix axisClass42Bin4 N ≤ 95354905462*N :=
  classPrefix_all axisClass42Bin4 95354905462 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin4_bound
def axisClass42Bin5 : ℕ → ℚ
  | 1 => 116626460682
  | 5 => 131888018183
  | _ => 0
theorem axisClass42Bin5_bound (N : ℕ) : classPrefix axisClass42Bin5 N ≤ 116626460682*N :=
  classPrefix_all axisClass42Bin5 116626460682 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin5_bound
def axisClass42Bin6 : ℕ → ℚ
  | 1 => 144333616237
  | 5 => 157508414901
  | _ => 0
theorem axisClass42Bin6_bound (N : ℕ) : classPrefix axisClass42Bin6 N ≤ 144333616237*N :=
  classPrefix_all axisClass42Bin6 144333616237 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin6_bound
def axisClass42Bin7 : ℕ → ℚ
  | 1 => 174349479716
  | 5 => 188552970404
  | _ => 0
theorem axisClass42Bin7_bound (N : ℕ) : classPrefix axisClass42Bin7 N ≤ 174349479716*N :=
  classPrefix_all axisClass42Bin7 174349479716 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin7_bound
def axisClass42Bin8 : ℕ → ℚ
  | 1 => 205532627561
  | 5 => 220999337340
  | _ => 0
theorem axisClass42Bin8_bound (N : ℕ) : classPrefix axisClass42Bin8 N ≤ 205532627561*N :=
  classPrefix_all axisClass42Bin8 205532627561 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin8_bound
def axisClass42Bin9 : ℕ → ℚ
  | 1 => 240072682056
  | 5 => 257126780395
  | _ => 0
theorem axisClass42Bin9_bound (N : ℕ) : classPrefix axisClass42Bin9 N ≤ 240072682056*N :=
  classPrefix_all axisClass42Bin9 240072682056 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin9_bound
def axisClass42Bin10 : ℕ → ℚ
  | 1 => 277711197257
  | 5 => 295979246844
  | _ => 0
theorem axisClass42Bin10_bound (N : ℕ) : classPrefix axisClass42Bin10 N ≤ 277711197257*N :=
  classPrefix_all axisClass42Bin10 277711197257 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin10_bound
def axisClass42Bin11 : ℕ → ℚ
  | 1 => 317566840406
  | 5 => 337054629774
  | _ => 0
theorem axisClass42Bin11_bound (N : ℕ) : classPrefix axisClass42Bin11 N ≤ 317566840406*N :=
  classPrefix_all axisClass42Bin11 317566840406 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass42Bin11_bound
def axisClass70Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 3 => 77309411328
  | _ => 0
theorem axisClass70Bin0_bound (N : ℕ) : classPrefix axisClass70Bin0 N ≤ 37223049899*N :=
  classPrefix_all axisClass70Bin0 37223049899 8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin0_bound
def axisClass70Bin1 : ℕ → ℚ
  | 1 => 77309411328
  | 3 => 77309411328
  | _ => 0
theorem axisClass70Bin1_bound (N : ℕ) : classPrefix axisClass70Bin1 N ≤ 77309411328*N :=
  classPrefix_all axisClass70Bin1 77309411328 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin1_bound
def axisClass70Bin2 : ℕ → ℚ
  | 1 => 77309411328
  | 3 => 77309411328
  | _ => 0
theorem axisClass70Bin2_bound (N : ℕ) : classPrefix axisClass70Bin2 N ≤ 77309411328*N :=
  classPrefix_all axisClass70Bin2 77309411328 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin2_bound
def axisClass70Bin3 : ℕ → ℚ
  | 1 => 97362136415
  | 3 => 108254650696
  | _ => 0
theorem axisClass70Bin3_bound (N : ℕ) : classPrefix axisClass70Bin3 N ≤ 97362136415*N :=
  classPrefix_all axisClass70Bin3 97362136415 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin3_bound
def axisClass70Bin4 : ℕ → ℚ
  | 1 => 126122179482
  | 3 => 154985847160
  | _ => 0
theorem axisClass70Bin4_bound (N : ℕ) : classPrefix axisClass70Bin4 N ≤ 126122179482*N :=
  classPrefix_all axisClass70Bin4 126122179482 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin4_bound
def axisClass70Bin5 : ℕ → ℚ
  | 1 => 169041292177
  | 3 => 189918746184
  | _ => 0
theorem axisClass70Bin5_bound (N : ℕ) : classPrefix axisClass70Bin5 N ≤ 169041292177*N :=
  classPrefix_all axisClass70Bin5 169041292177 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin5_bound
def axisClass70Bin6 : ℕ → ℚ
  | 1 => 205768978212
  | 3 => 226812117457
  | _ => 0
theorem axisClass70Bin6_bound (N : ℕ) : classPrefix axisClass70Bin6 N ≤ 205768978212*N :=
  classPrefix_all axisClass70Bin6 205768978212 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin6_bound
def axisClass70Bin7 : ℕ → ℚ
  | 1 => 248982133757
  | 3 => 271516277381
  | _ => 0
theorem axisClass70Bin7_bound (N : ℕ) : classPrefix axisClass70Bin7 N ≤ 248982133757*N :=
  classPrefix_all axisClass70Bin7 248982133757 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin7_bound
def axisClass70Bin8 : ℕ → ℚ
  | 1 => 292292571883
  | 3 => 318239045769
  | _ => 0
theorem axisClass70Bin8_bound (N : ℕ) : classPrefix axisClass70Bin8 N ≤ 292292571883*N :=
  classPrefix_all axisClass70Bin8 292292571883 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin8_bound
def axisClass70Bin9 : ℕ → ℚ
  | 1 => 342378978900
  | 3 => 370262563768
  | _ => 0
theorem axisClass70Bin9_bound (N : ℕ) : classPrefix axisClass70Bin9 N ≤ 342378978900*N :=
  classPrefix_all axisClass70Bin9 342378978900 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin9_bound
def axisClass70Bin10 : ℕ → ℚ
  | 1 => 396138772444
  | 3 => 426210115454
  | _ => 0
theorem axisClass70Bin10_bound (N : ℕ) : classPrefix axisClass70Bin10 N ≤ 396138772444*N :=
  classPrefix_all axisClass70Bin10 396138772444 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin10_bound
def axisClass70Bin11 : ℕ → ℚ
  | 1 => 453614486613
  | 3 => 485358666875
  | _ => 0
theorem axisClass70Bin11_bound (N : ℕ) : classPrefix axisClass70Bin11 N ≤ 453614486613*N :=
  classPrefix_all axisClass70Bin11 453614486613 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass70Bin11_bound
def axisClass105Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | 2 => 137438953472
  | _ => 0
theorem axisClass105Bin0_bound (N : ℕ) : classPrefix axisClass105Bin0 N ≤ 85899345920*N :=
  classPrefix_all axisClass105Bin0 85899345920 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin0_bound
def axisClass105Bin1 : ℕ → ℚ
  | 1 => 137438953472
  | 2 => 137438953472
  | _ => 0
theorem axisClass105Bin1_bound (N : ℕ) : classPrefix axisClass105Bin1 N ≤ 137438953472*N :=
  classPrefix_all axisClass105Bin1 137438953472 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin1_bound
def axisClass105Bin2 : ℕ → ℚ
  | 1 => 137438953472
  | 2 => 137438953472
  | _ => 0
theorem axisClass105Bin2_bound (N : ℕ) : classPrefix axisClass105Bin2 N ≤ 137438953472*N :=
  classPrefix_all axisClass105Bin2 137438953472 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin2_bound
def axisClass105Bin3 : ℕ → ℚ
  | 1 => 163790963926
  | 2 => 192452712348
  | _ => 0
theorem axisClass105Bin3_bound (N : ℕ) : classPrefix axisClass105Bin3 N ≤ 178121838137*N :=
  classPrefix_all axisClass105Bin3 178121838137 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin3_bound
def axisClass105Bin4 : ℕ → ℚ
  | 1 => 232133272718
  | 2 => 275530394950
  | _ => 0
theorem axisClass105Bin4_bound (N : ℕ) : classPrefix axisClass105Bin4 N ≤ 253831833834*N :=
  classPrefix_all axisClass105Bin4 253831833834 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin4_bound
def axisClass105Bin5 : ℕ → ℚ
  | 1 => 305793589214
  | 2 => 337633326548
  | _ => 0
theorem axisClass105Bin5_bound (N : ℕ) : classPrefix axisClass105Bin5 N ≤ 321713457881*N :=
  classPrefix_all axisClass105Bin5 321713457881 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin5_bound
def axisClass105Bin6 : ℕ → ℚ
  | 1 => 369700187281
  | 2 => 403221542146
  | _ => 0
theorem axisClass105Bin6_bound (N : ℕ) : classPrefix axisClass105Bin6 N ≤ 386460864714*N :=
  classPrefix_all axisClass105Bin6 386460864714 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin6_bound
def axisClass105Bin7 : ℕ → ℚ
  | 1 => 442065588258
  | 2 => 482695604233
  | _ => 0
theorem axisClass105Bin7_bound (N : ℕ) : classPrefix axisClass105Bin7 N ≤ 462380596246*N :=
  classPrefix_all axisClass105Bin7 462380596246 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin7_bound
def axisClass105Bin8 : ℕ → ℚ
  | 1 => 523403089359
  | 2 => 565758303589
  | _ => 0
theorem axisClass105Bin8_bound (N : ℕ) : classPrefix axisClass105Bin8 N ≤ 544580696474*N :=
  classPrefix_all axisClass105Bin8 544580696474 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin8_bound
def axisClass105Bin9 : ℕ → ℚ
  | 1 => 611126641966
  | 2 => 658244557810
  | _ => 0
theorem axisClass105Bin9_bound (N : ℕ) : classPrefix axisClass105Bin9 N ≤ 634685599888*N :=
  classPrefix_all axisClass105Bin9 634685599888 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin9_bound
def axisClass105Bin10 : ℕ → ℚ
  | 1 => 707101304095
  | 2 => 757706871919
  | _ => 0
theorem axisClass105Bin10_bound (N : ℕ) : classPrefix axisClass105Bin10 N ≤ 732404088007*N :=
  classPrefix_all axisClass105Bin10 732404088007 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin10_bound
def axisClass105Bin11 : ℕ → ℚ
  | 1 => 809429585730
  | 2 => 862859852221
  | _ => 0
theorem axisClass105Bin11_bound (N : ℕ) : classPrefix axisClass105Bin11 N ≤ 836144718976*N :=
  classPrefix_all axisClass105Bin11 836144718976 5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass105Bin11_bound
def axisClass210Bin0 : ℕ → ℚ
  | 1 => 34359738368
  | _ => 0
theorem axisClass210Bin0_bound (N : ℕ) : classPrefix axisClass210Bin0 N ≤ 34359738368*N :=
  classPrefix_all axisClass210Bin0 34359738368 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin0_bound
def axisClass210Bin1 : ℕ → ℚ
  | 1 => 34359738368
  | _ => 0
theorem axisClass210Bin1_bound (N : ℕ) : classPrefix axisClass210Bin1 N ≤ 34359738368*N :=
  classPrefix_all axisClass210Bin1 34359738368 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin1_bound
def axisClass210Bin2 : ℕ → ℚ
  | 1 => 34359738368
  | _ => 0
theorem axisClass210Bin2_bound (N : ℕ) : classPrefix axisClass210Bin2 N ≤ 34359738368*N :=
  classPrefix_all axisClass210Bin2 34359738368 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin2_bound
def axisClass210Bin3 : ℕ → ℚ
  | 1 => 48113178087
  | _ => 0
theorem axisClass210Bin3_bound (N : ℕ) : classPrefix axisClass210Bin3 N ≤ 48113178087*N :=
  classPrefix_all axisClass210Bin3 48113178087 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin3_bound
def axisClass210Bin4 : ℕ → ℚ
  | 1 => 68882598738
  | _ => 0
theorem axisClass210Bin4_bound (N : ℕ) : classPrefix axisClass210Bin4 N ≤ 68882598738*N :=
  classPrefix_all axisClass210Bin4 68882598738 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin4_bound
def axisClass210Bin5 : ℕ → ℚ
  | 1 => 84408331637
  | _ => 0
theorem axisClass210Bin5_bound (N : ℕ) : classPrefix axisClass210Bin5 N ≤ 84408331637*N :=
  classPrefix_all axisClass210Bin5 84408331637 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin5_bound
def axisClass210Bin6 : ℕ → ℚ
  | 1 => 100805385537
  | _ => 0
theorem axisClass210Bin6_bound (N : ℕ) : classPrefix axisClass210Bin6 N ≤ 100805385537*N :=
  classPrefix_all axisClass210Bin6 100805385537 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin6_bound
def axisClass210Bin7 : ℕ → ℚ
  | 1 => 120673901059
  | _ => 0
theorem axisClass210Bin7_bound (N : ℕ) : classPrefix axisClass210Bin7 N ≤ 120673901059*N :=
  classPrefix_all axisClass210Bin7 120673901059 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin7_bound
def axisClass210Bin8 : ℕ → ℚ
  | 1 => 141439575898
  | _ => 0
theorem axisClass210Bin8_bound (N : ℕ) : classPrefix axisClass210Bin8 N ≤ 141439575898*N :=
  classPrefix_all axisClass210Bin8 141439575898 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin8_bound
def axisClass210Bin9 : ℕ → ℚ
  | 1 => 164561139453
  | _ => 0
theorem axisClass210Bin9_bound (N : ℕ) : classPrefix axisClass210Bin9 N ≤ 164561139453*N :=
  classPrefix_all axisClass210Bin9 164561139453 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin9_bound
def axisClass210Bin10 : ℕ → ℚ
  | 1 => 189426717980
  | _ => 0
theorem axisClass210Bin10_bound (N : ℕ) : classPrefix axisClass210Bin10 N ≤ 189426717980*N :=
  classPrefix_all axisClass210Bin10 189426717980 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin10_bound
def axisClass210Bin11 : ℕ → ℚ
  | 1 => 215714963056
  | _ => 0
theorem axisClass210Bin11_bound (N : ℕ) : classPrefix axisClass210Bin11 N ≤ 215714963056*N :=
  classPrefix_all axisClass210Bin11 215714963056 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms axisClass210Bin11_bound
end LegendreP2.Proofs.H28
