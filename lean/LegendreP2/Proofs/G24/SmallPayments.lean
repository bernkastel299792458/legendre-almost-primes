import LegendreP2.Proofs.G24.SmallPriceLine

/-! S9 PROOF section 6. Per-cell machine-checked prices for the small-square family. -/
namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem allCons {α : Type*} {x : α} {xs : List α} {f : α → Bool}
    (hx : f x = true) (hs : xs.all f = true) : (x::xs).all f = true := by
  simp only [List.all_cons, hx, hs, Bool.and_self]


private abbrev smallBand1 : BandRow := (lowRows[0]'(by decide)).band
private abbrev smallCell1_1 : TagCell := (smallTagPlans[0]'(by decide))[0]'(by decide)
private abbrev smallLine1_1 : SmallLine := ⟨52428800, 366477312, 8025, 911576⟩
private theorem smallPay1_1 : smallCell1_1.Paid smallBand1 (5431433/100000000) := by
  apply smallCell1_1.paid_of_line smallBand1 (5431433/100000000) smallLine1_1
  · apply smallLine1_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell1_2 : TagCell := (smallTagPlans[0]'(by decide))[1]'(by decide)
private abbrev smallLine1_2 : SmallLine := ⟨2621440000, 18446024704, 403925, 911576⟩
private theorem smallPay1_2 : smallCell1_2.Paid smallBand1 (5431433/100000000) := by
  apply smallCell1_2.paid_of_line smallBand1 (5431433/100000000) smallLine1_2
  · apply smallLine1_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow1 : tagRowPaid (lowRows[0]'(by decide), smallTagPlans[0]'(by decide)) = true := by
  change (smallTagPlans[0]'(by decide)).all (fun c => decide (c.Paid smallBand1 (5431433/100000000))) = true
  exact allCons (decide_eq_true smallPay1_1) (allCons (decide_eq_true smallPay1_2) (rfl))

private abbrev smallBand2 : BandRow := (lowRows[1]'(by decide)).band
private abbrev smallCell2_1 : TagCell := (smallTagPlans[1]'(by decide))[0]'(by decide)
private abbrev smallLine2_1 : SmallLine := ⟨327680000, 2321022976, 50825, 911576⟩
private theorem smallPay2_1 : smallCell2_1.Paid smallBand2 (5214767/100000000) := by
  apply smallCell2_1.paid_of_line smallBand2 (5214767/100000000) smallLine2_1
  · apply smallLine2_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell2_2 : TagCell := (smallTagPlans[1]'(by decide))[1]'(by decide)
private abbrev smallLine2_2 : SmallLine := ⟨2621440000, 18690342912, 409275, 911576⟩
private theorem smallPay2_2 : smallCell2_2.Paid smallBand2 (5214767/100000000) := by
  apply smallCell2_2.paid_of_line smallBand2 (5214767/100000000) smallLine2_2
  · apply smallLine2_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow2 : tagRowPaid (lowRows[1]'(by decide), smallTagPlans[1]'(by decide)) = true := by
  change (smallTagPlans[1]'(by decide)).all (fun c => decide (c.Paid smallBand2 (5214767/100000000))) = true
  exact allCons (decide_eq_true smallPay2_1) (allCons (decide_eq_true smallPay2_2) (rfl))

private abbrev smallBand3 : BandRow := (lowRows[2]'(by decide)).band
private abbrev smallCell3_1 : TagCell := (smallTagPlans[2]'(by decide))[0]'(by decide)
private abbrev smallLine3_1 : SmallLine := ⟨1966080000, 8861253632, 301455, 960392⟩
private theorem smallPay3_1 : smallCell3_1.Paid smallBand3 (39033/781250) := by
  apply smallCell3_1.paid_of_line smallBand3 (39033/781250) smallLine3_1
  · apply smallLine3_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell3_2 : TagCell := (smallTagPlans[2]'(by decide))[1]'(by decide)
private abbrev smallLine3_2 : SmallLine := ⟨786432000, 3567517696, 121365, 960392⟩
private theorem smallPay3_2 : smallCell3_2.Paid smallBand3 (39033/781250) := by
  apply smallCell3_2.paid_of_line smallBand3 (39033/781250) smallLine3_2
  · apply smallLine3_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow3 : tagRowPaid (lowRows[2]'(by decide), smallTagPlans[2]'(by decide)) = true := by
  change (smallTagPlans[2]'(by decide)).all (fun c => decide (c.Paid smallBand3 (39033/781250))) = true
  exact allCons (decide_eq_true smallPay3_1) (allCons (decide_eq_true smallPay3_2) (rfl))

private abbrev smallBand4 : BandRow := (lowRows[3]'(by decide)).band
private abbrev smallCell4_1 : TagCell := (smallTagPlans[3]'(by decide))[0]'(by decide)
private abbrev smallLine4_1 : SmallLine := ⟨327680000, 1496055808, 50895, 960392⟩
private theorem smallPay4_1 : smallCell4_1.Paid smallBand4 (242127/5000000) := by
  apply smallCell4_1.paid_of_line smallBand4 (242127/5000000) smallLine4_1
  · apply smallLine4_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell4_2 : TagCell := (smallTagPlans[3]'(by decide))[1]'(by decide)
private abbrev smallLine4_2 : SmallLine := ⟨3932160000, 18067750912, 614655, 960392⟩
private theorem smallPay4_2 : smallCell4_2.Paid smallBand4 (242127/5000000) := by
  apply smallCell4_2.paid_of_line smallBand4 (242127/5000000) smallLine4_2
  · apply smallLine4_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell4_3 : TagCell := (smallTagPlans[3]'(by decide))[2]'(by decide)
private abbrev smallLine4_3 : SmallLine := ⟨1966080000, 9091416064, 309285, 960392⟩
private theorem smallPay4_3 : smallCell4_3.Paid smallBand4 (242127/5000000) := by
  apply smallCell4_3.paid_of_line smallBand4 (242127/5000000) smallLine4_3
  · apply smallLine4_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell4_4 : TagCell := (smallTagPlans[3]'(by decide))[3]'(by decide)
private abbrev smallLine4_4 : SmallLine := ⟨1310720000, 6099304448, 207495, 960392⟩
private theorem smallPay4_4 : smallCell4_4.Paid smallBand4 (242127/5000000) := by
  apply smallCell4_4.paid_of_line smallBand4 (242127/5000000) smallLine4_4
  · apply smallLine4_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow4 : tagRowPaid (lowRows[3]'(by decide), smallTagPlans[3]'(by decide)) = true := by
  change (smallTagPlans[3]'(by decide)).all (fun c => decide (c.Paid smallBand4 (242127/5000000))) = true
  exact allCons (decide_eq_true smallPay4_1) (allCons (decide_eq_true smallPay4_2) (allCons (decide_eq_true smallPay4_3) (allCons (decide_eq_true smallPay4_4) (rfl))))

private abbrev smallBand5 : BandRow := (lowRows[4]'(by decide)).band
private abbrev smallCell5_1 : TagCell := (smallTagPlans[4]'(by decide))[0]'(by decide)
private abbrev smallLine5_1 : SmallLine := ⟨24576000, 115081216, 3915, 960392⟩
private theorem smallPay5_1 : smallCell5_1.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_1.paid_of_line smallBand5 (4549987/100000000) smallLine5_1
  · apply smallLine5_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell5_2 : TagCell := (smallTagPlans[4]'(by decide))[1]'(by decide)
private abbrev smallLine5_2 : SmallLine := ⟨3932160000, 18528075776, 630315, 960392⟩
private theorem smallPay5_2 : smallCell5_2.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_2.paid_of_line smallBand5 (4549987/100000000) smallLine5_2
  · apply smallLine5_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell5_3 : TagCell := (smallTagPlans[4]'(by decide))[2]'(by decide)
private abbrev smallLine5_3 : SmallLine := ⟨655360000, 3107192832, 105705, 960392⟩
private theorem smallPay5_3 : smallCell5_3.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_3.paid_of_line smallBand5 (4549987/100000000) smallLine5_3
  · apply smallLine5_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell5_4 : TagCell := (smallTagPlans[4]'(by decide))[3]'(by decide)
private abbrev smallLine5_4 : SmallLine := ⟨3932160000, 18758238208, 638145, 960392⟩
private theorem smallPay5_4 : smallCell5_4.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_4.paid_of_line smallBand5 (4549987/100000000) smallLine5_4
  · apply smallLine5_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell5_5 : TagCell := (smallTagPlans[4]'(by decide))[4]'(by decide)
private abbrev smallLine5_5 : SmallLine := ⟨983040000, 4718329856, 160515, 960392⟩
private theorem smallPay5_5 : smallCell5_5.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_5.paid_of_line smallBand5 (4549987/100000000) smallLine5_5
  · apply smallLine5_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell5_6 : TagCell := (smallTagPlans[4]'(by decide))[5]'(by decide)
private abbrev smallLine5_6 : SmallLine := ⟨262144000, 1265893376, 43065, 960392⟩
private theorem smallPay5_6 : smallCell5_6.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_6.paid_of_line smallBand5 (4549987/100000000) smallLine5_6
  · apply smallLine5_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell5_7 : TagCell := (smallTagPlans[4]'(by decide))[6]'(by decide)
private abbrev smallLine5_7 : SmallLine := ⟨1966080000, 9551740928, 324945, 960392⟩
private theorem smallPay5_7 : smallCell5_7.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_7.paid_of_line smallBand5 (4549987/100000000) smallLine5_7
  · apply smallLine5_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell5_8 : TagCell := (smallTagPlans[4]'(by decide))[7]'(by decide)
private abbrev smallLine5_8 : SmallLine := ⟨3932160000, 19218563072, 653805, 960392⟩
private theorem smallPay5_8 : smallCell5_8.Paid smallBand5 (4549987/100000000) := by
  apply smallCell5_8.paid_of_line smallBand5 (4549987/100000000) smallLine5_8
  · apply smallLine5_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow5 : tagRowPaid (lowRows[4]'(by decide), smallTagPlans[4]'(by decide)) = true := by
  change (smallTagPlans[4]'(by decide)).all (fun c => decide (c.Paid smallBand5 (4549987/100000000))) = true
  exact allCons (decide_eq_true smallPay5_1) (allCons (decide_eq_true smallPay5_2) (allCons (decide_eq_true smallPay5_3) (allCons (decide_eq_true smallPay5_4) (allCons (decide_eq_true smallPay5_5) (allCons (decide_eq_true smallPay5_6) (allCons (decide_eq_true smallPay5_7) (allCons (decide_eq_true smallPay5_8) (rfl))))))))

private abbrev smallBand6 : BandRow := (lowRows[5]'(by decide)).band
private abbrev smallCell6_1 : TagCell := (smallTagPlans[5]'(by decide))[0]'(by decide)
private abbrev smallLine6_1 : SmallLine := ⟨163840000, 805568512, 27405, 960392⟩
private theorem smallPay6_1 : smallCell6_1.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_1.paid_of_line smallBand6 (4077857/100000000) smallLine6_1
  · apply smallLine6_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell6_2 : TagCell := (smallTagPlans[5]'(by decide))[1]'(by decide)
private abbrev smallLine6_2 : SmallLine := ⟨3932160000, 19448725504, 661635, 960392⟩
private theorem smallPay6_2 : smallCell6_2.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_2.paid_of_line smallBand6 (4077857/100000000) smallLine6_2
  · apply smallLine6_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell6_3 : TagCell := (smallTagPlans[5]'(by decide))[2]'(by decide)
private abbrev smallLine6_3 : SmallLine := ⟨393216000, 1956380672, 66555, 960392⟩
private theorem smallPay6_3 : smallCell6_3.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_3.paid_of_line smallBand6 (4077857/100000000) smallLine6_3
  · apply smallLine6_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell6_4 : TagCell := (smallTagPlans[5]'(by decide))[3]'(by decide)
private abbrev smallLine6_4 : SmallLine := ⟨1310720000, 6559629312, 223155, 960392⟩
private theorem smallPay6_4 : smallCell6_4.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_4.paid_of_line smallBand6 (4077857/100000000) smallLine6_4
  · apply smallLine6_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell6_5 : TagCell := (smallTagPlans[5]'(by decide))[4]'(by decide)
private abbrev smallLine6_5 : SmallLine := ⟨983040000, 4948492288, 168345, 960392⟩
private theorem smallPay6_5 : smallCell6_5.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_5.paid_of_line smallBand6 (4077857/100000000) smallLine6_5
  · apply smallLine6_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell6_6 : TagCell := (smallTagPlans[5]'(by decide))[5]'(by decide)
private abbrev smallLine6_6 : SmallLine := ⟨3932160000, 19909050368, 677295, 960392⟩
private theorem smallPay6_6 : smallCell6_6.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_6.paid_of_line smallBand6 (4077857/100000000) smallLine6_6
  · apply smallLine6_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell6_7 : TagCell := (smallTagPlans[5]'(by decide))[6]'(by decide)
private abbrev smallLine6_7 : SmallLine := ⟨655360000, 3337355264, 113535, 960392⟩
private theorem smallPay6_7 : smallCell6_7.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_7.paid_of_line smallBand6 (4077857/100000000) smallLine6_7
  · apply smallLine6_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell6_8 : TagCell := (smallTagPlans[5]'(by decide))[7]'(by decide)
private abbrev smallLine6_8 : SmallLine := ⟨157286400, 805568512, 27405, 960392⟩
private theorem smallPay6_8 : smallCell6_8.Paid smallBand6 (4077857/100000000) := by
  apply smallCell6_8.paid_of_line smallBand6 (4077857/100000000) smallLine6_8
  · apply smallLine6_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow6 : tagRowPaid (lowRows[5]'(by decide), smallTagPlans[5]'(by decide)) = true := by
  change (smallTagPlans[5]'(by decide)).all (fun c => decide (c.Paid smallBand6 (4077857/100000000))) = true
  exact allCons (decide_eq_true smallPay6_1) (allCons (decide_eq_true smallPay6_2) (allCons (decide_eq_true smallPay6_3) (allCons (decide_eq_true smallPay6_4) (allCons (decide_eq_true smallPay6_5) (allCons (decide_eq_true smallPay6_6) (allCons (decide_eq_true smallPay6_7) (allCons (decide_eq_true smallPay6_8) (rfl))))))))

private abbrev smallBand7 : BandRow := (lowRows[6]'(by decide)).band
private abbrev smallCell7_1 : TagCell := (smallTagPlans[6]'(by decide))[0]'(by decide)
private abbrev smallLine7_1 : SmallLine := ⟨245760000, 1035206656, 42735, 975905⟩
private theorem smallPay7_1 : smallCell7_1.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_1.paid_of_line smallBand7 (2000323/50000000) smallLine7_1
  · apply smallLine7_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell7_2 : TagCell := (smallTagPlans[6]'(by decide))[1]'(by decide)
private abbrev smallLine7_2 : SmallLine := ⟨1310720000, 5552472064, 229215, 975905⟩
private theorem smallPay7_2 : smallCell7_2.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_2.paid_of_line smallBand7 (2000323/50000000) smallLine7_2
  · apply smallLine7_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell7_3 : TagCell := (smallTagPlans[6]'(by decide))[2]'(by decide)
private abbrev smallLine7_3 : SmallLine := ⟨1966080000, 8375762944, 345765, 975905⟩
private theorem smallPay7_3 : smallCell7_3.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_3.paid_of_line smallBand7 (2000323/50000000) smallLine7_3
  · apply smallLine7_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell7_4 : TagCell := (smallTagPlans[6]'(by decide))[3]'(by decide)
private abbrev smallLine7_4 : SmallLine := ⟨3932160000, 16845635584, 695415, 975905⟩
private theorem smallPay7_4 : smallCell7_4.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_4.paid_of_line smallBand7 (2000323/50000000) smallLine7_4
  · apply smallLine7_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell7_5 : TagCell := (smallTagPlans[6]'(by decide))[4]'(by decide)
private abbrev smallLine7_5 : SmallLine := ⟨65536000, 282329088, 11655, 975905⟩
private theorem smallPay7_5 : smallCell7_5.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_5.paid_of_line smallBand7 (2000323/50000000) smallLine7_5
  · apply smallLine7_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell7_6 : TagCell := (smallTagPlans[6]'(by decide))[5]'(by decide)
private abbrev smallLine7_6 : SmallLine := ⟨3932160000, 17033854976, 703185, 975905⟩
private theorem smallPay7_6 : smallCell7_6.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_6.paid_of_line smallBand7 (2000323/50000000) smallLine7_6
  · apply smallLine7_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell7_7 : TagCell := (smallTagPlans[6]'(by decide))[6]'(by decide)
private abbrev smallLine7_7 : SmallLine := ⟨1966080000, 8563982336, 353535, 975905⟩
private theorem smallPay7_7 : smallCell7_7.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_7.paid_of_line smallBand7 (2000323/50000000) smallLine7_7
  · apply smallLine7_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell7_8 : TagCell := (smallTagPlans[6]'(by decide))[7]'(by decide)
private abbrev smallLine7_8 : SmallLine := ⟨1310720000, 5740691456, 236985, 975905⟩
private theorem smallPay7_8 : smallCell7_8.Paid smallBand7 (2000323/50000000) := by
  apply smallCell7_8.paid_of_line smallBand7 (2000323/50000000) smallLine7_8
  · apply smallLine7_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow7 : tagRowPaid (lowRows[6]'(by decide), smallTagPlans[6]'(by decide)) = true := by
  change (smallTagPlans[6]'(by decide)).all (fun c => decide (c.Paid smallBand7 (2000323/50000000))) = true
  exact allCons (decide_eq_true smallPay7_1) (allCons (decide_eq_true smallPay7_2) (allCons (decide_eq_true smallPay7_3) (allCons (decide_eq_true smallPay7_4) (allCons (decide_eq_true smallPay7_5) (allCons (decide_eq_true smallPay7_6) (allCons (decide_eq_true smallPay7_7) (allCons (decide_eq_true smallPay7_8) (rfl))))))))

private abbrev smallBand8 : BandRow := (lowRows[7]'(by decide)).band
private abbrev smallCell8_1 : TagCell := (smallTagPlans[7]'(by decide))[0]'(by decide)
private abbrev smallLine8_1 : SmallLine := ⟨491520000, 2164523008, 89355, 975905⟩
private theorem smallPay8_1 : smallCell8_1.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_1.paid_of_line smallBand8 (3573921/100000000) smallLine8_1
  · apply smallLine8_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell8_2 : TagCell := (smallTagPlans[7]'(by decide))[1]'(by decide)
private abbrev smallLine8_2 : SmallLine := ⟨786432000, 3482058752, 143745, 975905⟩
private theorem smallPay8_2 : smallCell8_2.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_2.paid_of_line smallBand8 (3573921/100000000) smallLine8_2
  · apply smallLine8_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell8_3 : TagCell := (smallTagPlans[7]'(by decide))[2]'(by decide)
private abbrev smallLine8_3 : SmallLine := ⟨655360000, 2917400576, 120435, 975905⟩
private theorem smallPay8_3 : smallCell8_3.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_3.paid_of_line smallBand8 (3573921/100000000) smallLine8_3
  · apply smallLine8_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell8_4 : TagCell := (smallTagPlans[7]'(by decide))[3]'(by decide)
private abbrev smallLine8_4 : SmallLine := ⟨3932160000, 17598513152, 726495, 975905⟩
private theorem smallPay8_4 : smallCell8_4.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_4.paid_of_line smallBand8 (3573921/100000000) smallLine8_4
  · apply smallLine8_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell8_5 : TagCell := (smallTagPlans[7]'(by decide))[4]'(by decide)
private abbrev smallLine8_5 : SmallLine := ⟨983040000, 4423155712, 182595, 975905⟩
private theorem smallPay8_5 : smallCell8_5.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_5.paid_of_line smallBand8 (3573921/100000000) smallLine8_5
  · apply smallLine8_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell8_6 : TagCell := (smallTagPlans[7]'(by decide))[5]'(by decide)
private abbrev smallLine8_6 : SmallLine := ⟨1310720000, 5928910848, 244755, 975905⟩
private theorem smallPay8_6 : smallCell8_6.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_6.paid_of_line smallBand8 (3573921/100000000) smallLine8_6
  · apply smallLine8_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell8_7 : TagCell := (smallTagPlans[7]'(by decide))[6]'(by decide)
private abbrev smallLine8_7 : SmallLine := ⟨393216000, 1788084224, 73815, 975905⟩
private theorem smallPay8_7 : smallCell8_7.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_7.paid_of_line smallBand8 (3573921/100000000) smallLine8_7
  · apply smallLine8_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell8_8 : TagCell := (smallTagPlans[7]'(by decide))[7]'(by decide)
private abbrev smallLine8_8 : SmallLine := ⟨3932160000, 17974951936, 742035, 975905⟩
private theorem smallPay8_8 : smallCell8_8.Paid smallBand8 (3573921/100000000) := by
  apply smallCell8_8.paid_of_line smallBand8 (3573921/100000000) smallLine8_8
  · apply smallLine8_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow8 : tagRowPaid (lowRows[7]'(by decide), smallTagPlans[7]'(by decide)) = true := by
  change (smallTagPlans[7]'(by decide)).all (fun c => decide (c.Paid smallBand8 (3573921/100000000))) = true
  exact allCons (decide_eq_true smallPay8_1) (allCons (decide_eq_true smallPay8_2) (allCons (decide_eq_true smallPay8_3) (allCons (decide_eq_true smallPay8_4) (allCons (decide_eq_true smallPay8_5) (allCons (decide_eq_true smallPay8_6) (allCons (decide_eq_true smallPay8_7) (allCons (decide_eq_true smallPay8_8) (rfl))))))))

private abbrev smallBand9 : BandRow := (lowRows[8]'(by decide)).band
private abbrev smallCell9_1 : TagCell := (smallTagPlans[8]'(by decide))[0]'(by decide)
private abbrev smallLine9_1 : SmallLine := ⟨20480000, 94109696, 3885, 975905⟩
private theorem smallPay9_1 : smallCell9_1.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_1.paid_of_line smallBand9 (3377457/100000000) smallLine9_1
  · apply smallLine9_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell9_2 : TagCell := (smallTagPlans[8]'(by decide))[1]'(by decide)
private abbrev smallLine9_2 : SmallLine := ⟨3932160000, 18163171328, 749805, 975905⟩
private theorem smallPay9_2 : smallCell9_2.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_2.paid_of_line smallBand9 (3377457/100000000) smallLine9_2
  · apply smallLine9_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell9_3 : TagCell := (smallTagPlans[8]'(by decide))[2]'(by decide)
private abbrev smallLine9_3 : SmallLine := ⟨1966080000, 9128640512, 376845, 975905⟩
private theorem smallPay9_3 : smallCell9_3.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_3.paid_of_line smallBand9 (3377457/100000000) smallLine9_3
  · apply smallLine9_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell9_4 : TagCell := (smallTagPlans[8]'(by decide))[3]'(by decide)
private abbrev smallLine9_4 : SmallLine := ⟨262144000, 1223426048, 50505, 975905⟩
private theorem smallPay9_4 : smallCell9_4.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_4.paid_of_line smallBand9 (3377457/100000000) smallLine9_4
  · apply smallLine9_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell9_5 : TagCell := (smallTagPlans[8]'(by decide))[4]'(by decide)
private abbrev smallLine9_5 : SmallLine := ⟨983040000, 4611375104, 190365, 975905⟩
private theorem smallPay9_5 : smallCell9_5.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_5.paid_of_line smallBand9 (3377457/100000000) smallLine9_5
  · apply smallLine9_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell9_6 : TagCell := (smallTagPlans[8]'(by decide))[5]'(by decide)
private abbrev smallLine9_6 : SmallLine := ⟨3932160000, 18539610112, 765345, 975905⟩
private theorem smallPay9_6 : smallCell9_6.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_6.paid_of_line smallBand9 (3377457/100000000) smallLine9_6
  · apply smallLine9_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell9_7 : TagCell := (smallTagPlans[8]'(by decide))[6]'(by decide)
private abbrev smallLine9_7 : SmallLine := ⟨655360000, 3105619968, 128205, 975905⟩
private theorem smallPay9_7 : smallCell9_7.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_7.paid_of_line smallBand9 (3377457/100000000) smallLine9_7
  · apply smallLine9_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell9_8 : TagCell := (smallTagPlans[8]'(by decide))[7]'(by decide)
private abbrev smallLine9_8 : SmallLine := ⟨3932160000, 18727829504, 773115, 975905⟩
private theorem smallPay9_8 : smallCell9_8.Paid smallBand9 (3377457/100000000) := by
  apply smallCell9_8.paid_of_line smallBand9 (3377457/100000000) smallLine9_8
  · apply smallLine9_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow9 : tagRowPaid (lowRows[8]'(by decide), smallTagPlans[8]'(by decide)) = true := by
  change (smallTagPlans[8]'(by decide)).all (fun c => decide (c.Paid smallBand9 (3377457/100000000))) = true
  exact allCons (decide_eq_true smallPay9_1) (allCons (decide_eq_true smallPay9_2) (allCons (decide_eq_true smallPay9_3) (allCons (decide_eq_true smallPay9_4) (allCons (decide_eq_true smallPay9_5) (allCons (decide_eq_true smallPay9_6) (allCons (decide_eq_true smallPay9_7) (allCons (decide_eq_true smallPay9_8) (rfl))))))))

private abbrev smallBand10 : BandRow := (lowRows[9]'(by decide)).band
private abbrev smallCell10_1 : TagCell := (smallTagPlans[9]'(by decide))[0]'(by decide)
private abbrev smallLine10_1 : SmallLine := ⟨19660800, 94109696, 3885, 975905⟩
private theorem smallPay10_1 : smallCell10_1.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_1.paid_of_line smallBand10 (2861807/100000000) smallLine10_1
  · apply smallLine10_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell10_2 : TagCell := (smallTagPlans[9]'(by decide))[1]'(by decide)
private abbrev smallLine10_2 : SmallLine := ⟨1310720000, 6305349632, 260295, 975905⟩
private theorem smallPay10_2 : smallCell10_2.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_2.paid_of_line smallBand10 (2861807/100000000) smallLine10_2
  · apply smallLine10_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell10_3 : TagCell := (smallTagPlans[9]'(by decide))[2]'(by decide)
private abbrev smallLine10_3 : SmallLine := ⟨1966080000, 9505079296, 392385, 975905⟩
private theorem smallPay10_3 : smallCell10_3.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_3.paid_of_line smallBand10 (2861807/100000000) smallLine10_3
  · apply smallLine10_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell10_4 : TagCell := (smallTagPlans[9]'(by decide))[3]'(by decide)
private abbrev smallLine10_4 : SmallLine := ⟨3932160000, 19104268288, 788655, 975905⟩
private theorem smallPay10_4 : smallCell10_4.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_4.paid_of_line smallBand10 (2861807/100000000) smallLine10_4
  · apply smallLine10_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell10_5 : TagCell := (smallTagPlans[9]'(by decide))[4]'(by decide)
private abbrev smallLine10_5 : SmallLine := ⟨327680000, 1599864832, 66045, 975905⟩
private theorem smallPay10_5 : smallCell10_5.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_5.paid_of_line smallBand10 (2861807/100000000) smallLine10_5
  · apply smallLine10_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell10_6 : TagCell := (smallTagPlans[9]'(by decide))[5]'(by decide)
private abbrev smallLine10_6 : SmallLine := ⟨786432000, 3858497536, 159285, 975905⟩
private theorem smallPay10_6 : smallCell10_6.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_6.paid_of_line smallBand10 (2861807/100000000) smallLine10_6
  · apply smallLine10_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell10_7 : TagCell := (smallTagPlans[9]'(by decide))[6]'(by decide)
private abbrev smallLine10_7 : SmallLine := ⟨1966080000, 9693298688, 400155, 975905⟩
private theorem smallPay10_7 : smallCell10_7.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_7.paid_of_line smallBand10 (2861807/100000000) smallLine10_7
  · apply smallLine10_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell10_8 : TagCell := (smallTagPlans[9]'(by decide))[7]'(by decide)
private abbrev smallLine10_8 : SmallLine := ⟨1310720000, 6493569024, 268065, 975905⟩
private theorem smallPay10_8 : smallCell10_8.Paid smallBand10 (2861807/100000000) := by
  apply smallCell10_8.paid_of_line smallBand10 (2861807/100000000) smallLine10_8
  · apply smallLine10_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow10 : tagRowPaid (lowRows[9]'(by decide), smallTagPlans[9]'(by decide)) = true := by
  change (smallTagPlans[9]'(by decide)).all (fun c => decide (c.Paid smallBand10 (2861807/100000000))) = true
  exact allCons (decide_eq_true smallPay10_1) (allCons (decide_eq_true smallPay10_2) (allCons (decide_eq_true smallPay10_3) (allCons (decide_eq_true smallPay10_4) (allCons (decide_eq_true smallPay10_5) (allCons (decide_eq_true smallPay10_6) (allCons (decide_eq_true smallPay10_7) (allCons (decide_eq_true smallPay10_8) (rfl))))))))

private abbrev smallBand11 : BandRow := (lowRows[10]'(by decide)).band
private abbrev smallCell11_1 : TagCell := (smallTagPlans[10]'(by decide))[0]'(by decide)
private abbrev smallLine11_1 : SmallLine := ⟨245760000, 1223426048, 50505, 975905⟩
private theorem smallPay11_1 : smallCell11_1.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_1.paid_of_line smallBand11 (645541/25000000) smallLine11_1
  · apply smallLine11_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_2 : TagCell := (smallTagPlans[10]'(by decide))[1]'(by decide)
private abbrev smallLine11_2 : SmallLine := ⟨3932160000, 19668926464, 811965, 975905⟩
private theorem smallPay11_2 : smallCell11_2.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_2.paid_of_line smallBand11 (645541/25000000) smallLine11_2
  · apply smallLine11_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_3 : TagCell := (smallTagPlans[10]'(by decide))[2]'(by decide)
private abbrev smallLine11_3 : SmallLine := ⟨131072000, 658767872, 27195, 975905⟩
private theorem smallPay11_3 : smallCell11_3.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_3.paid_of_line smallBand11 (645541/25000000) smallLine11_3
  · apply smallLine11_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_4 : TagCell := (smallTagPlans[10]'(by decide))[3]'(by decide)
private abbrev smallLine11_4 : SmallLine := ⟨3932160000, 19857145856, 819735, 975905⟩
private theorem smallPay11_4 : smallCell11_4.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_4.paid_of_line smallBand11 (645541/25000000) smallLine11_4
  · apply smallLine11_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_5 : TagCell := (smallTagPlans[10]'(by decide))[4]'(by decide)
private abbrev smallLine11_5 : SmallLine := ⟨983040000, 4987813888, 205905, 975905⟩
private theorem smallPay11_5 : smallCell11_5.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_5.paid_of_line smallBand11 (645541/25000000) smallLine11_5
  · apply smallLine11_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_6 : TagCell := (smallTagPlans[10]'(by decide))[5]'(by decide)
private abbrev smallLine11_6 : SmallLine := ⟨1310720000, 6681788416, 275835, 975905⟩
private theorem smallPay11_6 : smallCell11_6.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_6.paid_of_line smallBand11 (645541/25000000) smallLine11_6
  · apply smallLine11_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_7 : TagCell := (smallTagPlans[10]'(by decide))[6]'(by decide)
private abbrev smallLine11_7 : SmallLine := ⟨1966080000, 10069737472, 415695, 975905⟩
private theorem smallPay11_7 : smallCell11_7.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_7.paid_of_line smallBand11 (645541/25000000) smallLine11_7
  · apply smallLine11_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_8 : TagCell := (smallTagPlans[10]'(by decide))[7]'(by decide)
private abbrev smallLine11_8 : SmallLine := ⟨786432000, 4046716928, 167055, 975905⟩
private theorem smallPay11_8 : smallCell11_8.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_8.paid_of_line smallBand11 (645541/25000000) smallLine11_8
  · apply smallLine11_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_9 : TagCell := (smallTagPlans[10]'(by decide))[8]'(by decide)
private abbrev smallLine11_9 : SmallLine := ⟨163840000, 846987264, 34965, 975905⟩
private theorem smallPay11_9 : smallCell11_9.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_9.paid_of_line smallBand11 (645541/25000000) smallLine11_9
  · apply smallLine11_9.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_10 : TagCell := (smallTagPlans[10]'(by decide))[9]'(by decide)
private abbrev smallLine11_10 : SmallLine := ⟨3932160000, 20421804032, 843045, 975905⟩
private theorem smallPay11_10 : smallCell11_10.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_10.paid_of_line smallBand11 (645541/25000000) smallLine11_10
  · apply smallLine11_10.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_11 : TagCell := (smallTagPlans[10]'(by decide))[10]'(by decide)
private abbrev smallLine11_11 : SmallLine := ⟨1966080000, 10257956864, 423465, 975905⟩
private theorem smallPay11_11 : smallCell11_11.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_11.paid_of_line smallBand11 (645541/25000000) smallLine11_11
  · apply smallLine11_11.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_12 : TagCell := (smallTagPlans[10]'(by decide))[11]'(by decide)
private abbrev smallLine11_12 : SmallLine := ⟨1310720000, 6870007808, 283605, 975905⟩
private theorem smallPay11_12 : smallCell11_12.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_12.paid_of_line smallBand11 (645541/25000000) smallLine11_12
  · apply smallLine11_12.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_13 : TagCell := (smallTagPlans[10]'(by decide))[12]'(by decide)
private abbrev smallLine11_13 : SmallLine := ⟨196608000, 1035206656, 42735, 975905⟩
private theorem smallPay11_13 : smallCell11_13.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_13.paid_of_line smallBand11 (645541/25000000) smallLine11_13
  · apply smallLine11_13.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_14 : TagCell := (smallTagPlans[10]'(by decide))[13]'(by decide)
private abbrev smallLine11_14 : SmallLine := ⟨3932160000, 20798242816, 858585, 975905⟩
private theorem smallPay11_14 : smallCell11_14.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_14.paid_of_line smallBand11 (645541/25000000) smallLine11_14
  · apply smallLine11_14.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_15 : TagCell := (smallTagPlans[10]'(by decide))[14]'(by decide)
private abbrev smallLine11_15 : SmallLine := ⟨655360000, 3482058752, 143745, 975905⟩
private theorem smallPay11_15 : smallCell11_15.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_15.paid_of_line smallBand11 (645541/25000000) smallLine11_15
  · apply smallLine11_15.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell11_16 : TagCell := (smallTagPlans[10]'(by decide))[15]'(by decide)
private abbrev smallLine11_16 : SmallLine := ⟨3932160000, 20986462208, 866355, 975905⟩
private theorem smallPay11_16 : smallCell11_16.Paid smallBand11 (645541/25000000) := by
  apply smallCell11_16.paid_of_line smallBand11 (645541/25000000) smallLine11_16
  · apply smallLine11_16.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow11 : tagRowPaid (lowRows[10]'(by decide), smallTagPlans[10]'(by decide)) = true := by
  change (smallTagPlans[10]'(by decide)).all (fun c => decide (c.Paid smallBand11 (645541/25000000))) = true
  exact allCons (decide_eq_true smallPay11_1) (allCons (decide_eq_true smallPay11_2) (allCons (decide_eq_true smallPay11_3) (allCons (decide_eq_true smallPay11_4) (allCons (decide_eq_true smallPay11_5) (allCons (decide_eq_true smallPay11_6) (allCons (decide_eq_true smallPay11_7) (allCons (decide_eq_true smallPay11_8) (allCons (decide_eq_true smallPay11_9) (allCons (decide_eq_true smallPay11_10) (allCons (decide_eq_true smallPay11_11) (allCons (decide_eq_true smallPay11_12) (allCons (decide_eq_true smallPay11_13) (allCons (decide_eq_true smallPay11_14) (allCons (decide_eq_true smallPay11_15) (allCons (decide_eq_true smallPay11_16) (rfl))))))))))))))))

private abbrev smallBand12 : BandRow := (lowRows[11]'(by decide)).band
private abbrev smallCell12_1 : TagCell := (smallTagPlans[11]'(by decide))[0]'(by decide)
private abbrev smallLine12_1 : SmallLine := ⟨122880000, 658767872, 27195, 975905⟩
private theorem smallPay12_1 : smallCell12_1.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_1.paid_of_line smallBand12 (920643/50000000) smallLine12_1
  · apply smallLine12_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_2 : TagCell := (smallTagPlans[11]'(by decide))[1]'(by decide)
private abbrev smallLine12_2 : SmallLine := ⟨52428800, 282329088, 11655, 975905⟩
private theorem smallPay12_2 : smallCell12_2.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_2.paid_of_line smallBand12 (920643/50000000) smallLine12_2
  · apply smallLine12_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_3 : TagCell := (smallTagPlans[11]'(by decide))[2]'(by decide)
private abbrev smallLine12_3 : SmallLine := ⟨1966080000, 10634395648, 439005, 975905⟩
private theorem smallPay12_3 : smallCell12_3.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_3.paid_of_line smallBand12 (920643/50000000) smallLine12_3
  · apply smallLine12_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_4 : TagCell := (smallTagPlans[11]'(by decide))[3]'(by decide)
private abbrev smallLine12_4 : SmallLine := ⟨3932160000, 21362900992, 881895, 975905⟩
private theorem smallPay12_4 : smallCell12_4.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_4.paid_of_line smallBand12 (920643/50000000) smallLine12_4
  · apply smallLine12_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_5 : TagCell := (smallTagPlans[11]'(by decide))[4]'(by decide)
private abbrev smallLine12_5 : SmallLine := ⟨327680000, 1788084224, 73815, 975905⟩
private theorem smallPay12_5 : smallCell12_5.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_5.paid_of_line smallBand12 (920643/50000000) smallLine12_5
  · apply smallLine12_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_6 : TagCell := (smallTagPlans[11]'(by decide))[5]'(by decide)
private abbrev smallLine12_6 : SmallLine := ⟨3932160000, 21551120384, 889665, 975905⟩
private theorem smallPay12_6 : smallCell12_6.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_6.paid_of_line smallBand12 (920643/50000000) smallLine12_6
  · apply smallLine12_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_7 : TagCell := (smallTagPlans[11]'(by decide))[6]'(by decide)
private abbrev smallLine12_7 : SmallLine := ⟨393216000, 2164523008, 89355, 975905⟩
private theorem smallPay12_7 : smallCell12_7.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_7.paid_of_line smallBand12 (920643/50000000) smallLine12_7
  · apply smallLine12_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_8 : TagCell := (smallTagPlans[11]'(by decide))[7]'(by decide)
private abbrev smallLine12_8 : SmallLine := ⟨1310720000, 7246446592, 299145, 975905⟩
private theorem smallPay12_8 : smallCell12_8.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_8.paid_of_line smallBand12 (920643/50000000) smallLine12_8
  · apply smallLine12_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_9 : TagCell := (smallTagPlans[11]'(by decide))[8]'(by decide)
private abbrev smallLine12_9 : SmallLine := ⟨491520000, 2729181184, 112665, 975905⟩
private theorem smallPay12_9 : smallCell12_9.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_9.paid_of_line smallBand12 (920643/50000000) smallLine12_9
  · apply smallLine12_9.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_10 : TagCell := (smallTagPlans[11]'(by decide))[9]'(by decide)
private abbrev smallLine12_10 : SmallLine := ⟨3932160000, 21927559168, 905205, 975905⟩
private theorem smallPay12_10 : smallCell12_10.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_10.paid_of_line smallBand12 (920643/50000000) smallLine12_10
  · apply smallLine12_10.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_11 : TagCell := (smallTagPlans[11]'(by decide))[10]'(by decide)
private abbrev smallLine12_11 : SmallLine := ⟨655360000, 3670278144, 151515, 975905⟩
private theorem smallPay12_11 : smallCell12_11.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_11.paid_of_line smallBand12 (920643/50000000) smallLine12_11
  · apply smallLine12_11.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_12 : TagCell := (smallTagPlans[11]'(by decide))[11]'(by decide)
private abbrev smallLine12_12 : SmallLine := ⟨786432000, 4423155712, 182595, 975905⟩
private theorem smallPay12_12 : smallCell12_12.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_12.paid_of_line smallBand12 (920643/50000000) smallLine12_12
  · apply smallLine12_12.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_13 : TagCell := (smallTagPlans[11]'(by decide))[12]'(by decide)
private abbrev smallLine12_13 : SmallLine := ⟨983040000, 5552472064, 229215, 975905⟩
private theorem smallPay12_13 : smallCell12_13.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_13.paid_of_line smallBand12 (920643/50000000) smallLine12_13
  · apply smallLine12_13.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_14 : TagCell := (smallTagPlans[11]'(by decide))[13]'(by decide)
private abbrev smallLine12_14 : SmallLine := ⟨1310720000, 7434665984, 306915, 975905⟩
private theorem smallPay12_14 : smallCell12_14.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_14.paid_of_line smallBand12 (920643/50000000) smallLine12_14
  · apply smallLine12_14.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_15 : TagCell := (smallTagPlans[11]'(by decide))[14]'(by decide)
private abbrev smallLine12_15 : SmallLine := ⟨1966080000, 11199053824, 462315, 975905⟩
private theorem smallPay12_15 : smallCell12_15.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_15.paid_of_line smallBand12 (920643/50000000) smallLine12_15
  · apply smallLine12_15.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell12_16 : TagCell := (smallTagPlans[11]'(by decide))[15]'(by decide)
private abbrev smallLine12_16 : SmallLine := ⟨3932160000, 22492217344, 928515, 975905⟩
private theorem smallPay12_16 : smallCell12_16.Paid smallBand12 (920643/50000000) := by
  apply smallCell12_16.paid_of_line smallBand12 (920643/50000000) smallLine12_16
  · apply smallLine12_16.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow12 : tagRowPaid (lowRows[11]'(by decide), smallTagPlans[11]'(by decide)) = true := by
  change (smallTagPlans[11]'(by decide)).all (fun c => decide (c.Paid smallBand12 (920643/50000000))) = true
  exact allCons (decide_eq_true smallPay12_1) (allCons (decide_eq_true smallPay12_2) (allCons (decide_eq_true smallPay12_3) (allCons (decide_eq_true smallPay12_4) (allCons (decide_eq_true smallPay12_5) (allCons (decide_eq_true smallPay12_6) (allCons (decide_eq_true smallPay12_7) (allCons (decide_eq_true smallPay12_8) (allCons (decide_eq_true smallPay12_9) (allCons (decide_eq_true smallPay12_10) (allCons (decide_eq_true smallPay12_11) (allCons (decide_eq_true smallPay12_12) (allCons (decide_eq_true smallPay12_13) (allCons (decide_eq_true smallPay12_14) (allCons (decide_eq_true smallPay12_15) (allCons (decide_eq_true smallPay12_16) (rfl))))))))))))))))

private abbrev smallBand13 : BandRow := (lowRows[12]'(by decide)).band
private abbrev smallCell13_1 : TagCell := (smallTagPlans[12]'(by decide))[0]'(by decide)
private abbrev smallLine13_1 : SmallLine := ⟨16384000, 94109696, 3885, 975905⟩
private theorem smallPay13_1 : smallCell13_1.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_1.paid_of_line smallBand13 (269733/20000000) smallLine13_1
  · apply smallLine13_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_2 : TagCell := (smallTagPlans[12]'(by decide))[1]'(by decide)
private abbrev smallLine13_2 : SmallLine := ⟨3932160000, 22680436736, 936285, 975905⟩
private theorem smallPay13_2 : smallCell13_2.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_2.paid_of_line smallBand13 (269733/20000000) smallLine13_2
  · apply smallLine13_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_3 : TagCell := (smallTagPlans[12]'(by decide))[2]'(by decide)
private abbrev smallLine13_3 : SmallLine := ⟨1966080000, 11387273216, 470085, 975905⟩
private theorem smallPay13_3 : smallCell13_3.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_3.paid_of_line smallBand13 (269733/20000000) smallLine13_3
  · apply smallLine13_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_4 : TagCell := (smallTagPlans[12]'(by decide))[3]'(by decide)
private abbrev smallLine13_4 : SmallLine := ⟨1310720000, 7622885376, 314685, 975905⟩
private theorem smallPay13_4 : smallCell13_4.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_4.paid_of_line smallBand13 (269733/20000000) smallLine13_4
  · apply smallLine13_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_5 : TagCell := (smallTagPlans[12]'(by decide))[4]'(by decide)
private abbrev smallLine13_5 : SmallLine := ⟨983040000, 5740691456, 236985, 975905⟩
private theorem smallPay13_5 : smallCell13_5.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_5.paid_of_line smallBand13 (269733/20000000) smallLine13_5
  · apply smallLine13_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_6 : TagCell := (smallTagPlans[12]'(by decide))[5]'(by decide)
private abbrev smallLine13_6 : SmallLine := ⟨786432000, 4611375104, 190365, 975905⟩
private theorem smallPay13_6 : smallCell13_6.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_6.paid_of_line smallBand13 (269733/20000000) smallLine13_6
  · apply smallLine13_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_7 : TagCell := (smallTagPlans[12]'(by decide))[6]'(by decide)
private abbrev smallLine13_7 : SmallLine := ⟨655360000, 3858497536, 159285, 975905⟩
private theorem smallPay13_7 : smallCell13_7.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_7.paid_of_line smallBand13 (269733/20000000) smallLine13_7
  · apply smallLine13_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_8 : TagCell := (smallTagPlans[12]'(by decide))[7]'(by decide)
private abbrev smallLine13_8 : SmallLine := ⟨3932160000, 23245094912, 959595, 975905⟩
private theorem smallPay13_8 : smallCell13_8.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_8.paid_of_line smallBand13 (269733/20000000) smallLine13_8
  · apply smallLine13_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_9 : TagCell := (smallTagPlans[12]'(by decide))[8]'(by decide)
private abbrev smallLine13_9 : SmallLine := ⟨491520000, 2917400576, 120435, 975905⟩
private theorem smallPay13_9 : smallCell13_9.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_9.paid_of_line smallBand13 (269733/20000000) smallLine13_9
  · apply smallLine13_9.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_10 : TagCell := (smallTagPlans[12]'(by decide))[9]'(by decide)
private abbrev smallLine13_10 : SmallLine := ⟨1310720000, 7811104768, 322455, 975905⟩
private theorem smallPay13_10 : smallCell13_10.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_10.paid_of_line smallBand13 (269733/20000000) smallLine13_10
  · apply smallLine13_10.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_11 : TagCell := (smallTagPlans[12]'(by decide))[10]'(by decide)
private abbrev smallLine13_11 : SmallLine := ⟨15728640, 94109696, 3885, 975905⟩
private theorem smallPay13_11 : smallCell13_11.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_11.paid_of_line smallBand13 (269733/20000000) smallLine13_11
  · apply smallLine13_11.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_12 : TagCell := (smallTagPlans[12]'(by decide))[11]'(by decide)
private abbrev smallLine13_12 : SmallLine := ⟨3932160000, 23621533696, 975135, 975905⟩
private theorem smallPay13_12 : smallCell13_12.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_12.paid_of_line smallBand13 (269733/20000000) smallLine13_12
  · apply smallLine13_12.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_13 : TagCell := (smallTagPlans[12]'(by decide))[12]'(by decide)
private abbrev smallLine13_13 : SmallLine := ⟨327680000, 1976303616, 81585, 975905⟩
private theorem smallPay13_13 : smallCell13_13.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_13.paid_of_line smallBand13 (269733/20000000) smallLine13_13
  · apply smallLine13_13.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_14 : TagCell := (smallTagPlans[12]'(by decide))[13]'(by decide)
private abbrev smallLine13_14 : SmallLine := ⟨3932160000, 23809753088, 982905, 975905⟩
private theorem smallPay13_14 : smallCell13_14.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_14.paid_of_line smallBand13 (269733/20000000) smallLine13_14
  · apply smallLine13_14.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_15 : TagCell := (smallTagPlans[12]'(by decide))[14]'(by decide)
private abbrev smallLine13_15 : SmallLine := ⟨1966080000, 11951931392, 493395, 975905⟩
private theorem smallPay13_15 : smallCell13_15.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_15.paid_of_line smallBand13 (269733/20000000) smallLine13_15
  · apply smallLine13_15.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell13_16 : TagCell := (smallTagPlans[12]'(by decide))[15]'(by decide)
private abbrev smallLine13_16 : SmallLine := ⟨262144000, 1599864832, 66045, 975905⟩
private theorem smallPay13_16 : smallCell13_16.Paid smallBand13 (269733/20000000) := by
  apply smallCell13_16.paid_of_line smallBand13 (269733/20000000) smallLine13_16
  · apply smallLine13_16.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow13 : tagRowPaid (lowRows[12]'(by decide), smallTagPlans[12]'(by decide)) = true := by
  change (smallTagPlans[12]'(by decide)).all (fun c => decide (c.Paid smallBand13 (269733/20000000))) = true
  exact allCons (decide_eq_true smallPay13_1) (allCons (decide_eq_true smallPay13_2) (allCons (decide_eq_true smallPay13_3) (allCons (decide_eq_true smallPay13_4) (allCons (decide_eq_true smallPay13_5) (allCons (decide_eq_true smallPay13_6) (allCons (decide_eq_true smallPay13_7) (allCons (decide_eq_true smallPay13_8) (allCons (decide_eq_true smallPay13_9) (allCons (decide_eq_true smallPay13_10) (allCons (decide_eq_true smallPay13_11) (allCons (decide_eq_true smallPay13_12) (allCons (decide_eq_true smallPay13_13) (allCons (decide_eq_true smallPay13_14) (allCons (decide_eq_true smallPay13_15) (allCons (decide_eq_true smallPay13_16) (rfl))))))))))))))))

private abbrev smallBand14 : BandRow := (lowRows[13]'(by decide)).band
private abbrev smallCell14_1 : TagCell := (smallTagPlans[13]'(by decide))[0]'(by decide)
private abbrev smallLine14_1 : SmallLine := ⟨15360000, 94109696, 3885, 975905⟩
private theorem smallPay14_1 : smallCell14_1.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_1.paid_of_line smallBand14 (1008489/100000000) smallLine14_1
  · apply smallLine14_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_2 : TagCell := (smallTagPlans[13]'(by decide))[1]'(by decide)
private abbrev smallLine14_2 : SmallLine := ⟨3932160000, 24186191872, 998445, 975905⟩
private theorem smallPay14_2 : smallCell14_2.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_2.paid_of_line smallBand14 (1008489/100000000) smallLine14_2
  · apply smallLine14_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_3 : TagCell := (smallTagPlans[13]'(by decide))[2]'(by decide)
private abbrev smallLine14_3 : SmallLine := ⟨655360000, 4046716928, 167055, 975905⟩
private theorem smallPay14_3 : smallCell14_3.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_3.paid_of_line smallBand14 (1008489/100000000) smallLine14_3
  · apply smallLine14_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_4 : TagCell := (smallTagPlans[13]'(by decide))[3]'(by decide)
private abbrev smallLine14_4 : SmallLine := ⟨3932160000, 24374411264, 1006215, 975905⟩
private theorem smallPay14_4 : smallCell14_4.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_4.paid_of_line smallBand14 (1008489/100000000) smallLine14_4
  · apply smallLine14_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_5 : TagCell := (smallTagPlans[13]'(by decide))[4]'(by decide)
private abbrev smallLine14_5 : SmallLine := ⟨196608000, 1223426048, 50505, 975905⟩
private theorem smallPay14_5 : smallCell14_5.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_5.paid_of_line smallBand14 (1008489/100000000) smallLine14_5
  · apply smallLine14_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_6 : TagCell := (smallTagPlans[13]'(by decide))[5]'(by decide)
private abbrev smallLine14_6 : SmallLine := ⟨1310720000, 8187543552, 337995, 975905⟩
private theorem smallPay14_6 : smallCell14_6.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_6.paid_of_line smallBand14 (1008489/100000000) smallLine14_6
  · apply smallLine14_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_7 : TagCell := (smallTagPlans[13]'(by decide))[6]'(by decide)
private abbrev smallLine14_7 : SmallLine := ⟨1966080000, 12328370176, 508935, 975905⟩
private theorem smallPay14_7 : smallCell14_7.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_7.paid_of_line smallBand14 (1008489/100000000) smallLine14_7
  · apply smallLine14_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_8 : TagCell := (smallTagPlans[13]'(by decide))[7]'(by decide)
private abbrev smallLine14_8 : SmallLine := ⟨3932160000, 24750850048, 1021755, 975905⟩
private theorem smallPay14_8 : smallCell14_8.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_8.paid_of_line smallBand14 (1008489/100000000) smallLine14_8
  · apply smallLine14_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_9 : TagCell := (smallTagPlans[13]'(by decide))[8]'(by decide)
private abbrev smallLine14_9 : SmallLine := ⟨163840000, 1035206656, 42735, 975905⟩
private theorem smallPay14_9 : smallCell14_9.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_9.paid_of_line smallBand14 (1008489/100000000) smallLine14_9
  · apply smallLine14_9.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_10 : TagCell := (smallTagPlans[13]'(by decide))[9]'(by decide)
private abbrev smallLine14_10 : SmallLine := ⟨786432000, 4987813888, 205905, 975905⟩
private theorem smallPay14_10 : smallCell14_10.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_10.paid_of_line smallBand14 (1008489/100000000) smallLine14_10
  · apply smallLine14_10.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_11 : TagCell := (smallTagPlans[13]'(by decide))[10]'(by decide)
private abbrev smallLine14_11 : SmallLine := ⟨1966080000, 12516589568, 516705, 975905⟩
private theorem smallPay14_11 : smallCell14_11.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_11.paid_of_line smallBand14 (1008489/100000000) smallLine14_11
  · apply smallLine14_11.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_12 : TagCell := (smallTagPlans[13]'(by decide))[11]'(by decide)
private abbrev smallLine14_12 : SmallLine := ⟨1310720000, 8375762944, 345765, 975905⟩
private theorem smallPay14_12 : smallCell14_12.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_12.paid_of_line smallBand14 (1008489/100000000) smallLine14_12
  · apply smallLine14_12.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_13 : TagCell := (smallTagPlans[13]'(by decide))[12]'(by decide)
private abbrev smallLine14_13 : SmallLine := ⟨983040000, 6305349632, 260295, 975905⟩
private theorem smallPay14_13 : smallCell14_13.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_13.paid_of_line smallBand14 (1008489/100000000) smallLine14_13
  · apply smallLine14_13.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_14 : TagCell := (smallTagPlans[13]'(by decide))[13]'(by decide)
private abbrev smallLine14_14 : SmallLine := ⟨3932160000, 25315508224, 1045065, 975905⟩
private theorem smallPay14_14 : smallCell14_14.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_14.paid_of_line smallBand14 (1008489/100000000) smallLine14_14
  · apply smallLine14_14.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_15 : TagCell := (smallTagPlans[13]'(by decide))[14]'(by decide)
private abbrev smallLine14_15 : SmallLine := ⟨131072000, 846987264, 34965, 975905⟩
private theorem smallPay14_15 : smallCell14_15.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_15.paid_of_line smallBand14 (1008489/100000000) smallLine14_15
  · apply smallLine14_15.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_16 : TagCell := (smallTagPlans[13]'(by decide))[15]'(by decide)
private abbrev smallLine14_16 : SmallLine := ⟨3932160000, 25503727616, 1052835, 975905⟩
private theorem smallPay14_16 : smallCell14_16.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_16.paid_of_line smallBand14 (1008489/100000000) smallLine14_16
  · apply smallLine14_16.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_17 : TagCell := (smallTagPlans[13]'(by decide))[16]'(by decide)
private abbrev smallLine14_17 : SmallLine := ⟨245760000, 1599864832, 66045, 975905⟩
private theorem smallPay14_17 : smallCell14_17.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_17.paid_of_line smallBand14 (1008489/100000000) smallLine14_17
  · apply smallLine14_17.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_18 : TagCell := (smallTagPlans[13]'(by decide))[17]'(by decide)
private abbrev smallLine14_18 : SmallLine := ⟨1310720000, 8563982336, 353535, 975905⟩
private theorem smallPay14_18 : smallCell14_18.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_18.paid_of_line smallBand14 (1008489/100000000) smallLine14_18
  · apply smallLine14_18.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_19 : TagCell := (smallTagPlans[13]'(by decide))[18]'(by decide)
private abbrev smallLine14_19 : SmallLine := ⟨1966080000, 12893028352, 532245, 975905⟩
private theorem smallPay14_19 : smallCell14_19.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_19.paid_of_line smallBand14 (1008489/100000000) smallLine14_19
  · apply smallLine14_19.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_20 : TagCell := (smallTagPlans[13]'(by decide))[19]'(by decide)
private abbrev smallLine14_20 : SmallLine := ⟨157286400, 1035206656, 42735, 975905⟩
private theorem smallPay14_20 : smallCell14_20.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_20.paid_of_line smallBand14 (1008489/100000000) smallLine14_20
  · apply smallLine14_20.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_21 : TagCell := (smallTagPlans[13]'(by decide))[20]'(by decide)
private abbrev smallLine14_21 : SmallLine := ⟨327680000, 2164523008, 89355, 975905⟩
private theorem smallPay14_21 : smallCell14_21.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_21.paid_of_line smallBand14 (1008489/100000000) smallLine14_21
  · apply smallLine14_21.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_22 : TagCell := (smallTagPlans[13]'(by decide))[21]'(by decide)
private abbrev smallLine14_22 : SmallLine := ⟨3932160000, 26068385792, 1076145, 975905⟩
private theorem smallPay14_22 : smallCell14_22.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_22.paid_of_line smallBand14 (1008489/100000000) smallLine14_22
  · apply smallLine14_22.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_23 : TagCell := (smallTagPlans[13]'(by decide))[22]'(by decide)
private abbrev smallLine14_23 : SmallLine := ⟨1966080000, 13081247744, 540015, 975905⟩
private theorem smallPay14_23 : smallCell14_23.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_23.paid_of_line smallBand14 (1008489/100000000) smallLine14_23
  · apply smallLine14_23.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell14_24 : TagCell := (smallTagPlans[13]'(by decide))[23]'(by decide)
private abbrev smallLine14_24 : SmallLine := ⟨1310720000, 8752201728, 361305, 975905⟩
private theorem smallPay14_24 : smallCell14_24.Paid smallBand14 (1008489/100000000) := by
  apply smallCell14_24.paid_of_line smallBand14 (1008489/100000000) smallLine14_24
  · apply smallLine14_24.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow14 : tagRowPaid (lowRows[13]'(by decide), smallTagPlans[13]'(by decide)) = true := by
  change (smallTagPlans[13]'(by decide)).all (fun c => decide (c.Paid smallBand14 (1008489/100000000))) = true
  exact allCons (decide_eq_true smallPay14_1) (allCons (decide_eq_true smallPay14_2) (allCons (decide_eq_true smallPay14_3) (allCons (decide_eq_true smallPay14_4) (allCons (decide_eq_true smallPay14_5) (allCons (decide_eq_true smallPay14_6) (allCons (decide_eq_true smallPay14_7) (allCons (decide_eq_true smallPay14_8) (allCons (decide_eq_true smallPay14_9) (allCons (decide_eq_true smallPay14_10) (allCons (decide_eq_true smallPay14_11) (allCons (decide_eq_true smallPay14_12) (allCons (decide_eq_true smallPay14_13) (allCons (decide_eq_true smallPay14_14) (allCons (decide_eq_true smallPay14_15) (allCons (decide_eq_true smallPay14_16) (allCons (decide_eq_true smallPay14_17) (allCons (decide_eq_true smallPay14_18) (allCons (decide_eq_true smallPay14_19) (allCons (decide_eq_true smallPay14_20) (allCons (decide_eq_true smallPay14_21) (allCons (decide_eq_true smallPay14_22) (allCons (decide_eq_true smallPay14_23) (allCons (decide_eq_true smallPay14_24) (rfl))))))))))))))))))))))))

private abbrev smallBand15 : BandRow := (lowRows[14]'(by decide)).band
private abbrev smallCell15_1 : TagCell := (smallTagPlans[14]'(by decide))[0]'(by decide)
private abbrev smallLine15_1 : SmallLine := ⟨98304000, 658767872, 27195, 975905⟩
private theorem smallPay15_1 : smallCell15_1.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_1.paid_of_line smallBand15 (385447/50000000) smallLine15_1
  · apply smallLine15_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_2 : TagCell := (smallTagPlans[14]'(by decide))[1]'(by decide)
private abbrev smallLine15_2 : SmallLine := ⟨3932160000, 26444824576, 1091685, 975905⟩
private theorem smallPay15_2 : smallCell15_2.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_2.paid_of_line smallBand15 (385447/50000000) smallLine15_2
  · apply smallLine15_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_3 : TagCell := (smallTagPlans[14]'(by decide))[2]'(by decide)
private abbrev smallLine15_3 : SmallLine := ⟨655360000, 4423155712, 182595, 975905⟩
private theorem smallPay15_3 : smallCell15_3.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_3.paid_of_line smallBand15 (385447/50000000) smallLine15_3
  · apply smallLine15_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_4 : TagCell := (smallTagPlans[14]'(by decide))[3]'(by decide)
private abbrev smallLine15_4 : SmallLine := ⟨3932160000, 26633043968, 1099455, 975905⟩
private theorem smallPay15_4 : smallCell15_4.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_4.paid_of_line smallBand15 (385447/50000000) smallLine15_4
  · apply smallLine15_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_5 : TagCell := (smallTagPlans[14]'(by decide))[4]'(by decide)
private abbrev smallLine15_5 : SmallLine := ⟨983040000, 6681788416, 275835, 975905⟩
private theorem smallPay15_5 : smallCell15_5.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_5.paid_of_line smallBand15 (385447/50000000) smallLine15_5
  · apply smallLine15_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_6 : TagCell := (smallTagPlans[14]'(by decide))[5]'(by decide)
private abbrev smallLine15_6 : SmallLine := ⟨262144000, 1788084224, 73815, 975905⟩
private theorem smallPay15_6 : smallCell15_6.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_6.paid_of_line smallBand15 (385447/50000000) smallLine15_6
  · apply smallLine15_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_7 : TagCell := (smallTagPlans[14]'(by decide))[6]'(by decide)
private abbrev smallLine15_7 : SmallLine := ⟨1966080000, 13457686528, 555555, 975905⟩
private theorem smallPay15_7 : smallCell15_7.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_7.paid_of_line smallBand15 (385447/50000000) smallLine15_7
  · apply smallLine15_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_8 : TagCell := (smallTagPlans[14]'(by decide))[7]'(by decide)
private abbrev smallLine15_8 : SmallLine := ⟨3932160000, 27009482752, 1114995, 975905⟩
private theorem smallPay15_8 : smallCell15_8.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_8.paid_of_line smallBand15 (385447/50000000) smallLine15_8
  · apply smallLine15_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_9 : TagCell := (smallTagPlans[14]'(by decide))[8]'(by decide)
private abbrev smallLine15_9 : SmallLine := ⟨40960000, 282329088, 11655, 975905⟩
private theorem smallPay15_9 : smallCell15_9.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_9.paid_of_line smallBand15 (385447/50000000) smallLine15_9
  · apply smallLine15_9.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_10 : TagCell := (smallTagPlans[14]'(by decide))[9]'(by decide)
private abbrev smallLine15_10 : SmallLine := ⟨3932160000, 27197702144, 1122765, 975905⟩
private theorem smallPay15_10 : smallCell15_10.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_10.paid_of_line smallBand15 (385447/50000000) smallLine15_10
  · apply smallLine15_10.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_11 : TagCell := (smallTagPlans[14]'(by decide))[10]'(by decide)
private abbrev smallLine15_11 : SmallLine := ⟨393216000, 2729181184, 112665, 975905⟩
private theorem smallPay15_11 : smallCell15_11.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_11.paid_of_line smallBand15 (385447/50000000) smallLine15_11
  · apply smallLine15_11.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_12 : TagCell := (smallTagPlans[14]'(by decide))[11]'(by decide)
private abbrev smallLine15_12 : SmallLine := ⟨1310720000, 9128640512, 376845, 975905⟩
private theorem smallPay15_12 : smallCell15_12.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_12.paid_of_line smallBand15 (385447/50000000) smallLine15_12
  · apply smallLine15_12.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_13 : TagCell := (smallTagPlans[14]'(by decide))[12]'(by decide)
private abbrev smallLine15_13 : SmallLine := ⟨983040000, 6870007808, 283605, 975905⟩
private theorem smallPay15_13 : smallCell15_13.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_13.paid_of_line smallBand15 (385447/50000000) smallLine15_13
  · apply smallLine15_13.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_14 : TagCell := (smallTagPlans[14]'(by decide))[13]'(by decide)
private abbrev smallLine15_14 : SmallLine := ⟨3932160000, 27574140928, 1138305, 975905⟩
private theorem smallPay15_14 : smallCell15_14.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_14.paid_of_line smallBand15 (385447/50000000) smallLine15_14
  · apply smallLine15_14.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_15 : TagCell := (smallTagPlans[14]'(by decide))[14]'(by decide)
private abbrev smallLine15_15 : SmallLine := ⟨655360000, 4611375104, 190365, 975905⟩
private theorem smallPay15_15 : smallCell15_15.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_15.paid_of_line smallBand15 (385447/50000000) smallLine15_15
  · apply smallLine15_15.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell15_16 : TagCell := (smallTagPlans[14]'(by decide))[15]'(by decide)
private abbrev smallLine15_16 : SmallLine := ⟨786432000, 5552472064, 229215, 975905⟩
private theorem smallPay15_16 : smallCell15_16.Paid smallBand15 (385447/50000000) := by
  apply smallCell15_16.paid_of_line smallBand15 (385447/50000000) smallLine15_16
  · apply smallLine15_16.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow15 : tagRowPaid (lowRows[14]'(by decide), smallTagPlans[14]'(by decide)) = true := by
  change (smallTagPlans[14]'(by decide)).all (fun c => decide (c.Paid smallBand15 (385447/50000000))) = true
  exact allCons (decide_eq_true smallPay15_1) (allCons (decide_eq_true smallPay15_2) (allCons (decide_eq_true smallPay15_3) (allCons (decide_eq_true smallPay15_4) (allCons (decide_eq_true smallPay15_5) (allCons (decide_eq_true smallPay15_6) (allCons (decide_eq_true smallPay15_7) (allCons (decide_eq_true smallPay15_8) (allCons (decide_eq_true smallPay15_9) (allCons (decide_eq_true smallPay15_10) (allCons (decide_eq_true smallPay15_11) (allCons (decide_eq_true smallPay15_12) (allCons (decide_eq_true smallPay15_13) (allCons (decide_eq_true smallPay15_14) (allCons (decide_eq_true smallPay15_15) (allCons (decide_eq_true smallPay15_16) (rfl))))))))))))))))

private abbrev smallBand16 : BandRow := (lowRows[15]'(by decide)).band
private abbrev smallCell16_1 : TagCell := (smallTagPlans[15]'(by decide))[0]'(by decide)
private abbrev smallLine16_1 : SmallLine := ⟨491520000, 3482058752, 143745, 975905⟩
private theorem smallPay16_1 : smallCell16_1.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_1.paid_of_line smallBand16 (159673/25000000) smallLine16_1
  · apply smallLine16_1.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_2 : TagCell := (smallTagPlans[15]'(by decide))[1]'(by decide)
private abbrev smallLine16_2 : SmallLine := ⟨1310720000, 9316859904, 384615, 975905⟩
private theorem smallPay16_2 : smallCell16_2.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_2.paid_of_line smallBand16 (159673/25000000) smallLine16_2
  · apply smallLine16_2.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_3 : TagCell := (smallTagPlans[15]'(by decide))[2]'(by decide)
private abbrev smallLine16_3 : SmallLine := ⟨1966080000, 14022344704, 578865, 975905⟩
private theorem smallPay16_3 : smallCell16_3.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_3.paid_of_line smallBand16 (159673/25000000) smallLine16_3
  · apply smallLine16_3.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_4 : TagCell := (smallTagPlans[15]'(by decide))[3]'(by decide)
private abbrev smallLine16_4 : SmallLine := ⟨3932160000, 28138799104, 1161615, 975905⟩
private theorem smallPay16_4 : smallCell16_4.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_4.paid_of_line smallBand16 (159673/25000000) smallLine16_4
  · apply smallLine16_4.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_5 : TagCell := (smallTagPlans[15]'(by decide))[4]'(by decide)
private abbrev smallLine16_5 : SmallLine := ⟨13107200, 94109696, 3885, 975905⟩
private theorem smallPay16_5 : smallCell16_5.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_5.paid_of_line smallBand16 (159673/25000000) smallLine16_5
  · apply smallLine16_5.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_6 : TagCell := (smallTagPlans[15]'(by decide))[5]'(by decide)
private abbrev smallLine16_6 : SmallLine := ⟨3932160000, 28327018496, 1169385, 975905⟩
private theorem smallPay16_6 : smallCell16_6.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_6.paid_of_line smallBand16 (159673/25000000) smallLine16_6
  · apply smallLine16_6.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_7 : TagCell := (smallTagPlans[15]'(by decide))[6]'(by decide)
private abbrev smallLine16_7 : SmallLine := ⟨1966080000, 14210564096, 586635, 975905⟩
private theorem smallPay16_7 : smallCell16_7.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_7.paid_of_line smallBand16 (159673/25000000) smallLine16_7
  · apply smallLine16_7.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_8 : TagCell := (smallTagPlans[15]'(by decide))[7]'(by decide)
private abbrev smallLine16_8 : SmallLine := ⟨1310720000, 9505079296, 392385, 975905⟩
private theorem smallPay16_8 : smallCell16_8.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_8.paid_of_line smallBand16 (159673/25000000) smallLine16_8
  · apply smallLine16_8.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_9 : TagCell := (smallTagPlans[15]'(by decide))[8]'(by decide)
private abbrev smallLine16_9 : SmallLine := ⟨245760000, 1788084224, 73815, 975905⟩
private theorem smallPay16_9 : smallCell16_9.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_9.paid_of_line smallBand16 (159673/25000000) smallLine16_9
  · apply smallLine16_9.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_10 : TagCell := (smallTagPlans[15]'(by decide))[9]'(by decide)
private abbrev smallLine16_10 : SmallLine := ⟨786432000, 5740691456, 236985, 975905⟩
private theorem smallPay16_10 : smallCell16_10.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_10.paid_of_line smallBand16 (159673/25000000) smallLine16_10
  · apply smallLine16_10.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_11 : TagCell := (smallTagPlans[15]'(by decide))[10]'(by decide)
private abbrev smallLine16_11 : SmallLine := ⟨655360000, 4799594496, 198135, 975905⟩
private theorem smallPay16_11 : smallCell16_11.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_11.paid_of_line smallBand16 (159673/25000000) smallLine16_11
  · apply smallLine16_11.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_12 : TagCell := (smallTagPlans[15]'(by decide))[11]'(by decide)
private abbrev smallLine16_12 : SmallLine := ⟨3932160000, 28891676672, 1192695, 975905⟩
private theorem smallPay16_12 : smallCell16_12.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_12.paid_of_line smallBand16 (159673/25000000) smallLine16_12
  · apply smallLine16_12.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_13 : TagCell := (smallTagPlans[15]'(by decide))[12]'(by decide)
private abbrev smallLine16_13 : SmallLine := ⟨983040000, 7246446592, 299145, 975905⟩
private theorem smallPay16_13 : smallCell16_13.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_13.paid_of_line smallBand16 (159673/25000000) smallLine16_13
  · apply smallLine16_13.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_14 : TagCell := (smallTagPlans[15]'(by decide))[13]'(by decide)
private abbrev smallLine16_14 : SmallLine := ⟨1310720000, 9693298688, 400155, 975905⟩
private theorem smallPay16_14 : smallCell16_14.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_14.paid_of_line smallBand16 (159673/25000000) smallLine16_14
  · apply smallLine16_14.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_15 : TagCell := (smallTagPlans[15]'(by decide))[14]'(by decide)
private abbrev smallLine16_15 : SmallLine := ⟨393216000, 2917400576, 120435, 975905⟩
private theorem smallPay16_15 : smallCell16_15.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_15.paid_of_line smallBand16 (159673/25000000) smallLine16_15
  · apply smallLine16_15.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_16 : TagCell := (smallTagPlans[15]'(by decide))[15]'(by decide)
private abbrev smallLine16_16 : SmallLine := ⟨3932160000, 29268115456, 1208235, 975905⟩
private theorem smallPay16_16 : smallCell16_16.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_16.paid_of_line smallBand16 (159673/25000000) smallLine16_16
  · apply smallLine16_16.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_17 : TagCell := (smallTagPlans[15]'(by decide))[16]'(by decide)
private abbrev smallLine16_17 : SmallLine := ⟨163840000, 1223426048, 50505, 975905⟩
private theorem smallPay16_17 : smallCell16_17.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_17.paid_of_line smallBand16 (159673/25000000) smallLine16_17
  · apply smallLine16_17.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_18 : TagCell := (smallTagPlans[15]'(by decide))[17]'(by decide)
private abbrev smallLine16_18 : SmallLine := ⟨3932160000, 29456334848, 1216005, 975905⟩
private theorem smallPay16_18 : smallCell16_18.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_18.paid_of_line smallBand16 (159673/25000000) smallLine16_18
  · apply smallLine16_18.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_19 : TagCell := (smallTagPlans[15]'(by decide))[18]'(by decide)
private abbrev smallLine16_19 : SmallLine := ⟨1966080000, 14775222272, 609945, 975905⟩
private theorem smallPay16_19 : smallCell16_19.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_19.paid_of_line smallBand16 (159673/25000000) smallLine16_19
  · apply smallLine16_19.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_20 : TagCell := (smallTagPlans[15]'(by decide))[19]'(by decide)
private abbrev smallLine16_20 : SmallLine := ⟨262144000, 1976303616, 81585, 975905⟩
private theorem smallPay16_20 : smallCell16_20.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_20.paid_of_line smallBand16 (159673/25000000) smallLine16_20
  · apply smallLine16_20.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_21 : TagCell := (smallTagPlans[15]'(by decide))[20]'(by decide)
private abbrev smallLine16_21 : SmallLine := ⟨983040000, 7434665984, 306915, 975905⟩
private theorem smallPay16_21 : smallCell16_21.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_21.paid_of_line smallBand16 (159673/25000000) smallLine16_21
  · apply smallLine16_21.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_22 : TagCell := (smallTagPlans[15]'(by decide))[21]'(by decide)
private abbrev smallLine16_22 : SmallLine := ⟨3932160000, 29832773632, 1231545, 975905⟩
private theorem smallPay16_22 : smallCell16_22.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_22.paid_of_line smallBand16 (159673/25000000) smallLine16_22
  · apply smallLine16_22.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_23 : TagCell := (smallTagPlans[15]'(by decide))[22]'(by decide)
private abbrev smallLine16_23 : SmallLine := ⟨655360000, 4987813888, 205905, 975905⟩
private theorem smallPay16_23 : smallCell16_23.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_23.paid_of_line smallBand16 (159673/25000000) smallLine16_23
  · apply smallLine16_23.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private abbrev smallCell16_24 : TagCell := (smallTagPlans[15]'(by decide))[23]'(by decide)
private abbrev smallLine16_24 : SmallLine := ⟨3932160000, 30020993024, 1239315, 975905⟩
private theorem smallPay16_24 : smallCell16_24.Paid smallBand16 (159673/25000000) := by
  apply smallCell16_24.paid_of_line smallBand16 (159673/25000000) smallLine16_24
  · apply smallLine16_24.ok_of_params <;> decide +kernel
  all_goals decide +kernel
private theorem smallRow16 : tagRowPaid (lowRows[15]'(by decide), smallTagPlans[15]'(by decide)) = true := by
  change (smallTagPlans[15]'(by decide)).all (fun c => decide (c.Paid smallBand16 (159673/25000000))) = true
  exact allCons (decide_eq_true smallPay16_1) (allCons (decide_eq_true smallPay16_2) (allCons (decide_eq_true smallPay16_3) (allCons (decide_eq_true smallPay16_4) (allCons (decide_eq_true smallPay16_5) (allCons (decide_eq_true smallPay16_6) (allCons (decide_eq_true smallPay16_7) (allCons (decide_eq_true smallPay16_8) (allCons (decide_eq_true smallPay16_9) (allCons (decide_eq_true smallPay16_10) (allCons (decide_eq_true smallPay16_11) (allCons (decide_eq_true smallPay16_12) (allCons (decide_eq_true smallPay16_13) (allCons (decide_eq_true smallPay16_14) (allCons (decide_eq_true smallPay16_15) (allCons (decide_eq_true smallPay16_16) (allCons (decide_eq_true smallPay16_17) (allCons (decide_eq_true smallPay16_18) (allCons (decide_eq_true smallPay16_19) (allCons (decide_eq_true smallPay16_20) (allCons (decide_eq_true smallPay16_21) (allCons (decide_eq_true smallPay16_22) (allCons (decide_eq_true smallPay16_23) (allCons (decide_eq_true smallPay16_24) (rfl))))))))))))))))))))))))

theorem smallPayments_checked : (lowRows.zip smallTagPlans).all tagRowPaid = true := by
  exact allCons smallRow1 (allCons smallRow2 (allCons smallRow3 (allCons smallRow4 (allCons smallRow5 (allCons smallRow6 (allCons smallRow7 (allCons smallRow8 (allCons smallRow9 (allCons smallRow10 (allCons smallRow11 (allCons smallRow12 (allCons smallRow13 (allCons smallRow14 (allCons smallRow15 (allCons smallRow16 (rfl))))))))))))))))

end LegendreP2.Proofs.G24
