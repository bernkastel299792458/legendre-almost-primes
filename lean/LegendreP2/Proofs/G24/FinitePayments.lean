import LegendreP2.Proofs.G24.FiniteLogs
import LegendreP2.Proofs.G24.TagPaymentDefs

/-! S9 PROOF §§5–6. Integer rates for all finite-row subintervals. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

private theorem paidCons {α : Type*} {a : α} {as : List α} {f : α → Bool}
    (ha : f a = true) (hs : as.all f = true) : (a::as).all f = true :=
  by simp only [List.all_cons, ha, hs, Bool.and_self]

private theorem finitePayment_17_1 :
    let c := (finiteTagPlans[0]'(by decide))[0]'(by decide)
    let r := (lowRows[16]'(by decide)).band
    decide (c.Paid r (5793451/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[0]'(by decide))[0]'(by decide)
  let r := (lowRows[16]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5793451/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,483183686582272,19891200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_17_2 :
    let c := (finiteTagPlans[0]'(by decide))[1]'(by decide)
    let r := (lowRows[16]'(by decide)).band
    decide (c.Paid r (5793451/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[0]'(by decide))[1]'(by decide)
  let r := (lowRows[16]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5793451/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,2461216903528448,101320800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_17_3 :
    let c := (finiteTagPlans[0]'(by decide))[2]'(by decide)
    let r := (lowRows[16]'(by decide)).band
    decide (c.Paid r (5793451/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[0]'(by decide))[2]'(by decide)
  let r := (lowRows[16]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5793451/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,2506515374145536,103185600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_18_1 :
    let c := (finiteTagPlans[1]'(by decide))[0]'(by decide)
    let r := (lowRows[17]'(by decide)).band
    decide (c.Paid r (4391943/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[1]'(by decide))[0]'(by decide)
  let r := (lowRows[17]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(4391943/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,2597112315379712,106915200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_18_2 :
    let c := (finiteTagPlans[1]'(by decide))[1]'(by decide)
    let r := (lowRows[17]'(by decide)).band
    decide (c.Paid r (4391943/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[1]'(by decide))[1]'(by decide)
  let r := (lowRows[17]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(4391943/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨46875,105696431439872,4351200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_18_3 :
    let c := (finiteTagPlans[1]'(by decide))[2]'(by decide)
    let r := (lowRows[17]'(by decide)).band
    decide (c.Paid r (4391943/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[1]'(by decide))[2]'(by decide)
  let r := (lowRows[17]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(4391943/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,2687709256613888,110644800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_19_1 :
    let c := (finiteTagPlans[2]'(by decide))[0]'(by decide)
    let r := (lowRows[18]'(by decide)).band
    decide (c.Paid r (440199/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[2]'(by decide))[0]'(by decide)
  let r := (lowRows[18]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(440199/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,2778306197848064,114374400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_19_2 :
    let c := (finiteTagPlans[2]'(by decide))[1]'(by decide)
    let r := (lowRows[18]'(by decide)).band
    decide (c.Paid r (440199/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[2]'(by decide))[1]'(by decide)
  let r := (lowRows[18]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(440199/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,2838704158670848,116860800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_19_3 :
    let c := (finiteTagPlans[2]'(by decide))[2]'(by decide)
    let r := (lowRows[18]'(by decide)).band
    decide (c.Paid r (440199/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[2]'(by decide))[2]'(by decide)
  let r := (lowRows[18]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(440199/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,966367373164544,39782400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_20_1 :
    let c := (finiteTagPlans[3]'(by decide))[0]'(by decide)
    let r := (lowRows[19]'(by decide)).band
    decide (c.Paid r (664987/25000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[3]'(by decide))[0]'(by decide)
  let r := (lowRows[19]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(664987/25000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨46875,120795921645568,4972800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_20_2 :
    let c := (finiteTagPlans[3]'(by decide))[1]'(by decide)
    let r := (lowRows[19]'(by decide)).band
    decide (c.Paid r (664987/25000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[3]'(by decide))[1]'(by decide)
  let r := (lowRows[19]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(664987/25000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1026765333987328,42268800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_20_3 :
    let c := (finiteTagPlans[3]'(by decide))[2]'(by decide)
    let r := (lowRows[19]'(by decide)).band
    decide (c.Paid r (664987/25000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[3]'(by decide))[2]'(by decide)
  let r := (lowRows[19]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(664987/25000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,3140693962784768,129292800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_21_1 :
    let c := (finiteTagPlans[4]'(by decide))[0]'(by decide)
    let r := (lowRows[20]'(by decide)).band
    decide (c.Paid r (1190379/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[4]'(by decide))[0]'(by decide)
  let r := (lowRows[20]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1190379/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1087163294810112,44755200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_21_2 :
    let c := (finiteTagPlans[4]'(by decide))[1]'(by decide)
    let r := (lowRows[20]'(by decide)).band
    decide (c.Paid r (1190379/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[4]'(by decide))[1]'(by decide)
  let r := (lowRows[20]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1190379/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,664377569050624,27350400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_21_3 :
    let c := (finiteTagPlans[4]'(by decide))[2]'(by decide)
    let r := (lowRows[20]'(by decide)).band
    decide (c.Paid r (1190379/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[4]'(by decide))[2]'(by decide)
  let r := (lowRows[20]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1190379/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,3382285806075904,139238400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_22_1 :
    let c := (finiteTagPlans[5]'(by decide))[0]'(by decide)
    let r := (lowRows[21]'(by decide)).band
    decide (c.Paid r (1966837/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[5]'(by decide))[0]'(by decide)
  let r := (lowRows[21]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1966837/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,3503081727721472,144211200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_22_2 :
    let c := (finiteTagPlans[5]'(by decide))[1]'(by decide)
    let r := (lowRows[21]'(by decide)).band
    decide (c.Paid r (1966837/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[5]'(by decide))[1]'(by decide)
  let r := (lowRows[21]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1966837/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,3563479688544256,146697600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_22_3 :
    let c := (finiteTagPlans[5]'(by decide))[2]'(by decide)
    let r := (lowRows[21]'(by decide)).band
    decide (c.Paid r (1966837/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[5]'(by decide))[2]'(by decide)
  let r := (lowRows[21]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1966837/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨78125,241591843291136,9945600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_22_4 :
    let c := (finiteTagPlans[5]'(by decide))[3]'(by decide)
    let r := (lowRows[21]'(by decide)).band
    decide (c.Paid r (1966837/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[5]'(by decide))[3]'(by decide)
  let r := (lowRows[21]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1966837/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,3684275610189824,151670400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_23_1 :
    let c := (finiteTagPlans[6]'(by decide))[0]'(by decide)
    let r := (lowRows[22]'(by decide)).band
    decide (c.Paid r (1840217/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[6]'(by decide))[0]'(by decide)
  let r := (lowRows[22]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1840217/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,3744673571012608,154156800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_23_2 :
    let c := (finiteTagPlans[6]'(by decide))[1]'(by decide)
    let r := (lowRows[22]'(by decide)).band
    decide (c.Paid r (1840217/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[6]'(by decide))[1]'(by decide)
  let r := (lowRows[22]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1840217/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1268357177278464,52214400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_23_3 :
    let c := (finiteTagPlans[6]'(by decide))[2]'(by decide)
    let r := (lowRows[22]'(by decide)).band
    decide (c.Paid r (1840217/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[6]'(by decide))[2]'(by decide)
  let r := (lowRows[22]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1840217/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,3865469492658176,159129600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_23_4 :
    let c := (finiteTagPlans[6]'(by decide))[3]'(by decide)
    let r := (lowRows[22]'(by decide)).band
    decide (c.Paid r (1840217/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[6]'(by decide))[3]'(by decide)
  let r := (lowRows[22]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1840217/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,785173490696192,32323200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_24_1 :
    let c := (finiteTagPlans[7]'(by decide))[0]'(by decide)
    let r := (lowRows[23]'(by decide)).band
    decide (c.Paid r (399383/25000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[7]'(by decide))[0]'(by decide)
  let r := (lowRows[23]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(399383/25000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1328755138101248,54700800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_24_2 :
    let c := (finiteTagPlans[7]'(by decide))[1]'(by decide)
    let r := (lowRows[23]'(by decide)).band
    decide (c.Paid r (399383/25000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[7]'(by decide))[1]'(by decide)
  let r := (lowRows[23]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(399383/25000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4046663375126528,166588800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_24_3 :
    let c := (finiteTagPlans[7]'(by decide))[2]'(by decide)
    let r := (lowRows[23]'(by decide)).band
    decide (c.Paid r (399383/25000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[7]'(by decide))[2]'(by decide)
  let r := (lowRows[23]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(399383/25000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4107061335949312,169075200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_24_4 :
    let c := (finiteTagPlans[7]'(by decide))[3]'(by decide)
    let r := (lowRows[23]'(by decide)).band
    decide (c.Paid r (399383/25000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[7]'(by decide))[3]'(by decide)
  let r := (lowRows[23]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(399383/25000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1389153098924032,57187200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_25_1 :
    let c := (finiteTagPlans[8]'(by decide))[0]'(by decide)
    let r := (lowRows[24]'(by decide)).band
    decide (c.Paid r (670009/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[8]'(by decide))[0]'(by decide)
  let r := (lowRows[24]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(670009/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,845571451518976,34809600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_25_2 :
    let c := (finiteTagPlans[8]'(by decide))[1]'(by decide)
    let r := (lowRows[24]'(by decide)).band
    decide (c.Paid r (670009/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[8]'(by decide))[1]'(by decide)
  let r := (lowRows[24]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(670009/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4288255218417664,176534400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_25_3 :
    let c := (finiteTagPlans[8]'(by decide))[2]'(by decide)
    let r := (lowRows[24]'(by decide)).band
    decide (c.Paid r (670009/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[8]'(by decide))[2]'(by decide)
  let r := (lowRows[24]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(670009/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1449551059746816,59673600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_25_4 :
    let c := (finiteTagPlans[8]'(by decide))[3]'(by decide)
    let r := (lowRows[24]'(by decide)).band
    decide (c.Paid r (670009/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[8]'(by decide))[3]'(by decide)
  let r := (lowRows[24]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(670009/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4409051140063232,181507200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_26_1 :
    let c := (finiteTagPlans[9]'(by decide))[0]'(by decide)
    let r := (lowRows[25]'(by decide)).band
    decide (c.Paid r (1053797/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[9]'(by decide))[0]'(by decide)
  let r := (lowRows[25]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1053797/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4469449100886016,183993600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_26_2 :
    let c := (finiteTagPlans[9]'(by decide))[1]'(by decide)
    let r := (lowRows[25]'(by decide)).band
    decide (c.Paid r (1053797/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[9]'(by decide))[1]'(by decide)
  let r := (lowRows[25]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1053797/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨15625,60397960822784,2486400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_26_3 :
    let c := (finiteTagPlans[9]'(by decide))[2]'(by decide)
    let r := (lowRows[25]'(by decide)).band
    decide (c.Paid r (1053797/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[9]'(by decide))[2]'(by decide)
  let r := (lowRows[25]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1053797/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4590245022531584,188966400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_26_4 :
    let c := (finiteTagPlans[9]'(by decide))[3]'(by decide)
    let r := (lowRows[25]'(by decide)).band
    decide (c.Paid r (1053797/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[9]'(by decide))[3]'(by decide)
  let r := (lowRows[25]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(1053797/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4650642983354368,191452800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_27_1 :
    let c := (finiteTagPlans[10]'(by decide))[0]'(by decide)
    let r := (lowRows[26]'(by decide)).band
    decide (c.Paid r (5223/400000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[10]'(by decide))[0]'(by decide)
  let r := (lowRows[26]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5223/400000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1570346981392384,64646400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_27_2 :
    let c := (finiteTagPlans[10]'(by decide))[1]'(by decide)
    let r := (lowRows[26]'(by decide)).band
    decide (c.Paid r (5223/400000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[10]'(by decide))[1]'(by decide)
  let r := (lowRows[26]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5223/400000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4748789669691392,195493200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_27_3 :
    let c := (finiteTagPlans[10]'(by decide))[2]'(by decide)
    let r := (lowRows[26]'(by decide)).band
    decide (c.Paid r (5223/400000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[10]'(by decide))[2]'(by decide)
  let r := (lowRows[26]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5223/400000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4786538395205632,197047200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_27_4 :
    let c := (finiteTagPlans[10]'(by decide))[3]'(by decide)
    let r := (lowRows[26]'(by decide)).band
    decide (c.Paid r (5223/400000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[10]'(by decide))[3]'(by decide)
  let r := (lowRows[26]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5223/400000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,4862035846234112,200155200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_27_5 :
    let c := (finiteTagPlans[10]'(by decide))[4]'(by decide)
    let r := (lowRows[26]'(by decide)).band
    decide (c.Paid r (5223/400000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[10]'(by decide))[4]'(by decide)
  let r := (lowRows[26]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(5223/400000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1645844432420864,67754400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_1 :
    let c := (finiteTagPlans[11]'(by decide))[0]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[0]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5013030748291072,206371200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_2 :
    let c := (finiteTagPlans[11]'(by decide))[1]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[1]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1683593157935104,69308400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_3 :
    let c := (finiteTagPlans[11]'(by decide))[2]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[2]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5088528199319552,209479200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_4 :
    let c := (finiteTagPlans[11]'(by decide))[3]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[3]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5126276924833792,211033200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_5 :
    let c := (finiteTagPlans[11]'(by decide))[4]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[4]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1721341883449344,70862400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_6 :
    let c := (finiteTagPlans[11]'(by decide))[5]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[5]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5201774375862272,214141200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_7 :
    let c := (finiteTagPlans[11]'(by decide))[6]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[6]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5239523101376512,215695200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_28_8 :
    let c := (finiteTagPlans[11]'(by decide))[7]'(by decide)
    let r := (lowRows[27]'(by decide)).band
    decide (c.Paid r (552341/50000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[11]'(by decide))[7]'(by decide)
  let r := (lowRows[27]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(552341/50000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨390625,1759090608963584,72416400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_1 :
    let c := (finiteTagPlans[12]'(by decide))[0]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[0]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5315020552404992,218803200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_2 :
    let c := (finiteTagPlans[12]'(by decide))[1]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[1]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1072063804604416,44133600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_3 :
    let c := (finiteTagPlans[12]'(by decide))[2]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[2]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5405617493639168,222532800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_4 :
    let c := (finiteTagPlans[12]'(by decide))[3]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[3]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5450915964256256,224397600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_5 :
    let c := (finiteTagPlans[12]'(by decide))[4]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[4]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5496214434873344,226262400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_6 :
    let c := (finiteTagPlans[12]'(by decide))[5]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[5]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5541512905490432,228127200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_7 :
    let c := (finiteTagPlans[12]'(by decide))[6]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[6]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1117362275221504,45998400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_29_8 :
    let c := (finiteTagPlans[12]'(by decide))[7]'(by decide)
    let r := (lowRows[28]'(by decide)).band
    decide (c.Paid r (230133/20000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[12]'(by decide))[7]'(by decide)
  let r := (lowRows[28]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(230133/20000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5632109846724608,231856800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_1 :
    let c := (finiteTagPlans[13]'(by decide))[0]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[0]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5677408317341696,233721600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_2 :
    let c := (finiteTagPlans[13]'(by decide))[1]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[1]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5722706787958784,235586400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_3 :
    let c := (finiteTagPlans[13]'(by decide))[2]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[2]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5768005258575872,237451200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_4 :
    let c := (finiteTagPlans[13]'(by decide))[3]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[3]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1162660745838592,47863200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_5 :
    let c := (finiteTagPlans[13]'(by decide))[4]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[4]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5858602199810048,241180800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_6 :
    let c := (finiteTagPlans[13]'(by decide))[5]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[5]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5903900670427136,243045600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_7 :
    let c := (finiteTagPlans[13]'(by decide))[6]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[6]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5949199141044224,244910400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_30_8 :
    let c := (finiteTagPlans[13]'(by decide))[7]'(by decide)
    let r := (lowRows[29]'(by decide)).band
    decide (c.Paid r (134541/12500000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[13]'(by decide))[7]'(by decide)
  let r := (lowRows[29]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(134541/12500000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨1171875,5994497611661312,246775200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_1 :
    let c := (finiteTagPlans[14]'(by decide))[0]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[0]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨46875,241591843291136,9945600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_2 :
    let c := (finiteTagPlans[14]'(by decide))[1]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[1]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨78125,403911363002368,16627800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_3 :
    let c := (finiteTagPlans[14]'(by decide))[2]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[2]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1215508961558528,50038800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_4 :
    let c := (finiteTagPlans[14]'(by decide))[3]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[3]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1219283834109952,50194200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_5 :
    let c := (finiteTagPlans[14]'(by decide))[4]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[4]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨78125,407686235553792,16783200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_6 :
    let c := (finiteTagPlans[14]'(by decide))[5]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[5]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨9375,49073343168512,2020200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_7 :
    let c := (finiteTagPlans[14]'(by decide))[6]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[6]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1230608451764224,50660400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_8 :
    let c := (finiteTagPlans[14]'(by decide))[7]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[7]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨78125,411461108105216,16938600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_9 :
    let c := (finiteTagPlans[14]'(by decide))[8]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[8]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1238158196867072,50971200000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_10 :
    let c := (finiteTagPlans[14]'(by decide))[9]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[9]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1241933069418496,51126600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_11 :
    let c := (finiteTagPlans[14]'(by decide))[10]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[10]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨15625,83047196131328,3418800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_12 :
    let c := (finiteTagPlans[14]'(by decide))[11]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[11]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1249482814521344,51437400000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_13 :
    let c := (finiteTagPlans[14]'(by decide))[12]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[12]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1253257687072768,51592800000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem finitePayment_31_14 :
    let c := (finiteTagPlans[14]'(by decide))[13]'(by decide)
    let r := (lowRows[30]'(by decide)).band
    decide (c.Paid r (914049/100000000 : ℚ)) = true := by
  dsimp only
  apply decide_eq_true
  let c := (finiteTagPlans[14]'(by decide))[13]'(by decide)
  let r := (lowRows[30]'(by decide)).band
  change c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*(914049/100000000 : ℚ)
  rw [TagCell.charge, ite_eq_left (by decide +kernel : c.M = 30 ∧ 16384 ≤ c.T)]
  apply finitePrefix_payment _ _ _ ⟨234375,1260807432175616,51903600000,975703⟩ _ finiteLogs_cover
  all_goals decide +kernel

private theorem rowPaid17 : tagRowPaid (lowRows[16]'(by decide), finiteTagPlans[0]'(by decide)) = true := by
  change (finiteTagPlans[0]'(by decide)).all (fun c => decide (c.Paid (lowRows[16]'(by decide)).band (5793451/100000000 : ℚ))) = true
  exact paidCons finitePayment_17_1 <| paidCons finitePayment_17_2 <| paidCons finitePayment_17_3 <| rfl

private theorem rowPaid18 : tagRowPaid (lowRows[17]'(by decide), finiteTagPlans[1]'(by decide)) = true := by
  change (finiteTagPlans[1]'(by decide)).all (fun c => decide (c.Paid (lowRows[17]'(by decide)).band (4391943/100000000 : ℚ))) = true
  exact paidCons finitePayment_18_1 <| paidCons finitePayment_18_2 <| paidCons finitePayment_18_3 <| rfl

private theorem rowPaid19 : tagRowPaid (lowRows[18]'(by decide), finiteTagPlans[2]'(by decide)) = true := by
  change (finiteTagPlans[2]'(by decide)).all (fun c => decide (c.Paid (lowRows[18]'(by decide)).band (440199/12500000 : ℚ))) = true
  exact paidCons finitePayment_19_1 <| paidCons finitePayment_19_2 <| paidCons finitePayment_19_3 <| rfl

private theorem rowPaid20 : tagRowPaid (lowRows[19]'(by decide), finiteTagPlans[3]'(by decide)) = true := by
  change (finiteTagPlans[3]'(by decide)).all (fun c => decide (c.Paid (lowRows[19]'(by decide)).band (664987/25000000 : ℚ))) = true
  exact paidCons finitePayment_20_1 <| paidCons finitePayment_20_2 <| paidCons finitePayment_20_3 <| rfl

private theorem rowPaid21 : tagRowPaid (lowRows[20]'(by decide), finiteTagPlans[4]'(by decide)) = true := by
  change (finiteTagPlans[4]'(by decide)).all (fun c => decide (c.Paid (lowRows[20]'(by decide)).band (1190379/50000000 : ℚ))) = true
  exact paidCons finitePayment_21_1 <| paidCons finitePayment_21_2 <| paidCons finitePayment_21_3 <| rfl

private theorem rowPaid22 : tagRowPaid (lowRows[21]'(by decide), finiteTagPlans[5]'(by decide)) = true := by
  change (finiteTagPlans[5]'(by decide)).all (fun c => decide (c.Paid (lowRows[21]'(by decide)).band (1966837/100000000 : ℚ))) = true
  exact paidCons finitePayment_22_1 <| paidCons finitePayment_22_2 <| paidCons finitePayment_22_3 <| paidCons finitePayment_22_4 <| rfl

private theorem rowPaid23 : tagRowPaid (lowRows[22]'(by decide), finiteTagPlans[6]'(by decide)) = true := by
  change (finiteTagPlans[6]'(by decide)).all (fun c => decide (c.Paid (lowRows[22]'(by decide)).band (1840217/100000000 : ℚ))) = true
  exact paidCons finitePayment_23_1 <| paidCons finitePayment_23_2 <| paidCons finitePayment_23_3 <| paidCons finitePayment_23_4 <| rfl

private theorem rowPaid24 : tagRowPaid (lowRows[23]'(by decide), finiteTagPlans[7]'(by decide)) = true := by
  change (finiteTagPlans[7]'(by decide)).all (fun c => decide (c.Paid (lowRows[23]'(by decide)).band (399383/25000000 : ℚ))) = true
  exact paidCons finitePayment_24_1 <| paidCons finitePayment_24_2 <| paidCons finitePayment_24_3 <| paidCons finitePayment_24_4 <| rfl

private theorem rowPaid25 : tagRowPaid (lowRows[24]'(by decide), finiteTagPlans[8]'(by decide)) = true := by
  change (finiteTagPlans[8]'(by decide)).all (fun c => decide (c.Paid (lowRows[24]'(by decide)).band (670009/50000000 : ℚ))) = true
  exact paidCons finitePayment_25_1 <| paidCons finitePayment_25_2 <| paidCons finitePayment_25_3 <| paidCons finitePayment_25_4 <| rfl

private theorem rowPaid26 : tagRowPaid (lowRows[25]'(by decide), finiteTagPlans[9]'(by decide)) = true := by
  change (finiteTagPlans[9]'(by decide)).all (fun c => decide (c.Paid (lowRows[25]'(by decide)).band (1053797/100000000 : ℚ))) = true
  exact paidCons finitePayment_26_1 <| paidCons finitePayment_26_2 <| paidCons finitePayment_26_3 <| paidCons finitePayment_26_4 <| rfl

private theorem rowPaid27 : tagRowPaid (lowRows[26]'(by decide), finiteTagPlans[10]'(by decide)) = true := by
  change (finiteTagPlans[10]'(by decide)).all (fun c => decide (c.Paid (lowRows[26]'(by decide)).band (5223/400000 : ℚ))) = true
  exact paidCons finitePayment_27_1 <| paidCons finitePayment_27_2 <| paidCons finitePayment_27_3 <| paidCons finitePayment_27_4 <| paidCons finitePayment_27_5 <| rfl

private theorem rowPaid28 : tagRowPaid (lowRows[27]'(by decide), finiteTagPlans[11]'(by decide)) = true := by
  change (finiteTagPlans[11]'(by decide)).all (fun c => decide (c.Paid (lowRows[27]'(by decide)).band (552341/50000000 : ℚ))) = true
  exact paidCons finitePayment_28_1 <| paidCons finitePayment_28_2 <| paidCons finitePayment_28_3 <| paidCons finitePayment_28_4 <| paidCons finitePayment_28_5 <| paidCons finitePayment_28_6 <| paidCons finitePayment_28_7 <| paidCons finitePayment_28_8 <| rfl

private theorem rowPaid29 : tagRowPaid (lowRows[28]'(by decide), finiteTagPlans[12]'(by decide)) = true := by
  change (finiteTagPlans[12]'(by decide)).all (fun c => decide (c.Paid (lowRows[28]'(by decide)).band (230133/20000000 : ℚ))) = true
  exact paidCons finitePayment_29_1 <| paidCons finitePayment_29_2 <| paidCons finitePayment_29_3 <| paidCons finitePayment_29_4 <| paidCons finitePayment_29_5 <| paidCons finitePayment_29_6 <| paidCons finitePayment_29_7 <| paidCons finitePayment_29_8 <| rfl

private theorem rowPaid30 : tagRowPaid (lowRows[29]'(by decide), finiteTagPlans[13]'(by decide)) = true := by
  change (finiteTagPlans[13]'(by decide)).all (fun c => decide (c.Paid (lowRows[29]'(by decide)).band (134541/12500000 : ℚ))) = true
  exact paidCons finitePayment_30_1 <| paidCons finitePayment_30_2 <| paidCons finitePayment_30_3 <| paidCons finitePayment_30_4 <| paidCons finitePayment_30_5 <| paidCons finitePayment_30_6 <| paidCons finitePayment_30_7 <| paidCons finitePayment_30_8 <| rfl

private theorem rowPaid31 : tagRowPaid (lowRows[30]'(by decide), finiteTagPlans[14]'(by decide)) = true := by
  change (finiteTagPlans[14]'(by decide)).all (fun c => decide (c.Paid (lowRows[30]'(by decide)).band (914049/100000000 : ℚ))) = true
  exact paidCons finitePayment_31_1 <| paidCons finitePayment_31_2 <| paidCons finitePayment_31_3 <| paidCons finitePayment_31_4 <| paidCons finitePayment_31_5 <| paidCons finitePayment_31_6 <| paidCons finitePayment_31_7 <| paidCons finitePayment_31_8 <| paidCons finitePayment_31_9 <| paidCons finitePayment_31_10 <| paidCons finitePayment_31_11 <| paidCons finitePayment_31_12 <| paidCons finitePayment_31_13 <| paidCons finitePayment_31_14 <| rfl

theorem finitePayments_checked :
    ((lowRows.drop 16).zip finiteTagPlans).all tagRowPaid = true := by
  exact paidCons rowPaid17 <| paidCons rowPaid18 <| paidCons rowPaid19 <| paidCons rowPaid20 <| paidCons rowPaid21 <| paidCons rowPaid22 <| paidCons rowPaid23 <| paidCons rowPaid24 <| paidCons rowPaid25 <| paidCons rowPaid26 <| paidCons rowPaid27 <| paidCons rowPaid28 <| paidCons rowPaid29 <| paidCons rowPaid30 <| paidCons rowPaid31 <| rfl

end LegendreP2.Proofs.G24
