import SmoothPrices.S8PlanSparse279
namespace K1Next.SmoothPrices.S8Row279.Large117
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelTables
def J117K0caps : List (ℕ×ℕ) := [(63842,8416),(65298,8600),(66950,8796),(68700,9018),(70664,9254),(72842,9519),(75266,9812),(78012,10139),(78222,10167),(79593,10337),(81059,10508),(81158,10518),(82816,10725),(84602,10944),(86604,11180),(88760,11445),(91170,11729),(93856,12048),(96770,12403),(99919,12770)]
abbrev jobJ117K0 := Ledger.editJob values 117 Funded279.job117
theorem J117K0 : PrimeHeightJob r jobJ117K0 (jobJ117K0.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J117K0caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J117K0
def J117K1caps : List (ℕ×ℕ) := [(58454,7758),(60086,7948),(61830,8170),(63770,8407),(65916,8671),(68217,8962),(70782,9275),(71498,9356),(72966,9537),(73726,9624),(74640,9733),(76453,9956),(76938,10019),(78500,10198),(80742,10471),(83162,10770),(85846,11093),(88802,11451),(92166,11845),(94744,12160)]
abbrev jobJ117K1 := Ledger.editJob values 117 Funded279.job117
theorem J117K1 : PrimeHeightJob r jobJ117K1 (jobJ117K1.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J117K1caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J117K1
end
end K1Next.SmoothPrices.S8Row279.Large117
