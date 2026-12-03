import SmoothPrices.S8Period306
import S8.RealRows.Funded306Osc
namespace K1Next.SmoothPrices.S8Row306
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def liftBank (p : Ledger.Prices r Funded306.plan)
    (keep : ∀j∈p.slots,values[j]?.join=none) : Ledger.Prices r plan :=
  ⟨p.slots,fun pe j hj b eq=>p.paid pe j hj b ((Ledger.atOld (keep j hj)).symm.trans eq)⟩
def Covers (banks : List (Ledger.Prices r plan)) := (List.range plan.jobs.length).all (fun j=>banks.any (fun b=>b.slots.contains j))=true
theorem registered (banks : List (Ledger.Prices r plan)) (covered : Covers banks)
    (pe : LegendreInputs.PrimeEstimates) (sq : Funded306.Squares) : GrantRows.RowGoal r := by
  refine ⟨debit,affordable.1,plan,GrantRows.register r debit plan affordable.2 (Ledger.assemble (families:=banks) covered pe) ?_⟩
  apply Ledger.moveOsc Funded306.plan values
  intro j b hb h; exact Funded306.allOsc pe sq b (List.mem_iff_getElem?.mpr ⟨j,hb⟩) h
#print axioms registered
end
end K1Next.SmoothPrices.S8Row306
