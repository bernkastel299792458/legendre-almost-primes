import SmoothPrices.S8Original279_0
import SmoothPrices.S8Original279_1
import SmoothPrices.S8Original279_2
import SmoothPrices.S8Sparse279Point32
import SmoothPrices.S8Sparse279Point40
import SmoothPrices.S8Sparse279Point72
import SmoothPrices.S8Sparse279Point80
import S8.RealRows.Funded279Osc
namespace K1Next.SmoothPrices.S8Row279
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25
def active : List (Ledger.Prices r plan) := [Point32Bank,Point40Bank,Point72Bank,Point80Bank]
def earlier := Funded279.DirectGroup0.group ++ Funded279.DirectGroup1.group ++ Funded279.DirectGroup2.group
theorem noneAt (p : Ledger.Prices r Funded279.plan) (inOld : p∈earlier) : ∀j∈p.slots,values[j]?.join=none := by
  have all : earlier.all (fun b=>b.slots.all (fun j=>(values[j]?.join).isNone))=true := by decide +kernel
  intro j mem;exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp (List.all_eq_true.mp all p inOld) j mem)
def liftOld (p : Ledger.Prices r Funded279.plan) (inp : p∈earlier) : Ledger.Prices r plan :=
  ⟨p.slots,fun pe j hj b eq=>p.paid pe j hj b ((Ledger.atOld (noneAt p inp j hj)).symm.trans eq)⟩
def banks : List (Ledger.Prices r plan) := active ++ earlier.attach.map (fun p => liftOld p.val p.property)
theorem heights (pe : LegendreInputs.PrimeEstimates) : ∀b∈plan.jobs,∀s∈b.block.steps,PrimeHeightJob r b s := Ledger.assemble (families:=banks) (by decide +kernel) pe
theorem rowGoal (pe : LegendreInputs.PrimeEstimates) (square : Funded279.Squares) : GrantRows.RowGoal r := by
  refine ⟨debit,affordable.1,plan,GrantRows.register r debit plan affordable.2 (heights pe) ?_⟩
  apply Ledger.moveOsc Funded279.plan values
  intro j b hb h;exact Funded279.allOsc pe square b (List.mem_iff_getElem?.mpr ⟨j,hb⟩) h
#print axioms heights
#print axioms rowGoal
end
end K1Next.SmoothPrices.S8Row279
