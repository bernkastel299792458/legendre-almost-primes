import SmoothPrices.UniformLedger
import SmoothPrices.LedgerRow0
import SmoothPrices.LedgerRow1
import SmoothPrices.LedgerRow2
import SmoothPrices.LedgerRow3
import SmoothPrices.LedgerRow4
import SmoothPrices.LedgerRow5
namespace K1Next.SmoothPrices.Uniform
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly
set_option maxHeartbeats 0
set_option maxRecDepth 400000
noncomputable def values : Fin 6 → Ledger.Heights
  | ⟨0,_⟩ => Ledger.Row0.values
  | ⟨1,_⟩ => Ledger.Row1.values
  | ⟨2,_⟩ => Ledger.Row2.values
  | ⟨3,_⟩ => Ledger.Row3.values
  | ⟨4,_⟩ => Ledger.Row4.values
  | _ => Ledger.Row5.values
noncomputable def base (i : Fin 6) := Ledger.plan (multiPlan i) (values i)
noncomputable def debit (i : Fin 6) := (Q4.k1Row i.val).grant-1/1000
theorem target (i : Fin 6) : ((base i).jobs.map bonus).sum=9/1000 := by
  fin_cases i <;> decide +kernel
theorem baseOK (i : Fin 6) : (base i).check {Q4.k1Row i.val with cost:=(Q4.k1Row i.val).grant-1/100}=true := by
  fin_cases i
  · exact Ledger.Row0.checked.1
  · exact Ledger.Row1.checked.1
  · exact Ledger.Row2.checked.1
  · exact Ledger.Row3.checked.1
  · exact Ledger.Row4.checked.1
  · exact Ledger.Row5.checked.1
theorem checked (i : Fin 6) : (plan (base i)).check {Q4.k1Row i.val with cost:=debit i}=true := by
  apply funded (base i) _ _ _ (baseOK i)
  rw [target];unfold debit;linarith
theorem admissible (i : Fin 6) : ({Q4.k1Row i.val with cost:=debit i}:BandRow).Admissible := by
  fin_cases i <;> decide +kernel
theorem strict (i : Fin 6) : debit i < (Q4.k1Row i.val).grant := by unfold debit;linarith
#print axioms target
#print axioms checked
end K1Next.SmoothPrices.Uniform
