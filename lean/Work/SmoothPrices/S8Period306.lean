import S8.RealRows.Funded306
import SmoothPrices.Restore
import SmoothPrices.S8PeriodBase
namespace K1Next.SmoothPrices.S8Row306
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev r := Funded306.r
abbrev context := Funded306.context
def values : Ledger.Heights := List.replicate 127 none ++ [some [(203/100)],some [(99/50)],some [(193/100)]]
abbrev plan := Ledger.plan Funded306.plan values
def debit : ℚ := r.grant-1/1000
theorem affordable : debit<r.grant ∧ plan.check (GrantRows.recost r debit)=true := by decide +kernel
abbrev job125 := Ledger.editJob values 125 Funded306.job125
abbrev job126 := Ledger.editJob values 126 Funded306.job126
abbrev job127 := Ledger.editJob values 127 Funded306.job127
abbrev job128 := Ledger.editJob values 128 Funded306.job128
abbrev job129 := Ledger.editJob values 129 Funded306.job129
abbrev job130 := Ledger.editJob values 130 Funded306.job130
abbrev job131 := Ledger.editJob values 131 Funded306.job131
abbrev job132 := Ledger.editJob values 132 Funded306.job132
def periods127 : List ℕ := [29,30,31,32,33,34,35,36,37,39,41,43,45,47,49,51,53,55,57,60,63,65]
theorem first127 : PrimeHeightJob r job127 (job127.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (Period2310.capTable periods127) r context.adm context.deg 325 rfl .leaf _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms first127
def periods128 : List ℕ := [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,41,43,45,47,49,51,52]
theorem first128 : PrimeHeightJob r job128 (job128.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (Period2310.capTable periods128) r context.adm context.deg 325 rfl .leaf _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms first128
def periods129 : List ℕ := [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,41]
theorem first129 : PrimeHeightJob r job129 (job129.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (Period2310.capTable periods129) r context.adm context.deg 325 rfl .leaf _ _ rfl
    (by decide +kernel) (by decide +kernel)
#print axioms first129
#print axioms affordable
end
end K1Next.SmoothPrices.S8Row306
