import SmoothPrices.Groups
import SmoothPrices.LedgerRow1
namespace K1Next.SmoothPrices.Row1
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := Ledger.Row1.r
abbrev base := Ledger.Row1.funded
def job (j : ℕ) := base.jobs[j]?.getD Q4.job00_0
theorem ctx : Context r 413 := by
  have member := Q4.k1Row_mem 1 (by decide)
  obtain ⟨adm,deg⟩ := rowsGeometry k1RowsChecked r member
  refine ⟨by decide +kernel,adm,deg,?_,rfl,by decide +kernel⟩
  change Scope (window 372 413 r.grant r.cost)
  exact windowScope (by decide +kernel) (by decide +kernel)
#print axioms ctx
end
end K1Next.SmoothPrices.Row1
