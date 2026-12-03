import SmoothPrices.Groups
import SmoothPrices.LedgerRow0
namespace K1Next.SmoothPrices.Row0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := Ledger.Row0.r
abbrev base := Ledger.Row0.funded
def job (j : ℕ) := base.jobs[j]?.getD Q4.job00_0
theorem ctx : Context r 372 := by
  have member := Q4.k1Row_mem 0 (by decide)
  obtain ⟨adm,deg⟩ := rowsGeometry k1RowsChecked r member
  refine ⟨by decide +kernel,adm,deg,?_,rfl,by decide +kernel⟩
  change Scope (window 339 372 r.grant r.cost)
  exact windowScope (by decide +kernel) (by decide +kernel)
#print axioms ctx
end
end K1Next.SmoothPrices.Row0
