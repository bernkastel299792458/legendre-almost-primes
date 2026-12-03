import SmoothPrices.Groups
import SmoothPrices.LedgerRow2
import SmoothPrices.LedgerRow3
import SmoothPrices.LedgerRow4
import SmoothPrices.LedgerRow5
namespace K1Next.SmoothPrices.Row2
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := Ledger.Row2.r
abbrev base := Ledger.Row2.funded
def job (j : ℕ) := base.jobs[j]?.getD Q4.job00_0
theorem ctx : Context r 455 := by
  have member := Q4.k1Row_mem 2 (by decide)
  obtain ⟨adm,deg⟩ := rowsGeometry k1RowsChecked r member
  refine ⟨by decide +kernel,adm,deg,?_,rfl,by decide +kernel⟩
  change Scope (window 413 455 r.grant r.cost)
  exact windowScope (by decide +kernel) (by decide +kernel)
#print axioms ctx
end
end K1Next.SmoothPrices.Row2

namespace K1Next.SmoothPrices.Row3
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := Ledger.Row3.r
abbrev base := Ledger.Row3.funded
def job (j : ℕ) := base.jobs[j]?.getD Q4.job00_0
theorem ctx : Context r 493 := by
  have member := Q4.k1Row_mem 3 (by decide)
  obtain ⟨adm,deg⟩ := rowsGeometry k1RowsChecked r member
  refine ⟨by decide +kernel,adm,deg,?_,rfl,by decide +kernel⟩
  change Scope (window 455 493 r.grant r.cost)
  exact windowScope (by decide +kernel) (by decide +kernel)
#print axioms ctx
end
end K1Next.SmoothPrices.Row3

namespace K1Next.SmoothPrices.Row4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := Ledger.Row4.r
abbrev base := Ledger.Row4.funded
def job (j : ℕ) := base.jobs[j]?.getD Q4.job00_0
theorem ctx : Context r 537 := by
  have member := Q4.k1Row_mem 4 (by decide)
  obtain ⟨adm,deg⟩ := rowsGeometry k1RowsChecked r member
  refine ⟨by decide +kernel,adm,deg,?_,rfl,by decide +kernel⟩
  change Scope (window 493 537 r.grant r.cost)
  exact windowScope (by decide +kernel) (by decide +kernel)
#print axioms ctx
end
end K1Next.SmoothPrices.Row4

namespace K1Next.SmoothPrices.Row5
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
abbrev r := Ledger.Row5.r
abbrev base := Ledger.Row5.funded
def job (j : ℕ) := base.jobs[j]?.getD Q4.job00_0
theorem ctx : Context r 565 := by
  have member := Q4.k1Row_mem 5 (by decide)
  obtain ⟨adm,deg⟩ := rowsGeometry k1RowsChecked r member
  refine ⟨by decide +kernel,adm,deg,?_,rfl,by decide +kernel⟩
  change Scope (window 537 565 r.grant r.cost)
  exact windowScope (by decide +kernel) (by decide +kernel)
#print axioms ctx
end
end K1Next.SmoothPrices.Row5
