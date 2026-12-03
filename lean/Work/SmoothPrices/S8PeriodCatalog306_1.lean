import SmoothPrices.S8PeriodLift306
import S8.RealRows.Funded306Head56
import S8.RealRows.Funded306Head64
import S8.RealRows.Funded306Head72
import S8.RealRows.Funded306Head80
import S8.RealRows.Funded306Head88
import S8.RealRows.Funded306Head96
import S8.RealRows.Funded306Head104
namespace ClosedCusp.Funded306.PeriodOriginalGroup1
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def Head56Bank : Ledger.Prices r plan := by
  refine ⟨[61, 62, 63, 64, 65, 66, 67, 68],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job61=b := Option.some.inj atJob
    exact e ▸ Head56.paid61 pe
  rcases listed with rfl | listed
  · have e : job62=b := Option.some.inj atJob
    exact e ▸ Head56.paid62 pe
  rcases listed with rfl | listed
  · have e : job63=b := Option.some.inj atJob
    exact e ▸ Head56.paid63 pe
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ Head56.paid64 pe
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ Head56.paid65 pe
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ Head56.paid66 pe
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ Head56.paid67 pe
  subst j
  have e : job68=b := Option.some.inj atJob
  exact e ▸ Head56.paid68 pe
def Head64Bank : Ledger.Prices r plan := by
  refine ⟨[69, 70, 71, 72, 73, 74, 75, 76],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job69=b := Option.some.inj atJob
    exact e ▸ Head64.paid69 pe
  rcases listed with rfl | listed
  · have e : job70=b := Option.some.inj atJob
    exact e ▸ Head64.paid70 pe
  rcases listed with rfl | listed
  · have e : job71=b := Option.some.inj atJob
    exact e ▸ Head64.paid71 pe
  rcases listed with rfl | listed
  · have e : job72=b := Option.some.inj atJob
    exact e ▸ Head64.paid72 pe
  rcases listed with rfl | listed
  · have e : job73=b := Option.some.inj atJob
    exact e ▸ Head64.paid73 pe
  rcases listed with rfl | listed
  · have e : job74=b := Option.some.inj atJob
    exact e ▸ Head64.paid74 pe
  rcases listed with rfl | listed
  · have e : job75=b := Option.some.inj atJob
    exact e ▸ Head64.paid75 pe
  subst j
  have e : job76=b := Option.some.inj atJob
  exact e ▸ Head64.paid76 pe
def Head72Bank : Ledger.Prices r plan := by
  refine ⟨[77, 78, 79, 80, 81, 82, 83, 84],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job77=b := Option.some.inj atJob
    exact e ▸ Head72.paid77 pe
  rcases listed with rfl | listed
  · have e : job78=b := Option.some.inj atJob
    exact e ▸ Head72.paid78 pe
  rcases listed with rfl | listed
  · have e : job79=b := Option.some.inj atJob
    exact e ▸ Head72.paid79 pe
  rcases listed with rfl | listed
  · have e : job80=b := Option.some.inj atJob
    exact e ▸ Head72.paid80 pe
  rcases listed with rfl | listed
  · have e : job81=b := Option.some.inj atJob
    exact e ▸ Head72.paid81 pe
  rcases listed with rfl | listed
  · have e : job82=b := Option.some.inj atJob
    exact e ▸ Head72.paid82 pe
  rcases listed with rfl | listed
  · have e : job83=b := Option.some.inj atJob
    exact e ▸ Head72.paid83 pe
  subst j
  have e : job84=b := Option.some.inj atJob
  exact e ▸ Head72.paid84 pe
def Head80Bank : Ledger.Prices r plan := by
  refine ⟨[85, 86, 87, 88, 89, 90, 91, 92],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job85=b := Option.some.inj atJob
    exact e ▸ Head80.paid85 pe
  rcases listed with rfl | listed
  · have e : job86=b := Option.some.inj atJob
    exact e ▸ Head80.paid86 pe
  rcases listed with rfl | listed
  · have e : job87=b := Option.some.inj atJob
    exact e ▸ Head80.paid87 pe
  rcases listed with rfl | listed
  · have e : job88=b := Option.some.inj atJob
    exact e ▸ Head80.paid88 pe
  rcases listed with rfl | listed
  · have e : job89=b := Option.some.inj atJob
    exact e ▸ Head80.paid89 pe
  rcases listed with rfl | listed
  · have e : job90=b := Option.some.inj atJob
    exact e ▸ Head80.paid90 pe
  rcases listed with rfl | listed
  · have e : job91=b := Option.some.inj atJob
    exact e ▸ Head80.paid91 pe
  subst j
  have e : job92=b := Option.some.inj atJob
  exact e ▸ Head80.paid92 pe
def Head88Bank : Ledger.Prices r plan := by
  refine ⟨[93, 94, 95, 96, 97, 98, 99, 100],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job93=b := Option.some.inj atJob
    exact e ▸ Head88.paid93 pe
  rcases listed with rfl | listed
  · have e : job94=b := Option.some.inj atJob
    exact e ▸ Head88.paid94 pe
  rcases listed with rfl | listed
  · have e : job95=b := Option.some.inj atJob
    exact e ▸ Head88.paid95 pe
  rcases listed with rfl | listed
  · have e : job96=b := Option.some.inj atJob
    exact e ▸ Head88.paid96 pe
  rcases listed with rfl | listed
  · have e : job97=b := Option.some.inj atJob
    exact e ▸ Head88.paid97 pe
  rcases listed with rfl | listed
  · have e : job98=b := Option.some.inj atJob
    exact e ▸ Head88.paid98 pe
  rcases listed with rfl | listed
  · have e : job99=b := Option.some.inj atJob
    exact e ▸ Head88.paid99 pe
  subst j
  have e : job100=b := Option.some.inj atJob
  exact e ▸ Head88.paid100 pe
def Head96Bank : Ledger.Prices r plan := by
  refine ⟨[101, 102, 103, 104, 105, 106, 107, 108],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job101=b := Option.some.inj atJob
    exact e ▸ Head96.paid101 pe
  rcases listed with rfl | listed
  · have e : job102=b := Option.some.inj atJob
    exact e ▸ Head96.paid102 pe
  rcases listed with rfl | listed
  · have e : job103=b := Option.some.inj atJob
    exact e ▸ Head96.paid103 pe
  rcases listed with rfl | listed
  · have e : job104=b := Option.some.inj atJob
    exact e ▸ Head96.paid104 pe
  rcases listed with rfl | listed
  · have e : job105=b := Option.some.inj atJob
    exact e ▸ Head96.paid105 pe
  rcases listed with rfl | listed
  · have e : job106=b := Option.some.inj atJob
    exact e ▸ Head96.paid106 pe
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ Head96.paid107 pe
  subst j
  have e : job108=b := Option.some.inj atJob
  exact e ▸ Head96.paid108 pe
def Head104Bank : Ledger.Prices r plan := by
  refine ⟨[109, 110, 111, 112, 113],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job109=b := Option.some.inj atJob
    exact e ▸ Head104.paid109 pe
  rcases listed with rfl | listed
  · have e : job110=b := Option.some.inj atJob
    exact e ▸ Head104.paid110 pe
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ Head104.paid111 pe
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ Head104.paid112 pe
  subst j
  have e : job113=b := Option.some.inj atJob
  exact e ▸ Head104.paid113 pe
def group : List (Ledger.Prices r S8Row306.plan) := [S8Row306.liftBank Head56Bank (by decide +kernel),S8Row306.liftBank Head64Bank (by decide +kernel),S8Row306.liftBank Head72Bank (by decide +kernel),S8Row306.liftBank Head80Bank (by decide +kernel),S8Row306.liftBank Head88Bank (by decide +kernel),S8Row306.liftBank Head96Bank (by decide +kernel),S8Row306.liftBank Head104Bank (by decide +kernel)]
#print axioms group
end
end ClosedCusp.Funded306.PeriodOriginalGroup1
