import SmoothPrices.S8PeriodLift306
import S8.RealRows.Funded306Head0
import S8.RealRows.Funded306Head8
import S8.RealRows.Funded306Head16
import S8.RealRows.Funded306Head24
import S8.RealRows.Funded306Head32
import S8.RealRows.Funded306Head40
import S8.RealRows.Funded306Head48
import S8.RealRows.Funded306Point0
import S8.RealRows.Funded306Point8
import S8.RealRows.Funded306Point48
import S8.RealRows.Funded306Point56
namespace ClosedCusp.Funded306.PeriodOriginalGroup0
open LegendreP2.Skeleton LegendreP2.Proofs K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def Head0Bank : Ledger.Prices r plan := by
  refine ⟨[0, 1, 2, 3, 4, 5, 6, 7],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ Head0.paid0 pe
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ Head0.paid1 pe
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ Head0.paid2 pe
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ Head0.paid3 pe
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ Head0.paid4 pe
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ Head0.paid5 pe
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ Head0.paid6 pe
  subst j
  have e : job7=b := Option.some.inj atJob
  exact e ▸ Head0.paid7 pe
def Head8Bank : Ledger.Prices r plan := by
  refine ⟨[8, 9, 10, 11, 12, 13, 14, 15],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job8=b := Option.some.inj atJob
    exact e ▸ Head8.paid8 pe
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ Head8.paid9 pe
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ Head8.paid10 pe
  rcases listed with rfl | listed
  · have e : job11=b := Option.some.inj atJob
    exact e ▸ Head8.paid11 pe
  rcases listed with rfl | listed
  · have e : job12=b := Option.some.inj atJob
    exact e ▸ Head8.paid12 pe
  rcases listed with rfl | listed
  · have e : job13=b := Option.some.inj atJob
    exact e ▸ Head8.paid13 pe
  rcases listed with rfl | listed
  · have e : job14=b := Option.some.inj atJob
    exact e ▸ Head8.paid14 pe
  subst j
  have e : job15=b := Option.some.inj atJob
  exact e ▸ Head8.paid15 pe
def Head16Bank : Ledger.Prices r plan := by
  refine ⟨[16, 17, 18, 19, 20, 21, 22, 23],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job16=b := Option.some.inj atJob
    exact e ▸ Head16.paid16 pe
  rcases listed with rfl | listed
  · have e : job17=b := Option.some.inj atJob
    exact e ▸ Head16.paid17 pe
  rcases listed with rfl | listed
  · have e : job18=b := Option.some.inj atJob
    exact e ▸ Head16.paid18 pe
  rcases listed with rfl | listed
  · have e : job19=b := Option.some.inj atJob
    exact e ▸ Head16.paid19 pe
  rcases listed with rfl | listed
  · have e : job20=b := Option.some.inj atJob
    exact e ▸ Head16.paid20 pe
  rcases listed with rfl | listed
  · have e : job21=b := Option.some.inj atJob
    exact e ▸ Head16.paid21 pe
  rcases listed with rfl | listed
  · have e : job22=b := Option.some.inj atJob
    exact e ▸ Head16.paid22 pe
  subst j
  have e : job23=b := Option.some.inj atJob
  exact e ▸ Head16.paid23 pe
def Head24Bank : Ledger.Prices r plan := by
  refine ⟨[24, 25, 26, 27, 28, 29, 30, 31],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job24=b := Option.some.inj atJob
    exact e ▸ Head24.paid24 pe
  rcases listed with rfl | listed
  · have e : job25=b := Option.some.inj atJob
    exact e ▸ Head24.paid25 pe
  rcases listed with rfl | listed
  · have e : job26=b := Option.some.inj atJob
    exact e ▸ Head24.paid26 pe
  rcases listed with rfl | listed
  · have e : job27=b := Option.some.inj atJob
    exact e ▸ Head24.paid27 pe
  rcases listed with rfl | listed
  · have e : job28=b := Option.some.inj atJob
    exact e ▸ Head24.paid28 pe
  rcases listed with rfl | listed
  · have e : job29=b := Option.some.inj atJob
    exact e ▸ Head24.paid29 pe
  rcases listed with rfl | listed
  · have e : job30=b := Option.some.inj atJob
    exact e ▸ Head24.paid30 pe
  subst j
  have e : job31=b := Option.some.inj atJob
  exact e ▸ Head24.paid31 pe
def Head32Bank : Ledger.Prices r plan := by
  refine ⟨[32, 33, 34, 35, 36, 37, 38, 39],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job32=b := Option.some.inj atJob
    exact e ▸ Head32.paid32 pe
  rcases listed with rfl | listed
  · have e : job33=b := Option.some.inj atJob
    exact e ▸ Head32.paid33 pe
  rcases listed with rfl | listed
  · have e : job34=b := Option.some.inj atJob
    exact e ▸ Head32.paid34 pe
  rcases listed with rfl | listed
  · have e : job35=b := Option.some.inj atJob
    exact e ▸ Head32.paid35 pe
  rcases listed with rfl | listed
  · have e : job36=b := Option.some.inj atJob
    exact e ▸ Head32.paid36 pe
  rcases listed with rfl | listed
  · have e : job37=b := Option.some.inj atJob
    exact e ▸ Head32.paid37 pe
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ Head32.paid38 pe
  subst j
  have e : job39=b := Option.some.inj atJob
  exact e ▸ Head32.paid39 pe
def Head40Bank : Ledger.Prices r plan := by
  refine ⟨[40, 41, 42, 43, 44, 45, 46, 52],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job40=b := Option.some.inj atJob
    exact e ▸ Head40.paid40 pe
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ Head40.paid41 pe
  rcases listed with rfl | listed
  · have e : job42=b := Option.some.inj atJob
    exact e ▸ Head40.paid42 pe
  rcases listed with rfl | listed
  · have e : job43=b := Option.some.inj atJob
    exact e ▸ Head40.paid43 pe
  rcases listed with rfl | listed
  · have e : job44=b := Option.some.inj atJob
    exact e ▸ Head40.paid44 pe
  rcases listed with rfl | listed
  · have e : job45=b := Option.some.inj atJob
    exact e ▸ Head40.paid45 pe
  rcases listed with rfl | listed
  · have e : job46=b := Option.some.inj atJob
    exact e ▸ Head40.paid46 pe
  subst j
  have e : job52=b := Option.some.inj atJob
  exact e ▸ Head40.paid52 pe
def Head48Bank : Ledger.Prices r plan := by
  refine ⟨[53, 54, 55, 56, 57, 58, 59, 60],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job53=b := Option.some.inj atJob
    exact e ▸ Head48.paid53 pe
  rcases listed with rfl | listed
  · have e : job54=b := Option.some.inj atJob
    exact e ▸ Head48.paid54 pe
  rcases listed with rfl | listed
  · have e : job55=b := Option.some.inj atJob
    exact e ▸ Head48.paid55 pe
  rcases listed with rfl | listed
  · have e : job56=b := Option.some.inj atJob
    exact e ▸ Head48.paid56 pe
  rcases listed with rfl | listed
  · have e : job57=b := Option.some.inj atJob
    exact e ▸ Head48.paid57 pe
  rcases listed with rfl | listed
  · have e : job58=b := Option.some.inj atJob
    exact e ▸ Head48.paid58 pe
  rcases listed with rfl | listed
  · have e : job59=b := Option.some.inj atJob
    exact e ▸ Head48.paid59 pe
  subst j
  have e : job60=b := Option.some.inj atJob
  exact e ▸ Head48.paid60 pe
def Point0Bank : Ledger.Prices r plan := by
  refine ⟨[47, 48, 49, 50, 51, 114, 115, 116],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job47=b := Option.some.inj atJob
    exact e ▸ Point0.paid47 pe
  rcases listed with rfl | listed
  · have e : job48=b := Option.some.inj atJob
    exact e ▸ Point0.paid48 pe
  rcases listed with rfl | listed
  · have e : job49=b := Option.some.inj atJob
    exact e ▸ Point0.paid49 pe
  rcases listed with rfl | listed
  · have e : job50=b := Option.some.inj atJob
    exact e ▸ Point0.paid50 pe
  rcases listed with rfl | listed
  · have e : job51=b := Option.some.inj atJob
    exact e ▸ Point0.paid51 pe
  rcases listed with rfl | listed
  · have e : job114=b := Option.some.inj atJob
    exact e ▸ Point0.paid114 pe
  rcases listed with rfl | listed
  · have e : job115=b := Option.some.inj atJob
    exact e ▸ Point0.paid115 pe
  subst j
  have e : job116=b := Option.some.inj atJob
  exact e ▸ Point0.paid116 pe
def Point8Bank : Ledger.Prices r plan := by
  refine ⟨[117, 118, 119, 120, 121, 122, 123, 124],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job117=b := Option.some.inj atJob
    exact e ▸ Point8.paid117 pe
  rcases listed with rfl | listed
  · have e : job118=b := Option.some.inj atJob
    exact e ▸ Point8.paid118 pe
  rcases listed with rfl | listed
  · have e : job119=b := Option.some.inj atJob
    exact e ▸ Point8.paid119 pe
  rcases listed with rfl | listed
  · have e : job120=b := Option.some.inj atJob
    exact e ▸ Point8.paid120 pe
  rcases listed with rfl | listed
  · have e : job121=b := Option.some.inj atJob
    exact e ▸ Point8.paid121 pe
  rcases listed with rfl | listed
  · have e : job122=b := Option.some.inj atJob
    exact e ▸ Point8.paid122 pe
  rcases listed with rfl | listed
  · have e : job123=b := Option.some.inj atJob
    exact e ▸ Point8.paid123 pe
  subst j
  have e : job124=b := Option.some.inj atJob
  exact e ▸ Point8.paid124 pe
def Point48Bank : Ledger.Prices r plan := by
  refine ⟨[157, 158, 159, 160, 161, 162, 163, 164],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job157=b := Option.some.inj atJob
    exact e ▸ Point48.paid157 pe
  rcases listed with rfl | listed
  · have e : job158=b := Option.some.inj atJob
    exact e ▸ Point48.paid158 pe
  rcases listed with rfl | listed
  · have e : job159=b := Option.some.inj atJob
    exact e ▸ Point48.paid159 pe
  rcases listed with rfl | listed
  · have e : job160=b := Option.some.inj atJob
    exact e ▸ Point48.paid160 pe
  rcases listed with rfl | listed
  · have e : job161=b := Option.some.inj atJob
    exact e ▸ Point48.paid161 pe
  rcases listed with rfl | listed
  · have e : job162=b := Option.some.inj atJob
    exact e ▸ Point48.paid162 pe
  rcases listed with rfl | listed
  · have e : job163=b := Option.some.inj atJob
    exact e ▸ Point48.paid163 pe
  subst j
  have e : job164=b := Option.some.inj atJob
  exact e ▸ Point48.paid164 pe
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[165, 166],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job165=b := Option.some.inj atJob
    exact e ▸ Point56.paid165 pe
  subst j
  have e : job166=b := Option.some.inj atJob
  exact e ▸ Point56.paid166 pe
def group : List (Ledger.Prices r S8Row306.plan) := [S8Row306.liftBank Head0Bank (by decide +kernel),S8Row306.liftBank Head8Bank (by decide +kernel),S8Row306.liftBank Head16Bank (by decide +kernel),S8Row306.liftBank Head24Bank (by decide +kernel),S8Row306.liftBank Head32Bank (by decide +kernel),S8Row306.liftBank Head40Bank (by decide +kernel),S8Row306.liftBank Head48Bank (by decide +kernel),S8Row306.liftBank Point0Bank (by decide +kernel),S8Row306.liftBank Point8Bank (by decide +kernel),S8Row306.liftBank Point48Bank (by decide +kernel),S8Row306.liftBank Point56Bank (by decide +kernel)]
#print axioms group
end
end ClosedCusp.Funded306.PeriodOriginalGroup0
