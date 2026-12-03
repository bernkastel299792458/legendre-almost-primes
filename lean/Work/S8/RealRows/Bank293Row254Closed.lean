import S8.RealRows.Bank293Row254Plan
import S8.RealRows.Common254OrdinaryHead0
import S8.RealRows.Common254OrdinaryHead32
import S8.RealRows.Common254OrdinaryPoint0
import S8.RealRows.Common254OrdinaryPoint32
import S8.RealRows.Common254OrdinaryPoint56
import S8.RealRows.Bank293Row254Point0
import WindowUnion
import S8.RealRows.Funded254Osc
import PrimeAlternative.SmoothSquares.Flexible.SharedHigh
namespace ClosedCusp.Bank293Row254.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head0Bank : Ledger.Prices r plan := by
  refine ⟨[0, 1, 2, 3, 54, 55, 56, 57],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead0.paid0 pe
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead0.paid1 pe
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead0.paid2 pe
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead0.paid3 pe
  rcases listed with rfl | listed
  · have e : job54=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead0.paid54 pe
  rcases listed with rfl | listed
  · have e : job55=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead0.paid55 pe
  rcases listed with rfl | listed
  · have e : job56=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead0.paid56 pe
  subst j
  have e : job57=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedHead0.paid57 pe
def Head8Bank : Ledger.Prices r plan := by
  refine ⟨[58, 59, 60, 61, 62, 63, 64, 65],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job58=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead8.paid58 pe
  rcases listed with rfl | listed
  · have e : job59=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead8.paid59 pe
  rcases listed with rfl | listed
  · have e : job60=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead8.paid60 pe
  rcases listed with rfl | listed
  · have e : job61=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead8.paid61 pe
  rcases listed with rfl | listed
  · have e : job62=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead8.paid62 pe
  rcases listed with rfl | listed
  · have e : job63=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead8.paid63 pe
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead8.paid64 pe
  subst j
  have e : job65=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedHead8.paid65 pe
def Head16Bank : Ledger.Prices r plan := by
  refine ⟨[66, 67, 68, 69, 70, 71, 72, 73],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead16.paid66 pe
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead16.paid67 pe
  rcases listed with rfl | listed
  · have e : job68=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead16.paid68 pe
  rcases listed with rfl | listed
  · have e : job69=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead16.paid69 pe
  rcases listed with rfl | listed
  · have e : job70=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead16.paid70 pe
  rcases listed with rfl | listed
  · have e : job71=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead16.paid71 pe
  rcases listed with rfl | listed
  · have e : job72=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead16.paid72 pe
  subst j
  have e : job73=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedHead16.paid73 pe
def Head24Bank : Ledger.Prices r plan := by
  refine ⟨[74, 75, 76, 77, 78, 79, 80, 81],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job74=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead24.paid74 pe
  rcases listed with rfl | listed
  · have e : job75=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead24.paid75 pe
  rcases listed with rfl | listed
  · have e : job76=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead24.paid76 pe
  rcases listed with rfl | listed
  · have e : job77=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead24.paid77 pe
  rcases listed with rfl | listed
  · have e : job78=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead24.paid78 pe
  rcases listed with rfl | listed
  · have e : job79=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead24.paid79 pe
  rcases listed with rfl | listed
  · have e : job80=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead24.paid80 pe
  subst j
  have e : job81=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedHead24.paid81 pe
end
end ClosedCusp.Bank293Row254.Collected
namespace ClosedCusp.Bank293Row254.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head32Bank : Ledger.Prices r plan := by
  refine ⟨[82, 83, 84, 97, 98, 99, 100, 101],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job82=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead32.paid82 pe
  rcases listed with rfl | listed
  · have e : job83=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead32.paid83 pe
  rcases listed with rfl | listed
  · have e : job84=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead32.paid84 pe
  rcases listed with rfl | listed
  · have e : job97=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead32.paid97 pe
  rcases listed with rfl | listed
  · have e : job98=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead32.paid98 pe
  rcases listed with rfl | listed
  · have e : job99=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead32.paid99 pe
  rcases listed with rfl | listed
  · have e : job100=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead32.paid100 pe
  subst j
  have e : job101=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedHead32.paid101 pe
def Head40Bank : Ledger.Prices r plan := by
  refine ⟨[102, 103],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job102=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedHead40.paid102 pe
  subst j
  have e : job103=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedHead40.paid103 pe
def Point0Bank : Ledger.Prices r plan := by
  refine ⟨[4, 5, 6, 7, 8, 9, 10, 11],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint0.paid4 pe
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint0.paid5 pe
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint0.paid6 pe
  rcases listed with rfl | listed
  · have e : job7=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint0.paid7 pe
  rcases listed with rfl | listed
  · have e : job8=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint0.paid8 pe
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint0.paid9 pe
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint0.paid10 pe
  subst j
  have e : job11=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint0.paid11 pe
def Point8Bank : Ledger.Prices r plan := by
  refine ⟨[12, 13, 14, 15, 16, 17, 18, 19],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job12=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint8.paid12 pe
  rcases listed with rfl | listed
  · have e : job13=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint8.paid13 pe
  rcases listed with rfl | listed
  · have e : job14=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint8.paid14 pe
  rcases listed with rfl | listed
  · have e : job15=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint8.paid15 pe
  rcases listed with rfl | listed
  · have e : job16=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint8.paid16 pe
  rcases listed with rfl | listed
  · have e : job17=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint8.paid17 pe
  rcases listed with rfl | listed
  · have e : job18=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint8.paid18 pe
  subst j
  have e : job19=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint8.paid19 pe
end
end ClosedCusp.Bank293Row254.Collected
namespace ClosedCusp.Bank293Row254.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point16Bank : Ledger.Prices r plan := by
  refine ⟨[20, 21, 22, 23, 24, 25, 26, 27],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job20=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint16.paid20 pe
  rcases listed with rfl | listed
  · have e : job21=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint16.paid21 pe
  rcases listed with rfl | listed
  · have e : job22=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint16.paid22 pe
  rcases listed with rfl | listed
  · have e : job23=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint16.paid23 pe
  rcases listed with rfl | listed
  · have e : job24=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint16.paid24 pe
  rcases listed with rfl | listed
  · have e : job25=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint16.paid25 pe
  rcases listed with rfl | listed
  · have e : job26=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint16.paid26 pe
  subst j
  have e : job27=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint16.paid27 pe
def Point24Bank : Ledger.Prices r plan := by
  refine ⟨[28, 29, 30, 31, 32, 33, 34, 35],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job28=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint24.paid28 pe
  rcases listed with rfl | listed
  · have e : job29=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint24.paid29 pe
  rcases listed with rfl | listed
  · have e : job30=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint24.paid30 pe
  rcases listed with rfl | listed
  · have e : job31=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint24.paid31 pe
  rcases listed with rfl | listed
  · have e : job32=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint24.paid32 pe
  rcases listed with rfl | listed
  · have e : job33=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint24.paid33 pe
  rcases listed with rfl | listed
  · have e : job34=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint24.paid34 pe
  subst j
  have e : job35=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint24.paid35 pe
def Point32Bank : Ledger.Prices r plan := by
  refine ⟨[36, 37, 38, 39, 40, 41, 42, 43],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job36=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint32.paid36 pe
  rcases listed with rfl | listed
  · have e : job37=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint32.paid37 pe
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint32.paid38 pe
  rcases listed with rfl | listed
  · have e : job39=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint32.paid39 pe
  rcases listed with rfl | listed
  · have e : job40=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint32.paid40 pe
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint32.paid41 pe
  rcases listed with rfl | listed
  · have e : job42=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint32.paid42 pe
  subst j
  have e : job43=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint32.paid43 pe
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[44, 45, 46, 47, 48, 49, 50, 51],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job44=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint40.paid44 pe
  rcases listed with rfl | listed
  · have e : job45=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint40.paid45 pe
  rcases listed with rfl | listed
  · have e : job46=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint40.paid46 pe
  rcases listed with rfl | listed
  · have e : job47=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint40.paid47 pe
  rcases listed with rfl | listed
  · have e : job48=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint40.paid48 pe
  rcases listed with rfl | listed
  · have e : job49=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint40.paid49 pe
  rcases listed with rfl | listed
  · have e : job50=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint40.paid50 pe
  subst j
  have e : job51=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint40.paid51 pe
end
end ClosedCusp.Bank293Row254.Collected
namespace ClosedCusp.Bank293Row254.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point48Bank : Ledger.Prices r plan := by
  refine ⟨[52, 53, 85, 86, 87, 88, 89, 90],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job52=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint48.paid52 pe
  rcases listed with rfl | listed
  · have e : job53=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint48.paid53 pe
  rcases listed with rfl | listed
  · have e : job85=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint48.paid85 pe
  rcases listed with rfl | listed
  · have e : job86=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint48.paid86 pe
  rcases listed with rfl | listed
  · have e : job87=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint48.paid87 pe
  rcases listed with rfl | listed
  · have e : job88=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint48.paid88 pe
  rcases listed with rfl | listed
  · have e : job89=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint48.paid89 pe
  subst j
  have e : job90=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint48.paid90 pe
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[91, 92, 93, 94, 95, 96, 104, 105],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job91=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint56.paid91 pe
  rcases listed with rfl | listed
  · have e : job92=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint56.paid92 pe
  rcases listed with rfl | listed
  · have e : job93=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint56.paid93 pe
  rcases listed with rfl | listed
  · have e : job94=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint56.paid94 pe
  rcases listed with rfl | listed
  · have e : job95=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint56.paid95 pe
  rcases listed with rfl | listed
  · have e : job96=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint56.paid96 pe
  rcases listed with rfl | listed
  · have e : job104=b := Option.some.inj atJob
    exact e ▸ Funded254.CheckedPoint56.paid104 pe
  subst j
  have e : job105=b := Option.some.inj atJob
  exact e ▸ Funded254.CheckedPoint56.paid105 pe
def Point64Bank : Ledger.Prices r plan := by
  refine ⟨[106, 107, 108, 109, 110, 111, 112, 113],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job106=b := Option.some.inj atJob
    exact e ▸ Point64.paid106 pe
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ Point64.paid107 pe
  rcases listed with rfl | listed
  · have e : job108=b := Option.some.inj atJob
    exact e ▸ Point64.paid108 pe
  rcases listed with rfl | listed
  · have e : job109=b := Option.some.inj atJob
    exact e ▸ Point64.paid109 pe
  rcases listed with rfl | listed
  · have e : job110=b := Option.some.inj atJob
    exact e ▸ Point64.paid110 pe
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ Point64.paid111 pe
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ Point64.paid112 pe
  subst j
  have e : job113=b := Option.some.inj atJob
  exact e ▸ Point64.paid113 pe
def Point72Bank : Ledger.Prices r plan := by
  refine ⟨[114, 115, 116, 117, 118, 119, 120, 121],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job114=b := Option.some.inj atJob
    exact e ▸ Point72.paid114 pe
  rcases listed with rfl | listed
  · have e : job115=b := Option.some.inj atJob
    exact e ▸ Point72.paid115 pe
  rcases listed with rfl | listed
  · have e : job116=b := Option.some.inj atJob
    exact e ▸ Point72.paid116 pe
  rcases listed with rfl | listed
  · have e : job117=b := Option.some.inj atJob
    exact e ▸ Point72.paid117 pe
  rcases listed with rfl | listed
  · have e : job118=b := Option.some.inj atJob
    exact e ▸ Point72.paid118 pe
  rcases listed with rfl | listed
  · have e : job119=b := Option.some.inj atJob
    exact e ▸ Point72.paid119 pe
  rcases listed with rfl | listed
  · have e : job120=b := Option.some.inj atJob
    exact e ▸ Point72.paid120 pe
  subst j
  have e : job121=b := Option.some.inj atJob
  exact e ▸ Point72.paid121 pe
end
end ClosedCusp.Bank293Row254.Collected
namespace ClosedCusp.Bank293Row254.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point80Bank : Ledger.Prices r plan := by
  refine ⟨[122, 123, 124, 125, 126, 127, 128, 129],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job122=b := Option.some.inj atJob
    exact e ▸ Point80.paid122 pe
  rcases listed with rfl | listed
  · have e : job123=b := Option.some.inj atJob
    exact e ▸ Point80.paid123 pe
  rcases listed with rfl | listed
  · have e : job124=b := Option.some.inj atJob
    exact e ▸ Point80.paid124 pe
  rcases listed with rfl | listed
  · have e : job125=b := Option.some.inj atJob
    exact e ▸ Point80.paid125 pe
  rcases listed with rfl | listed
  · have e : job126=b := Option.some.inj atJob
    exact e ▸ Point80.paid126 pe
  rcases listed with rfl | listed
  · have e : job127=b := Option.some.inj atJob
    exact e ▸ Point80.paid127 pe
  rcases listed with rfl | listed
  · have e : job128=b := Option.some.inj atJob
    exact e ▸ Point80.paid128 pe
  subst j
  have e : job129=b := Option.some.inj atJob
  exact e ▸ Point80.paid129 pe
def Point88Bank : Ledger.Prices r plan := by
  refine ⟨[130, 131, 132, 133, 134, 135, 136, 137],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job130=b := Option.some.inj atJob
    exact e ▸ Point88.paid130 pe
  rcases listed with rfl | listed
  · have e : job131=b := Option.some.inj atJob
    exact e ▸ Point88.paid131 pe
  rcases listed with rfl | listed
  · have e : job132=b := Option.some.inj atJob
    exact e ▸ Point88.paid132 pe
  rcases listed with rfl | listed
  · have e : job133=b := Option.some.inj atJob
    exact e ▸ Point88.paid133 pe
  rcases listed with rfl | listed
  · have e : job134=b := Option.some.inj atJob
    exact e ▸ Point88.paid134 pe
  rcases listed with rfl | listed
  · have e : job135=b := Option.some.inj atJob
    exact e ▸ Point88.paid135 pe
  rcases listed with rfl | listed
  · have e : job136=b := Option.some.inj atJob
    exact e ▸ Point88.paid136 pe
  subst j
  have e : job137=b := Option.some.inj atJob
  exact e ▸ Point88.paid137 pe
def Point96Bank : Ledger.Prices r plan := by
  refine ⟨[138, 139, 140, 141, 142, 143, 144, 145],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job138=b := Option.some.inj atJob
    exact e ▸ Point96.paid138 pe
  rcases listed with rfl | listed
  · have e : job139=b := Option.some.inj atJob
    exact e ▸ Point96.paid139 pe
  rcases listed with rfl | listed
  · have e : job140=b := Option.some.inj atJob
    exact e ▸ Point96.paid140 pe
  rcases listed with rfl | listed
  · have e : job141=b := Option.some.inj atJob
    exact e ▸ Point96.paid141 pe
  rcases listed with rfl | listed
  · have e : job142=b := Option.some.inj atJob
    exact e ▸ Point96.paid142 pe
  rcases listed with rfl | listed
  · have e : job143=b := Option.some.inj atJob
    exact e ▸ Point96.paid143 pe
  rcases listed with rfl | listed
  · have e : job144=b := Option.some.inj atJob
    exact e ▸ Point96.paid144 pe
  subst j
  have e : job145=b := Option.some.inj atJob
  exact e ▸ Point96.paid145 pe
def Point104Bank : Ledger.Prices r plan := by
  refine ⟨[146, 147, 148, 149, 150, 151, 152, 153],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job146=b := Option.some.inj atJob
    exact e ▸ Point104.paid146 pe
  rcases listed with rfl | listed
  · have e : job147=b := Option.some.inj atJob
    exact e ▸ Point104.paid147 pe
  rcases listed with rfl | listed
  · have e : job148=b := Option.some.inj atJob
    exact e ▸ Point104.paid148 pe
  rcases listed with rfl | listed
  · have e : job149=b := Option.some.inj atJob
    exact e ▸ Point104.paid149 pe
  rcases listed with rfl | listed
  · have e : job150=b := Option.some.inj atJob
    exact e ▸ Point104.paid150 pe
  rcases listed with rfl | listed
  · have e : job151=b := Option.some.inj atJob
    exact e ▸ Point104.paid151 pe
  rcases listed with rfl | listed
  · have e : job152=b := Option.some.inj atJob
    exact e ▸ Point104.paid152 pe
  subst j
  have e : job153=b := Option.some.inj atJob
  exact e ▸ Point104.paid153 pe
end
end ClosedCusp.Bank293Row254.Collected
namespace ClosedCusp.Bank293Row254.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point112Bank : Ledger.Prices r plan := by
  refine ⟨[154, 155, 156, 157, 158, 159],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job154=b := Option.some.inj atJob
    exact e ▸ Point112.paid154 pe
  rcases listed with rfl | listed
  · have e : job155=b := Option.some.inj atJob
    exact e ▸ Point112.paid155 pe
  rcases listed with rfl | listed
  · have e : job156=b := Option.some.inj atJob
    exact e ▸ Point112.paid156 pe
  rcases listed with rfl | listed
  · have e : job157=b := Option.some.inj atJob
    exact e ▸ Point112.paid157 pe
  rcases listed with rfl | listed
  · have e : job158=b := Option.some.inj atJob
    exact e ▸ Point112.paid158 pe
  subst j
  have e : job159=b := Option.some.inj atJob
  exact e ▸ Point112.paid159 pe
end
end ClosedCusp.Bank293Row254.Collected
namespace ClosedCusp.Bank293Row254.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def banks : List (Ledger.Prices r plan) := [Head0Bank,Head8Bank,Head16Bank,Head24Bank,Head32Bank,Head40Bank,Point0Bank,Point8Bank,Point16Bank,Point24Bank,Point32Bank,Point40Bank,Point48Bank,Point56Bank,Point64Bank,Point72Bank,Point80Bank,Point88Bank,Point96Bank,Point104Bank,Point112Bank]
theorem squareReceipts (pe : LegendreInputs.PrimeEstimates) : Funded254.Squares := by
  intro j mem b atJob
  apply PrimeAlternative.SmoothSquares.Flexible.R254Funded.squares pe j b atJob
  have all : Funded254.squares.all (fun j=>(Funded254.plan.jobs[j]?.map Uniform.square).getD false)=true := by decide +kernel
  simpa only [atJob,Option.map_some,Option.getD_some] using List.all_eq_true.mp all j mem
theorem registered (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := by
  refine ⟨debit,affordable.1,plan,GrantRows.register r debit plan affordable.2 (Ledger.assemble (families:=banks) (by decide +kernel) pe) ?_⟩
  apply Ledger.moveOsc Funded254.plan values
  intro j b hb h; exact Funded254.allOsc pe (squareReceipts pe) b (List.mem_iff_getElem?.mpr ⟨j,hb⟩) h
#print axioms registered
end
end ClosedCusp.Bank293Row254.Collected
