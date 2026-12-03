import S8.RealRows.Dyadic244Plan
import S8.RealRows.Common244OrdinaryHead0
import S8.RealRows.Common244OrdinaryHead32
import S8.RealRows.Dyadic244Points004
import S8.RealRows.Dyadic244Points008
import S8.RealRows.Dyadic244Points012
import S8.RealRows.Dyadic244Points044
import S8.RealRows.Dyadic244Points048
import S8.RealRows.Dyadic244Points052
import S8.RealRows.Dyadic244Points056
import S8.RealRows.Dyadic244Points060
import S8.RealRows.Dyadic244Points086
import S8.RealRows.Dyadic244Points090
import S8.RealRows.Dyadic244Points094
import S8.RealRows.Dyadic244Points098
import S8.RealRows.Dyadic244Points070
import S8.RealRows.Dyadic244Points074
import S8.RealRows.Dyadic244Points078
import S8.RealRows.Dyadic244Points082
import S8.RealRows.Dyadic244Points110
import S8.RealRows.Dyadic244Points114
import S8.RealRows.Dyadic244Points118
import S8.RealRows.Dyadic244Points122
import S8.RealRows.Dyadic244Points102
import S8.RealRows.Dyadic244Points106
import WindowUnion
import S8.RealRows.Funded244Osc
import PrimeAlternative.SmoothSquares.Flexible.SharedLowReady
namespace ClosedCusp.Dyadic244.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head0Bank : Ledger.Prices r plan := by
  refine ⟨[0, 1, 2, 3, 16, 17, 18, 19],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead0.paid0 pe
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead0.paid1 pe
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead0.paid2 pe
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead0.paid3 pe
  rcases listed with rfl | listed
  · have e : job16=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead0.paid16 pe
  rcases listed with rfl | listed
  · have e : job17=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead0.paid17 pe
  rcases listed with rfl | listed
  · have e : job18=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead0.paid18 pe
  subst j
  have e : job19=b := Option.some.inj atJob
  exact e ▸ Funded244.CheckedHead0.paid19 pe
def Head8Bank : Ledger.Prices r plan := by
  refine ⟨[20, 21, 22, 23, 24, 25, 26, 27],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job20=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead8.paid20 pe
  rcases listed with rfl | listed
  · have e : job21=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead8.paid21 pe
  rcases listed with rfl | listed
  · have e : job22=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead8.paid22 pe
  rcases listed with rfl | listed
  · have e : job23=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead8.paid23 pe
  rcases listed with rfl | listed
  · have e : job24=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead8.paid24 pe
  rcases listed with rfl | listed
  · have e : job25=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead8.paid25 pe
  rcases listed with rfl | listed
  · have e : job26=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead8.paid26 pe
  subst j
  have e : job27=b := Option.some.inj atJob
  exact e ▸ Funded244.CheckedHead8.paid27 pe
def Head16Bank : Ledger.Prices r plan := by
  refine ⟨[28, 29, 30, 31, 32, 33, 34, 35],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job28=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead16.paid28 pe
  rcases listed with rfl | listed
  · have e : job29=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead16.paid29 pe
  rcases listed with rfl | listed
  · have e : job30=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead16.paid30 pe
  rcases listed with rfl | listed
  · have e : job31=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead16.paid31 pe
  rcases listed with rfl | listed
  · have e : job32=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead16.paid32 pe
  rcases listed with rfl | listed
  · have e : job33=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead16.paid33 pe
  rcases listed with rfl | listed
  · have e : job34=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead16.paid34 pe
  subst j
  have e : job35=b := Option.some.inj atJob
  exact e ▸ Funded244.CheckedHead16.paid35 pe
def Head24Bank : Ledger.Prices r plan := by
  refine ⟨[36, 37, 38, 39, 40, 41, 42, 43],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job36=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead24.paid36 pe
  rcases listed with rfl | listed
  · have e : job37=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead24.paid37 pe
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead24.paid38 pe
  rcases listed with rfl | listed
  · have e : job39=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead24.paid39 pe
  rcases listed with rfl | listed
  · have e : job40=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead24.paid40 pe
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead24.paid41 pe
  rcases listed with rfl | listed
  · have e : job42=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead24.paid42 pe
  subst j
  have e : job43=b := Option.some.inj atJob
  exact e ▸ Funded244.CheckedHead24.paid43 pe
end
end ClosedCusp.Dyadic244.Collected
namespace ClosedCusp.Dyadic244.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head32Bank : Ledger.Prices r plan := by
  refine ⟨[64, 65, 66, 67, 68, 69],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead32.paid64 pe
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead32.paid65 pe
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead32.paid66 pe
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead32.paid67 pe
  rcases listed with rfl | listed
  · have e : job68=b := Option.some.inj atJob
    exact e ▸ Funded244.CheckedHead32.paid68 pe
  subst j
  have e : job69=b := Option.some.inj atJob
  exact e ▸ Funded244.CheckedHead32.paid69 pe
def Point0Bank : Ledger.Prices r plan := by
  refine ⟨[4, 5, 6, 7, 8, 9, 10, 11],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid4 pe
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid5 pe
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid6 pe
  rcases listed with rfl | listed
  · have e : job7=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid7 pe
  rcases listed with rfl | listed
  · have e : job8=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid8 pe
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid9 pe
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid10 pe
  subst j
  have e : job11=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid11 pe
def Point8Bank : Ledger.Prices r plan := by
  refine ⟨[12, 13, 14, 15, 44, 45, 46, 47],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job12=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid12 pe
  rcases listed with rfl | listed
  · have e : job13=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid13 pe
  rcases listed with rfl | listed
  · have e : job14=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid14 pe
  rcases listed with rfl | listed
  · have e : job15=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid15 pe
  rcases listed with rfl | listed
  · have e : job44=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid44 pe
  rcases listed with rfl | listed
  · have e : job45=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid45 pe
  rcases listed with rfl | listed
  · have e : job46=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid46 pe
  subst j
  have e : job47=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid47 pe
def Point16Bank : Ledger.Prices r plan := by
  refine ⟨[48, 49, 50, 51, 52, 53, 54, 55],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job48=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid48 pe
  rcases listed with rfl | listed
  · have e : job49=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid49 pe
  rcases listed with rfl | listed
  · have e : job50=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid50 pe
  rcases listed with rfl | listed
  · have e : job51=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid51 pe
  rcases listed with rfl | listed
  · have e : job52=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid52 pe
  rcases listed with rfl | listed
  · have e : job53=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid53 pe
  rcases listed with rfl | listed
  · have e : job54=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid54 pe
  subst j
  have e : job55=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid55 pe
end
end ClosedCusp.Dyadic244.Collected
namespace ClosedCusp.Dyadic244.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point24Bank : Ledger.Prices r plan := by
  refine ⟨[56, 57, 58, 59, 60, 61, 62, 63],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job56=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid56 pe
  rcases listed with rfl | listed
  · have e : job57=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid57 pe
  rcases listed with rfl | listed
  · have e : job58=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid58 pe
  rcases listed with rfl | listed
  · have e : job59=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid59 pe
  rcases listed with rfl | listed
  · have e : job60=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid60 pe
  rcases listed with rfl | listed
  · have e : job61=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid61 pe
  rcases listed with rfl | listed
  · have e : job62=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid62 pe
  subst j
  have e : job63=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid63 pe
def Point32Bank : Ledger.Prices r plan := by
  refine ⟨[70, 71, 72, 73, 74, 75, 76, 77],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job70=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid70 pe
  rcases listed with rfl | listed
  · have e : job71=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid71 pe
  rcases listed with rfl | listed
  · have e : job72=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid72 pe
  rcases listed with rfl | listed
  · have e : job73=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid73 pe
  rcases listed with rfl | listed
  · have e : job74=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid74 pe
  rcases listed with rfl | listed
  · have e : job75=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid75 pe
  rcases listed with rfl | listed
  · have e : job76=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid76 pe
  subst j
  have e : job77=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid77 pe
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[78, 79, 80, 81, 82, 83, 84, 85],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job78=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid78 pe
  rcases listed with rfl | listed
  · have e : job79=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid79 pe
  rcases listed with rfl | listed
  · have e : job80=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid80 pe
  rcases listed with rfl | listed
  · have e : job81=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid81 pe
  rcases listed with rfl | listed
  · have e : job82=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid82 pe
  rcases listed with rfl | listed
  · have e : job83=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid83 pe
  rcases listed with rfl | listed
  · have e : job84=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid84 pe
  subst j
  have e : job85=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid85 pe
def Point48Bank : Ledger.Prices r plan := by
  refine ⟨[86, 87, 88, 89, 90, 91, 92, 93],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job86=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid86 pe
  rcases listed with rfl | listed
  · have e : job87=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid87 pe
  rcases listed with rfl | listed
  · have e : job88=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid88 pe
  rcases listed with rfl | listed
  · have e : job89=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid89 pe
  rcases listed with rfl | listed
  · have e : job90=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid90 pe
  rcases listed with rfl | listed
  · have e : job91=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid91 pe
  rcases listed with rfl | listed
  · have e : job92=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid92 pe
  subst j
  have e : job93=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid93 pe
end
end ClosedCusp.Dyadic244.Collected
namespace ClosedCusp.Dyadic244.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[94, 95, 96, 97, 98, 99, 100, 101],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job94=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid94 pe
  rcases listed with rfl | listed
  · have e : job95=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid95 pe
  rcases listed with rfl | listed
  · have e : job96=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid96 pe
  rcases listed with rfl | listed
  · have e : job97=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid97 pe
  rcases listed with rfl | listed
  · have e : job98=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid98 pe
  rcases listed with rfl | listed
  · have e : job99=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid99 pe
  rcases listed with rfl | listed
  · have e : job100=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid100 pe
  subst j
  have e : job101=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid101 pe
def Point64Bank : Ledger.Prices r plan := by
  refine ⟨[102, 103, 104, 105, 106, 107, 108, 109],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job102=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid102 pe
  rcases listed with rfl | listed
  · have e : job103=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid103 pe
  rcases listed with rfl | listed
  · have e : job104=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid104 pe
  rcases listed with rfl | listed
  · have e : job105=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid105 pe
  rcases listed with rfl | listed
  · have e : job106=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid106 pe
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid107 pe
  rcases listed with rfl | listed
  · have e : job108=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid108 pe
  subst j
  have e : job109=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid109 pe
def Point72Bank : Ledger.Prices r plan := by
  refine ⟨[110, 111, 112, 113, 114, 115, 116, 117],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job110=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid110 pe
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid111 pe
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid112 pe
  rcases listed with rfl | listed
  · have e : job113=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid113 pe
  rcases listed with rfl | listed
  · have e : job114=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid114 pe
  rcases listed with rfl | listed
  · have e : job115=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid115 pe
  rcases listed with rfl | listed
  · have e : job116=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid116 pe
  subst j
  have e : job117=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid117 pe
def Point80Bank : Ledger.Prices r plan := by
  refine ⟨[118, 119, 120, 121, 122, 123, 124],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job118=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid118 pe
  rcases listed with rfl | listed
  · have e : job119=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid119 pe
  rcases listed with rfl | listed
  · have e : job120=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid120 pe
  rcases listed with rfl | listed
  · have e : job121=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid121 pe
  rcases listed with rfl | listed
  · have e : job122=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid122 pe
  rcases listed with rfl | listed
  · have e : job123=b := Option.some.inj atJob
    exact e ▸ Dyadic244.Exec.paid123 pe
  subst j
  have e : job124=b := Option.some.inj atJob
  exact e ▸ Dyadic244.Exec.paid124 pe
end
end ClosedCusp.Dyadic244.Collected
namespace ClosedCusp.Dyadic244.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def banks : List (Ledger.Prices r plan) := [Head0Bank,Head8Bank,Head16Bank,Head24Bank,Head32Bank,Point0Bank,Point8Bank,Point16Bank,Point24Bank,Point32Bank,Point40Bank,Point48Bank,Point56Bank,Point64Bank,Point72Bank,Point80Bank]
theorem squareReceipts (pe : LegendreInputs.PrimeEstimates) : Funded244.Squares := by
  intro j mem b atJob
  apply PrimeAlternative.SmoothSquares.Flexible.R244Funded.squares pe j b atJob
  have all : Funded244.squares.all (fun j=>(Funded244.plan.jobs[j]?.map Uniform.square).getD false)=true := by decide +kernel
  simpa only [atJob,Option.map_some,Option.getD_some] using List.all_eq_true.mp all j mem
theorem registered (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := by
  refine ⟨debit,affordable.1,plan,GrantRows.register r debit plan affordable.2 (Ledger.assemble (families:=banks) (by
    change (List.range plan.jobs.length).all (fun j => ([[0, 1, 2, 3, 16, 17, 18, 19],[20, 21, 22, 23, 24, 25, 26, 27],[28, 29, 30, 31, 32, 33, 34, 35],[36, 37, 38, 39, 40, 41, 42, 43],[64, 65, 66, 67, 68, 69],[4, 5, 6, 7, 8, 9, 10, 11],[12, 13, 14, 15, 44, 45, 46, 47],[48, 49, 50, 51, 52, 53, 54, 55],[56, 57, 58, 59, 60, 61, 62, 63],[70, 71, 72, 73, 74, 75, 76, 77],[78, 79, 80, 81, 82, 83, 84, 85],[86, 87, 88, 89, 90, 91, 92, 93],[94, 95, 96, 97, 98, 99, 100, 101],[102, 103, 104, 105, 106, 107, 108, 109],[110, 111, 112, 113, 114, 115, 116, 117],[118, 119, 120, 121, 122, 123, 124]] : List (List ℕ)).any (fun row => row.contains j)) = true
    decide +kernel) pe) ?_⟩
  apply Ledger.moveOsc Funded244.plan values
  intro j b hb h; exact Funded244.allOsc pe (squareReceipts pe) b (List.mem_iff_getElem?.mpr ⟨j,hb⟩) h
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 244 247 :=
  ConsecutiveSquares.WindowUnion.ofBand (r:=r) rfl rfl (GrantRows.good pe r (S8RowBasis.mem 42) (registered pe))
#print axioms registered
#print axioms interval
end
end ClosedCusp.Dyadic244.Collected
