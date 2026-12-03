import S8.RealRows.Dyadic250Plan
import S8.RealRows.Common250OrdinaryHead0
import S8.RealRows.Common250OrdinaryHead32
import S8.RealRows.Dyadic250Points004
import S8.RealRows.Dyadic250Points008
import S8.RealRows.Dyadic250Points012
import S8.RealRows.Dyadic250Points016
import S8.RealRows.Dyadic250Points020
import S8.RealRows.Dyadic250Points024
import S8.RealRows.Dyadic250Points028
import S8.RealRows.Dyadic250Points032
import S8.RealRows.Dyadic250Points036
import S8.RealRows.Dyadic250Points040
import S8.RealRows.Dyadic250Points044
import S8.RealRows.Dyadic250Points048
import S8.RealRows.Dyadic250Points052
import S8.RealRows.Dyadic250Points085
import S8.RealRows.Dyadic250Points089
import S8.RealRows.Dyadic250Points093
import S8.RealRows.Dyadic250Points118
import S8.RealRows.Dyadic250Points122
import S8.RealRows.Dyadic250Points126
import S8.RealRows.Dyadic250Points130
import S8.RealRows.Dyadic250Points134
import S8.RealRows.Dyadic250Points138
import S8.RealRows.Dyadic250Points099
import S8.RealRows.Dyadic250Points106
import S8.RealRows.Dyadic250Points110
import S8.RealRows.Dyadic250Points114
import S8.RealRows.Dyadic250Points142
import S8.RealRows.Dyadic250Points146
import S8.RealRows.Dyadic250Points150
import S8.RealRows.Dyadic250Points154
import S8.RealRows.Common250OrdinaryPoint120
import WindowUnion
import S8.RealRows.Funded250Osc
import PrimeAlternative.SmoothSquares.Flexible.SharedLowReady
namespace ClosedCusp.Dyadic250.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head0Bank : Ledger.Prices r plan := by
  refine ⟨[0, 1, 2, 3, 55, 56, 57, 58],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead0.paid0 pe
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead0.paid1 pe
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead0.paid2 pe
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead0.paid3 pe
  rcases listed with rfl | listed
  · have e : job55=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead0.paid55 pe
  rcases listed with rfl | listed
  · have e : job56=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead0.paid56 pe
  rcases listed with rfl | listed
  · have e : job57=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead0.paid57 pe
  subst j
  have e : job58=b := Option.some.inj atJob
  exact e ▸ Funded250.CheckedHead0.paid58 pe
def Head8Bank : Ledger.Prices r plan := by
  refine ⟨[59, 60, 61, 62, 63, 64, 65, 66],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job59=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead8.paid59 pe
  rcases listed with rfl | listed
  · have e : job60=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead8.paid60 pe
  rcases listed with rfl | listed
  · have e : job61=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead8.paid61 pe
  rcases listed with rfl | listed
  · have e : job62=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead8.paid62 pe
  rcases listed with rfl | listed
  · have e : job63=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead8.paid63 pe
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead8.paid64 pe
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead8.paid65 pe
  subst j
  have e : job66=b := Option.some.inj atJob
  exact e ▸ Funded250.CheckedHead8.paid66 pe
def Head16Bank : Ledger.Prices r plan := by
  refine ⟨[67, 68, 69, 70, 71, 72, 73, 74],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead16.paid67 pe
  rcases listed with rfl | listed
  · have e : job68=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead16.paid68 pe
  rcases listed with rfl | listed
  · have e : job69=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead16.paid69 pe
  rcases listed with rfl | listed
  · have e : job70=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead16.paid70 pe
  rcases listed with rfl | listed
  · have e : job71=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead16.paid71 pe
  rcases listed with rfl | listed
  · have e : job72=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead16.paid72 pe
  rcases listed with rfl | listed
  · have e : job73=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead16.paid73 pe
  subst j
  have e : job74=b := Option.some.inj atJob
  exact e ▸ Funded250.CheckedHead16.paid74 pe
def Head24Bank : Ledger.Prices r plan := by
  refine ⟨[75, 76, 77, 78, 79, 80, 81, 82],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job75=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead24.paid75 pe
  rcases listed with rfl | listed
  · have e : job76=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead24.paid76 pe
  rcases listed with rfl | listed
  · have e : job77=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead24.paid77 pe
  rcases listed with rfl | listed
  · have e : job78=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead24.paid78 pe
  rcases listed with rfl | listed
  · have e : job79=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead24.paid79 pe
  rcases listed with rfl | listed
  · have e : job80=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead24.paid80 pe
  rcases listed with rfl | listed
  · have e : job81=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead24.paid81 pe
  subst j
  have e : job82=b := Option.some.inj atJob
  exact e ▸ Funded250.CheckedHead24.paid82 pe
end
end ClosedCusp.Dyadic250.Collected
namespace ClosedCusp.Dyadic250.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head32Bank : Ledger.Prices r plan := by
  refine ⟨[84, 97, 98, 100, 101, 102],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job84=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead32.paid84 pe
  rcases listed with rfl | listed
  · have e : job97=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead32.paid97 pe
  rcases listed with rfl | listed
  · have e : job98=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead32.paid98 pe
  rcases listed with rfl | listed
  · have e : job100=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead32.paid100 pe
  rcases listed with rfl | listed
  · have e : job101=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedHead32.paid101 pe
  subst j
  have e : job102=b := Option.some.inj atJob
  exact e ▸ Funded250.CheckedHead32.paid102 pe
def Point0Bank : Ledger.Prices r plan := by
  refine ⟨[4, 5, 6, 7, 8, 9, 10, 11],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid4 pe
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid5 pe
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid6 pe
  rcases listed with rfl | listed
  · have e : job7=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid7 pe
  rcases listed with rfl | listed
  · have e : job8=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid8 pe
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid9 pe
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid10 pe
  subst j
  have e : job11=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid11 pe
def Point8Bank : Ledger.Prices r plan := by
  refine ⟨[12, 13, 14, 15, 16, 17, 18, 19],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job12=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid12 pe
  rcases listed with rfl | listed
  · have e : job13=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid13 pe
  rcases listed with rfl | listed
  · have e : job14=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid14 pe
  rcases listed with rfl | listed
  · have e : job15=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid15 pe
  rcases listed with rfl | listed
  · have e : job16=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid16 pe
  rcases listed with rfl | listed
  · have e : job17=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid17 pe
  rcases listed with rfl | listed
  · have e : job18=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid18 pe
  subst j
  have e : job19=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid19 pe
def Point16Bank : Ledger.Prices r plan := by
  refine ⟨[20, 21, 22, 23, 24, 25, 26, 27],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job20=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid20 pe
  rcases listed with rfl | listed
  · have e : job21=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid21 pe
  rcases listed with rfl | listed
  · have e : job22=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid22 pe
  rcases listed with rfl | listed
  · have e : job23=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid23 pe
  rcases listed with rfl | listed
  · have e : job24=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid24 pe
  rcases listed with rfl | listed
  · have e : job25=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid25 pe
  rcases listed with rfl | listed
  · have e : job26=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid26 pe
  subst j
  have e : job27=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid27 pe
end
end ClosedCusp.Dyadic250.Collected
namespace ClosedCusp.Dyadic250.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point24Bank : Ledger.Prices r plan := by
  refine ⟨[28, 29, 30, 31, 32, 33, 34, 35],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job28=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid28 pe
  rcases listed with rfl | listed
  · have e : job29=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid29 pe
  rcases listed with rfl | listed
  · have e : job30=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid30 pe
  rcases listed with rfl | listed
  · have e : job31=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid31 pe
  rcases listed with rfl | listed
  · have e : job32=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid32 pe
  rcases listed with rfl | listed
  · have e : job33=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid33 pe
  rcases listed with rfl | listed
  · have e : job34=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid34 pe
  subst j
  have e : job35=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid35 pe
def Point32Bank : Ledger.Prices r plan := by
  refine ⟨[36, 37, 38, 39, 40, 41, 42, 43],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job36=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid36 pe
  rcases listed with rfl | listed
  · have e : job37=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid37 pe
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid38 pe
  rcases listed with rfl | listed
  · have e : job39=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid39 pe
  rcases listed with rfl | listed
  · have e : job40=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid40 pe
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid41 pe
  rcases listed with rfl | listed
  · have e : job42=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid42 pe
  subst j
  have e : job43=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid43 pe
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[44, 45, 46, 47, 48, 49, 50, 51],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job44=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid44 pe
  rcases listed with rfl | listed
  · have e : job45=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid45 pe
  rcases listed with rfl | listed
  · have e : job46=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid46 pe
  rcases listed with rfl | listed
  · have e : job47=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid47 pe
  rcases listed with rfl | listed
  · have e : job48=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid48 pe
  rcases listed with rfl | listed
  · have e : job49=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid49 pe
  rcases listed with rfl | listed
  · have e : job50=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid50 pe
  subst j
  have e : job51=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid51 pe
def Point48Bank : Ledger.Prices r plan := by
  refine ⟨[52, 53, 54, 83, 85, 86, 87, 88],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job52=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid52 pe
  rcases listed with rfl | listed
  · have e : job53=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid53 pe
  rcases listed with rfl | listed
  · have e : job54=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid54 pe
  rcases listed with rfl | listed
  · have e : job83=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid83 pe
  rcases listed with rfl | listed
  · have e : job85=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid85 pe
  rcases listed with rfl | listed
  · have e : job86=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid86 pe
  rcases listed with rfl | listed
  · have e : job87=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid87 pe
  subst j
  have e : job88=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid88 pe
end
end ClosedCusp.Dyadic250.Collected
namespace ClosedCusp.Dyadic250.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[89, 90, 91, 92, 93, 94, 95, 96],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job89=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid89 pe
  rcases listed with rfl | listed
  · have e : job90=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid90 pe
  rcases listed with rfl | listed
  · have e : job91=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid91 pe
  rcases listed with rfl | listed
  · have e : job92=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid92 pe
  rcases listed with rfl | listed
  · have e : job93=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid93 pe
  rcases listed with rfl | listed
  · have e : job94=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid94 pe
  rcases listed with rfl | listed
  · have e : job95=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid95 pe
  subst j
  have e : job96=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid96 pe
def Point64Bank : Ledger.Prices r plan := by
  refine ⟨[99, 103, 104, 105, 106, 107, 108, 109],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job99=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid99 pe
  rcases listed with rfl | listed
  · have e : job103=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid103 pe
  rcases listed with rfl | listed
  · have e : job104=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid104 pe
  rcases listed with rfl | listed
  · have e : job105=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid105 pe
  rcases listed with rfl | listed
  · have e : job106=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid106 pe
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid107 pe
  rcases listed with rfl | listed
  · have e : job108=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid108 pe
  subst j
  have e : job109=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid109 pe
def Point72Bank : Ledger.Prices r plan := by
  refine ⟨[110, 111, 112, 113, 114, 115, 116, 117],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job110=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid110 pe
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid111 pe
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid112 pe
  rcases listed with rfl | listed
  · have e : job113=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid113 pe
  rcases listed with rfl | listed
  · have e : job114=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid114 pe
  rcases listed with rfl | listed
  · have e : job115=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid115 pe
  rcases listed with rfl | listed
  · have e : job116=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid116 pe
  subst j
  have e : job117=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid117 pe
def Point80Bank : Ledger.Prices r plan := by
  refine ⟨[118, 119, 120, 121, 122, 123, 124, 125],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job118=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid118 pe
  rcases listed with rfl | listed
  · have e : job119=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid119 pe
  rcases listed with rfl | listed
  · have e : job120=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid120 pe
  rcases listed with rfl | listed
  · have e : job121=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid121 pe
  rcases listed with rfl | listed
  · have e : job122=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid122 pe
  rcases listed with rfl | listed
  · have e : job123=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid123 pe
  rcases listed with rfl | listed
  · have e : job124=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid124 pe
  subst j
  have e : job125=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid125 pe
end
end ClosedCusp.Dyadic250.Collected
namespace ClosedCusp.Dyadic250.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point88Bank : Ledger.Prices r plan := by
  refine ⟨[126, 127, 128, 129, 130, 131, 132, 133],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job126=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid126 pe
  rcases listed with rfl | listed
  · have e : job127=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid127 pe
  rcases listed with rfl | listed
  · have e : job128=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid128 pe
  rcases listed with rfl | listed
  · have e : job129=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid129 pe
  rcases listed with rfl | listed
  · have e : job130=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid130 pe
  rcases listed with rfl | listed
  · have e : job131=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid131 pe
  rcases listed with rfl | listed
  · have e : job132=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid132 pe
  subst j
  have e : job133=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid133 pe
def Point96Bank : Ledger.Prices r plan := by
  refine ⟨[134, 135, 136, 137, 138, 139, 140, 141],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job134=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid134 pe
  rcases listed with rfl | listed
  · have e : job135=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid135 pe
  rcases listed with rfl | listed
  · have e : job136=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid136 pe
  rcases listed with rfl | listed
  · have e : job137=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid137 pe
  rcases listed with rfl | listed
  · have e : job138=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid138 pe
  rcases listed with rfl | listed
  · have e : job139=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid139 pe
  rcases listed with rfl | listed
  · have e : job140=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid140 pe
  subst j
  have e : job141=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid141 pe
def Point104Bank : Ledger.Prices r plan := by
  refine ⟨[142, 143, 144, 145, 146, 147, 148, 149],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job142=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid142 pe
  rcases listed with rfl | listed
  · have e : job143=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid143 pe
  rcases listed with rfl | listed
  · have e : job144=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid144 pe
  rcases listed with rfl | listed
  · have e : job145=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid145 pe
  rcases listed with rfl | listed
  · have e : job146=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid146 pe
  rcases listed with rfl | listed
  · have e : job147=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid147 pe
  rcases listed with rfl | listed
  · have e : job148=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid148 pe
  subst j
  have e : job149=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid149 pe
def Point112Bank : Ledger.Prices r plan := by
  refine ⟨[150, 151, 152, 153, 154, 155, 156, 157],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job150=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid150 pe
  rcases listed with rfl | listed
  · have e : job151=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid151 pe
  rcases listed with rfl | listed
  · have e : job152=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid152 pe
  rcases listed with rfl | listed
  · have e : job153=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid153 pe
  rcases listed with rfl | listed
  · have e : job154=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid154 pe
  rcases listed with rfl | listed
  · have e : job155=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid155 pe
  rcases listed with rfl | listed
  · have e : job156=b := Option.some.inj atJob
    exact e ▸ Dyadic250.Exec.paid156 pe
  subst j
  have e : job157=b := Option.some.inj atJob
  exact e ▸ Dyadic250.Exec.paid157 pe
end
end ClosedCusp.Dyadic250.Collected
namespace ClosedCusp.Dyadic250.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point120Bank : Ledger.Prices r plan := by
  refine ⟨[158, 159],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job158=b := Option.some.inj atJob
    exact e ▸ Funded250.CheckedPoint120.paid158 pe
  subst j
  have e : job159=b := Option.some.inj atJob
  exact e ▸ Funded250.CheckedPoint120.paid159 pe
end
end ClosedCusp.Dyadic250.Collected
namespace ClosedCusp.Dyadic250.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def banks : List (Ledger.Prices r plan) := [Head0Bank,Head8Bank,Head16Bank,Head24Bank,Head32Bank,Point0Bank,Point8Bank,Point16Bank,Point24Bank,Point32Bank,Point40Bank,Point48Bank,Point56Bank,Point64Bank,Point72Bank,Point80Bank,Point88Bank,Point96Bank,Point104Bank,Point112Bank,Point120Bank]
theorem squareReceipts (pe : LegendreInputs.PrimeEstimates) : Funded250.Squares := by
  intro j mem b atJob
  apply PrimeAlternative.SmoothSquares.Flexible.R250Funded.squares pe j b atJob
  have all : Funded250.squares.all (fun j=>(Funded250.plan.jobs[j]?.map Uniform.square).getD false)=true := by decide +kernel
  simpa only [atJob,Option.map_some,Option.getD_some] using List.all_eq_true.mp all j mem
theorem registered (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := by
  refine ⟨debit,affordable.1,plan,GrantRows.register r debit plan affordable.2 (Ledger.assemble (families:=banks) (by
    change (List.range plan.jobs.length).all (fun j => ([[0, 1, 2, 3, 55, 56, 57, 58],[59, 60, 61, 62, 63, 64, 65, 66],[67, 68, 69, 70, 71, 72, 73, 74],[75, 76, 77, 78, 79, 80, 81, 82],[84, 97, 98, 100, 101, 102],[4, 5, 6, 7, 8, 9, 10, 11],[12, 13, 14, 15, 16, 17, 18, 19],[20, 21, 22, 23, 24, 25, 26, 27],[28, 29, 30, 31, 32, 33, 34, 35],[36, 37, 38, 39, 40, 41, 42, 43],[44, 45, 46, 47, 48, 49, 50, 51],[52, 53, 54, 83, 85, 86, 87, 88],[89, 90, 91, 92, 93, 94, 95, 96],[99, 103, 104, 105, 106, 107, 108, 109],[110, 111, 112, 113, 114, 115, 116, 117],[118, 119, 120, 121, 122, 123, 124, 125],[126, 127, 128, 129, 130, 131, 132, 133],[134, 135, 136, 137, 138, 139, 140, 141],[142, 143, 144, 145, 146, 147, 148, 149],[150, 151, 152, 153, 154, 155, 156, 157],[158, 159]] : List (List ℕ)).any (fun row => row.contains j)) = true
    decide +kernel) pe) ?_⟩
  apply Ledger.moveOsc Funded250.plan values
  intro j b hb h; exact Funded250.allOsc pe (squareReceipts pe) b (List.mem_iff_getElem?.mpr ⟨j,hb⟩) h
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 250 254 :=
  ConsecutiveSquares.WindowUnion.ofBand (r:=r) rfl rfl (GrantRows.good pe r (S8RowBasis.mem 44) (registered pe))
#print axioms registered
#print axioms interval
end
end ClosedCusp.Dyadic250.Collected
