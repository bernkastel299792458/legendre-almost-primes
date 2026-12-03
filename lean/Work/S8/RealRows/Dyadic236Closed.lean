import S8.RealRows.Dyadic236Plan
import S8.RealRows.Common236OrdinaryHead0
import S8.RealRows.Common236OrdinaryHead32
import S8.RealRows.Dyadic236Points004
import S8.RealRows.Dyadic236Points008
import S8.RealRows.Dyadic236Points012
import S8.RealRows.Dyadic236Points016
import S8.RealRows.Dyadic236Points046
import S8.RealRows.Dyadic236Points050
import S8.RealRows.Dyadic236Points054
import S8.RealRows.Dyadic236Points058
import S8.RealRows.Dyadic236Points083
import S8.RealRows.Dyadic236Points087
import S8.RealRows.Dyadic236Points091
import S8.RealRows.Dyadic236Points095
import S8.RealRows.Dyadic236Points099
import S8.RealRows.Dyadic236Points103
import S8.RealRows.Dyadic236Points062
import S8.RealRows.Dyadic236Points071
import S8.RealRows.Dyadic236Points075
import S8.RealRows.Dyadic236Points079
import S8.RealRows.Dyadic236Points107
import S8.RealRows.Dyadic236Points111
import S8.RealRows.Dyadic236Points115
import S8.RealRows.Dyadic236Points119
import S8.RealRows.Common236OrdinaryPoint88
import WindowUnion
import S8.RealRows.Funded236Osc
import PrimeAlternative.SmoothSquares.Flexible.SharedLowTail
namespace ClosedCusp.Dyadic236.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head0Bank : Ledger.Prices r plan := by
  refine ⟨[0, 1, 2, 3, 17, 18, 19, 20],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead0.paid0 pe
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead0.paid1 pe
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead0.paid2 pe
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead0.paid3 pe
  rcases listed with rfl | listed
  · have e : job17=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead0.paid17 pe
  rcases listed with rfl | listed
  · have e : job18=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead0.paid18 pe
  rcases listed with rfl | listed
  · have e : job19=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead0.paid19 pe
  subst j
  have e : job20=b := Option.some.inj atJob
  exact e ▸ Funded236.CheckedHead0.paid20 pe
def Head8Bank : Ledger.Prices r plan := by
  refine ⟨[21, 22, 23, 24, 25, 26, 27, 28],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job21=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead8.paid21 pe
  rcases listed with rfl | listed
  · have e : job22=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead8.paid22 pe
  rcases listed with rfl | listed
  · have e : job23=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead8.paid23 pe
  rcases listed with rfl | listed
  · have e : job24=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead8.paid24 pe
  rcases listed with rfl | listed
  · have e : job25=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead8.paid25 pe
  rcases listed with rfl | listed
  · have e : job26=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead8.paid26 pe
  rcases listed with rfl | listed
  · have e : job27=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead8.paid27 pe
  subst j
  have e : job28=b := Option.some.inj atJob
  exact e ▸ Funded236.CheckedHead8.paid28 pe
def Head16Bank : Ledger.Prices r plan := by
  refine ⟨[29, 30, 31, 32, 33, 34, 35, 36],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job29=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead16.paid29 pe
  rcases listed with rfl | listed
  · have e : job30=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead16.paid30 pe
  rcases listed with rfl | listed
  · have e : job31=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead16.paid31 pe
  rcases listed with rfl | listed
  · have e : job32=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead16.paid32 pe
  rcases listed with rfl | listed
  · have e : job33=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead16.paid33 pe
  rcases listed with rfl | listed
  · have e : job34=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead16.paid34 pe
  rcases listed with rfl | listed
  · have e : job35=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead16.paid35 pe
  subst j
  have e : job36=b := Option.some.inj atJob
  exact e ▸ Funded236.CheckedHead16.paid36 pe
def Head24Bank : Ledger.Prices r plan := by
  refine ⟨[37, 38, 39, 40, 41, 42, 64, 65],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job37=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead24.paid37 pe
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead24.paid38 pe
  rcases listed with rfl | listed
  · have e : job39=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead24.paid39 pe
  rcases listed with rfl | listed
  · have e : job40=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead24.paid40 pe
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead24.paid41 pe
  rcases listed with rfl | listed
  · have e : job42=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead24.paid42 pe
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead24.paid64 pe
  subst j
  have e : job65=b := Option.some.inj atJob
  exact e ▸ Funded236.CheckedHead24.paid65 pe
end
end ClosedCusp.Dyadic236.Collected
namespace ClosedCusp.Dyadic236.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Head32Bank : Ledger.Prices r plan := by
  refine ⟨[66, 67, 68],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead32.paid66 pe
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedHead32.paid67 pe
  subst j
  have e : job68=b := Option.some.inj atJob
  exact e ▸ Funded236.CheckedHead32.paid68 pe
def Point0Bank : Ledger.Prices r plan := by
  refine ⟨[4, 5, 6, 7, 8, 9, 10, 11],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid4 pe
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid5 pe
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid6 pe
  rcases listed with rfl | listed
  · have e : job7=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid7 pe
  rcases listed with rfl | listed
  · have e : job8=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid8 pe
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid9 pe
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid10 pe
  subst j
  have e : job11=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid11 pe
def Point8Bank : Ledger.Prices r plan := by
  refine ⟨[12, 13, 14, 15, 16, 43, 44, 45],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job12=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid12 pe
  rcases listed with rfl | listed
  · have e : job13=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid13 pe
  rcases listed with rfl | listed
  · have e : job14=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid14 pe
  rcases listed with rfl | listed
  · have e : job15=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid15 pe
  rcases listed with rfl | listed
  · have e : job16=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid16 pe
  rcases listed with rfl | listed
  · have e : job43=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid43 pe
  rcases listed with rfl | listed
  · have e : job44=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid44 pe
  subst j
  have e : job45=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid45 pe
def Point16Bank : Ledger.Prices r plan := by
  refine ⟨[46, 47, 48, 49, 50, 51, 52, 53],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job46=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid46 pe
  rcases listed with rfl | listed
  · have e : job47=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid47 pe
  rcases listed with rfl | listed
  · have e : job48=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid48 pe
  rcases listed with rfl | listed
  · have e : job49=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid49 pe
  rcases listed with rfl | listed
  · have e : job50=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid50 pe
  rcases listed with rfl | listed
  · have e : job51=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid51 pe
  rcases listed with rfl | listed
  · have e : job52=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid52 pe
  subst j
  have e : job53=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid53 pe
end
end ClosedCusp.Dyadic236.Collected
namespace ClosedCusp.Dyadic236.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point24Bank : Ledger.Prices r plan := by
  refine ⟨[54, 55, 56, 57, 58, 59, 60, 61],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job54=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid54 pe
  rcases listed with rfl | listed
  · have e : job55=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid55 pe
  rcases listed with rfl | listed
  · have e : job56=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid56 pe
  rcases listed with rfl | listed
  · have e : job57=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid57 pe
  rcases listed with rfl | listed
  · have e : job58=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid58 pe
  rcases listed with rfl | listed
  · have e : job59=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid59 pe
  rcases listed with rfl | listed
  · have e : job60=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid60 pe
  subst j
  have e : job61=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid61 pe
def Point32Bank : Ledger.Prices r plan := by
  refine ⟨[62, 63, 69, 70, 71, 72, 73, 74],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job62=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid62 pe
  rcases listed with rfl | listed
  · have e : job63=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid63 pe
  rcases listed with rfl | listed
  · have e : job69=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid69 pe
  rcases listed with rfl | listed
  · have e : job70=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid70 pe
  rcases listed with rfl | listed
  · have e : job71=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid71 pe
  rcases listed with rfl | listed
  · have e : job72=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid72 pe
  rcases listed with rfl | listed
  · have e : job73=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid73 pe
  subst j
  have e : job74=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid74 pe
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[75, 76, 77, 78, 79, 80, 81, 82],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job75=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid75 pe
  rcases listed with rfl | listed
  · have e : job76=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid76 pe
  rcases listed with rfl | listed
  · have e : job77=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid77 pe
  rcases listed with rfl | listed
  · have e : job78=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid78 pe
  rcases listed with rfl | listed
  · have e : job79=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid79 pe
  rcases listed with rfl | listed
  · have e : job80=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid80 pe
  rcases listed with rfl | listed
  · have e : job81=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid81 pe
  subst j
  have e : job82=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid82 pe
def Point48Bank : Ledger.Prices r plan := by
  refine ⟨[83, 84, 85, 86, 87, 88, 89, 90],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job83=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid83 pe
  rcases listed with rfl | listed
  · have e : job84=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid84 pe
  rcases listed with rfl | listed
  · have e : job85=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid85 pe
  rcases listed with rfl | listed
  · have e : job86=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid86 pe
  rcases listed with rfl | listed
  · have e : job87=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid87 pe
  rcases listed with rfl | listed
  · have e : job88=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid88 pe
  rcases listed with rfl | listed
  · have e : job89=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid89 pe
  subst j
  have e : job90=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid90 pe
end
end ClosedCusp.Dyadic236.Collected
namespace ClosedCusp.Dyadic236.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[91, 92, 93, 94, 95, 96, 97, 98],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job91=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid91 pe
  rcases listed with rfl | listed
  · have e : job92=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid92 pe
  rcases listed with rfl | listed
  · have e : job93=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid93 pe
  rcases listed with rfl | listed
  · have e : job94=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid94 pe
  rcases listed with rfl | listed
  · have e : job95=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid95 pe
  rcases listed with rfl | listed
  · have e : job96=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid96 pe
  rcases listed with rfl | listed
  · have e : job97=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid97 pe
  subst j
  have e : job98=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid98 pe
def Point64Bank : Ledger.Prices r plan := by
  refine ⟨[99, 100, 101, 102, 103, 104, 105, 106],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job99=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid99 pe
  rcases listed with rfl | listed
  · have e : job100=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid100 pe
  rcases listed with rfl | listed
  · have e : job101=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid101 pe
  rcases listed with rfl | listed
  · have e : job102=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid102 pe
  rcases listed with rfl | listed
  · have e : job103=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid103 pe
  rcases listed with rfl | listed
  · have e : job104=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid104 pe
  rcases listed with rfl | listed
  · have e : job105=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid105 pe
  subst j
  have e : job106=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid106 pe
def Point72Bank : Ledger.Prices r plan := by
  refine ⟨[107, 108, 109, 110, 111, 112, 113, 114],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid107 pe
  rcases listed with rfl | listed
  · have e : job108=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid108 pe
  rcases listed with rfl | listed
  · have e : job109=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid109 pe
  rcases listed with rfl | listed
  · have e : job110=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid110 pe
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid111 pe
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid112 pe
  rcases listed with rfl | listed
  · have e : job113=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid113 pe
  subst j
  have e : job114=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid114 pe
def Point80Bank : Ledger.Prices r plan := by
  refine ⟨[115, 116, 117, 118, 119, 120, 121, 122],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job115=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid115 pe
  rcases listed with rfl | listed
  · have e : job116=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid116 pe
  rcases listed with rfl | listed
  · have e : job117=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid117 pe
  rcases listed with rfl | listed
  · have e : job118=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid118 pe
  rcases listed with rfl | listed
  · have e : job119=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid119 pe
  rcases listed with rfl | listed
  · have e : job120=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid120 pe
  rcases listed with rfl | listed
  · have e : job121=b := Option.some.inj atJob
    exact e ▸ Dyadic236.Exec.paid121 pe
  subst j
  have e : job122=b := Option.some.inj atJob
  exact e ▸ Dyadic236.Exec.paid122 pe
end
end ClosedCusp.Dyadic236.Collected
namespace ClosedCusp.Dyadic236.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point88Bank : Ledger.Prices r plan := by
  refine ⟨[123, 124],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job123=b := Option.some.inj atJob
    exact e ▸ Funded236.CheckedPoint88.paid123 pe
  subst j
  have e : job124=b := Option.some.inj atJob
  exact e ▸ Funded236.CheckedPoint88.paid124 pe
end
end ClosedCusp.Dyadic236.Collected
namespace ClosedCusp.Dyadic236.Collected
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def banks : List (Ledger.Prices r plan) := [Head0Bank,Head8Bank,Head16Bank,Head24Bank,Head32Bank,Point0Bank,Point8Bank,Point16Bank,Point24Bank,Point32Bank,Point40Bank,Point48Bank,Point56Bank,Point64Bank,Point72Bank,Point80Bank,Point88Bank]
theorem squareReceipts (pe : LegendreInputs.PrimeEstimates) : Funded236.Squares := by
  intro j mem b atJob
  apply PrimeAlternative.SmoothSquares.Flexible.R236Funded.squares pe j b atJob
  have all : Funded236.squares.all (fun j=>(Funded236.plan.jobs[j]?.map Uniform.square).getD false)=true := by decide +kernel
  simpa only [atJob,Option.map_some,Option.getD_some] using List.all_eq_true.mp all j mem
theorem registered (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := by
  refine ⟨debit,affordable.1,plan,GrantRows.register r debit plan affordable.2 (Ledger.assemble (families:=banks) (by
    change (List.range plan.jobs.length).all (fun j => ([[0, 1, 2, 3, 17, 18, 19, 20],[21, 22, 23, 24, 25, 26, 27, 28],[29, 30, 31, 32, 33, 34, 35, 36],[37, 38, 39, 40, 41, 42, 64, 65],[66, 67, 68],[4, 5, 6, 7, 8, 9, 10, 11],[12, 13, 14, 15, 16, 43, 44, 45],[46, 47, 48, 49, 50, 51, 52, 53],[54, 55, 56, 57, 58, 59, 60, 61],[62, 63, 69, 70, 71, 72, 73, 74],[75, 76, 77, 78, 79, 80, 81, 82],[83, 84, 85, 86, 87, 88, 89, 90],[91, 92, 93, 94, 95, 96, 97, 98],[99, 100, 101, 102, 103, 104, 105, 106],[107, 108, 109, 110, 111, 112, 113, 114],[115, 116, 117, 118, 119, 120, 121, 122],[123, 124]] : List (List ℕ)).any (fun row => row.contains j)) = true
    decide +kernel) pe) ?_⟩
  apply Ledger.moveOsc Funded236.plan values
  intro j b hb h; exact Funded236.allOsc pe (squareReceipts pe) b (List.mem_iff_getElem?.mpr ⟨j,hb⟩) h
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 236 237 :=
  ConsecutiveSquares.WindowUnion.ofBand (r:=r) rfl rfl (GrantRows.good pe r (S8RowBasis.mem 39) (registered pe))
#print axioms registered
#print axioms interval
end
end ClosedCusp.Dyadic236.Collected
