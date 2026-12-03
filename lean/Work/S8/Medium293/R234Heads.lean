import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R234Rates00
import S8.Medium293.R234Ledger
import SmoothPrices.Restore
namespace ClosedCusp.Medium293Row234
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
def Head0Bank : Ledger.Prices r plan := by
  refine ⟨[0, 17, 18, 19, 20, 21, 22, 23],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head0.paid0 pe
  rcases listed with rfl | listed
  · have e : job17=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head0.paid17 pe
  rcases listed with rfl | listed
  · have e : job18=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head0.paid18 pe
  rcases listed with rfl | listed
  · have e : job19=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head0.paid19 pe
  rcases listed with rfl | listed
  · have e : job20=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head0.paid20 pe
  rcases listed with rfl | listed
  · have e : job21=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head0.paid21 pe
  rcases listed with rfl | listed
  · have e : job22=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head0.paid22 pe
  subst j
  have e : job23=b := Option.some.inj atJob
  exact e ▸ PackedFunded234.Head0.paid23 pe
def Head8Bank : Ledger.Prices r plan := by
  refine ⟨[24, 25, 26, 27, 28, 29, 30, 31],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job24=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head8.paid24 pe
  rcases listed with rfl | listed
  · have e : job25=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head8.paid25 pe
  rcases listed with rfl | listed
  · have e : job26=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head8.paid26 pe
  rcases listed with rfl | listed
  · have e : job27=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head8.paid27 pe
  rcases listed with rfl | listed
  · have e : job28=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head8.paid28 pe
  rcases listed with rfl | listed
  · have e : job29=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head8.paid29 pe
  rcases listed with rfl | listed
  · have e : job30=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head8.paid30 pe
  subst j
  have e : job31=b := Option.some.inj atJob
  exact e ▸ PackedFunded234.Head8.paid31 pe
def Head16Bank : Ledger.Prices r plan := by
  refine ⟨[32, 33, 34, 35, 36, 37, 38, 39],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job32=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head16.paid32 pe
  rcases listed with rfl | listed
  · have e : job33=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head16.paid33 pe
  rcases listed with rfl | listed
  · have e : job34=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head16.paid34 pe
  rcases listed with rfl | listed
  · have e : job35=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head16.paid35 pe
  rcases listed with rfl | listed
  · have e : job36=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head16.paid36 pe
  rcases listed with rfl | listed
  · have e : job37=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head16.paid37 pe
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head16.paid38 pe
  subst j
  have e : job39=b := Option.some.inj atJob
  exact e ▸ PackedFunded234.Head16.paid39 pe
def Head24Bank : Ledger.Prices r plan := by
  refine ⟨[40, 41, 64, 65, 66, 67, 68],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job40=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head24.paid40 pe
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head24.paid41 pe
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head24.paid64 pe
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head24.paid65 pe
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head24.paid66 pe
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ PackedFunded234.Head24.paid67 pe
  subst j
  have e : job68=b := Option.some.inj atJob
  exact e ▸ PackedFunded234.Head24.paid68 pe
end
end ClosedCusp.Medium293Row234
