import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R226Ledger
import RowWheel
import S8.Medium293.R226Point01
import SmoothPrices.Restore

namespace ClosedCusp.Simplified293Row226.Point16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
set_option maxRecDepth 380000
set_option maxHeartbeats 0
theorem paid33 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job33.block.steps, PrimeHeightJob r job33 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid33 pe
theorem paid34 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job34.block.steps, PrimeHeightJob r job34 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid34 pe
theorem paid35 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job35.block.steps, PrimeHeightJob r job35 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid35 pe
theorem paid36 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job36.block.steps, PrimeHeightJob r job36 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid36 pe
theorem paid37 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job37.block.steps, PrimeHeightJob r job37 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid37 pe
theorem paid38 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job38.block.steps, PrimeHeightJob r job38 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid38 pe
theorem paid39 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job39.block.steps, PrimeHeightJob r job39 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid39 pe
theorem paid40 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job40.block.steps, PrimeHeightJob r job40 s :=
  _root_.ClosedCusp.Medium293Row226.Point16.paid40 pe
end ClosedCusp.Simplified293Row226.Point16

namespace ClosedCusp.Simplified293Row226
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point16Bank : Ledger.Prices r plan := by
  refine ⟨[33, 34, 35, 36, 37, 38, 39, 40],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job33=b := Option.some.inj atJob
    exact e ▸ Point16.paid33 pe
  rcases listed with rfl | listed
  · have e : job34=b := Option.some.inj atJob
    exact e ▸ Point16.paid34 pe
  rcases listed with rfl | listed
  · have e : job35=b := Option.some.inj atJob
    exact e ▸ Point16.paid35 pe
  rcases listed with rfl | listed
  · have e : job36=b := Option.some.inj atJob
    exact e ▸ Point16.paid36 pe
  rcases listed with rfl | listed
  · have e : job37=b := Option.some.inj atJob
    exact e ▸ Point16.paid37 pe
  rcases listed with rfl | listed
  · have e : job38=b := Option.some.inj atJob
    exact e ▸ Point16.paid38 pe
  rcases listed with rfl | listed
  · have e : job39=b := Option.some.inj atJob
    exact e ▸ Point16.paid39 pe
  subst j
  have e : job40=b := Option.some.inj atJob
  exact e ▸ Point16.paid40 pe
end
end ClosedCusp.Simplified293Row226

namespace ClosedCusp.Simplified293Row226.Point24
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
set_option maxRecDepth 380000
set_option maxHeartbeats 0
theorem paid41 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job41.block.steps, PrimeHeightJob r job41 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid41 pe
theorem paid42 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job42.block.steps, PrimeHeightJob r job42 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid42 pe
theorem paid43 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job43.block.steps, PrimeHeightJob r job43 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid43 pe
theorem paid44 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job44.block.steps, PrimeHeightJob r job44 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid44 pe
theorem paid45 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job45.block.steps, PrimeHeightJob r job45 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid45 pe
theorem paid46 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job46.block.steps, PrimeHeightJob r job46 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid46 pe
theorem paid47 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job47.block.steps, PrimeHeightJob r job47 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid47 pe
theorem paid48 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job48.block.steps, PrimeHeightJob r job48 s :=
  _root_.ClosedCusp.Medium293Row226.Point24.paid48 pe
end ClosedCusp.Simplified293Row226.Point24

namespace ClosedCusp.Simplified293Row226
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point24Bank : Ledger.Prices r plan := by
  refine ⟨[41, 42, 43, 44, 45, 46, 47, 48],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job41=b := Option.some.inj atJob
    exact e ▸ Point24.paid41 pe
  rcases listed with rfl | listed
  · have e : job42=b := Option.some.inj atJob
    exact e ▸ Point24.paid42 pe
  rcases listed with rfl | listed
  · have e : job43=b := Option.some.inj atJob
    exact e ▸ Point24.paid43 pe
  rcases listed with rfl | listed
  · have e : job44=b := Option.some.inj atJob
    exact e ▸ Point24.paid44 pe
  rcases listed with rfl | listed
  · have e : job45=b := Option.some.inj atJob
    exact e ▸ Point24.paid45 pe
  rcases listed with rfl | listed
  · have e : job46=b := Option.some.inj atJob
    exact e ▸ Point24.paid46 pe
  rcases listed with rfl | listed
  · have e : job47=b := Option.some.inj atJob
    exact e ▸ Point24.paid47 pe
  subst j
  have e : job48=b := Option.some.inj atJob
  exact e ▸ Point24.paid48 pe
end
end ClosedCusp.Simplified293Row226
