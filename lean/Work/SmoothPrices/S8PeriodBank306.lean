import SmoothPrices.S8PeriodPoint306
namespace K1Next.SmoothPrices.S8Row306
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def Point16Bank : Ledger.Prices r plan := by
  refine ⟨[125, 126, 127, 128, 129, 130, 131, 132],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job125=b := Option.some.inj atJob
    exact e ▸ Point16.paid125 pe
  rcases listed with rfl | listed
  · have e : job126=b := Option.some.inj atJob
    exact e ▸ Point16.paid126 pe
  rcases listed with rfl | listed
  · have e : job127=b := Option.some.inj atJob
    exact e ▸ Point16.paid127 pe
  rcases listed with rfl | listed
  · have e : job128=b := Option.some.inj atJob
    exact e ▸ Point16.paid128 pe
  rcases listed with rfl | listed
  · have e : job129=b := Option.some.inj atJob
    exact e ▸ Point16.paid129 pe
  rcases listed with rfl | listed
  · have e : job130=b := Option.some.inj atJob
    exact e ▸ Point16.paid130 pe
  rcases listed with rfl | listed
  · have e : job131=b := Option.some.inj atJob
    exact e ▸ Point16.paid131 pe
  subst j
  have e : job132=b := Option.some.inj atJob
  exact e ▸ Point16.paid132 pe
end
end K1Next.SmoothPrices.S8Row306
