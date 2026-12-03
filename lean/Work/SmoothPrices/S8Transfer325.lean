import SmoothPrices.S8Plan325
import S8.RealRows.Wheel325All
import S9High.Substep

namespace K1Next.SmoothPrices.S8Row325
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxHeartbeats 0
set_option maxRecDepth 400000

theorem transport {old new : BlockJob} {box target : AbelStep}
    (same : old.model = new.model) (step : S8FlexTree.encompasses box target = true)
    (paid : PrimeHeightJob r old box) : PrimeHeightJob r new target := by
  apply S8FlexTree.price_substep r new box target ctx.adm ctx.deg step
  intro n hn hc
  change new.model.paysStep r n box
  rw [←same]
  exact paid n hn hc

theorem transfer132 :
    PrimeHeightJob r (job 132) ((job 132).block.steps[1]'(by decide +kernel)) := by
  let orig := ClosedCusp.ActualS8Row325.job132
  let oldStep := orig.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (132,1) (by decide +kernel) orig oldStep rfl rfl
  exact transport (old:=orig) (box:=oldStep) (by decide +kernel) (by decide +kernel) src

#print axioms transfer132
end K1Next.SmoothPrices.S8Row325
