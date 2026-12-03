import S8.RealRows.Sparse290J116K0
import S8.RealRows.Sparse290J116K1
import S8.RealRows.Sparse290J117K0
import S8.RealRows.Sparse290J117K1
import S8.RealRows.Sparse290J117K2
import S8.RealRows.Sparse290J118K1
import S8.RealRows.Sparse290J118K2
import S8.RealRows.Sparse290J119K0
import S8.RealRows.Sparse290J119K1
import S8.RealRows.Sparse290J120K0
import S8.RealRows.Sparse290J121K1
import S8.RealRows.Sparse290J122K0
import S8.RealRows.Sparse290J123K0
import S8.RealRows.Sparse290J125K0
import SmoothPrices.S8Regular290Remaining
namespace ClosedCusp.Sparse290.Condensed
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open K1Next.SmoothPrices
theorem wheelPrices : WheelPrices := ⟨J116K0.paid, J116K1.paid, J117K0.paid, J117K1.paid, J117K2.paid, J118K1.paid, J118K2.paid, J119K0.paid, J119K1.paid, J120K0.paid, J121K1.paid, J122K0.paid, J123K0.paid, J125K0.paid⟩
def Point0Bank : Ledger.Prices r plan := BeforeWheels.Point0Bank
def Point8Bank : Ledger.Prices r plan := BeforeWheels.Point8Bank
def Point16Bank : Ledger.Prices r plan := @BeforeWheels.Point16Bank wheelPrices
def Point24Bank : Ledger.Prices r plan := @BeforeWheels.Point24Bank wheelPrices
#print axioms wheelPrices
end
end ClosedCusp.Sparse290.Condensed
