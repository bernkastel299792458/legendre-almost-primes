import SmoothPrices.MiddleAux.R199Shared.Plan
import SmoothPrices.S8PhysicalSubwindow
import SmoothPrices.S8SignedRangeCell
section
namespace ClosedCusp.Aux199SharedAt72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (1866726666666666666666667/8320000000000000000000000) (1738086666666666666666667/7680000000000000000000000) 2340520745288000000 16779454000000 8641149015000000
private def signed0 : MovingMix.Cert := ⟨⟨13400000000000000,5,1137,(-5/4)⟩,(729/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,12021950210,(116049999/5000000),(232100001/10000000),(430540549/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨18100000000000000,5,1147,(-1)⟩,(747/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,12388073101,(116199999/5000000),(232400001/10000000),(88788979/20000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨18900000000000000,5,1157,(-1)⟩,(747/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,12765346093,(116349999/5000000),(232700001/10000000),(444393849/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨15500000000000000,5,1168,(-5/4)⟩,(729/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,13154108760,(116499999/5000000),(233000001/10000000),(86378427/20000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt72
end
section
namespace ClosedCusp.Aux199SharedAt78
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (1738086666666666666666667/7680000000000000000000000) (11394766666666666666666669/49920000000000000000000000) 2321690245202000000 16350063000000 8567118784000000
private def signed0 : MovingMix.Cert := ⟨⟨15600000000000000,5,1137,(-1)⟩,(729/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,14683643145,(117049999/5000000),(234100001/10000000),(106204477/25000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨16300000000000000,5,1147,(-1)⟩,(729/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,15130826653,(117199999/5000000),(234400001/10000000),(106315739/25000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨17100000000000000,5,1157,(-1)⟩,(729/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,15591628928,(117349999/5000000),(234700001/10000000),(42570801/10000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨18000000000000000,5,1168,(-1)⟩,(729/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,16066464720,(117499999/5000000),(235000001/10000000),(106538267/25000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt78
end
section
namespace ClosedCusp.Aux199SharedAt84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (11394766666666666666666669/49920000000000000000000000) (1532262666666666666666667/6656000000000000000000000) 2303868873527000000 15935198000000 8494346247000000
private def signed0 : MovingMix.Cert := ⟨⟨18100000000000000,5,1137,(-3/4)⟩,(365/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,18114888388,(118099999/5000000),(236200001/10000000),(104631681/25000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨18900000000000000,5,1147,(-3/4)⟩,(365/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,18666568872,(118249999/5000000),(236500001/10000000),(20948319/5000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨19900000000000000,5,1157,(-3/4)⟩,(731/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,19043658576,(118349999/5000000),(236700001/10000000),(420061953/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨20800000000000000,5,1168,(-3/4)⟩,(365/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,19623624323,(118499999/5000000),(237000001/10000000),(420501531/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt84
end
section
namespace ClosedCusp.Aux199SharedAt90
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (1532262666666666666666667/6656000000000000000000000) (1448646666666666666666667/6240000000000000000000000) 2285682125380000000 15534251000000 8422799622000000
private def signed0 : MovingMix.Cert := ⟨⟨16300000000000000,5,1137,(-3/4)⟩,(713/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,22125574641,(119099999/5000000),(238200001/10000000),(40055857/10000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨17100000000000000,5,1147,(-3/4)⟩,(713/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,22799398705,(119249999/5000000),(238500001/10000000),(400993883/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨18000000000000000,5,1157,(-3/4)⟩,(713/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,23493743767,(119399999/5000000),(238800001/10000000),(80285839/20000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨18800000000000000,5,1168,(-3/4)⟩,(713/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,24209234784,(119549999/5000000),(239100001/10000000),(401864507/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt90
end
section
namespace ClosedCusp.Aux199SharedAt96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (1448646666666666666666667/6240000000000000000000000) (23372753333333333333333339/99840000000000000000000000) 2268134303943000000 15146643000000 8352448191000000
private def signed0 : MovingMix.Cert := ⟨⟨19000000000000000,5,1137,(-1/2)⟩,(713/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,27024237892,(120099999/5000000),(240200001/10000000),(395215909/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨19900000000000000,5,1147,(-1/2)⟩,(713/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,27847248463,(120249999/5000000),(240500001/10000000),(395645671/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨16200000000000000,5,1157,(-3/4)⟩,(695/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,28695323437,(120399999/5000000),(240800001/10000000),(76785449/20000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨17000000000000000,5,1168,(-3/4)⟩,(695/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,29569226139,(120549999/5000000),(241100001/10000000),(384357879/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt96
end
section
namespace ClosedCusp.Aux199SharedAt102
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (23372753333333333333333339/99840000000000000000000000) (3927860000000000000000001/16640000000000000000000000) 2251078368554000000 14771824000000 8283262253000000
private def signed0 : MovingMix.Cert := ⟨⟨17100000000000000,5,1137,(-1/2)⟩,(87/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,33007478699,(121099999/5000000),(242200001/10000000),(377917001/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨18000000000000000,5,1147,(-1/2)⟩,(87/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,34012706080,(121249999/5000000),(242500001/10000000),(94585509/25000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨18800000000000000,5,1157,(-1/2)⟩,(695/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,35048547192,(121399999/5000000),(242800001/10000000),(378767067/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨19800000000000000,5,1168,(-1/2)⟩,(695/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,36115934363,(121549999/5000000),(243100001/10000000),(379192093/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt102
end
section
namespace ClosedCusp.Aux199SharedAt108
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (3927860000000000000000001/16640000000000000000000000) (23761566666666666666666673/99840000000000000000000000) 2234618032424000000 14409271000000 8215213083000000
private def signed0 : MovingMix.Cert := ⟨⟨15500000000000000,5,1137,(-1/2)⟩,(339/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,40315425523,(122099999/5000000),(244200001/10000000),(9027031/2500000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨16200000000000000,5,1147,(-1/2)⟩,(339/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,41543213019,(122249999/5000000),(244500001/10000000),(90375311/25000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨17000000000000000,5,1157,(-1/2)⟩,(339/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,42808392210,(122399999/5000000),(244800001/10000000),(361921243/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨17900000000000000,5,1168,(-1/2)⟩,(339/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,44112101844,(122549999/5000000),(245100001/10000000),(90585309/25000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt108
end
section
namespace ClosedCusp.Aux199SharedAt114
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (23761566666666666666666673/99840000000000000000000000) (1197798666666666666666667/4992000000000000000000000) 2218779974838000000 14058486000000 8148272893000000
private def signed0 : MovingMix.Cert := ⟨⟨14000000000000000,5,1137,(-1/2)⟩,(663/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,49241371931,(123099999/5000000),(246200001/10000000),(86175443/25000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨14700000000000000,5,1147,(-1/2)⟩,(663/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,50740994964,(123249999/5000000),(246500001/10000000),(345116457/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨15400000000000000,5,1157,(-1/2)⟩,(331/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,52286288318,(123399999/5000000),(246800001/10000000),(69106227/20000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨16100000000000000,5,1168,(-1/2)⟩,(331/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,54420132224,(123599999/5000000),(247200001/10000000),(345368733/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt114
end
section
namespace ClosedCusp.Aux199SharedAt120
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (1197798666666666666666667/4992000000000000000000000) (8050126666666666666666669/33280000000000000000000000) 2204222164918000000 13718995000000 8082414792000000
private def signed0 : MovingMix.Cert := ⟨⟨12700000000000000,5,1137,(-1/2)⟩,(81/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,60143547492,(124099999/5000000),(248200001/10000000),(20548247/6250000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨13300000000000000,5,1147,(-1/2)⟩,(81/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,62598052228,(124299999/5000000),(248600001/10000000),(20538801/6250000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨13900000000000000,5,1157,(-1/2)⟩,(81/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,64504446735,(124449999/5000000),(248900001/10000000),(65805979/20000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨14600000000000000,5,1168,(-1/2)⟩,(81/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,66468899598,(124599999/5000000),(249200001/10000000),(329438967/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt120
end
section
namespace ClosedCusp.Aux199SharedAt126
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (8050126666666666666666669/33280000000000000000000000) (12172393333333333333333337/49920000000000000000000000) 2189843746154000000 13390348000000 8017612753000000
private def signed0 : MovingMix.Cert := ⟨⟨11400000000000000,5,1137,(-1/2)⟩,(633/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,74197774989,(125149999/5000000),(250300001/10000000),(156370857/50000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨12000000000000000,5,1147,(-1/2)⟩,(633/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,76457433646,(125299999/5000000),(250600001/10000000),(9785779/3125000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨12600000000000000,5,1157,(-1/2)⟩,(633/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,78785909155,(125449999/5000000),(250900001/10000000),(62709627/20000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨13200000000000000,5,1168,(-1/2)⟩,(633/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,81185297301,(125599999/5000000),(251200001/10000000),(39243917/12500000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt126
end
section
namespace ClosedCusp.Aux199SharedAt132
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (12172393333333333333333337/49920000000000000000000000) (24539193333333333333333341/99840000000000000000000000) 2175550050311000000 13072115000000 7953841576000000
private def signed0 : MovingMix.Cert := ⟨⟨10300000000000000,5,1137,(-1/2)⟩,(617/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,90625367021,(126149999/5000000),(252300001/10000000),(297708369/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨10800000000000000,5,1147,(-1/2)⟩,(617/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,93385320337,(126299999/5000000),(252600001/10000000),(149052731/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨11400000000000000,5,1157,(-1/2)⟩,(617/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,96229326746,(126449999/5000000),(252900001/10000000),(74625637/25000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨11900000000000000,5,1168,(-1/2)⟩,(617/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,99159946045,(126599999/5000000),(253200001/10000000),(298899629/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt132
end
section
namespace ClosedCusp.Aux199SharedAt138
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (24539193333333333333333341/99840000000000000000000000) (1030566666666666666666667/4160000000000000000000000) 2161822857204000000 12763886000000 7891076857000000
private def signed0 : MovingMix.Cert := ⟨⟨12000000000000000,5,1137,(-1/4)⟩,(619/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,110690073238,(127149999/5000000),(254300001/10000000),(293523383/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨12600000000000000,5,1147,(-1/4)⟩,(619/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,114061087832,(127299999/5000000),(254600001/10000000),(293914757/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨13200000000000000,5,1157,(-1/4)⟩,(619/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,117534765104,(127449999/5000000),(254900001/10000000),(147153063/50000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨13800000000000000,5,1168,(-1/4)⟩,(619/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,121114231599,(127599999/5000000),(255200001/10000000),(29469749/10000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt138
end
section
namespace ClosedCusp.Aux199SharedAt144
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (1030566666666666666666667/4160000000000000000000000) (997120266666666666666667/3993600000000000000000000) 2148121326660000000 12465272000000 7829294956000000
private def signed0 : MovingMix.Cert := ⟨⟨10900000000000000,5,1137,(-1/4)⟩,(151/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,135197160754,(128149999/5000000),(256300001/10000000),(139541463/50000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨11400000000000000,5,1147,(-1/4)⟩,(151/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,139314527277,(128299999/5000000),(256600001/10000000),(279467941/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨11900000000000000,5,1157,(-1/4)⟩,(151/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,143557286278,(128449999/5000000),(256900001/10000000),(34981619/12500000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨12500000000000000,5,1168,(-1/4)⟩,(603/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,149415970272,(128649999/5000000),(257300001/10000000),(279733169/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt144
end
section
namespace ClosedCusp.Aux199SharedAt150
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (997120266666666666666667/3993600000000000000000000) (966246666666666666666667/3840000000000000000000000) 2134825805241000000 12175901000000 7768472967000000
private def signed0 : MovingMix.Cert := ⟨⟨9860000000000000,5,1137,(-1/4)⟩,(589/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,165130185041,(129149999/5000000),(258300001/10000000),(265062937/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨10300000000000000,5,1147,(-1/4)⟩,(589/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,170159147868,(129299999/5000000),(258600001/10000000),(265441373/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨10800000000000000,5,1157,(-1/4)⟩,(147/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,177103474428,(129499999/5000000),(259000001/10000000),(8291583/3125000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨11300000000000000,5,1168,(-1/4)⟩,(147/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,182497078204,(129649999/5000000),(259300001/10000000),(66427257/25000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt150
end
section
namespace ClosedCusp.Aux199SharedAt156
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (966246666666666666666667/3840000000000000000000000) (8438940000000000000000003/33280000000000000000000000) 2123146623526000000 11895418000000 7708588691000000
private def signed0 : MovingMix.Cert := ⟨⟨8910000000000000,5,1137,(-1/4)⟩,(9/64),⟨262144,797,0,0,0,(345691/31250)⟩,138,201690463464,(130149999/5000000),(260300001/10000000),(50291559/20000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨9330000000000000,5,1147,(-1/4)⟩,(9/64),⟨262144,797,0,0,0,(345691/31250)⟩,138,209921607426,(130349999/5000000),(260700001/10000000),(62838927/25000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨9770000000000000,5,1157,(-1/4)⟩,(9/64),⟨262144,797,0,0,0,(345691/31250)⟩,138,216314672147,(130499999/5000000),(261000001/10000000),(50345457/20000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨10200000000000000,5,1168,(-1/4)⟩,(9/64),⟨262144,797,0,0,0,(345691/31250)⟩,138,222902434674,(130649999/5000000),(261300001/10000000),(15756179/6250000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt156
end
section
namespace ClosedCusp.Aux199SharedAt162
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (8438940000000000000000003/33280000000000000000000000) (6377806666666666666666669/24960000000000000000000000) 2111816105102000000 11623484000000 7649620609000000
private def signed0 : MovingMix.Cert := ⟨⟨8060000000000000,4,1137,(-1/4)⟩,(141/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,246345288370,(131149999/5000000),(262300001/10000000),(23826203/10000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨8440000000000000,4,1147,(-1/4)⟩,(141/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,256398830307,(131349999/5000000),(262700001/10000000),(29771009/12500000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨8830000000000000,5,1157,(-1/4)⟩,(141/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,264207337190,(131499999/5000000),(263000001/10000000),(238532653/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨9250000000000000,5,1168,(-1/4)⟩,(141/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,272253648512,(131649999/5000000),(263300001/10000000),(238897241/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt162
end
section
namespace ClosedCusp.Aux199SharedAt168
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (6377806666666666666666669/24960000000000000000000000) (25705633333333333333333343/99840000000000000000000000) 2100274374985000000 11359775000000 7591547854000000
private def signed0 : MovingMix.Cert := ⟨⟨7280000000000000,4,1137,(-1/4)⟩,(551/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,303910777436,(132199999/5000000),(264400001/10000000),(225026671/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨7630000000000000,4,1147,(-1/4)⟩,(551/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,313166238526,(132349999/5000000),(264700001/10000000),(11269203/5000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨7980000000000000,4,1157,(-1/4)⟩,(551/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,322703570371,(132499999/5000000),(265000001/10000000),(225741459/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨8360000000000000,4,1168,(-1/4)⟩,(551/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,335873352912,(132699999/5000000),(265400001/10000000),(225655479/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt168
end
section
namespace ClosedCusp.Aux199SharedAt174
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (25705633333333333333333343/99840000000000000000000000) (863334666666666666666667/3328000000000000000000000) 2089287099792000000 11103984000000 7534350188000000
private def signed0 : MovingMix.Cert := ⟨⟨6590000000000000,4,1137,(-1/4)⟩,(269/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,371197461795,(133199999/5000000),(266400001/10000000),(212648477/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨6890000000000000,4,1147,(-1/4)⟩,(269/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,382502107499,(133349999/5000000),(266700001/10000000),(212998501/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨7220000000000000,4,1157,(-1/4)⟩,(269/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,394151030919,(133499999/5000000),(267000001/10000000),(106674269/50000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨7550000000000000,4,1168,(-1/4)⟩,(537/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,410236639640,(133699999/5000000),(267400001/10000000),(106634911/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt174
end
section
namespace ClosedCusp.Aux199SharedAt180
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (863334666666666666666667/3328000000000000000000000) (26094446666666666666666677/99840000000000000000000000) 2078440025638000000 10855816000000 7478007981000000
private def signed0 : MovingMix.Cert := ⟨⟨5950000000000000,4,1137,(-1/4)⟩,(131/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,453381603659,(134199999/5000000),(268400001/10000000),(100331931/50000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨6230000000000000,4,1147,(-1/4)⟩,(131/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,467189129101,(134349999/5000000),(268700001/10000000),(50251587/25000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨6520000000000000,4,1157,(-1/4)⟩,(131/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,486255479154,(134549999/5000000),(269100001/10000000),(40186921/20000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨6830000000000000,4,1168,(-1/4)⟩,(131/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,501064163154,(134699999/5000000),(269400001/10000000),(201277011/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt180
end
section
namespace ClosedCusp.Aux199SharedAt186
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (26094446666666666666666677/99840000000000000000000000) (821526666666666666666667/3120000000000000000000000) 2068167541511000000 10614988000000 7422502182000000
private def signed0 : MovingMix.Cert := ⟨⟨5380000000000000,4,1137,(-1/4)⟩,(511/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,553761541208,(135199999/5000000),(270400001/10000000),(189067897/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨5630000000000000,4,1147,(-1/4)⟩,(511/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,570626090867,(135349999/5000000),(270700001/10000000),(94701343/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨5890000000000000,4,1157,(-1/4)⟩,(511/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,593913783410,(135549999/5000000),(271100001/10000000),(189337443/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨6170000000000000,4,1168,(-1/4)⟩,(511/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,612001150892,(135699999/5000000),(271400001/10000000),(189672151/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt186
end
section
namespace ClosedCusp.Aux199SharedAt192
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (821526666666666666666667/3120000000000000000000000) (8827753333333333333333337/33280000000000000000000000) 2058219502920000000 10381231000000 7367814304000000
private def signed0 : MovingMix.Cert := ⟨⟨4870000000000000,4,1137,(-1/4)⟩,(499/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,676365873795,(136199999/5000000),(272400001/10000000),(177855777/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨5090000000000000,4,1147,(-1/4)⟩,(249/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,703968888741,(136399999/5000000),(272800001/10000000),(8889839/5000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨5330000000000000,4,1157,(-1/4)⟩,(249/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,725407933166,(136549999/5000000),(273100001/10000000),(22265451/12500000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨5570000000000000,4,1168,(-1/4)⟩,(249/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,747499893697,(136699999/5000000),(273400001/10000000),(89225233/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt192
end
section
namespace ClosedCusp.Aux199SharedAt198
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (8827753333333333333333337/33280000000000000000000000) (13338833333333333333333339/49920000000000000000000000) 2048644080692000000 10154287000000 7313926400000000
private def signed0 : MovingMix.Cert := ⟨⟨4400000000000000,4,1137,(-1/4)⟩,(243/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,826115143778,(137199999/5000000),(274400001/10000000),(167022811/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨4600000000000000,4,1147,(-1/4)⟩,(243/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,859829542368,(137399999/5000000),(274800001/10000000),(83484801/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨4820000000000000,4,1157,(-1/4)⟩,(243/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,886015250360,(137549999/5000000),(275100001/10000000),(16728843/10000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨5040000000000000,4,1168,(-1/4)⟩,(243/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,922174218674,(137749999/5000000),(275500001/10000000),(167235347/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt198
end
section
namespace ClosedCusp.Aux199SharedAt204
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (13338833333333333333333339/49920000000000000000000000) (5374414666666666666666669/19968000000000000000000000) 2040081764169000000 9933911000000 7260821043000000
private def signed0 : MovingMix.Cert := ⟨⟨3980000000000000,4,1137,(-1/4)⟩,(119/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,1019160127877,(138249999/5000000),(276500001/10000000),(15620601/10000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨4160000000000000,4,1147,(-1/4)⟩,(119/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,1050198174596,(138399999/5000000),(276800001/10000000),(156516659/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨4350000000000000,4,1157,(-1/4)⟩,(119/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,1082181470562,(138549999/5000000),(277100001/10000000),(3136547/2000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨4550000000000000,4,1168,(-1/4)⟩,(119/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,1126346134192,(138749999/5000000),(277500001/10000000),(156779693/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt204
end
section
namespace ClosedCusp.Aux199SharedAt210
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (5374414666666666666666669/19968000000000000000000000) (2255540000000000000000001/8320000000000000000000000) 2031788818647000000 9719865000000 7208481312000000
private def signed0 : MovingMix.Cert := ⟨⟨3600000000000000,4,1137,(-1/4)⟩,(233/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,1244804991196,(139249999/5000000),(278500001/10000000),(146131113/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨3760000000000000,4,1147,(-1/4)⟩,(233/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,1282714947066,(139399999/5000000),(278800001/10000000),(146433489/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨3930000000000000,4,1157,(-1/4)⟩,(233/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,1335063537124,(139599999/5000000),(279200001/10000000),(2927821/2000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨4110000000000000,4,1168,(-1/4)⟩,(233/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,1375722274946,(139749999/5000000),(279500001/10000000),(73346679/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt210
end
section
namespace ClosedCusp.Aux199SharedAt216
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (2255540000000000000000001/8320000000000000000000000) (27260886666666666666666679/99840000000000000000000000) 2024004275011000000 9511925000000 7156890768000000
private def signed0 : MovingMix.Cert := ⟨⟨3250000000000000,4,1137,(-1/4)⟩,(457/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,1520408249619,(140249999/5000000),(280500001/10000000),(17052719/12500000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨3400000000000000,4,1147,(-1/4)⟩,(457/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,1566711574280,(140399999/5000000),(280800001/10000000),(136715733/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨3560000000000000,4,1157,(-1/4)⟩,(457/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,1630650286563,(140599999/5000000),(281200001/10000000),(136678083/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨3720000000000000,4,1168,(-1/4)⟩,(457/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,1680310981081,(140749999/5000000),(281500001/10000000),(136972001/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt216
end
section
namespace ClosedCusp.Aux199SharedAt222
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (27260886666666666666666679/99840000000000000000000000) (13727646666666666666666673/49920000000000000000000000) 2015831805974000000 9309875000000 7106033438000000
private def signed0 : MovingMix.Cert := ⟨⟨2940000000000000,4,1137,(-1/4)⟩,(223/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,1857030829614,(141249999/5000000),(282500001/10000000),(127073661/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨3070000000000000,4,1147,(-1/4)⟩,(223/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,1932817695470,(141449999/5000000),(282900001/10000000),(127040617/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨3210000000000000,4,1157,(-1/4)⟩,(223/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,1991680757602,(141599999/5000000),(283200001/10000000),(127325967/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨3360000000000000,4,1168,(-1/4)⟩,(223/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,2072962791264,(141799999/5000000),(283600001/10000000),(63646483/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt222
end
section
namespace ClosedCusp.Aux199SharedAt228
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (13727646666666666666666673/49920000000000000000000000) (708966666666666666666667/2560000000000000000000000) 2008108683036000000 9113507000000 7055893802000000
private def signed0 : MovingMix.Cert := ⟨⟨2660000000000000,4,1137,(-1/4)⟩,(435/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,2268182577279,(142249999/5000000),(284500001/10000000),(59041333/50000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨2780000000000000,4,1147,(-1/4)⟩,(435/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,2360748864268,(142449999/5000000),(284900001/10000000),(14756727/12500000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨2900000000000000,4,1157,(-1/4)⟩,(435/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,2432644370710,(142599999/5000000),(285200001/10000000),(59165273/50000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨3040000000000000,4,1168,(-1/4)⟩,(435/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,2531922470814,(142799999/5000000),(285600001/10000000),(118301723/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt228
end
section
namespace ClosedCusp.Aux199SharedAt234
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (708966666666666666666667/2560000000000000000000000) (696102666666666666666667/2496000000000000000000000) 2000651102919000000 8922622000000 7006456774000000
private def signed0 : MovingMix.Cert := ⟨⟨2400000000000000,4,1137,(-1/4)⟩,(425/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,2770364455900,(143249999/5000000),(286500001/10000000),(54722343/50000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨2510000000000000,4,1147,(-1/4)⟩,(53/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,2883425174140,(143449999/5000000),(286900001/10000000),(27354937/25000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨2620000000000000,4,1157,(-1/4)⟩,(53/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,2971238544008,(143599999/5000000),(287200001/10000000),(27421939/25000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨2740000000000000,4,1168,(-1/4)⟩,(53/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,3092497089300,(287599999/10000000),(287600001/10000000),(27415707/25000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt234
end
section
namespace ClosedCusp.Aux199SharedAt240
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (696102666666666666666667/2496000000000000000000000) (28038513333333333333333347/99840000000000000000000000) 1993442371666000000 8737032000000 6957707690000000
private def signed0 : MovingMix.Cert := ⟨⟨2790000000000000,4,1137,(0)⟩,(215/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,3383730787545,(144249999/5000000),(288500001/10000000),(107443981/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨2920000000000000,4,1147,(0)⟩,(215/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,3521823460643,(144449999/5000000),(288900001/10000000),(53708947/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨3050000000000000,4,1157,(0)⟩,(215/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,3665551802641,(144649999/5000000),(289300001/10000000),(107391937/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨3190000000000000,4,1168,(0)⟩,(215/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,3777184474473,(144799999/5000000),(289600001/10000000),(107654881/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt240
end
section
namespace ClosedCusp.Aux199SharedAt246
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (28038513333333333333333347/99840000000000000000000000) (4705486666666666666666669/16640000000000000000000000) 1986236835636000000 8556553000000 6909632287000000
private def signed0 : MovingMix.Cert := ⟨⟨2520000000000000,4,1137,(0)⟩,(105/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,4174434433394,(145299999/5000000),(290600001/10000000),(24745651/25000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨2640000000000000,4,1147,(0)⟩,(105/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,4301564888583,(145449999/5000000),(290900001/10000000),(49618423/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨2750000000000000,4,1157,(0)⟩,(105/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,4477115081925,(145649999/5000000),(291300001/10000000),(99214489/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨2880000000000000,4,1168,(0)⟩,(419/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,4659829614566,(145849999/5000000),(291700001/10000000),(99192249/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt246
end
section
namespace ClosedCusp.Aux199SharedAt252
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (4705486666666666666666669/16640000000000000000000000) (28427326666666666666666681/99840000000000000000000000) 1979530927821000000 8381011000000 6862216698000000
private def signed0 : MovingMix.Cert := ⟨⟨2280000000000000,4,1137,(0)⟩,(205/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,5098665730707,(146299999/5000000),(292600001/10000000),(9115243/10000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨2380000000000000,4,1147,(0)⟩,(205/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,5253943219320,(146449999/5000000),(292900001/10000000),(45698923/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨2490000000000000,4,1157,(0)⟩,(205/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,5468360709663,(146649999/5000000),(293300001/10000000),(91378833/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨2600000000000000,4,1168,(0)⟩,(409/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,5691528743788,(146849999/5000000),(293700001/10000000),(22839981/25000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt252
end
section
namespace ClosedCusp.Aux199SharedAt258
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (28427326666666666666666681/99840000000000000000000000) (7155433333333333333333337/24960000000000000000000000) 1973587171026000000 8210237000000 6815447431000000
private def signed0 : MovingMix.Cert := ⟨⟨2060000000000000,4,1137,(0)⟩,(201/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,6227524386422,(147299999/5000000),(294600001/10000000),(8366063/10000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨2150000000000000,4,1147,(0)⟩,(201/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,6481674477934,(147499999/5000000),(295000001/10000000),(8364483/10000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨2250000000000000,4,1157,(0)⟩,(201/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,6679070853398,(147649999/5000000),(295300001/10000000),(10485153/12500000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨2350000000000000,4,1168,(0)⟩,(201/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,6951648905811,(147849999/5000000),(295700001/10000000),(41932701/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt258
end
section
namespace ClosedCusp.Aux199SharedAt264
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (7155433333333333333333337/24960000000000000000000000) (1921076000000000000000001/6656000000000000000000000) 1967841185190000000 8044073000000 6769311361000000
private def signed0 : MovingMix.Cert := ⟨⟨1860000000000000,4,1137,(0)⟩,(395/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,7606315462086,(148299999/5000000),(296600001/10000000),(478147/625000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨1950000000000000,4,1147,(0)⟩,(395/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,7916735084845,(148499999/5000000),(297000001/10000000),(3824529/5000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨2030000000000000,4,1157,(0)⟩,(395/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,8157835562287,(148649999/5000000),(297300001/10000000),(38358997/50000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨2120000000000000,4,1168,(0)⟩,(197/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,8490763147318,(148849999/5000000),(297700001/10000000),(76705023/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt264
end
section
namespace ClosedCusp.Aux199SharedAt270
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (1921076000000000000000001/6656000000000000000000000) (14505273333333333333333341/49920000000000000000000000) 1962526958940000000 7882362000000 6723795714000000
private def signed0 : MovingMix.Cert := ⟨⟨1680000000000000,4,1137,(0)⟩,(97/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,9290374684828,(149299999/5000000),(298600001/10000000),(69677493/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨1760000000000000,4,1147,(0)⟩,(97/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,9669522068253,(149499999/5000000),(299000001/10000000),(4354199/6250000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨1840000000000000,4,1157,(0)⟩,(97/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,10064142749929,(149699999/5000000),(299400001/10000000),(34828473/50000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨1920000000000000,4,1168,(0)⟩,(97/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,10370641527020,(149849999/5000000),(299700001/10000000),(34937601/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt270
end
section
namespace ClosedCusp.Aux199SharedAt276
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (14505273333333333333333341/49920000000000000000000000) (29204953333333333333333349/99840000000000000000000000) 1957185081196000000 7724956000000 6678888061000000
private def signed0 : MovingMix.Cert := ⟨⟨1520000000000000,4,1137,(0)⟩,(381/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,11347289264390,(150299999/5000000),(300600001/10000000),(7897377/12500000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨1590000000000000,4,1147,(0)⟩,(381/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,11810380924255,(150499999/5000000),(301000001/10000000),(31585559/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨1660000000000000,4,1157,(0)⟩,(381/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,12292371713281,(150699999/5000000),(301400001/10000000),(63163281/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨1730000000000000,4,1168,(0)⟩,(381/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,12794032919560,(150899999/5000000),(301800001/10000000),(63155507/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt276
end
section
namespace ClosedCusp.Aux199SharedAt282
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (29204953333333333333333349/99840000000000000000000000) (612486666666666666666667/2080000000000000000000000) 1951975251940000000 7571715000000 6634576298000000
private def signed0 : MovingMix.Cert := ⟨⟨1380000000000000,4,1137,(0)⟩,(373/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,13859610405168,(151299999/5000000),(302600001/10000000),(3562789/6250000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨1440000000000000,4,1147,(0)⟩,(373/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,14425231835807,(151499999/5000000),(303000001/10000000),(28499463/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨1500000000000000,4,1157,(0)⟩,(373/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,15013936714931,(151699999/5000000),(303400001/10000000),(44526/78125)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨1570000000000000,4,1168,(0)⟩,(373/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,15626667095943,(151899999/5000000),(303800001/10000000),(7123461/12500000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt282
end
section
namespace ClosedCusp.Aux199SharedAt288
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (612486666666666666666667/2080000000000000000000000) (29593766666666666666666683/99840000000000000000000000) 1946971340363000000 7422499000000 6590848644000000
private def signed0 : MovingMix.Cert := ⟨⟨1240000000000000,4,1137,(0)⟩,(365/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,17098297276404,(152349999/5000000),(304700001/10000000),(1592391/3125000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨1300000000000000,4,1147,(0)⟩,(365/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,17619017951355,(152499999/5000000),(305000001/10000000),(25573611/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨1360000000000000,4,1157,(0)⟩,(365/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,18338063714460,(305399999/10000000),(305400001/10000000),(25571781/50000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨1420000000000000,4,1168,(0)⟩,(365/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,19086454291836,(152899999/5000000),(305800001/10000000),(51139951/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt288
end
section
namespace ClosedCusp.Aux199SharedAt294
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (29593766666666666666666683/99840000000000000000000000) (595763466666666666666667/1996800000000000000000000) 1942171094858000000 7277179000000 6547693625000000
private def signed0 : MovingMix.Cert := ⟨⟨1120000000000000,4,1137,(0)⟩,(357/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,20883907453242,(153349999/5000000),(306700001/10000000),(2271563/5000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨1170000000000000,4,1147,(0)⟩,(357/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,21736195884571,(153549999/5000000),(307100001/10000000),(45429491/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨1220000000000000,4,1157,(0)⟩,(357/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,22398161600158,(153699999/5000000),(307400001/10000000),(2280541/5000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨1280000000000000,4,1168,(0)⟩,(357/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,23312247915547,(153899999/5000000),(307800001/10000000),(1425281/3125000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt294
end
section
namespace ClosedCusp.Aux199SharedAt300
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (595763466666666666666667/1996800000000000000000000) (9994193333333333333333339/33280000000000000000000000) 1937527585160000000 7135627000000 6505100066000000
private def signed0 : MovingMix.Cert := ⟨⟨1020000000000000,4,1137,(0)⟩,(175/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,25507662164552,(308699999/10000000),(308700001/10000000),(10054991/25000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨1060000000000000,4,1147,(0)⟩,(175/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,26548649605325,(154549999/5000000),(309100001/10000000),(40219797/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨1110000000000000,4,1157,(0)⟩,(175/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,27632120549481,(309499999/10000000),(309500001/10000000),(5027457/12500000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨1160000000000000,4,1168,(0)⟩,(349/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,28759808781682,(154949999/5000000),(309900001/10000000),(40219549/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt300
end
section
namespace ClosedCusp.Aux199SharedAt306
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (9994193333333333333333339/33280000000000000000000000) (580326666666666666666667/1920000000000000000000000) 1933257714213000000 6997724000000 6463057079000000
private def signed0 : MovingMix.Cert := ⟨⟨922000000000000,4,1137,(0)⟩,(343/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,31155128922001,(155349999/5000000),(310700001/10000000),(35319433/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨962000000000000,4,1147,(0)⟩,(343/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,32426593853372,(155549999/5000000),(311100001/10000000),(17660341/50000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨1000000000000000,4,1157,(0)⟩,(171/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,33749948252950,(155749999/5000000),(311500001/10000000),(8830489/25000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨1040000000000000,4,1168,(0)⟩,(171/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,35127309770106,(155949999/5000000),(311900001/10000000),(17661627/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt306
end
section
namespace ClosedCusp.Aux199SharedAt312
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (580326666666666666666667/1920000000000000000000000) (30371393333333333333333351/99840000000000000000000000) 1929223619645000000 6863350000000 6421554060000000
private def signed0 : MovingMix.Cert := ⟨⟨833000000000000,4,1137,(0)⟩,(21/256),⟨262144,797,0,0,0,(345691/31250)⟩,138,38052960396168,(156349999/5000000),(312700001/10000000),(15363263/50000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨870000000000000,4,1147,(0)⟩,(21/256),⟨262144,797,0,0,0,(345691/31250)⟩,138,39605931170248,(156549999/5000000),(313100001/10000000),(1536451/5000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨908000000000000,4,1157,(0)⟩,(335/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,41222279883916,(156749999/5000000),(313500001/10000000),(30731533/100000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨948000000000000,4,1168,(0)⟩,(335/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,42904593039954,(156949999/5000000),(313900001/10000000),(6146813/20000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt312
end
section
namespace ClosedCusp.Aux199SharedAt318
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (30371393333333333333333351/99840000000000000000000000) (5094300000000000000000003/16640000000000000000000000) 1925406845430000000 6732396000000 6380580671000000
private def signed0 : MovingMix.Cert := ⟨⟨754000000000000,4,1137,(0)⟩,(329/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,46477990784039,(157349999/5000000),(314700001/10000000),(26438169/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨786000000000000,4,1147,(0)⟩,(329/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,48374793570843,(157549999/5000000),(315100001/10000000),(26441741/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨821000000000000,4,1157,(0)⟩,(329/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,50349006347866,(157749999/5000000),(315500001/10000000),(13222663/50000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨856000000000000,4,1168,(0)⟩,(41/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,52403788276740,(157949999/5000000),(315900001/10000000),(13224463/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt318
end
section
namespace ClosedCusp.Aux199SharedAt324
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (5094300000000000000000003/16640000000000000000000000) (6152041333333333333333337/19968000000000000000000000) 1922058617916000000 6604752000000 6340126838000000
private def signed0 : MovingMix.Cert := ⟨⟨681000000000000,4,1137,(0)⟩,(81/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,57338877501141,(158399999/5000000),(316800001/10000000),(22321689/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨711000000000000,4,1147,(0)⟩,(81/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,59085106292856,(158549999/5000000),(317100001/10000000),(22455833/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨742000000000000,4,1157,(0)⟩,(81/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,61496415223907,(158749999/5000000),(317500001/10000000),(5615083/25000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨774000000000000,4,1168,(0)⟩,(323/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,64006131539252,(317899999/10000000),(317900001/10000000),(11232419/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt324
end
section
namespace ClosedCusp.Aux199SharedAt330
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (6152041333333333333333337/19968000000000000000000000) (3869326666666666666666669/12480000000000000000000000) 1918951941619000000 6480314000000 6300182743000000
private def signed0 : MovingMix.Cert := ⟨⟨616000000000000,4,1137,(0)⟩,(5/64),⟨262144,797,0,0,0,(345691/31250)⟩,138,70033863129702,(159399999/5000000),(318800001/10000000),(18643693/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨643000000000000,4,1147,(0)⟩,(319/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,72891999303709,(159599999/5000000),(319200001/10000000),(2331127/12500000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨670000000000000,4,1157,(0)⟩,(319/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,75866778227725,(319599999/10000000),(319600001/10000000),(2331793/12500000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨699000000000000,4,1168,(0)⟩,(319/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,78962960182680,(159999999/5000000),(320000001/10000000),(116623/625000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt330
end
section
namespace ClosedCusp.Aux199SharedAt336
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (3869326666666666666666669/12480000000000000000000000) (10383006666666666666666673/33280000000000000000000000) 1916102564606000000 6358983000000 6260738809000000
private def signed0 : MovingMix.Cert := ⟨⟨557000000000000,4,1137,(0)⟩,(79/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,85539553591230,(160399999/5000000),(320800001/10000000),(3052247/20000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨581000000000000,4,1147,(0)⟩,(79/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,89030488997359,(160599999/5000000),(321200001/10000000),(3053433/20000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨606000000000000,4,1157,(0)⟩,(315/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,92663892180068,(160799999/5000000),(321600001/10000000),(1909137/12500000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨632000000000000,4,1168,(0)⟩,(315/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,96445577359618,(321999999/10000000),(322000001/10000000),(3819757/25000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt336
end
section
namespace ClosedCusp.Aux199SharedAt342
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (10383006666666666666666673/33280000000000000000000000) (15671713333333333333333343/49920000000000000000000000) 1913428038420000000 6240661000000 6221785703000000
private def signed0 : MovingMix.Cert := ⟨⟨503000000000000,4,1137,(0)⟩,(39/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,104478246688118,(161399999/5000000),(322800001/10000000),(12171467/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨525000000000000,4,1147,(0)⟩,(39/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,108742084821724,(323199999/10000000),(323200001/10000000),(12177859/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨548000000000000,4,1157,(0)⟩,(39/512),⟨262144,797,0,0,0,(345691/31250)⟩,138,113179933490593,(323599999/10000000),(323600001/10000000),(3046063/25000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨571000000000000,4,1168,(0)⟩,(311/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,117798894199387,(323999999/10000000),(324000001/10000000),(12190643/100000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt342
end
section
namespace ClosedCusp.Aux199SharedAt348
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (15671713333333333333333343/49920000000000000000000000) (31537833333333333333333353/99840000000000000000000000) 1911036007074000000 6125258000000 6183314318000000
private def signed0 : MovingMix.Cert := ⟨⟨455000000000000,4,1137,(0)⟩,(309/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,127610018672606,(162399999/5000000),(324800001/10000000),(1171449/12500000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨475000000000000,4,1147,(0)⟩,(77/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,132817882329341,(162599999/5000000),(325200001/10000000),(9378313/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨495000000000000,4,1157,(0)⟩,(77/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,138238282933795,(325599999/10000000),(325600001/10000000),(938503/10000000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨516000000000000,4,1168,(0)⟩,(77/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,143879894283349,(162999999/5000000),(326000001/10000000),(4695873/50000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt348
end
section
namespace ClosedCusp.Aux199SharedAt354
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (31537833333333333333333353/99840000000000000000000000) (528870666666666666666667/1664000000000000000000000) 1908671638875000000 6012682000000 6145315775000000
private def signed0 : MovingMix.Cert := ⟨⟨411000000000000,4,1137,(0)⟩,(305/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,155863228775592,(163399999/5000000),(326800001/10000000),(6858863/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (199) (797/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (797/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(797/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed1 : MovingMix.Cert := ⟨⟨429000000000000,4,1147,(0)⟩,(305/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,162224127810050,(327199999/10000000),(327200001/10000000),(6865781/100000000)⟩
private theorem slice1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (797/4) (399/2)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed1 _ _ _ (399/2) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(399/2)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed2 : MovingMix.Cert := ⟨⟨447000000000000,4,1157,(0)⟩,(305/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,168844620058662,(163799999/5000000),(327600001/10000000),(859087/12500000)⟩
private theorem slice2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (399/2) (799/4)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed2 _ _ _ (799/4) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(799/4)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def signed3 : MovingMix.Cert := ⟨⟨467000000000000,4,1168,(0)⟩,(19/256),⟨262144,797,0,0,0,(345691/31250)⟩,138,177501468846264,(328099999/10000000),(328100001/10000000),(1700103/25000000)⟩
private theorem slice3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (restrictWindow Aux199Shared.row (799/4) (200)) Aux199Shared.job entry :=
  SignedRangeCell.job pe signed3 _ _ _ (200) rfl rfl (by decide +kernel) (LocalFunds.geometry (b:=(200)) (by decide +kernel : Aux199Shared.row.Admissible) Aux199Shared.degree (by decide +kernel)).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (PhysicalSubwindow.join Aux199Shared.row (199) (399/2) (200) _ _ (PhysicalSubwindow.join Aux199Shared.row (199) (797/4) (399/2) _ _ (slice0 pe) (slice1 pe)) (PhysicalSubwindow.join Aux199Shared.row (399/2) (799/4) (200) _ _ (slice2 pe) (slice3 pe)))
#print axioms paid
end ClosedCusp.Aux199SharedAt354
end
section
namespace ClosedCusp.Aux199SharedAt360
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (528870666666666666666667/1664000000000000000000000) (3676366666666666666666669/11520000000000000000000000) 1905280863401000000 5902848000000 4075996289000000
private def signed0 : MovingMix.Cert := ⟨⟨385000000000000,4,1137,(0)⟩,(301/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,190371777522259,(328799999/10000000),(328800001/10000000),(5511887/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt360
end
section
namespace ClosedCusp.Aux199SharedAt364
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (3676366666666666666666669/11520000000000000000000000) (11996793333333333333333341/37440000000000000000000000) 1903776621602000000 5831108000000 4059449963000000
private def signed0 : MovingMix.Cert := ⟨⟨360000000000000,4,1137,(0)⟩,(149/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,218979667725732,(330199999/10000000),(165100001/5000000),(4061903/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt364
end
section
namespace ClosedCusp.Aux199SharedAt368
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (11996793333333333333333341/37440000000000000000000000) (16060526666666666666666677/49920000000000000000000000) 1902380674156000000 5760525000000 4043037432000000
private def signed0 : MovingMix.Cert := ⟨⟨336000000000000,4,1137,(0)⟩,(295/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,249380260977057,(331499999/10000000),(331500001/10000000),(350763/12500000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt368
end
section
namespace ClosedCusp.Aux199SharedAt372
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (16060526666666666666666677/49920000000000000000000000) (24187993333333333333333349/74880000000000000000000000) 1901023896688000000 5691077000000 4026757079000000
private def signed0 : MovingMix.Cert := ⟨⟨314000000000000,4,1137,(0)⟩,(73/1024),⟨262144,797,0,0,0,(345691/31250)⟩,138,286855580154086,(332899999/10000000),(332900001/10000000),(1615789/100000000)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt372
end
section
namespace ClosedCusp.Aux199SharedAt376
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (24187993333333333333333349/74880000000000000000000000) (9714078666666666666666673/29952000000000000000000000) 1899441140873000000 5622741000000 4010607316000000
private def signed0 : MovingMix.Cert := ⟨⟨294000000000000,4,1137,(0)⟩,(289/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,0,(0),(0),(0)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt376
end
section
namespace ClosedCusp.Aux199SharedAt380
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (9714078666666666666666673/29952000000000000000000000) (507966666666666666666667/1560000000000000000000000) 1899008823242000000 5555494000000 3994586576000000
private def signed0 : MovingMix.Cert := ⟨⟨275000000000000,4,1137,(0)⟩,(9/128),⟨262144,797,0,0,0,(345691/31250)⟩,138,0,(0),(0),(0)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt380
end
section
namespace ClosedCusp.Aux199SharedAt384
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (507966666666666666666667/1560000000000000000000000) (48959206666666666666666699/149760000000000000000000000) 1898576885577000000 5489316000000 3978693319000000
private def signed0 : MovingMix.Cert := ⟨⟨257000000000000,4,1137,(0)⟩,(287/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,0,(0),(0),(0)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt384
end
section
namespace ClosedCusp.Aux199SharedAt388
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (48959206666666666666666699/149760000000000000000000000) (24576806666666666666666683/74880000000000000000000000) 1898280805789000000 5424184000000 3962926031000000
private def signed0 : MovingMix.Cert := ⟨⟨240000000000000,4,1137,(0)⟩,(287/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,0,(0),(0),(0)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt388
end
section
namespace ClosedCusp.Aux199SharedAt392
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (24576806666666666666666683/74880000000000000000000000) (5483113333333333333333337/16640000000000000000000000) 1897848718475000000 5360079000000 3947283218000000
private def signed0 : MovingMix.Cert := ⟨⟨225000000000000,4,1137,(0)⟩,(143/2048),⟨262144,797,0,0,0,(345691/31250)⟩,138,0,(0),(0),(0)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt392
end
section
namespace ClosedCusp.Aux199SharedAt396
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry := priorityStep (5483113333333333333333337/16640000000000000000000000) (495424266666666666666667/1497600000000000000000000) 1897416984623000000 5296980000000 3931763414000000
private def signed0 : MovingMix.Cert := ⟨⟨210000000000000,4,1137,(0)⟩,(285/4096),⟨262144,797,0,0,0,(345691/31250)⟩,138,0,(0),(0),(0)⟩
private theorem slice0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  SignedRangeCell.job pe signed0 _ _ _ (200) rfl rfl (by decide +kernel) Aux199Shared.degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Aux199Shared.row Aux199Shared.job entry :=
  (slice0 pe)
#print axioms paid
end ClosedCusp.Aux199SharedAt396
end
