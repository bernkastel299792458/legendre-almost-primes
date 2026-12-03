import S8.RealRows.ActualS8Row236
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle236

namespace ClosedCusp.Dyadic236PriceJ4K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(196261810833333333333333672401/962490880000000000000001664000),(41/200),(1239684612093/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨7930000000000000000,5,2015,(-13/4)⟩,(609/4096),⟨2251799813685248,2012,0,0,0,(1358433965488881/100000000000000)⟩,0,73459494792,(125099999/5000000),(250200001/10000000),(129763341/20000000)⟩) (.leaf ⟨⟨8330000000000000000,5,2031,(-13/4)⟩,(609/4096),⟨2251799813685248,2030,0,0,0,(1360443970174431/100000000000000)⟩,0,75696669470,(125249999/5000000),(250500001/10000000),(162328201/25000000)⟩)) (.split (.leaf ⟨⟨8750000000000000000,5,2048,(-13/4)⟩,(4875/32768),⟨2251799813685248,2040,0,0,0,(68055489387653/5000000000000)⟩,0,77225843629,(125349999/5000000),(250700001/10000000),(162654221/25000000)⟩) (.leaf ⟨⟨9190000000000000000,5,2064,(-13/4)⟩,(2437/16384),⟨2251799813685248,2064,0,0,0,(681214585385429/50000000000000)⟩,0,79577720706,(125499999/5000000),(251000001/10000000),(651112883/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K0End3D2

namespace ClosedCusp.Dyadic236PriceJ4K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(41/200),(33/160),(2467120706589/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨7340000000000000000,5,2015,(-13/4)⟩,(595/4096),⟨2251799813685248,2012,0,0,0,(1358433965488881/100000000000000)⟩,0,83657757694,(125749999/5000000),(251500001/10000000),(317223827/50000000)⟩) (.leaf ⟨⟨7710000000000000000,5,2031,(-13/4)⟩,(595/4096),⟨2251799813685248,2030,0,0,0,(1360443970174431/100000000000000)⟩,0,86205515716,(125899999/5000000),(251800001/10000000),(1587357/250000)⟩)) (.split (.leaf ⟨⟨8100000000000000000,5,2048,(-13/4)⟩,(2379/16384),⟨2251799813685248,2040,0,0,0,(68055489387653/5000000000000)⟩,0,88830864521,(126049999/5000000),(252100001/10000000),(63543799/10000000)⟩) (.leaf ⟨⟨8510000000000000000,5,2064,(-13/4)⟩,(9525/65536),⟨2251799813685248,2064,0,0,0,(681214585385429/50000000000000)⟩,0,90625367021,(126149999/5000000),(252300001/10000000),(636728671/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K4End7D2

namespace ClosedCusp.Dyadic236PriceJ4K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(33/160),(83/400),(613162618309/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨6800000000000000000,5,2015,(-13/4)⟩,(9255/65536),⟨1125899906842624,2012,0,0,0,(679176561681551/50000000000000)⟩,0,98173288097,(126549999/5000000),(253100001/10000000),(38585457/6250000)⟩) (.leaf ⟨⟨7140000000000000000,5,2031,(-13/4)⟩,(579/4096),⟨1125899906842624,2030,0,0,0,(1360361768955189/100000000000000)⟩,0,100156520071,(126649999/5000000),(253300001/10000000),(309321223/50000000)⟩)) (.split (.leaf ⟨⟨7500000000000000000,5,2048,(-13/4)⟩,(579/4096),⟨2251799813685248,2040,0,0,0,(68055489387653/5000000000000)⟩,0,103206740212,(126799999/5000000),(253600001/10000000),(619136351/100000000)⟩) (.leaf ⟨⟨7880000000000000000,5,2064,(-13/4)⟩,(9259/65536),⟨2251799813685248,2064,0,0,0,(681214585385429/50000000000000)⟩,0,106349853386,(126949999/5000000),(253900001/10000000),(154907573/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K8End11D2

namespace ClosedCusp.Dyadic236PriceJ4K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(83/400),(167/800),(304890992277/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨6300000000000000000,5,2015,(-13/4)⟩,(9027/65536),⟨1125899906842624,2012,0,0,0,(679176561681551/50000000000000)⟩,0,114061087832,(127299999/5000000),(254600001/10000000),(37584437/6250000)⟩) (.leaf ⟨⟨6610000000000000000,5,2031,(-13/4)⟩,(9025/65536),⟨1125899906842624,2030,0,0,0,(1360361768955189/100000000000000)⟩,0,117534765104,(127449999/5000000),(254900001/10000000),(601843529/100000000)⟩)) (.split (.leaf ⟨⟨6950000000000000000,5,2048,(-13/4)⟩,(9033/65536),⟨1125899906842624,2040,0,0,0,(1361027133252241/100000000000000)⟩,0,119909124859,(127549999/5000000),(255100001/10000000),(150775807/25000000)⟩) (.leaf ⟨⟨7300000000000000000,5,2064,(-13/4)⟩,(9031/65536),⟨2251799813685248,2064,0,0,0,(681214585385429/50000000000000)⟩,0,123560901373,(127699999/5000000),(255400001/10000000),(60359567/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K12End15D2

namespace ClosedCusp.Dyadic236PriceJ4K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(167/800),(21/100),(151594111759/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨7490000000000000000,5,2015,(-3)⟩,(4563/32768),⟨1125899906842624,2012,0,0,0,(679176561681551/50000000000000)⟩,0,132520077606,(128049999/5000000),(256100001/10000000),(74965977/12500000)⟩) (.leaf ⟨⟨7870000000000000000,5,2031,(-3)⟩,(2281/16384),⟨1125899906842624,2030,0,0,0,(1360361768955189/100000000000000)⟩,0,136555914809,(128199999/5000000),(256400001/10000000),(150054129/25000000)⟩)) (.split (.leaf ⟨⟨8260000000000000000,5,2048,(-3)⟩,(9123/65536),⟨1125899906842624,2040,0,0,0,(1361027133252241/100000000000000)⟩,0,140714661553,(128349999/5000000),(256700001/10000000),(300352623/50000000)⟩) (.leaf ⟨⟨8670000000000000000,5,2064,(-3)⟩,(571/4096),⟨1125899906842624,2064,0,0,0,(1362345409660609/100000000000000)⟩,0,143557286278,(128449999/5000000),(256900001/10000000),(75244667/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K16End19D2

namespace ClosedCusp.Dyadic236PriceJ4K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(21/100),(169/800),(1205916465199/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨6940000000000000000,5,2015,(-3)⟩,(8869/65536),⟨1125899906842624,2012,0,0,0,(679176561681551/50000000000000)⟩,0,155513751696,(128849999/5000000),(257700001/10000000),(29164861/5000000)⟩) (.leaf ⟨⟨7290000000000000000,5,2031,(-3)⟩,(555/4096),⟨1125899906842624,2030,0,0,0,(1360361768955189/100000000000000)⟩,0,158655337872,(128949999/5000000),(257900001/10000000),(292266883/50000000)⟩)) (.split (.leaf ⟨⟨7650000000000000000,5,2048,(-3)⟩,(555/4096),⟨1125899906842624,2040,0,0,0,(1361027133252241/100000000000000)⟩,0,163487112247,(129099999/5000000),(258200001/10000000),(18281899/3125000)⟩) (.leaf ⟨⟨8030000000000000000,5,2064,(-3)⟩,(555/4096),⟨1125899906842624,2064,0,0,0,(1362345409660609/100000000000000)⟩,0,168466036057,(129249999/5000000),(258500001/10000000),(292753897/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K20End23D2

namespace ClosedCusp.Dyadic236PriceJ4K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(169/800),(17/80),(2398876017453/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨6430000000000000000,5,2015,(-3)⟩,(4313/32768),⟨1125899906842624,2012,0,0,0,(679176561681551/50000000000000)⟩,0,180681201935,(129599999/5000000),(259200001/10000000),(567890193/100000000)⟩) (.leaf ⟨⟨6750000000000000000,5,2031,(-3)⟩,(539/4096),⟨1125899906842624,2030,0,0,0,(1360361768955189/100000000000000)⟩,0,186183763734,(129749999/5000000),(259500001/10000000),(568375383/100000000)⟩)) (.split (.leaf ⟨⟨7080000000000000000,5,2048,(-3)⟩,(135/1024),⟨1125899906842624,2040,0,0,0,(1361027133252241/100000000000000)⟩,0,189944925253,(129849999/5000000),(259700001/10000000),(7119957/1250000)⟩) (.leaf ⟨⟨7440000000000000000,5,2064,(-3)⟩,(135/1024),⟨1125899906842624,2064,0,0,0,(1362345409660609/100000000000000)⟩,0,195729609428,(129999999/5000000),(260000001/10000000),(570081661/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K24End27D2

namespace ClosedCusp.Dyadic236PriceJ4K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/80),(171/800),(1192953699609/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨5950000000000000000,5,2015,(-3)⟩,(8385/65536),⟨1125899906842624,2012,0,0,0,(679176561681551/50000000000000)⟩,0,209921607426,(130349999/5000000),(260700001/10000000),(276370357/50000000)⟩) (.leaf ⟨⟨8020000000000000000,5,2031,(-11/4)⟩,(8755/65536),⟨562949953421312,2030,0,0,0,(1360258081278809/100000000000000)⟩,0,216314672147,(130499999/5000000),(261000001/10000000),(283453123/50000000)⟩)) (.split (.leaf ⟨⟨8420000000000000000,5,2048,(-11/4)⟩,(8753/65536),⟨1125899906842624,2040,0,0,0,(1361027133252241/100000000000000)⟩,0,222902434674,(130649999/5000000),(261300001/10000000),(141846897/25000000)⟩) (.leaf ⟨⟨8840000000000000000,5,2064,(-11/4)⟩,(547/4096),⟨1125899906842624,2064,0,0,0,(1362345409660609/100000000000000)⟩,0,229690824439,(130799999/5000000),(261600001/10000000),(567868949/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K28End31D2
