import S8.RealRows.ActualS8Row236
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle236

namespace ClosedCusp.Dyadic236PriceJ9K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(163/600),(131/480),(496697359399/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2460000000000000000,5,2015,(-1/4)⟩,(7/128),⟨4398046511104,2012,0,0,0,(135631696017573/10000000000000)⟩,0,298562378461581,(333299999/10000000),(333300001/10000000),(37799691/25000000)⟩) (.leaf ⟨⟨2580000000000000000,5,2031,(-1/4)⟩,(7/128),⟨4398046511104,2030,0,0,0,(169787086674241/12500000000000)⟩,0,310746940271318,(333699999/10000000),(333700001/10000000),(151167039/100000000)⟩)) (.split (.leaf ⟨⟨2700000000000000000,5,2048,(-1/4)⟩,(7/128),⟨4398046511104,2040,0,0,0,(1358952429460321/100000000000000)⟩,0,320210593514763,(333999999/10000000),(334000001/10000000),(75726997/50000000)⟩) (.leaf ⟨⟨2820000000000000000,5,2064,(-1/4)⟩,(7/128),⟨4398046511104,2064,0,0,0,(1360247581938081/100000000000000)⟩,0,333278635740705,(334399999/10000000),(334400001/10000000),(75711153/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K8End11D2

namespace ClosedCusp.Dyadic236PriceJ9K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(131/480),(329/1200),(1982633151731/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2280000000000000000,5,2015,(-1/4)⟩,(27/512),⟨4398046511104,2012,0,0,0,(135631696017573/10000000000000)⟩,0,350366196793838,(334899999/10000000),(334900001/10000000),(36015617/25000000)⟩) (.leaf ⟨⟨2390000000000000000,5,2031,(-1/4)⟩,(27/512),⟨4398046511104,2030,0,0,0,(169787086674241/12500000000000)⟩,0,361036436030260,(335199999/10000000),(167600001/5000000),(144343801/100000000)⟩)) (.split (.leaf ⟨⟨2500000000000000000,5,2048,(-1/4)⟩,(27/512),⟨4398046511104,2040,0,0,0,(1358952429460321/100000000000000)⟩,0,375770612496316,(335599999/10000000),(335600001/10000000),(144314847/100000000)⟩) (.leaf ⟨⟨2610000000000000000,5,2064,(-1/4)⟩,(27/512),⟨4398046511104,2064,0,0,0,(1360247581938081/100000000000000)⟩,0,387214531373319,(335899999/10000000),(167950001/5000000),(72298071/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K12End15D2

namespace ClosedCusp.Dyadic236PriceJ9K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(329/1200),(661/2400),(494789626989/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨2110000000000000000,5,2015,(-1/4)⟩,(105/2048),⟨2199023255552,2012,0,0,0,(1355715443951989/100000000000000)⟩,0,407067444929556,(336399999/10000000),(336400001/10000000),(221759/160000)⟩) (.leaf ⟨⟨2310000000000000000,5,2048,(-1/4)⟩,(209/4096),⟨4398046511104,2040,0,0,0,(1358952429460321/100000000000000)⟩,0,436583165009200,(337099999/10000000),(337100001/10000000),(34712117/25000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K16End19D2

namespace ClosedCusp.Dyadic236PriceJ9K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(661/2400),(83/300),(1975215754193/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨1960000000000000000,5,2015,(-1/4)⟩,(101/2048),⟨2199023255552,2012,0,0,0,(1355715443951989/100000000000000)⟩,0,472944896619068,(337899999/10000000),(337900001/10000000),(132091321/100000000)⟩) (.leaf ⟨⟨2140000000000000000,5,2048,(-1/4)⟩,(201/4096),⟨2199023255552,2040,0,0,0,(679170364256939/50000000000000)⟩,0,512335090230305,(338699999/10000000),(338700001/10000000),(132042097/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K20End23D2

namespace ClosedCusp.Dyadic236PriceJ9K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(83/300),(667/2400),(123203767657/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨1810000000000000000,5,2015,(-1/4)⟩,(97/2048),⟨2199023255552,2012,0,0,0,(1355715443951989/100000000000000)⟩,0,555005977562576,(339499999/10000000),(339500001/10000000),(125464167/100000000)⟩) (.leaf ⟨⟨2540000000000000000,5,2048,(0)⟩,(215/4096),⟨2199023255552,2040,0,0,0,(679170364256939/50000000000000)⟩,0,595248451580857,(340199999/10000000),(170100001/5000000),(132099199/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K24End27D2

namespace ClosedCusp.Dyadic236PriceJ9K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(667/2400),(67/240),(1967497243137/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨1680000000000000000,5,2015,(-1/4)⟩,(23/512),⟨2199023255552,2012,0,0,0,(1355715443951989/100000000000000)⟩,0,644824949651085,(340999999/10000000),(341000001/10000000),(119298979/100000000)⟩) (.leaf ⟨⟨1830000000000000000,5,2048,(-1/4)⟩,(23/512),⟨2199023255552,2040,0,0,0,(679170364256939/50000000000000)⟩,0,691580033977627,(341699999/10000000),(341700001/10000000),(119538053/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K28End31D2

namespace ClosedCusp.Dyadic236PriceJ9K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(67/240),(673/2400),(1963871630077/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨1550000000000000000,5,2015,(-1/4)⟩,(177/4096),⟨2199023255552,2012,0,0,0,(1355715443951989/100000000000000)⟩,0,749179707070171,(342499999/10000000),(342500001/10000000),(113299413/100000000)⟩) (.leaf ⟨⟨1700000000000000000,5,2048,(-1/4)⟩,(177/4096),⟨2199023255552,2040,0,0,0,(679170364256939/50000000000000)⟩,0,811576688033628,(343299999/10000000),(343300001/10000000),(7078989/6250000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K32End35D2

namespace ClosedCusp.Dyadic236PriceJ9K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(673/2400),(169/600),(1960392382591/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨1440000000000000000,5,2015,(-1/4)⟩,(85/2048),⟨2199023255552,2012,0,0,0,(1355715443951989/100000000000000)⟩,0,879170530573302,(172049999/5000000),(344100001/10000000),(107201061/100000000)⟩) (.leaf ⟨⟨1570000000000000000,5,2048,(-1/4)⟩,(169/4096),⟨2199023255552,2040,0,0,0,(679170364256939/50000000000000)⟩,0,942917586757477,(172399999/5000000),(344800001/10000000),(21486541/20000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ9K36End39D2
