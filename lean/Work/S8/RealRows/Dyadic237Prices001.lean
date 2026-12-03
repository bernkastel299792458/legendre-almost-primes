import S8.RealRows.ActualS8Row237
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle237

namespace ClosedCusp.Dyadic237PriceJ5K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(559/2400),(281/1200),(1101140362081/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨19500000000000000000,5,2081,(-3/4)⟩,(505/4096),⟨70368744177664,2070,0,0,0,(272476969425803/20000000000000)⟩,0,2912404078915,(143499999/5000000),(287000001/10000000),(22171839/5000000)⟩) (.leaf ⟨⟨22400000000000000000,5,2132,(-3/4)⟩,(63/512),⟨70368744177664,2132,0,0,0,(1368175720370449/100000000000000)⟩,0,3186677646907,(143949999/5000000),(287900001/10000000),(44472111/10000000)⟩)) (.split (.leaf ⟨⟨25900000000000000000,5,2184,(-3/4)⟩,(63/512),⟨70368744177664,2180,0,0,0,(85747446419259/6250000000000)⟩,0,3486780731704,(144399999/5000000),(288800001/10000000),(89201083/20000000)⟩) (.leaf ⟨⟨29800000000000000000,5,2238,(-3/4)⟩,(63/512),⟨140737488355328,2238,0,0,0,(343815413457241/25000000000000)⟩,0,3815145809549,(144849999/5000000),(289700001/10000000),(13977803/3125000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K32End35D2

namespace ClosedCusp.Dyadic237PriceJ5K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(281/1200),(113/480),(109627525329/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨23100000000000000000,5,2081,(-1/2)⟩,(257/2048),⟨70368744177664,2070,0,0,0,(272476969425803/20000000000000)⟩,0,3383730787545,(144249999/5000000),(288500001/10000000),(221267609/50000000)⟩) (.leaf ⟨⟨20800000000000000000,5,2132,(-3/4)⟩,(123/1024),⟨70368744177664,2132,0,0,0,(1368175720370449/100000000000000)⟩,0,3739600860992,(144749999/5000000),(289500001/10000000),(107857129/25000000)⟩)) (.split (.leaf ⟨⟨30700000000000000000,5,2184,(-1/2)⟩,(513/4096),⟨70368744177664,2180,0,0,0,(85747446419259/6250000000000)⟩,0,4091775093419,(145199999/5000000),(290400001/10000000),(88895223/20000000)⟩) (.leaf ⟨⟨35400000000000000000,5,2238,(-1/2)⟩,(513/4096),⟨70368744177664,2238,0,0,0,(1375028161657173/100000000000000)⟩,0,4477115081925,(145649999/5000000),(291300001/10000000),(445749247/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K36End39D2

namespace ClosedCusp.Dyadic237PriceJ5K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(113/480),(227714460833333333333333725901/962490880000000000000001664000),(2183083928307/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨21500000000000000000,5,2081,(-1/2)⟩,(503/4096),⟨70368744177664,2070,0,0,0,(272476969425803/20000000000000)⟩,0,3970844863694,(145049999/5000000),(290100001/10000000),(429301581/100000000)⟩) (.leaf ⟨⟨24800000000000000000,5,2132,(-1/2)⟩,(251/2048),⟨70368744177664,2132,0,0,0,(1368175720370449/100000000000000)⟩,0,4344796334436,(145499999/5000000),(291000001/10000000),(215282407/50000000)⟩)) (.split (.leaf ⟨⟨28600000000000000000,5,2184,(-1/2)⟩,(251/2048),⟨70368744177664,2180,0,0,0,(85747446419259/6250000000000)⟩,0,4753964417077,(145949999/5000000),(291900001/10000000),(26989251/6250000)⟩) (.leaf ⟨⟨25600000000000000000,5,2238,(-3/4)⟩,(15/128),⟨70368744177664,2238,0,0,0,(1375028161657173/100000000000000)⟩,0,5201665610815,(146399999/5000000),(292800001/10000000),(5268637/1250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K40End43D2

namespace ClosedCusp.Dyadic237PriceJ6K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(227714460833333333333333725901/962490880000000000000001664000),(19/80),(217336850349/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨20300000000000000000,5,2081,(-1/2)⟩,(123/1024),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,4567558806034,(145749999/5000000),(291500001/10000000),(13053031/3125000)⟩) (.leaf ⟨⟨23400000000000000000,5,2132,(-1/2)⟩,(491/4096),⟨70368744177664,2132,0,0,0,(1368175720370449/100000000000000)⟩,0,4997705384873,(146199999/5000000),(292400001/10000000),(52368823/12500000)⟩)) (.split (.leaf ⟨⟨27000000000000000000,5,2184,(-1/2)⟩,(245/2048),⟨70368744177664,2180,0,0,0,(85747446419259/6250000000000)⟩,0,5523318648472,(146699999/5000000),(293400001/10000000),(419620613/100000000)⟩) (.leaf ⟨⟨31100000000000000000,5,2238,(-1/2)⟩,(245/2048),⟨70368744177664,2238,0,0,0,(1375028161657173/100000000000000)⟩,0,6043473225868,(147149999/5000000),(294300001/10000000),(42087417/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K0End3D2

namespace ClosedCusp.Dyadic237PriceJ6K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/80),(191/800),(2167187265391/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨18800000000000000000,5,2081,(-1/2)⟩,(481/4096),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,5098665730707,(146299999/5000000),(292600001/10000000),(408738677/100000000)⟩) (.leaf ⟨⟨21700000000000000000,5,2132,(-1/2)⟩,(15/128),⟨70368744177664,2132,0,0,0,(1368175720370449/100000000000000)⟩,0,5634897086566,(146799999/5000000),(293600001/10000000),(12794029/3125000)⟩)) (.split (.leaf ⟨⟨25000000000000000000,5,2184,(-1/2)⟩,(15/128),⟨70368744177664,2180,0,0,0,(85747446419259/6250000000000)⟩,0,6165559483446,(147249999/5000000),(294500001/10000000),(205327403/50000000)⟩) (.leaf ⟨⟨28800000000000000000,5,2238,(-1/2)⟩,(15/128),⟨70368744177664,2238,0,0,0,(1375028161657173/100000000000000)⟩,0,6746196631441,(147699999/5000000),(295400001/10000000),(205950323/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K4End7D2

namespace ClosedCusp.Dyadic237PriceJ6K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(191/800),(6/25),(269781884193/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨17400000000000000000,5,2081,(-1/2)⟩,(235/2048),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,5983339662538,(147099999/5000000),(294200001/10000000),(198061599/50000000)⟩) (.leaf ⟨⟨20100000000000000000,5,2132,(-1/2)⟩,(469/4096),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,6546816389422,(147549999/5000000),(295100001/10000000),(1589433/400000)⟩)) (.split (.leaf ⟨⟨23100000000000000000,5,2184,(-1/2)⟩,(469/4096),⟨70368744177664,2180,0,0,0,(85747446419259/6250000000000)⟩,0,7163358133446,(147999999/5000000),(296000001/10000000),(398593263/100000000)⟩) (.leaf ⟨⟨26600000000000000000,5,2238,(-1/2)⟩,(117/1024),⟨70368744177664,2238,0,0,0,(1375028161657173/100000000000000)⟩,0,7916735084845,(148499999/5000000),(297000001/10000000),(399263823/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K8End11D2

namespace ClosedCusp.Dyadic237PriceJ6K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(6/25),(193/800),(537433948663/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨16100000000000000000,5,2081,(-1/2)⟩,(459/4096),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,6951648905811,(147849999/5000000),(295700001/10000000),(38429627/10000000)⟩) (.leaf ⟨⟨18600000000000000000,5,2132,(-1/2)⟩,(229/2048),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,7682760203374,(148349999/5000000),(296700001/10000000),(76993267/20000000)⟩)) (.split (.leaf ⟨⟨21400000000000000000,5,2184,(-1/2)⟩,(229/2048),⟨70368744177664,2180,0,0,0,(85747446419259/6250000000000)⟩,0,8406278642406,(148799999/5000000),(297600001/10000000),(193095069/50000000)⟩) (.leaf ⟨⟨24600000000000000000,5,2238,(-1/2)⟩,(457/4096),⟨70368744177664,2238,0,0,0,(1375028161657173/100000000000000)⟩,0,9197933912181,(149249999/5000000),(298500001/10000000),(387413903/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K12End15D2

namespace ClosedCusp.Dyadic237PriceJ6K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(193/800),(97/400),(267658000149/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14900000000000000000,5,2081,(-1/2)⟩,(7/64),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,8157835562287,(148649999/5000000),(297300001/10000000),(186068521/50000000)⟩) (.leaf ⟨⟨17200000000000000000,5,2132,(-1/2)⟩,(447/4096),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,8926093882951,(149099999/5000000),(298200001/10000000),(373349373/100000000)⟩)) (.split (.leaf ⟨⟨19800000000000000000,5,2184,(-1/2)⟩,(447/4096),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,9766702380663,(149549999/5000000),(299100001/10000000),(374561669/100000000)⟩) (.leaf ⟨⟨22800000000000000000,5,2238,(-1/2)⟩,(223/2048),⟨70368744177664,2238,0,0,0,(1375028161657173/100000000000000)⟩,0,10793875436609,(150049999/5000000),(300100001/10000000),(75046203/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K16End19D2

namespace ClosedCusp.Dyadic237PriceJ6K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(97/400),(39/160),(2132738888827/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨13800000000000000000,5,2081,(-1/2)⟩,(435/4096),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,9478052702812,(149399999/5000000),(298800001/10000000),(14429623/4000000)⟩) (.leaf ⟨⟨15900000000000000000,5,2132,(-1/2)⟩,(435/4096),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,10474868207136,(149899999/5000000),(299800001/10000000),(361408657/100000000)⟩)) (.split (.leaf ⟨⟨18300000000000000000,5,2184,(-1/2)⟩,(217/2048),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,11461331417450,(150349999/5000000),(300700001/10000000),(181304537/50000000)⟩) (.leaf ⟨⟨21100000000000000000,5,2238,(-1/2)⟩,(217/2048),⟨35184372088832,2238,0,0,0,(687368907708433/50000000000000)⟩,0,12540694093996,(150799999/5000000),(301600001/10000000),(363809463/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K20End23D2

namespace ClosedCusp.Dyadic237PriceJ6K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(39/160),(49/200),(16996677753/8000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨12800000000000000000,5,2081,(-1/2)⟩,(423/4096),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,11011926184510,(150149999/5000000),(300300001/10000000),(349551253/100000000)⟩) (.leaf ⟨⟨14700000000000000000,5,2132,(-1/2)⟩,(423/4096),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,12170060571117,(150649999/5000000),(301300001/10000000),(350217497/100000000)⟩)) (.split (.leaf ⟨⟨16900000000000000000,5,2184,(-1/2)⟩,(423/4096),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,13316167308051,(151099999/5000000),(302200001/10000000),(70281161/20000000)⟩) (.leaf ⟨⟨19500000000000000000,5,2238,(-1/2)⟩,(211/2048),⟨35184372088832,2238,0,0,0,(687368907708433/50000000000000)⟩,0,14716640849087,(151599999/5000000),(303200001/10000000),(352072213/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K24End27D2

namespace ClosedCusp.Dyadic237PriceJ6K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(49/200),(197/800),(66146333489/31250000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨11800000000000000000,5,2081,(-1/2)⟩,(413/4096),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,12922615088082,(150949999/5000000),(301900001/10000000),(67611071/20000000)⟩) (.leaf ⟨⟨13600000000000000000,5,2132,(-1/2)⟩,(103/1024),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,14139593107601,(151399999/5000000),(302800001/10000000),(339231289/100000000)⟩)) (.split (.leaf ⟨⟨15700000000000000000,5,2184,(-1/2)⟩,(103/1024),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,15626667095943,(151899999/5000000),(303800001/10000000),(84973889/25000000)⟩) (.leaf ⟨⟨18000000000000000000,5,2238,(-1/2)⟩,(411/4096),⟨35184372088832,2238,0,0,0,(687368907708433/50000000000000)⟩,0,17270138020886,(152399999/5000000),(304800001/10000000),(68112013/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K28End31D2

namespace ClosedCusp.Dyadic237PriceJ6K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(197/800),(79399559166666666666666803467/320830293333333333333333888000),(2109065486677/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨11000000000000000000,5,2081,(-1/2)⟩,(201/2048),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,15013936714931,(151699999/5000000),(303400001/10000000),(65457/20000)⟩) (.leaf ⟨⟨16200000000000000000,5,2132,(-1/4)⟩,(423/4096),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,16592966223170,(152199999/5000000),(304400001/10000000),(338185703/100000000)⟩)) (.split (.leaf ⟨⟨18700000000000000000,5,2184,(-1/4)⟩,(423/4096),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,18155596931782,(152649999/5000000),(305300001/10000000),(339350951/100000000)⟩) (.leaf ⟨⟨21400000000000000000,5,2238,(-1/4)⟩,(211/2048),⟨35184372088832,2238,0,0,0,(687368907708433/50000000000000)⟩,0,20065037729309,(153149999/5000000),(306300001/10000000),(3400067/1000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ6K32End35D2

namespace ClosedCusp.Dyadic237PriceJ7K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(79399559166666666666666803467/320830293333333333333333888000),(149/600),(420105022817/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨13400000000000000000,5,2081,(-1/4)⟩,(207/2048),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,17443705793563,(152449999/5000000),(304900001/10000000),(40855197/12500000)⟩) (.leaf ⟨⟨15400000000000000000,5,2132,(-1/4)⟩,(413/4096),⟨17592186044416,2132,0,0,0,(341890052796999/25000000000000)⟩,0,19278276346513,(152949999/5000000),(305900001/10000000),(163747373/50000000)⟩)) (.split (.leaf ⟨⟨17700000000000000000,5,2184,(-1/4)⟩,(103/1024),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,21305790368792,(153449999/5000000),(306900001/10000000),(525037/160000)⟩) (.leaf ⟨⟨20300000000000000000,5,2238,(-1/4)⟩,(103/1024),⟨35184372088832,2238,0,0,0,(687368907708433/50000000000000)⟩,0,23312247915547,(153899999/5000000),(307800001/10000000),(329300813/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K0End3D2

namespace ClosedCusp.Dyadic237PriceJ7K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(149/600),(599/2400),(2096393441363/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨12400000000000000000,5,2081,(-1/4)⟩,(405/4096),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,19472026244891,(305999999/10000000),(306000001/10000000),(63851409/20000000)⟩) (.leaf ⟨⟨14200000000000000000,5,2132,(-1/4)⟩,(405/4096),⟨17592186044416,2132,0,0,0,(341890052796999/25000000000000)⟩,0,21519917121859,(153499999/5000000),(307000001/10000000),(9997141/3125000)⟩)) (.split (.leaf ⟨⟨16400000000000000000,5,2184,(-1/4)⟩,(405/4096),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,23546539902205,(153949999/5000000),(307900001/10000000),(160526251/50000000)⟩) (.leaf ⟨⟨18800000000000000000,5,2238,(-1/4)⟩,(101/1024),⟨35184372088832,2238,0,0,0,(687368907708433/50000000000000)⟩,0,26022951121225,(154449999/5000000),(308900001/10000000),(160852001/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K4End7D2

namespace ClosedCusp.Dyadic237PriceJ7K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(599/2400),(301/1200),(2092130983051/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨6980000000000000000,5,2081,(-3/4)⟩,(351/4096),⟨35184372088832,2070,0,0,0,(1362123645689119/100000000000000)⟩,0,22623266866618,(153749999/5000000),(307500001/10000000),(289413969/100000000)⟩) (.leaf ⟨⟨8020000000000000000,5,2132,(-3/4)⟩,(175/2048),⟨35184372088832,2132,0,0,0,(68395068838787/5000000000000)⟩,0,25002576612850,(154249999/5000000),(308500001/10000000),(72517977/25000000)⟩)) (.split (.leaf ⟨⟨9210000000000000000,5,2184,(-3/4)⟩,(175/2048),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,27632120549481,(309499999/10000000),(309500001/10000000),(290729933/100000000)⟩) (.leaf ⟨⟨10500000000000000000,5,2238,(-3/4)⟩,(349/4096),⟨35184372088832,2238,0,0,0,(687368907708433/50000000000000)⟩,0,30538216036046,(155249999/5000000),(310500001/10000000),(291388059/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K8End11D2

namespace ClosedCusp.Dyadic237PriceJ7K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(301/1200),(121/480),(2088975891179/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨6460000000000000000,5,2081,(-3/4)⟩,(173/2048),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,26548649605325,(154549999/5000000),(309100001/10000000),(284332907/100000000)⟩) (.leaf ⟨⟨8520000000000000000,5,2184,(-3/4)⟩,(345/4096),⟨35184372088832,2180,0,0,0,(342919006058817/25000000000000)⟩,0,32103943853583,(310999999/10000000),(311000001/10000000),(143048423/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K12End15D2

namespace ClosedCusp.Dyadic237PriceJ7K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(121/480),(19/75),(2079486710049/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨7680000000000000000,5,2081,(-1/2)⟩,(357/4096),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,30845130209661,(155299999/5000000),(310600001/10000000),(141984423/50000000)⟩) (.leaf ⟨⟨10100000000000000000,5,2184,(-1/2)⟩,(89/1024),⟨17592186044416,2180,0,0,0,(171415536575097/12500000000000)⟩,0,37674327113890,(156299999/5000000),(312600001/10000000),(142627511/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K16End19D2

namespace ClosedCusp.Dyadic237PriceJ7K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/75),(611/2400),(2072890797707/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨7110000000000000000,5,2081,(-1/2)⟩,(347/4096),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,36197095618195,(156099999/5000000),(312200001/10000000),(273789081/100000000)⟩) (.leaf ⟨⟨9370000000000000000,5,2184,(-1/2)⟩,(173/2048),⟨17592186044416,2180,0,0,0,(171415536575097/12500000000000)⟩,0,43771323312664,(157049999/5000000),(314100001/10000000),(137758091/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K20End23D2

namespace ClosedCusp.Dyadic237PriceJ7K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(611/2400),(307/1200),(516601860763/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨6590000000000000000,5,2081,(-1/2)⟩,(337/4096),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,42055025176529,(156849999/5000000),(313700001/10000000),(264261303/100000000)⟩) (.leaf ⟨⟨8670000000000000000,5,2184,(-1/2)⟩,(21/256),⟨17592186044416,2180,0,0,0,(171415536575097/12500000000000)⟩,0,51366123745108,(157849999/5000000),(315700001/10000000),(265529643/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K24End27D2

namespace ClosedCusp.Dyadic237PriceJ7K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(307/1200),(617/2400),(1029937966209/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨6100000000000000000,5,2081,(-1/2)⟩,(325/4096),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,48860968328892,(157599999/5000000),(315200001/10000000),(127462353/50000000)⟩) (.leaf ⟨⟨8030000000000000000,5,2184,(-1/2)⟩,(81/1024),⟨17592186044416,2180,0,0,0,(171415536575097/12500000000000)⟩,0,59678921483285,(158599999/5000000),(317200001/10000000),(32022871/12500000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K28End31D2

namespace ClosedCusp.Dyadic237PriceJ7K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(617/2400),(31/120),(1026902803081/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨5640000000000000000,5,2081,(-1/2)⟩,(79/1024),⟨17592186044416,2070,0,0,0,(21278098868123/1562500000000)⟩,0,57338877501141,(158399999/5000000),(316800001/10000000),(49071299/20000000)⟩) (.leaf ⟨⟨7430000000000000000,5,2184,(-1/2)⟩,(315/4096),⟨17592186044416,2180,0,0,0,(171415536575097/12500000000000)⟩,0,70033863129702,(159399999/5000000),(318800001/10000000),(24660439/10000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ7K32End35D2

namespace ClosedCusp.Dyadic237PriceJ8K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(248682894166666666666667094901/962490880000000000000001664000),(623/2400),(204758577863/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨5230000000000000000,5,2081,(-1/2)⟩,(153/2048),⟨8796093022208,2070,0,0,0,(1361393852338959/100000000000000)⟩,0,67287796078057,(159199999/5000000),(318400001/10000000),(58976883/25000000)⟩) (.leaf ⟨⟨6870000000000000000,5,2184,(-1/2)⟩,(305/4096),⟨17592186044416,2180,0,0,0,(171415536575097/12500000000000)⟩,0,82185499720258,(160199999/5000000),(320400001/10000000),(118571947/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ8K0End3D2

namespace ClosedCusp.Dyadic237PriceJ8K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(623/2400),(313/1200),(1021094887737/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨4840000000000000000,5,2081,(-1/2)⟩,(297/4096),⟨8796093022208,2070,0,0,0,(1361393852338959/100000000000000)⟩,0,78177265601205,(319899999/10000000),(319900001/10000000),(3550643/1562500)⟩) (.leaf ⟨⟨6360000000000000000,5,2184,(-1/2)⟩,(37/512),⟨17592186044416,2180,0,0,0,(171415536575097/12500000000000)⟩,0,95485927830731,(160949999/5000000),(321900001/10000000),(228466141/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ8K4End7D2

namespace ClosedCusp.Dyadic237PriceJ8K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(313/1200),(629/2400),(2034465240557/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨5750000000000000000,5,2081,(-1/4)⟩,(309/4096),⟨8796093022208,2070,0,0,0,(1361393852338959/100000000000000)⟩,0,90829024178344,(321399999/10000000),(321400001/10000000),(227049329/100000000)⟩) (.leaf ⟨⟨7560000000000000000,5,2184,(-1/4)⟩,(77/1024),⟨8796093022208,2180,0,0,0,(685444071801683/50000000000000)⟩,0,110938820652426,(161699999/5000000),(323400001/10000000),(114129149/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ8K8End11D2
