import S8.SumWheel293
import SmoothPrices.S8Mid187DirectWheelReady
namespace ClosedCusp.Mid187Direct1860To2302
end ClosedCusp.Mid187Direct1860To2302
namespace ClosedCusp.Mid187Direct1860To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow16Curve1Over1At187To190
def box1860 : List (ℕ×ℕ) := [(5886277,610651),(6098837,632370),(6318677,655206),(6547505,678823),(6810763,703407),(7080663,731689),(7357686,760685),(7664785,790446),(7744225,800289)]
private def sparseRefs1860 : List (ℕ×ℕ) := [(287,602),(299,604),(324,606),(338,608),(202,611),(293,613),(337,615),(271,618),(354,618)]
def step1860 := priorityStep (24075336900000000000000031/30009600000000000000000000) (722844088500000000000000931/900288000000000000000000000) 1531415082212000000 439790000000 808220658000000
theorem paid1860 : PrimeHeightJob row job step1860 := by
  have tab : p313.wheel.CapTable box1860 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1860 sparseRefs1860 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1860 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1860 : step1860∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[465]?=some step1860 from rfl)
def box1862 : List (ℕ×ℕ) := [(5529640,574766),(5731500,595624),(5960540,617367),(6194522,642038),(6435905,667241),(6706800,693242),(6982863,722421),(7262590,749831)]
private def sparseRefs1862 : List (ℕ×ℕ) := [(301,598),(322,600),(207,603),(292,605),(330,607),(246,610),(321,612),(615,624)]
def step1862 := priorityStep (722844088500000000000000931/900288000000000000000000000) (180857017500000000000000233/225072000000000000000000000) 1528539549945000000 438725000000 807567965000000
theorem paid1862 : PrimeHeightJob row job step1862 := by
  have tab : p313.wheel.CapTable box1862 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1862 sparseRefs1862 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1862 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1862 : step1862∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[466]?=some step1862 from rfl)
def box1864 : List (ℕ×ℕ) := [(5193542,540855),(5403295,560757),(5615329,583404),(5853613,606298),(6096025,632026),(6365958,658200),(6637760,687345),(6810909,703422)]
private def sparseRefs1864 : List (ℕ×ℕ) := [(312,594),(190,597),(298,599),(163,602),(295,604),(161,607),(317,609),(203,611)]
def step1864 := priorityStep (180857017500000000000000233/225072000000000000000000000) (241337350500000000000000311/300096000000000000000000000) 1525256255243000000 437663000000 806916326000000
theorem paid1864 : PrimeHeightJob row job step1864 := by
  have tab : p313.wheel.CapTable box1864 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1864 sparseRefs1864 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1864 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1864 : step1864∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[467]?=some step1864 from rfl)
def box1866 : List (ℕ×ℕ) := [(4896790,509004),(5091259,530040),(5309861,551090),(5529626,574752),(5773136,598539),(6019335,624898),(6289507,651547),(6387319,661126)]
private def sparseRefs1866 : List (ℕ×ℕ) := [(64,591),(285,593),(136,596),(301,598),(232,601),(325,603),(289,606),(265,607)]
def step1866 := priorityStep (241337350500000000000000311/300096000000000000000000000) (362298016500000000000000467/450144000000000000000000000) 1522125483181000000 436605000000 806265736000000
theorem paid1866 : PrimeHeightJob row job step1866 := by
  have tab : p313.wheel.CapTable box1866 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1866 sparseRefs1866 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1866 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1866 : step1866∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[468]?=some step1866 from rfl)
def box1868 : List (ℕ×ℕ) := [(4598649,479244),(4785295,499240),(4992797,519503),(5221925,542030),(5449920,566905),(5699802,591656),(5970941,618784),(5990074,621267)]
private def sparseRefs1868 : List (ℕ×ℕ) := [(215,587),(299,589),(239,592),(111,595),(310,597),(281,600),(250,603),(291,603)]
def step1868 := priorityStep (362298016500000000000000467/450144000000000000000000000) (145036002900000000000000187/180057600000000000000000000) 1519656068963000000 435550000000 805616196000000
theorem paid1868 : PrimeHeightJob row job step1868 := by
  have tab : p313.wheel.CapTable box1868 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1868 sparseRefs1868 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1868 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1868 : step1868∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[469]?=some step1868 from rfl)
def box1870 : List (ℕ×ℕ) := [(4318083,451031),(4511592,469965),(4705865,491026),(4919275,512170),(5151035,535397),(5402330,560621),(5617534,583684)]
private def sparseRefs1870 : List (ℕ×ℕ) := [(250,583),(112,586),(293,588),(257,591),(224,594),(182,597),(301,599)]
def step1870 := priorityStep (145036002900000000000000187/180057600000000000000000000) (10080055500000000000000013/12504000000000000000000000) 1516504217598000000 434499000000 804967701000000
theorem paid1870 : PrimeHeightJob row job step1870 := by
  have tab : p313.wheel.CapTable box1870 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1870 sparseRefs1870 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1870 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1870 : step1870∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[470]?=some step1870 from rfl)
def box1872 : List (ℕ×ℕ) := [(4060981,425016),(4247297,443660),(4448309,464015),(4668331,485976),(4903388,510013),(5153199,535693),(5268164,548192)]
private def sparseRefs1872 : List (ℕ×ℕ) := [(262,579),(237,582),(221,585),(150,588),(186,591),(233,594),(302,595)]
def step1872 := priorityStep (10080055500000000000000013/12504000000000000000000000) (726347977500000000000000937/900288000000000000000000000) 1515244743590000000 433451000000 804320249000000
theorem paid1872 : PrimeHeightJob row job step1872 := by
  have tab : p313.wheel.CapTable box1872 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1872 sparseRefs1872 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1872 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1872 : step1872∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[471]?=some step1872 from rfl)
def box1874 : List (ℕ×ℕ) := [(3818394,400406),(3998633,418641),(4192138,438403),(4398810,459618),(4621638,482277),(4859432,506708),(4940522,514955)]
private def sparseRefs1874 : List (ℕ×ℕ) := [(267,575),(263,578),(267,581),(280,584),(282,587),(297,590),(298,591)]
def step1874 := priorityStep (726347977500000000000000937/900288000000000000000000000) (363465979500000000000000469/450144000000000000000000000) 1513594238043000000 432406000000 803673838000000
theorem paid1874 : PrimeHeightJob row job step1874 := by
  have tab : p313.wheel.CapTable box1874 :=
    SumWheel293.capDivisor _ (by decide +kernel) box1874 sparseRefs1874 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p313.wheel) tab row Mid187Direct1860To2302.admiss Mid187Direct1860To2302.degree 190 rfl .leaf job step1874 rfl (by decide +kernel) (by decide +kernel)
theorem inPlan1874 : step1874∈LocalRow16Curve1Over1At187To190.steps := List.mem_of_getElem? (show LocalRow16Curve1Over1At187To190.steps[472]?=some step1874 from rfl)
end ClosedCusp.Mid187Direct1860To2302
#print axioms ClosedCusp.Mid187Direct1860To2302.paid1874
