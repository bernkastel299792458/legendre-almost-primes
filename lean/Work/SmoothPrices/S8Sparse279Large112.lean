import SmoothPrices.S8PlanSparse279
namespace K1Next.SmoothPrices.S8Row279.Large112
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelTables
def J112K1caps : List (ℕ×ℕ) := [(1704910,188861),(1780050,196990),(1860400,205673),(1946378,214957),(2038346,224891),(2136776,235517),(2208880,243321),(2241942,246890),(2274398,250381),(2343188,257807),(2354559,259037),(2415680,265605),(2491776,273822),(2571632,282448),(2655854,291500),(2744160,301046),(2837216,311056),(2935172,321604),(3038156,332708),(3097718,339122)]
abbrev jobJ112K1 := Ledger.editJob values 112 Funded279.job112
theorem J112K1 : PrimeHeightJob r jobJ112K1 (jobJ112K1.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K1caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K1
def J112K2caps : List (ℕ×ℕ) := [(1556532,172803),(1624692,180174),(1697416,188063),(1775340,196482),(1858830,205502),(1948122,215166),(2013646,222237),(2044060,225502),(2073132,228666),(2135748,235421),(2146612,236602),(2201494,242531),(2270870,249997),(2343870,257876),(2420816,266165),(2501750,274903),(2587026,284094),(2676782,293778),(2771358,303970),(2819095,309114)]
abbrev jobJ112K2 := Ledger.editJob values 112 Funded279.job112
theorem J112K2 : PrimeHeightJob r jobJ112K2 (jobJ112K2.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K2caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K2
def J112K3caps : List (ℕ×ℕ) := [(1420962,158129),(1482608,164799),(1548590,171949),(1619220,179601),(1694922,187793),(1776182,196573),(1835616,203001),(1863432,205997),(1889934,208852),(1947040,215033),(1957031,216109),(2007176,221530),(2070458,228372),(2137134,235572),(2207444,243159),(2281700,251158),(2359864,259607),(2442446,268500),(2529486,277896),(2565532,281795)]
abbrev jobJ112K3 := Ledger.editJob values 112 Funded279.job112
theorem J112K3 : PrimeHeightJob r jobJ112K3 (jobJ112K3.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K3caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K3
def J112K4caps : List (ℕ×ℕ) := [(1297248,144717),(1352946,150759),(1412720,157232),(1477058,164179),(1545920,171656),(1619736,179659),(1673346,185452),(1699130,188237),(1722632,190780),(1774568,196399),(1784192,197452),(1829462,202320),(1887336,208578),(1948322,215177),(2012760,222130),(2080702,229476),(2152406,237223),(2228342,245398),(2308472,254055),(2334776,256901)]
abbrev jobJ112K4 := Ledger.editJob values 112 Funded279.job112
theorem J112K4 : PrimeHeightJob r jobJ112K4 (jobJ112K4.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K4caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K4
def J112K5caps : List (ℕ×ℕ) := [(1184164,132456),(1234520,137913),(1288620,143778),(1346822,150078),(1409266,156857),(1476594,164129),(1525324,169437),(1548810,171971),(1570266,174277),(1617446,179412),(1626619,180380),(1667360,184802),(1720072,190505),(1775794,196528),(1834644,202895),(1896946,209618),(1962762,216737),(2032500,224257),(2106178,232225),(2124775,234240)]
abbrev jobJ112K5 := Ledger.editJob values 112 Funded279.job112
theorem J112K5 : PrimeHeightJob r jobJ112K5 (jobJ112K5.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K5caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K5
def J112K6caps : List (ℕ×ℕ) := [(1081148,121258),(1126538,126211),(1175552,131510),(1228336,137232),(1285088,143394),(1346292,150019),(1390676,154836),(1412094,157164),(1431456,159266),(1474662,163936),(1482961,164828),(1520334,168884),(1568630,174115),(1619562,179646),(1673498,185479),(1730880,191656),(1791384,198228),(1855694,205157),(1923630,212521),(1933662,213586)]
abbrev jobJ112K6 := Ledger.editJob values 112 Funded279.job112
theorem J112K6 : PrimeHeightJob r jobJ112K6 (jobJ112K6.block.steps[6]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K6caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K6
def J112K7caps : List (ℕ×ℕ) := [(987064,111026),(1028262,115518),(1072608,120340),(1120278,125529),(1171788,131109),(1227386,137137),(1267746,141517),(1287316,143644),(1304856,145553),(1344322,149814),(1351991,150650),(1386020,154345),(1430336,159132),(1477358,164221),(1527180,169620),(1580000,175340),(1636118,181404),(1695420,187847),(1758428,194656),(1759740,194797)]
abbrev jobJ112K7 := Ledger.editJob values 112 Funded279.job112
theorem J112K7 : PrimeHeightJob r jobJ112K7 (jobJ112K7.block.steps[7]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K7caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K7
def J112K8caps : List (ℕ×ℕ) := [(906398,102252),(943242,106257),(982680,110577),(1025224,115199),(1071292,120188),(1120762,125587),(1162778,130118),(1174324,131388),(1195942,133728),(1231262,137542),(1232362,137667),(1232588,137687),(1268570,141604),(1307852,145895),(1349744,150413),(1394432,155231),(1441584,160370),(1491700,165793),(1544956,171557),(1601460,177676)]
abbrev jobJ112K8 := Ledger.editJob values 112 Funded279.job112
theorem J112K8 : PrimeHeightJob r jobJ112K8 (jobJ112K8.block.steps[8]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J112K8caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J112K8
end
end K1Next.SmoothPrices.S8Row279.Large112
