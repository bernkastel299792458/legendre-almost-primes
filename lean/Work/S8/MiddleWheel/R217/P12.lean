import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2112 := priorityStep (2765593333333333333333337/3120000000000000000000000) (265691366666666666666667019/299520000000000000000000000) 1111633961422000000 209860000000 731968930000000
private def c2112g0Quotes : List (ℕ×ℕ) := [(2,960),(1,962),(5,963),(7,964),(4,965),(5,966),(9,968),(3,969),(0,970),(1,971),(2,972),(3,974),(4,975),(7,976),(3,977),(0,978)]
private def c2112g0 := absTableU 2 3046 c2112g0Quotes
private theorem c2112g0OK : p67.wheel.CapTable c2112g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3046 c2112g0Quotes (by decide +kernel)
private def c2112g1Quotes : List (ℕ×ℕ) := [(1,979),(2,980),(3,981),(3,982),(1,983),(2,984),(8,985),(0,987),(2,988),(1,989),(3,990),(4,992),(2,993),(2,994),(3,995),(0,996)]
private def c2112g1 := absTableU 2 3123 c2112g1Quotes
private theorem c2112g1OK : p67.wheel.CapTable c2112g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3123 c2112g1Quotes (by decide +kernel)
private def c2112g2Quotes : List (ℕ×ℕ) := [(10,997),(3,998),(2,999),(0,1001),(4,1002),(3,1003),(1,1004),(0,1005),(7,1006),(5,1007),(5,1008),(4,1009),(1,1010),(5,1011),(1,1014),(0,1015)]
private def c2112g2 := absTableU 2 3177 c2112g2Quotes
private theorem c2112g2OK : p67.wheel.CapTable c2112g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3177 c2112g2Quotes (by decide +kernel)
private def c2112g3Quotes : List (ℕ×ℕ) := [(6,1016),(0,1018),(1,1020),(0,1021),(1,1022),(8,1023),(0,1024),(2,1025),(3,1026),(1,1027),(1,1028),(2,1029),(3,1030),(1,1031),(3,1032),(0,1033)]
private def c2112g3 := absTableU 2 3248 c2112g3Quotes
private theorem c2112g3OK : p67.wheel.CapTable c2112g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3248 c2112g3Quotes (by decide +kernel)
private def c2112g4Quotes : List (ℕ×ℕ) := [(0,1034),(5,1035),(1,1036),(5,1038),(3,1039),(2,1040),(1,1041),(0,1042),(2,1043),(3,1044),(6,1046),(3,1047),(1,1048),(11,1049),(7,1050),(0,1053)]
private def c2112g4 := absTableU 2 3303 c2112g4Quotes
private theorem c2112g4OK : p67.wheel.CapTable c2112g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3303 c2112g4Quotes (by decide +kernel)
private def c2112g5Quotes : List (ℕ×ℕ) := [(11,1058),(0,1060),(7,1061),(0,1064)]
private def c2112g5 := absTableU 2 3378 c2112g5Quotes
private theorem c2112g5OK : p67.wheel.CapTable c2112g5 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3378 c2112g5Quotes (by decide +kernel)
def box2112 := ((c2112g0 ++ (c2112g1 ++ c2112g2)) ++ (c2112g3 ++ (c2112g4 ++ c2112g5)))
theorem paid2112 : PrimeHeightJob row job step2112 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2112g0OK (PhysicalCap.append c2112g1OK c2112g2OK)) (PhysicalCap.append c2112g3OK (PhysicalCap.append c2112g4OK c2112g5OK))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2112 rfl (by decide +kernel) (by decide +kernel)
def step2114 := priorityStep (265691366666666666666667019/299520000000000000000000000) (132942886666666666666666843/149760000000000000000000000) 1109515943550000000 209400000000 731433543000000
private def c2114g0Quotes : List (ℕ×ℕ) := [(2,900),(9,901),(4,903),(2,905),(2,907),(7,908),(0,910),(2,911),(0,912),(1,913),(7,915),(2,916),(2,917),(1,918),(2,919),(0,920)]
private def c2114g0 := absTableU 2 2845 c2114g0Quotes
private theorem c2114g0OK : p67.wheel.CapTable c2114g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2845 c2114g0Quotes (by decide +kernel)
private def c2114g1Quotes : List (ℕ×ℕ) := [(9,921),(2,922),(3,923),(5,924),(5,925),(3,927),(1,928),(0,929),(1,930),(6,931),(4,932),(0,933),(13,934),(0,935),(2,936),(0,937)]
private def c2114g1 := absTableU 2 2905 c2114g1Quotes
private theorem c2114g1OK : p67.wheel.CapTable c2114g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2905 c2114g1Quotes (by decide +kernel)
private def c2114g2Quotes : List (ℕ×ℕ) := [(2,938),(2,939),(0,940),(4,941),(9,944),(4,945),(1,946),(3,947),(0,948),(1,949),(0,950),(9,952),(1,953),(1,954),(2,955),(0,956)]
private def c2114g2 := absTableU 2 2976 c2114g2Quotes
private theorem c2114g2OK : p67.wheel.CapTable c2114g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2976 c2114g2Quotes (by decide +kernel)
private def c2114g3Quotes : List (ℕ×ℕ) := [(9,957),(3,958),(0,959),(1,960),(0,961),(1,962),(5,963),(7,964),(4,965),(5,966),(9,968),(3,969),(2,970),(2,972),(8,974),(0,976)]
private def c2114g3 := absTableU 2 3031 c2114g3Quotes
private theorem c2114g3OK : p67.wheel.CapTable c2114g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3031 c2114g3Quotes (by decide +kernel)
private def c2114g4Quotes : List (ℕ×ℕ) := [(11,977),(2,980),(3,981),(2,982),(7,983),(6,986),(7,987),(0,992)]
private def c2114g4 := absTableU 2 3113 c2114g4Quotes
private theorem c2114g4OK : p67.wheel.CapTable c2114g4 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3113 c2114g4Quotes (by decide +kernel)
def box2114 := ((c2114g0 ++ c2114g1) ++ (c2114g2 ++ (c2114g3 ++ c2114g4)))
theorem paid2114 : PrimeHeightJob row job step2114 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2114g0OK c2114g1OK) (PhysicalCap.append c2114g2OK (PhysicalCap.append c2114g3OK c2114g4OK))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2114 rfl (by decide +kernel) (by decide +kernel)
def step2116 := priorityStep (132942886666666666666666843/149760000000000000000000000) (88693393333333333333333451/99840000000000000000000000) 1107605908737000000 208941000000 730898939000000
private def c2116g0Quotes : List (ℕ×ℕ) := [(5,843),(8,847),(6,850),(1,852),(7,853),(3,854),(6,856),(1,858),(2,859),(8,860),(3,861),(8,863),(2,864),(9,865),(1,867),(0,868)]
private def c2116g0 := absTableU 2 2640 c2116g0Quotes
private theorem c2116g0OK : p67.wheel.CapTable c2116g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2640 c2116g0Quotes (by decide +kernel)
private def c2116g1Quotes : List (ℕ×ℕ) := [(2,870),(10,872),(2,873),(2,875),(21,876),(11,880),(20,883),(1,888),(17,889),(5,894),(8,895),(3,898),(20,900),(2,907),(7,908),(0,910)]
private def c2116g1 := absTableU 2 2731 c2116g1Quotes
private theorem c2116g1OK : p67.wheel.CapTable c2116g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2731 c2116g1Quotes (by decide +kernel)
private def c2116g2Quotes : List (ℕ×ℕ) := [(19,911),(0,918),(15,919),(18,922),(0,927)]
private def c2116g2 := absTableU 2 2878 c2116g2Quotes
private theorem c2116g2OK : p67.wheel.CapTable c2116g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2878 c2116g2Quotes (by decide +kernel)
def box2116 := (c2116g0 ++ (c2116g1 ++ c2116g2))
theorem paid2116 : PrimeHeightJob row job step2116 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2116g0OK (PhysicalCap.append c2116g1OK c2116g2OK)) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2116 rfl (by decide +kernel) (by decide +kernel)
def step2118 := priorityStep (88693393333333333333333451/99840000000000000000000000) (13313729333333333333333351/14976000000000000000000000) 1102162581067000000 208483000000 730365116000000
private def c2118g0Quotes : List (ℕ×ℕ) := [(3,787),(9,790),(3,792),(8,793),(2,795),(9,796),(1,800),(4,801),(4,803),(1,804),(2,805),(0,806),(6,807),(2,808),(3,809),(0,810)]
private def c2118g0 := absTableU 2 2448 c2118g0Quotes
private theorem c2118g0OK : p67.wheel.CapTable c2118g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2448 c2118g0Quotes (by decide +kernel)
private def c2118g1Quotes : List (ℕ×ℕ) := [(2,811),(4,812),(8,813),(5,815),(2,816),(2,817),(1,818),(6,819),(4,822),(0,824),(18,825),(0,827),(2,828),(5,830),(9,833),(0,834)]
private def c2118g1 := absTableU 2 2525 c2118g1Quotes
private theorem c2118g1OK : p67.wheel.CapTable c2118g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2525 c2118g1Quotes (by decide +kernel)
private def c2118g2Quotes : List (ℕ×ℕ) := [(2,835),(2,836),(13,837),(3,841),(4,842),(2,843),(4,845),(13,848),(1,852),(7,853),(10,854),(13,858),(12,861),(15,864),(0,869)]
private def c2118g2 := absTableU 2 2611 c2118g2Quotes
private theorem c2118g2OK : p67.wheel.CapTable c2118g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2611 c2118g2Quotes (by decide +kernel)
def box2118 := (c2118g0 ++ (c2118g1 ++ c2118g2))
theorem paid2118 : PrimeHeightJob row job step2118 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2118g0OK (PhysicalCap.append c2118g1OK c2118g2OK)) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2118 rfl (by decide +kernel) (by decide +kernel)
def step2120 := priorityStep (13313729333333333333333351/14976000000000000000000000) (266468993333333333333333687/299520000000000000000000000) 1097422672861000000 208027000000 729832072000000
private def c2120g0Quotes : List (ℕ×ℕ) := [(19,737),(6,742),(9,743),(0,749),(4,750),(7,753),(0,754),(16,755),(2,757),(0,758),(7,759),(2,762),(2,763),(2,765),(9,766),(0,768)]
private def c2120g0 := absTableU 2 2283 c2120g0Quotes
private theorem c2120g0OK : p67.wheel.CapTable c2120g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2283 c2120g0Quotes (by decide +kernel)
private def c2120g1Quotes : List (ℕ×ℕ) := [(3,769),(4,772),(4,773),(0,775),(1,776),(7,777),(4,778),(2,779),(1,780),(17,781),(5,784),(2,785),(3,787),(13,790),(6,793),(0,794)]
private def c2120g1 := absTableU 2 2386 c2120g1Quotes
private theorem c2120g1OK : p67.wheel.CapTable c2120g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2386 c2120g1Quotes (by decide +kernel)
private def c2120g2Quotes : List (ℕ×ℕ) := [(2,795),(9,796),(3,800),(13,802),(6,807),(19,808),(0,813)]
private def c2120g2 := absTableU 2 2475 c2120g2Quotes
private theorem c2120g2OK : p67.wheel.CapTable c2120g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2475 c2120g2Quotes (by decide +kernel)
def box2120 := (c2120g0 ++ (c2120g1 ++ c2120g2))
theorem paid2120 : PrimeHeightJob row job step2120 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2120g0OK (PhysicalCap.append c2120g1OK c2120g2OK)) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2120 rfl (by decide +kernel) (by decide +kernel)
def step2122 := priorityStep (266468993333333333333333687/299520000000000000000000000) (14814633333333333333333353/16640000000000000000000000) 1091525324944000000 207572000000 729299806000000
private def c2122g0Quotes : List (ℕ×ℕ) := [(18,689),(7,693),(16,694),(12,700),(1,706),(2,707),(6,708),(2,710),(11,712),(2,714),(4,716),(1,717),(5,719),(4,721),(2,722),(0,724)]
private def c2122g0 := absTableU 2 2121 c2122g0Quotes
private theorem c2122g0OK : p67.wheel.CapTable c2122g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2121 c2122g0Quotes (by decide +kernel)
private def c2122g1Quotes : List (ℕ×ℕ) := [(6,725),(8,726),(1,729),(3,730),(1,732),(11,733),(2,734),(11,735),(6,737),(1,739),(21,741),(1,746),(3,747),(13,749),(0,754),(0,755)]
private def c2122g1 := absTableU 2 2232 c2122g1Quotes
private theorem c2122g1OK : p67.wheel.CapTable c2122g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2232 c2122g1Quotes (by decide +kernel)
private def c2122g2Quotes : List (ℕ×ℕ) := [(0,758)]
private def c2122g2 := absTableU 2 2353 c2122g2Quotes
private theorem c2122g2OK : p67.wheel.CapTable c2122g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2353 c2122g2Quotes (by decide +kernel)
def box2122 := (c2122g0 ++ (c2122g1 ++ c2122g2))
theorem paid2122 : PrimeHeightJob row job step2122 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2122g0OK (PhysicalCap.append c2122g1OK c2122g2OK)) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2122 rfl (by decide +kernel) (by decide +kernel)
def step2124 := priorityStep (14814633333333333333333353/16640000000000000000000000) (266857806666666666666667021/299520000000000000000000000) 1086053861176000000 207118000000 728768315000000
private def c2124g0Quotes : List (ℕ×ℕ) := [(21,644),(3,649),(5,653),(2,655),(9,656),(1,659),(4,660),(0,661),(2,662),(0,663),(2,664),(1,665),(1,666),(3,667),(1,668),(0,669)]
private def c2124g0 := absTableU 2 1973 c2124g0Quotes
private theorem c2124g0OK : p67.wheel.CapTable c2124g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1973 c2124g0Quotes (by decide +kernel)
private def c2124g1Quotes : List (ℕ×ℕ) := [(0,670),(7,671),(3,673),(7,674),(4,675),(3,676),(5,678),(11,681),(2,682),(17,684),(8,689),(18,691),(1,695),(9,696),(10,699),(0,704)]
private def c2124g1 := absTableU 2 2052 c2124g1Quotes
private theorem c2124g1OK : p67.wheel.CapTable c2124g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2052 c2124g1Quotes (by decide +kernel)
private def c2124g2Quotes : List (ℕ×ℕ) := [(9,706),(0,709)]
private def c2124g2 := absTableU 2 2176 c2124g2Quotes
private theorem c2124g2OK : p67.wheel.CapTable c2124g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2176 c2124g2Quotes (by decide +kernel)
def box2124 := (c2124g0 ++ (c2124g1 ++ c2124g2))
theorem paid2124 : PrimeHeightJob row job step2124 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2124g0OK (PhysicalCap.append c2124g1OK c2124g2OK)) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2124 rfl (by decide +kernel) (by decide +kernel)
def step2126 := priorityStep (266857806666666666666667021/299520000000000000000000000) (33381526666666666666666711/37440000000000000000000000) 1078597683545000000 206666000000 728237599000000
private def c2126g0Quotes : List (ℕ×ℕ) := [(5,601),(5,604),(2,606),(6,607),(4,608),(1,610),(7,611),(2,612),(6,613),(7,615),(6,617),(0,618),(1,619),(2,620),(1,622),(0,623)]
private def c2126g0 := absTableU 2 1828 c2126g0Quotes
private theorem c2126g0OK : p67.wheel.CapTable c2126g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1828 c2126g0Quotes (by decide +kernel)
private def c2126g1Quotes : List (ℕ×ℕ) := [(3,624),(8,625),(1,626),(2,627),(15,628),(4,631),(14,633),(3,637),(1,640),(10,641),(7,644),(1,646),(1,647),(9,648),(3,649),(0,653)]
private def c2126g1 := absTableU 2 1902 c2126g1Quotes
private theorem c2126g1OK : p67.wheel.CapTable c2126g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1902 c2126g1Quotes (by decide +kernel)
private def c2126g2Quotes : List (ℕ×ℕ) := [(6,654),(6,657),(8,659),(4,662),(0,665)]
private def c2126g2 := absTableU 2 2003 c2126g2Quotes
private theorem c2126g2OK : p67.wheel.CapTable c2126g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2003 c2126g2Quotes (by decide +kernel)
def box2126 := (c2126g0 ++ (c2126g1 ++ c2126g2))
theorem paid2126 : PrimeHeightJob row job step2126 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2126g0OK (PhysicalCap.append c2126g1OK c2126g2OK)) row admiss degree 218 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2126 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2126
end ClosedCusp.SmallWheel217
