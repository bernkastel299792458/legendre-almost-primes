import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2112 := priorityStep (2765593333333333333333337/3120000000000000000000000) (265691366666666666666667019/299520000000000000000000000) 1112524421188000000 212788000000 731968930000000
private def c2112g0Quotes : List (ℕ×ℕ) := [(11,928),(4,932),(15,933),(4,936),(5,938),(2,940),(0,942),(1,943),(9,944),(6,945),(3,947),(2,948),(0,950),(9,952),(1,953),(0,954)]
private def c2112g0 := absTableU 2 2938 c2112g0Quotes
private theorem c2112g0OK : p67.wheel.CapTable c2112g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2938 c2112g0Quotes (by decide +kernel)
private def c2112g1Quotes : List (ℕ×ℕ) := [(2,955),(0,956),(9,957),(3,958),(0,959),(1,960),(0,961),(1,962),(5,963),(7,964),(4,965),(1,966),(13,967),(4,969),(1,971),(0,972)]
private def c2112g1 := absTableU 2 3027 c2112g1Quotes
private theorem c2112g1OK : p67.wheel.CapTable c2112g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3027 c2112g1Quotes (by decide +kernel)
private def c2112g2Quotes : List (ℕ×ℕ) := [(1,973),(20,974),(5,978),(1,979),(2,980),(3,981),(10,982),(7,986),(2,988),(1,989),(3,990),(7,992),(8,994),(14,997),(3,999),(0,1002)]
private def c2112g2 := absTableU 2 3094 c2112g2Quotes
private theorem c2112g2OK : p67.wheel.CapTable c2112g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3094 c2112g2Quotes (by decide +kernel)
private def c2112g3Quotes : List (ℕ×ℕ) := [(27,1005),(1,1011),(5,1012),(17,1015),(7,1023),(0,1024)]
private def c2112g3 := absTableU 2 3207 c2112g3Quotes
private theorem c2112g3OK : p67.wheel.CapTable c2112g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 3207 c2112g3Quotes (by decide +kernel)
def box2112 := ((c2112g0 ++ c2112g1) ++ (c2112g2 ++ c2112g3))
theorem paid2112 : PrimeHeightJob row job step2112 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2112g0OK c2112g1OK) (PhysicalCap.append c2112g2OK c2112g3OK)) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2112 rfl (by decide +kernel) (by decide +kernel)
def step2114 := priorityStep (265691366666666666666667019/299520000000000000000000000) (132942886666666666666666843/149760000000000000000000000) 1107565319051000000 212322000000 731433543000000
private def c2114g0Quotes : List (ℕ×ℕ) := [(7,868),(0,871),(10,872),(0,873),(4,874),(14,876),(0,877),(4,878),(12,879),(8,883),(4,884),(6,886),(1,888),(2,889),(5,890),(0,891)]
private def c2114g0 := absTableU 2 2725 c2114g0Quotes
private theorem c2114g0OK : p67.wheel.CapTable c2114g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2725 c2114g0Quotes (by decide +kernel)
private def c2114g1Quotes : List (ℕ×ℕ) := [(1,892),(2,893),(5,894),(2,895),(3,896),(1,897),(1,898),(1,899),(9,900),(7,902),(1,905),(0,906),(2,907),(8,908),(2,911),(0,912)]
private def c2114g1 := absTableU 2 2821 c2114g1Quotes
private theorem c2114g1OK : p67.wheel.CapTable c2114g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2821 c2114g1Quotes (by decide +kernel)
private def c2114g2Quotes : List (ℕ×ℕ) := [(0,913),(0,914),(7,915),(5,916),(1,918),(2,919),(1,920),(12,921),(3,923),(5,924),(2,925),(2,926),(3,927),(1,928),(0,929),(0,930)]
private def c2114g2 := absTableU 2 2882 c2114g2Quotes
private theorem c2114g2OK : p67.wheel.CapTable c2114g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2882 c2114g2Quotes (by decide +kernel)
private def c2114g3Quotes : List (ℕ×ℕ) := [(12,931),(13,934),(0,935),(2,936),(1,937),(6,938),(14,941),(4,945),(1,946),(3,947),(15,948),(4,954),(0,956),(6,957),(0,958)]
private def c2114g3 := absTableU 2 2943 c2114g3Quotes
private theorem c2114g3OK : p67.wheel.CapTable c2114g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2943 c2114g3Quotes (by decide +kernel)
def box2114 := ((c2114g0 ++ c2114g1) ++ (c2114g2 ++ c2114g3))
theorem paid2114 : PrimeHeightJob row job step2114 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2114g0OK c2114g1OK) (PhysicalCap.append c2114g2OK c2114g3OK)) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2114 rfl (by decide +kernel) (by decide +kernel)
def step2116 := priorityStep (132942886666666666666666843/149760000000000000000000000) (88693393333333333333333451/99840000000000000000000000) 1105300092519000000 211856000000 730898939000000
private def c2116g0Quotes : List (ℕ×ℕ) := [(14,814),(10,817),(0,821),(4,822),(0,824),(8,825),(9,826),(1,827),(4,829),(0,831),(1,832),(9,833),(2,834),(2,835),(4,836),(0,838)]
private def c2116g0 := absTableU 2 2536 c2116g0Quotes
private theorem c2116g0OK : p67.wheel.CapTable c2116g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2536 c2116g0Quotes (by decide +kernel)
private def c2116g1Quotes : List (ℕ×ℕ) := [(3,839),(1,840),(3,841),(4,842),(0,843),(1,844),(0,845),(1,846),(1,847),(1,848),(4,849),(0,850),(5,851),(1,852),(7,853),(0,854)]
private def c2116g1 := absTableU 2 2625 c2116g1Quotes
private theorem c2116g1OK : p67.wheel.CapTable c2116g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2625 c2116g1Quotes (by decide +kernel)
private def c2116g2Quotes : List (ℕ×ℕ) := [(1,855),(5,856),(0,857),(1,858),(2,859),(8,860),(0,861),(2,862),(8,863),(2,864),(5,865),(7,866),(5,869),(0,871),(10,872),(0,873)]
private def c2116g2 := absTableU 2 2674 c2116g2Quotes
private theorem c2116g2OK : p67.wheel.CapTable c2116g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2674 c2116g2Quotes (by decide +kernel)
private def c2116g3Quotes : List (ℕ×ℕ) := [(0,877),(4,878),(5,879),(27,881),(10,888),(6,891),(0,894)]
private def c2116g3 := absTableU 2 2766 c2116g3Quotes
private theorem c2116g3OK : p67.wheel.CapTable c2116g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2766 c2116g3Quotes (by decide +kernel)
def box2116 := ((c2116g0 ++ c2116g1) ++ (c2116g2 ++ c2116g3))
theorem paid2116 : PrimeHeightJob row job step2116 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2116g0OK c2116g1OK) (PhysicalCap.append c2116g2OK c2116g3OK)) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2116 rfl (by decide +kernel) (by decide +kernel)
def step2118 := priorityStep (88693393333333333333333451/99840000000000000000000000) (13313729333333333333333351/14976000000000000000000000) 1102354121219000000 211392000000 730365116000000
private def c2118g0Quotes : List (ℕ×ℕ) := [(5,763),(12,766),(3,769),(6,772),(2,774),(10,775),(4,778),(4,779),(1,781),(9,782),(5,783),(5,784),(0,785),(3,786),(1,789),(0,790)]
private def c2118g0 := absTableU 2 2367 c2118g0Quotes
private theorem c2118g0OK : p67.wheel.CapTable c2118g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2367 c2118g0Quotes (by decide +kernel)
private def c2118g1Quotes : List (ℕ×ℕ) := [(7,791),(3,792),(6,793),(1,794),(2,795),(6,796),(2,798),(3,800),(2,802),(4,803),(1,804),(3,805),(6,807),(2,808),(3,809),(0,810)]
private def c2118g1 := absTableU 2 2454 c2118g1Quotes
private theorem c2118g1OK : p67.wheel.CapTable c2118g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2454 c2118g1Quotes (by decide +kernel)
private def c2118g2Quotes : List (ℕ×ℕ) := [(4,812),(2,813),(5,814),(11,815),(1,818),(5,819),(0,821),(5,822),(18,825),(1,827),(1,829),(0,830),(18,831),(6,836),(4,838),(0,839)]
private def c2118g2 := absTableU 2 2528 c2118g2Quotes
private theorem c2118g2OK : p67.wheel.CapTable c2118g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2528 c2118g2Quotes (by decide +kernel)
def box2118 := (c2118g0 ++ (c2118g1 ++ c2118g2))
theorem paid2118 : PrimeHeightJob row job step2118 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2118g0OK (PhysicalCap.append c2118g1OK c2118g2OK)) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2118 rfl (by decide +kernel) (by decide +kernel)
def step2120 := priorityStep (13313729333333333333333351/14976000000000000000000000) (266468993333333333333333687/299520000000000000000000000) 1096037325218000000 210930000000 729832072000000
private def c2120g0Quotes : List (ℕ×ℕ) := [(6,713),(2,714),(4,716),(1,717),(2,719),(2,720),(4,721),(2,722),(2,724),(6,725),(1,726),(5,727),(0,728),(1,729),(1,730),(0,731)]
private def c2120g0 := absTableU 2 2198 c2120g0Quotes
private theorem c2120g0OK : p67.wheel.CapTable c2120g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2198 c2120g0Quotes (by decide +kernel)
private def c2120g1Quotes : List (ℕ×ℕ) := [(1,732),(11,733),(2,734),(2,735),(10,736),(4,738),(12,739),(6,742),(0,743),(2,744),(1,746),(4,747),(1,750),(10,752),(0,754),(0,755)]
private def c2120g1 := absTableU 2 2254 c2120g1Quotes
private theorem c2120g1OK : p67.wheel.CapTable c2120g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2254 c2120g1Quotes (by decide +kernel)
private def c2120g2Quotes : List (ℕ×ℕ) := [(11,756),(0,758),(1,759),(1,760),(3,761),(2,762),(0,763),(4,764),(3,766),(5,767),(2,768),(1,769),(1,771),(4,772),(5,773),(0,776)]
private def c2120g2 := absTableU 2 2343 c2120g2Quotes
private theorem c2120g2OK : p67.wheel.CapTable c2120g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2343 c2120g2Quotes (by decide +kernel)
private def c2120g3Quotes : List (ℕ×ℕ) := [(6,777),(5,778),(4,779),(0,781),(16,782),(0,784)]
private def c2120g3 := absTableU 2 2403 c2120g3Quotes
private theorem c2120g3OK : p67.wheel.CapTable c2120g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2403 c2120g3Quotes (by decide +kernel)
def box2120 := ((c2120g0 ++ c2120g1) ++ (c2120g2 ++ c2120g3))
theorem paid2120 : PrimeHeightJob row job step2120 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2120g0OK c2120g1OK) (PhysicalCap.append c2120g2OK c2120g3OK)) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2120 rfl (by decide +kernel) (by decide +kernel)
def step2122 := priorityStep (266468993333333333333333687/299520000000000000000000000) (14814633333333333333333353/16640000000000000000000000) 1088991102763000000 210468000000 729299806000000
private def c2122g0Quotes : List (ℕ×ℕ) := [(1,666),(3,667),(1,668),(8,669),(0,670),(2,671),(4,672),(3,673),(7,674),(4,675),(1,676),(1,677),(2,678),(0,679),(1,680),(0,681)]
private def c2122g0 := absTableU 2 2035 c2122g0Quotes
private theorem c2122g0OK : p67.wheel.CapTable c2122g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2035 c2122g0Quotes (by decide +kernel)
private def c2122g1Quotes : List (ℕ×ℕ) := [(0,682),(1,683),(0,684),(7,685),(3,686),(2,687),(1,688),(1,689),(6,690),(7,691),(1,692),(7,693),(0,694),(1,695),(11,696),(0,699)]
private def c2122g1 := absTableU 2 2100 c2122g1Quotes
private theorem c2122g1OK : p67.wheel.CapTable c2122g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2100 c2122g1Quotes (by decide +kernel)
private def c2122g2Quotes : List (ℕ×ℕ) := [(3,700),(0,702),(1,703),(0,704),(4,705),(1,706),(2,707),(3,708),(2,709),(0,710),(1,711),(4,712),(6,713),(0,714),(6,715),(0,717)]
private def c2122g2 := absTableU 2 2165 c2122g2Quotes
private theorem c2122g2OK : p67.wheel.CapTable c2122g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2165 c2122g2Quotes (by decide +kernel)
private def c2122g3Quotes : List (ℕ×ℕ) := [(2,719),(2,720),(4,721),(2,722),(2,724),(6,725),(0,726),(6,727),(0,728),(5,729),(12,732),(0,734)]
private def c2122g3 := absTableU 2 2215 c2122g3Quotes
private theorem c2122g3OK : p67.wheel.CapTable c2122g3 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2215 c2122g3Quotes (by decide +kernel)
def box2122 := ((c2122g0 ++ c2122g1) ++ (c2122g2 ++ c2122g3))
theorem paid2122 : PrimeHeightJob row job step2122 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append (PhysicalCap.append c2122g0OK c2122g1OK) (PhysicalCap.append c2122g2OK c2122g3OK)) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2122 rfl (by decide +kernel) (by decide +kernel)
def step2124 := priorityStep (14814633333333333333333353/16640000000000000000000000) (266857806666666666666667021/299520000000000000000000000) 1081133651898000000 210008000000 728768315000000
private def c2124g0Quotes : List (ℕ×ℕ) := [(3,621),(3,623),(12,624),(12,626),(6,629),(0,630),(2,631),(7,632),(6,635),(1,636),(1,637),(1,639),(5,640),(3,642),(2,643),(0,644)]
private def c2124g0 := absTableU 2 1894 c2124g0Quotes
private theorem c2124g0OK : p67.wheel.CapTable c2124g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1894 c2124g0Quotes (by decide +kernel)
private def c2124g1Quotes : List (ℕ×ℕ) := [(1,646),(2,647),(9,648),(0,650),(1,651),(3,653),(1,654),(2,655),(1,656),(2,657),(4,658),(1,659),(4,660),(0,661),(3,662),(0,664)]
private def c2124g1 := absTableU 2 1981 c2124g1Quotes
private theorem c2124g1OK : p67.wheel.CapTable c2124g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1981 c2124g1Quotes (by decide +kernel)
private def c2124g2Quotes : List (ℕ×ℕ) := [(1,665),(1,666),(3,667),(1,668),(8,669),(0,670),(0,671),(6,672),(11,673),(4,675),(9,676),(8,681),(5,682),(3,684),(0,686)]
private def c2124g2 := absTableU 2 2033 c2124g2Quotes
private theorem c2124g2OK : p67.wheel.CapTable c2124g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 2033 c2124g2Quotes (by decide +kernel)
def box2124 := (c2124g0 ++ (c2124g1 ++ c2124g2))
theorem paid2124 : PrimeHeightJob row job step2124 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2124g0OK (PhysicalCap.append c2124g1OK c2124g2OK)) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2124 rfl (by decide +kernel) (by decide +kernel)
def step2126 := priorityStep (266857806666666666666667021/299520000000000000000000000) (33381526666666666666666711/37440000000000000000000000) 1078359437308000000 209550000000 728237599000000
private def c2126g0Quotes : List (ℕ×ℕ) := [(7,582),(7,585),(6,587),(1,589),(0,590),(11,591),(1,592),(11,593),(0,596),(7,597),(3,600),(1,601),(2,602),(3,603),(2,605),(0,606)]
private def c2126g0 := absTableU 2 1763 c2126g0Quotes
private theorem c2126g0OK : p67.wheel.CapTable c2126g0 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1763 c2126g0Quotes (by decide +kernel)
private def c2126g1Quotes : List (ℕ×ℕ) := [(6,607),(4,608),(1,610),(7,611),(9,612),(0,615),(6,616),(10,617),(1,621),(1,622),(18,623),(2,627),(6,628),(17,629),(1,634),(0,635)]
private def c2126g1 := absTableU 2 1843 c2126g1Quotes
private theorem c2126g1OK : p67.wheel.CapTable c2126g1 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1843 c2126g1Quotes (by decide +kernel)
private def c2126g2Quotes : List (ℕ×ℕ) := [(4,636),(0,639)]
private def c2126g2 := absTableU 2 1953 c2126g2Quotes
private theorem c2126g2OK : p67.wheel.CapTable c2126g2 :=
  QuotientTable.SharedBounds.priceTable p67 2 QuotientTable.SharedP67U2.sound 1953 c2126g2Quotes (by decide +kernel)
def box2126 := (c2126g0 ++ (c2126g1 ++ c2126g2))
theorem paid2126 : PrimeHeightJob row job step2126 :=
  RowWheel.cap_paid (domain:=p67.wheel) (PhysicalCap.append c2126g0OK (PhysicalCap.append c2126g1OK c2126g2OK)) row admiss degree 217 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job step2126 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2126
end ClosedCusp.SmallWheel216
