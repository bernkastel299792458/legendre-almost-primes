import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
import Wheel.Shelves.U8To293
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step1984 := priorityStep (7907966666666666666666677/9360000000000000000000000) (84416446666666666666666777/99840000000000000000000000) 1355547933265000000 242362000000 767944047000000
private def c1984g0 := [(662864,75916),(665472,76309),(670640,76575),(674448,77206),(677392,77645),(682944,77990),(686976,78618),(693488,79100),(698160,79823),(704864,80350),(710240,81150),(717552,81765),(726208,82529),(732784,83539),(740864,84240),(751216,85278)]
private theorem c1984g0OK : p281.wheel.CapTable c1984g0 :=
  recover c1984g0 [(662864,74953),(665472,75343),(670640,75601),(674448,76228),(677392,76664),(682944,76998),(686976,77621),(693488,78093),(698160,78809),(704864,79326),(710240,80118),(717552,80723),(726208,81475),(732784,82475),(740864,83163),(751216,84188)] [(131,466),(169,466),(467,624),(149,467),(182,467),(106,468),(169,468),(99,469),(174,469),(112,470),(184,470),(134,471),(472,624),(179,472),(132,473),(111,474)] (by decide +kernel) (by decide +kernel)
private def c1984g1 := [(754064,85732)]
private theorem c1984g1OK : p281.wheel.CapTable c1984g1 :=
  recover c1984g1 [(754064,84638)] [(157,474)] (by decide +kernel) (by decide +kernel)
def box1984 := (c1984g0 ++ c1984g1)
theorem paid1984 : PrimeHeightJob row job step1984 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append c1984g0OK c1984g1OK) row admiss degree 218 rfl .leaf job step1984 rfl (by decide +kernel) (by decide +kernel)
def step1986 := priorityStep (84416446666666666666666777/99840000000000000000000000) (126721873333333333333333499/149760000000000000000000000) 1353566933936000000 241804000000 767354762000000
private def c1986g0 := [(614832,70849),(619760,71130),(623248,71692),(626016,72108),(630960,72390),(634704,72980),(640512,73415),(644656,74072),(651040,74555),(655904,75310),(662432,75842),(670640,76575),(676880,77565),(684896,78308),(693152,79044),(700576,80046)]
private theorem c1986g0OK : p281.wheel.CapTable c1986g0 :=
  recover c1986g0 [(614832,69956),(619760,70230),(623248,70785),(626016,71197),(630960,71474),(634704,72059),(640512,72484),(644656,73135),(651040,73610),(655904,74359),(662432,74880),(670640,75601),(676880,76584),(684896,77314),(693152,78039),(700576,79029)] [(161,461),(462,624),(141,462),(176,462),(103,463),(165,463),(87,464),(166,464),(109,465),(179,465),(121,466),(467,624),(178,467),(141,468),(82,469),(470,624)] (by decide +kernel) (by decide +kernel)
def box1986 := c1986g0
theorem paid1986 : PrimeHeightJob row job step1986 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1986g0OK row admiss degree 218 rfl .leaf job step1986 rfl (by decide +kernel) (by decide +kernel)
def step1988 := priorityStep (126721873333333333333333499/149760000000000000000000000) (50727630666666666666666733/59904000000000000000000000) 1352011790026000000 241248000000 766766380000000
private def c1988g0 := [(573296,66214),(576016,66646),(581312,66966),(585200,67604),(591296,68058),(595616,68749),(601824,69264),(606384,69975),(612656,70518),(620304,71200),(626128,72116),(633632,72815),(642144,73690),(650880,74529)]
private theorem c1988g0OK : p281.wheel.CapTable c1988g0 :=
  recover c1988g0 [(573296,65381),(576016,65809),(581312,66121),(585200,66753),(591296,67199),(595616,67884),(601824,68389),(606384,69093),(612656,69627),(620304,70298),(626128,71205),(633632,71894),(642144,72757),(650880,73584)] [(107,457),(153,457),(8,458),(151,458),(41,459),(160,459),(96,460),(172,460),(126,461),(48,462),(177,462),(151,463),(127,464),(103,465)] (by decide +kernel) (by decide +kernel)
def box1988 := c1988g0
theorem paid1988 : PrimeHeightJob row job step1988 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1988g0OK row admiss degree 218 rfl .leaf job step1988 rfl (by decide +kernel) (by decide +kernel)
def step1990 := priorityStep (50727630666666666666666733/59904000000000000000000000) (21152713333333333333333361/24960000000000000000000000) 1350196778463000000 240694000000 766178899000000
private def c1990g0 := [(531904,61871),(536400,62154),(539760,62693),(544960,63083),(548528,63662),(554160,64109),(558304,64764),(564304,65240),(568832,65946),(574496,66409),(582160,67119),(590560,67997),(597056,68970),(604704,69728)]
private theorem c1990g0OK : p281.wheel.CapTable c1990g0 :=
  recover c1990g0 [(531904,61097),(536400,61373),(539760,61907),(544960,62291),(548528,62863),(554160,63303),(558304,63951),(564304,64419),(568832,65118),(574496,65574),(582160,66272),(590560,67139),(597056,68102),(604704,68848)] [(158,452),(63,453),(151,453),(66,454),(155,454),(99,455),(169,455),(110,456),(176,456),(126,457),(85,458),(459,624),(176,459),(152,460)] (by decide +kernel) (by decide +kernel)
def box1990 := c1990g0
theorem paid1990 : PrimeHeightJob row job step1990 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1990g0OK row admiss degree 218 rfl .leaf job step1990 rfl (by decide +kernel) (by decide +kernel)
def step1992 := priorityStep (21152713333333333333333361/24960000000000000000000000) (254026966666666666666666999/299520000000000000000000000) 1347899523747000000 240141000000 765592319000000
private def c1992g0 := [(495776,57749),(498416,58175),(502992,58498),(506480,59064),(511440,59431),(515312,60053),(520512,60514),(524544,61110),(530128,61593),(536656,62200),(544496,63002),(552672,63893),(557680,64668),(561808,64979)]
private theorem c1992g0OK : p281.wheel.CapTable c1992g0 :=
  recover c1992g0 [(495776,57027),(498416,57449),(502992,57765),(506480,58328),(511440,58686),(515312,59303),(520512,59755),(524544,60347),(530128,60821),(536656,61418),(544496,62210),(552672,63089),(557680,63855),(561808,64163)] [(89,448),(146,448),(45,449),(149,449),(56,450),(157,450),(112,451),(171,451),(129,452),(82,453),(23,454),(455,624),(161,455),(456,624)] (by decide +kernel) (by decide +kernel)
def box1992 := c1992g0
theorem paid1992 : PrimeHeightJob row job step1992 :=
  RowWheel.cap_paid (domain:=p281.wheel) c1992g0OK row admiss degree 218 rfl .leaf job step1992 rfl (by decide +kernel) (by decide +kernel)
def step1994 := priorityStep (254026966666666666666666999/299520000000000000000000000) (127110686666666666666666833/149760000000000000000000000) 1328495785191000000 239590000000 765006636000000
private def c1994g0Quotes : List (ℕ×ℕ) := [(81,53501),(82,53584),(27,53660),(74,53681),(28,53738),(82,53749),(14,53834),(27,53846),(67,53863),(0,53937),(9,53939),(93,53947),(7,54022),(8,54028),(4,54043),(0,54046)]
private def c1994g0 := absTableU 8 57252 c1994g0Quotes
private theorem c1994g0OK : p281.wheel.CapTable c1994g0 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 57252 c1994g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g1Quotes : List (ℕ×ℕ) := [(10,54110),(0,54114)]
private def c1994g1 := absTableU 8 57934 c1994g1Quotes
private theorem c1994g1OK : p281.wheel.CapTable c1994g1 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 57934 c1994g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g2 := [(463952,54125),(464256,54167),(464584,54226)]
private theorem c1994g2OK : p281.wheel.CapTable c1994g2 :=
  recover97 c1994g2 [(463952,53556),(464256,53597),(464584,53656)] [(444,624),(28,444),(58,444)] (by decide +kernel) (by decide +kernel)
private def c1994g3Quotes : List (ℕ×ℕ) := [(19,54262),(4,54278),(9,54282),(68,54289),(14,54342),(17,54359),(31,54381),(4,54406),(35,54412),(0,54436),(30,54438),(8,54471),(45,54485),(6,54522),(1,54535),(0,54538)]
private def c1994g3 := absTableU 8 58112 c1994g3Quotes
private theorem c1994g3OK : p281.wheel.CapTable c1994g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 58112 c1994g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g4Quotes : List (ℕ×ℕ) := [(44,54547),(0,54592),(0,54594),(6,54596),(38,54602),(8,54628),(9,54637),(38,54650),(10,54674),(6,54687),(21,54697),(0,54713),(4,54715),(18,54726),(24,54743),(0,54764)]
private def c1994g4 := absTableU 8 58431 c1994g4Quotes
private theorem c1994g4OK : p281.wheel.CapTable c1994g4 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 58431 c1994g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g5Quotes : List (ℕ×ℕ) := [(3,54781),(11,54786),(15,54794),(6,54813),(0,54820),(16,54825),(14,54837),(7,54849),(4,54857),(0,54860),(59,54863),(10,54907),(0,54917)]
private def c1994g5 := absTableU 8 58698 c1994g5Quotes
private theorem c1994g5OK : p281.wheel.CapTable c1994g5 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 58698 c1994g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g6 := [(471456,54925),(471544,54937),(471752,54977),(471896,55012),(472136,55044)]
private theorem c1994g6OK : p281.wheel.CapTable c1994g6 :=
  recover97 c1994g6 [(471456,54349),(471544,54360),(471752,54400),(471896,54435),(472136,54467)] [(445,624),(6,445),(34,445),(51,445),(66,445)] (by decide +kernel) (by decide +kernel)
private def c1994g7Quotes : List (ℕ×ℕ) := [(21,55070),(46,55094),(28,55128),(21,55152),(2,55169),(22,55172),(4,55186),(11,55195),(16,55209),(19,55229),(12,55244),(5,55261),(4,55269),(47,55275),(32,55322),(0,55338)]
private def c1994g7 := absTableU 8 59044 c1994g7Quotes
private theorem c1994g7OK : p281.wheel.CapTable c1994g7 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 59044 c1994g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g8Quotes : List (ℕ×ℕ) := [(10,55343),(0,55349),(13,55350),(21,55371),(16,55387),(31,55396),(5,55422),(3,55430),(10,55432),(25,55445),(23,55473),(1,55490),(11,55493),(8,55502),(14,55512),(0,55526)]
private def c1994g8 := absTableU 8 59353 c1994g8Quotes
private theorem c1994g8OK : p281.wheel.CapTable c1994g8 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 59353 c1994g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g9Quotes : List (ℕ×ℕ) := [(0,55547),(23,55548),(11,55565),(3,55576),(9,55579),(13,55589),(12,55600),(3,55607),(12,55613),(23,55627),(6,55655),(7,55657),(18,55668),(18,55680),(16,55700),(0,55714)]
private def c1994g9 := absTableU 8 59585 c1994g9Quotes
private theorem c1994g9OK : p281.wheel.CapTable c1994g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 59585 c1994g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g10Quotes : List (ℕ×ℕ) := [(5,55715),(21,55719),(0,55741)]
private def c1994g10 := absTableU 8 59775 c1994g10Quotes
private theorem c1994g10OK : p281.wheel.CapTable c1994g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 59775 c1994g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g11 := [(479008,55749),(479080,55764),(479264,55799),(479360,55815),(479488,55838),(479608,55859),(479824,55895)]
private theorem c1994g11OK : p281.wheel.CapTable c1994g11 :=
  recover97 c1994g11 [(479008,55164),(479080,55179),(479264,55214),(479360,55230),(479488,55253),(479608,55274),(479824,55310)] [(446,624),(10,446),(33,446),(47,446),(53,446),(62,446),(79,446)] (by decide +kernel) (by decide +kernel)
private def c1994g12Quotes : List (ℕ×ℕ) := [(15,55925),(15,55940),(3,55949),(31,55955),(1,55979),(8,55983),(23,55989),(1,56012),(14,56015),(18,56027),(41,56044),(0,56077),(14,56079),(22,56092),(2,56108),(0,56110)]
private def c1994g12 := absTableU 8 60003 c1994g12Quotes
private theorem c1994g12OK : p281.wheel.CapTable c1994g12 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 60003 c1994g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g13Quotes : List (ℕ×ℕ) := [(2,56116),(13,56119),(2,56133),(14,56135),(0,56149),(29,56150),(6,56168),(5,56174),(15,56181),(2,56197),(26,56201),(3,56223),(10,56227),(26,56237),(1,56266),(0,56270)]
private def c1994g13 := absTableU 8 60235 c1994g13Quotes
private theorem c1994g13OK : p281.wheel.CapTable c1994g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 60235 c1994g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g14Quotes : List (ℕ×ℕ) := [(2,56280),(11,56286),(9,56298),(9,56305),(17,56312),(6,56323),(6,56331),(0,56337),(11,56338),(15,56354),(9,56372),(9,56377),(15,56386),(1,56401),(8,56405),(0,56410)]
private def c1994g14 := absTableU 8 60412 c1994g14Quotes
private theorem c1994g14OK : p281.wheel.CapTable c1994g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 60412 c1994g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g15Quotes : List (ℕ×ℕ) := [(2,56411),(9,56413),(5,56421),(8,56428),(17,56436),(10,56445),(28,56452),(4,56475),(10,56480),(5,56492),(14,56501),(28,56512),(17,56533),(1,56548),(9,56549),(0,56559)]
private def c1994g15 := absTableU 8 60557 c1994g15Quotes
private theorem c1994g15OK : p281.wheel.CapTable c1994g15 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 60557 c1994g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g16Quotes : List (ℕ×ℕ) := [(26,56566),(2,56591),(11,56598),(9,56609),(7,56613),(0,56622)]
private def c1994g16 := absTableU 8 60743 c1994g16Quotes
private theorem c1994g16OK : p281.wheel.CapTable c1994g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 60743 c1994g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g17 := [(486936,56624),(487088,56625),(487160,56635),(487256,56660),(487384,56678),(487472,56694),(487528,56712),(487736,56740)]
private theorem c1994g17OK : p281.wheel.CapTable c1994g17 :=
  recover97 c1994g17 [(486936,56033),(487088,56033),(487160,56043),(487256,56068),(487384,56085),(487472,56101),(487528,56119),(487736,56148)] [(447,624),(447,624),(5,447),(23,447),(35,447),(47,447),(51,447),(65,447)] (by decide +kernel) (by decide +kernel)
private def c1994g18Quotes : List (ℕ×ℕ) := [(29,56774),(11,56792),(3,56808),(31,56813),(34,56839),(40,56872),(2,56911),(3,56913),(35,56919),(31,56948),(5,56976),(22,56984),(27,56998),(44,57025),(14,57055),(0,57069)]
private def c1994g18 := absTableU 8 60993 c1994g18Quotes
private theorem c1994g18OK : p281.wheel.CapTable c1994g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 60993 c1994g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g19Quotes : List (ℕ×ℕ) := [(26,57088),(9,57117),(13,57131),(52,57148),(0,57188),(14,57189),(37,57202),(9,57230),(19,57237),(28,57253),(39,57280),(20,57312),(34,57330),(12,57360),(29,57374),(0,57402)]
private def c1994g19 := absTableU 8 61362 c1994g19Quotes
private theorem c1994g19OK : p281.wheel.CapTable c1994g19 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 61362 c1994g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g20Quotes : List (ℕ×ℕ) := [(29,57419),(0,57442)]
private def c1994g20 := absTableU 8 61735 c1994g20Quotes
private theorem c1994g20OK : p281.wheel.CapTable c1994g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 61735 c1994g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g21 := [(494736,57452),(494880,57473),(494936,57487),(495000,57496),(495168,57529),(495264,57544),(495416,57569),(495456,57577),(495536,57590)]
private theorem c1994g21OK : p281.wheel.CapTable c1994g21 :=
  recover97 c1994g21 [(494736,56851),(494880,56872),(494936,56886),(495000,56895),(495168,56928),(495264,56942),(495416,56967),(495456,56975),(495536,56988)] [(448,624),(16,448),(23,448),(29,448),(50,448),(54,448),(66,448),(69,448),(75,448)] (by decide +kernel) (by decide +kernel)
private def c1994g22Quotes : List (ℕ×ℕ) := [(71,57638),(79,57687),(37,57763),(1,57790),(7,57794),(7,57803),(22,57811),(4,57834),(48,57841),(71,57887),(40,57942),(6,57985),(23,57994),(8,58006),(65,58012),(0,58063)]
private def c1994g22 := absTableU 8 61992 c1994g22Quotes
private theorem c1994g22OK : p281.wheel.CapTable c1994g22 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 61992 c1994g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g23Quotes : List (ℕ×ℕ) := [(81,58078),(9,58141),(32,58152),(19,58179),(34,58190),(16,58231),(4,58245),(0,58254)]
private def c1994g23 := absTableU 8 62507 c1994g23Quotes
private theorem c1994g23OK : p281.wheel.CapTable c1994g23 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 62507 c1994g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g24 := [(502480,58311),(502872,58357),(503000,58378),(503064,58399)]
private theorem c1994g24OK : p281.wheel.CapTable c1994g24 :=
  recover97 c1994g24 [(502480,57701),(502872,57745),(503000,57766),(503064,57787)] [(449,624),(29,449),(46,449),(51,449)] (by decide +kernel) (by decide +kernel)
private def c1994g25Quotes : List (ℕ×ℕ) := [(1,58501),(5,58502),(87,58519),(19,58592),(26,58611),(103,58633),(67,58713),(22,58776),(27,58796),(77,58816),(45,58889),(2,58938),(149,58943),(1,59067),(51,59070),(0,59109)]
private def c1994g25 := absTableU 8 63000 c1994g25Quotes
private theorem c1994g25OK : p281.wheel.CapTable c1994g25 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 63000 c1994g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g26Quotes : List (ℕ×ℕ) := [(10,59165),(0,59174)]
private def c1994g26 := absTableU 8 63757 c1994g26Quotes
private theorem c1994g26OK : p281.wheel.CapTable c1994g26 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 63757 c1994g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1994g27 := [(510720,59212),(511528,59324)]
private theorem c1994g27OK : p281.wheel.CapTable c1994g27 :=
  recover97 c1994g27 [(510720,58592),(511528,58703)] [(450,624),(63,450)] (by decide +kernel) (by decide +kernel)
private def c1994g28Quotes : List (ℕ×ℕ) := [(41,59379),(5,59415),(76,59417),(147,59476),(11,59604),(72,59615),(162,59684),(120,59812),(72,59917),(44,59980),(239,60026),(80,60253),(158,60311),(0,60443)]
private def c1994g28 := absTableU 8 64005 c1994g28Quotes
private theorem c1994g28OK : p281.wheel.CapTable c1994g28 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 64005 c1994g28Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box1994 := ((((c1994g0 ++ (c1994g1 ++ c1994g2)) ++ ((c1994g3 ++ c1994g4) ++ (c1994g5 ++ c1994g6))) ++ ((c1994g7 ++ (c1994g8 ++ c1994g9)) ++ ((c1994g10 ++ c1994g11) ++ (c1994g12 ++ c1994g13)))) ++ (((c1994g14 ++ (c1994g15 ++ c1994g16)) ++ ((c1994g17 ++ c1994g18) ++ (c1994g19 ++ c1994g20))) ++ (((c1994g21 ++ c1994g22) ++ (c1994g23 ++ c1994g24)) ++ ((c1994g25 ++ c1994g26) ++ (c1994g27 ++ c1994g28)))))
theorem paid1994 : PrimeHeightJob row job step1994 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1994g0OK (PhysicalCap.append c1994g1OK c1994g2OK)) (PhysicalCap.append (PhysicalCap.append c1994g3OK c1994g4OK) (PhysicalCap.append c1994g5OK c1994g6OK))) (PhysicalCap.append (PhysicalCap.append c1994g7OK (PhysicalCap.append c1994g8OK c1994g9OK)) (PhysicalCap.append (PhysicalCap.append c1994g10OK c1994g11OK) (PhysicalCap.append c1994g12OK c1994g13OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1994g14OK (PhysicalCap.append c1994g15OK c1994g16OK)) (PhysicalCap.append (PhysicalCap.append c1994g17OK c1994g18OK) (PhysicalCap.append c1994g19OK c1994g20OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1994g21OK c1994g22OK) (PhysicalCap.append c1994g23OK c1994g24OK)) (PhysicalCap.append (PhysicalCap.append c1994g25OK c1994g26OK) (PhysicalCap.append c1994g27OK c1994g28OK))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1994 rfl (by decide +kernel) (by decide +kernel)
def step1996 := priorityStep (127110686666666666666666833/149760000000000000000000000) (28268420000000000000000037/33280000000000000000000000) 1325840334878000000 239041000000 764421848000000
private def c1996g0Quotes : List (ℕ×ℕ) := [(64,49944),(68,50011),(47,50072),(39,50113),(38,50135),(52,50168),(0,50220)]
private def c1996g0 := absTableU 8 53197 c1996g0Quotes
private theorem c1996g0OK : p281.wheel.CapTable c1996g0 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 53197 c1996g0Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g1 := [(428240,50221),(428624,50260),(428832,50307),(429040,50333)]
private theorem c1996g1OK : p281.wheel.CapTable c1996g1 :=
  recover97 c1996g1 [(428240,49701),(428624,49740),(428832,49787),(429040,49814)] [(439,624),(27,439),(51,439),(64,439)] (by decide +kernel) (by decide +kernel)
private def c1996g2Quotes : List (ℕ×ℕ) := [(14,50379),(2,50390),(64,50393),(1,50447),(28,50450),(33,50480),(16,50499),(13,50511),(42,50525),(13,50557),(22,50570),(26,50589),(2,50616),(5,50620),(49,50628),(0,50676)]
private def c1996g2 := absTableU 8 53677 c1996g2Quotes
private theorem c1996g2OK : p281.wheel.CapTable c1996g2 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 53677 c1996g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g3Quotes : List (ℕ×ℕ) := [(10,50677),(11,50685),(19,50696),(10,50716),(31,50728),(12,50758),(15,50766),(9,50780),(5,50790),(21,50797),(22,50814),(8,50832),(4,50837),(0,50838),(47,50840),(0,50879)]
private def c1996g3 := absTableU 8 54023 c1996g3Quotes
private theorem c1996g3OK : p281.wheel.CapTable c1996g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54023 c1996g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g4Quotes : List (ℕ×ℕ) := [(3,50908),(2,50910),(0,50916),(24,50918),(0,50937),(27,50939),(0,50961)]
private def c1996g4 := absTableU 8 54299 c1996g4Quotes
private theorem c1996g4OK : p281.wheel.CapTable c1996g4 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54299 c1996g4Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g5 := [(435272,50977),(435352,50998),(435568,51032),(435608,51050)]
private theorem c1996g5OK : p281.wheel.CapTable c1996g5 :=
  recover97 c1996g5 [(435272,50446),(435352,50467),(435568,50500),(435608,50518)] [(9,440),(23,440),(48,440),(51,440)] (by decide +kernel) (by decide +kernel)
private def c1996g6Quotes : List (ℕ×ℕ) := [(31,51072),(34,51106),(10,51133),(14,51146),(4,51156),(14,51162),(7,51181),(11,51188),(11,51196),(14,51207),(2,51221),(34,51224),(4,51252),(10,51257),(7,51271),(0,51278)]
private def c1996g6 := absTableU 8 54484 c1996g6Quotes
private theorem c1996g6OK : p281.wheel.CapTable c1996g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54484 c1996g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g7Quotes : List (ℕ×ℕ) := [(4,51298),(10,51305),(8,51313),(7,51319),(8,51324),(17,51334),(22,51347),(4,51370),(3,51371),(17,51376),(9,51392),(11,51400),(6,51412),(1,51421),(11,51424),(0,51433)]
private def c1996g7 := absTableU 8 54727 c1996g7Quotes
private theorem c1996g7OK : p281.wheel.CapTable c1996g7 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54727 c1996g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g8Quotes : List (ℕ×ℕ) := [(18,51447),(6,51454),(0,51461),(12,51464),(1,51477),(7,51479),(19,51486),(11,51500),(25,51505),(2,51531),(4,51535),(0,51538),(2,51539),(2,51543),(4,51546),(0,51549)]
private def c1996g8 := absTableU 8 54889 c1996g8Quotes
private theorem c1996g8OK : p281.wheel.CapTable c1996g8 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54889 c1996g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g9Quotes : List (ℕ×ℕ) := [(29,51552),(5,51579),(24,51583),(1,51604),(17,51607),(7,51623),(24,51625),(2,51648),(1,51650),(2,51652),(9,51656),(5,51662),(9,51666),(3,51674),(7,51677),(0,51682)]
private def c1996g9 := absTableU 8 55022 c1996g9Quotes
private theorem c1996g9OK : p281.wheel.CapTable c1996g9 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 55022 c1996g9Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g10Quotes : List (ℕ×ℕ) := [(29,51687),(0,51714)]
private def c1996g10 := absTableU 8 55189 c1996g10Quotes
private theorem c1996g10OK : p281.wheel.CapTable c1996g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 55189 c1996g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g11 := [(442176,51726),(442288,51750),(442448,51779),(442528,51792),(442632,51812)]
private theorem c1996g11OK : p281.wheel.CapTable c1996g11 :=
  recover97 c1996g11 [(442176,51185),(442288,51209),(442448,51238),(442528,51251),(442632,51271)] [(441,624),(19,441),(36,441),(47,441),(51,441)] (by decide +kernel) (by decide +kernel)
private def c1996g12Quotes : List (ℕ×ℕ) := [(0,51823),(0,51824),(6,51826),(0,51834),(21,51836),(6,51860),(25,51868),(4,51895),(12,51902),(16,51915),(4,51932),(16,51939),(13,51953),(0,51959),(10,51960),(0,51971)]
private def c1996g12 := absTableU 8 55345 c1996g12Quotes
private theorem c1996g12OK : p281.wheel.CapTable c1996g12 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 55345 c1996g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g13Quotes : List (ℕ×ℕ) := [(16,51984),(1,51995),(13,51998),(10,52010),(5,52020),(11,52021),(2,52034),(2,52038),(11,52040),(26,52051),(1,52074),(29,52079),(13,52106),(2,52114),(17,52119),(0,52135)]
private def c1996g13 := absTableU 8 55508 c1996g13Quotes
private theorem c1996g13OK : p281.wheel.CapTable c1996g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 55508 c1996g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g14Quotes : List (ℕ×ℕ) := [(9,52138),(12,52145),(5,52157),(0,52166),(11,52167),(10,52173),(10,52185),(0,52197),(22,52199),(4,52214),(11,52217),(22,52232),(0,52244),(9,52245),(4,52256),(0,52262)]
private def c1996g14 := absTableU 8 55687 c1996g14Quotes
private theorem c1996g14OK : p281.wheel.CapTable c1996g14 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 55687 c1996g14Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g15Quotes : List (ℕ×ℕ) := [(4,52269),(8,52276),(5,52282),(29,52284),(6,52302),(9,52313),(2,52327),(10,52331),(5,52337),(1,52345),(8,52347),(17,52351),(3,52366),(4,52371),(14,52377),(0,52390)]
private def c1996g15 := absTableU 8 55837 c1996g15Quotes
private theorem c1996g15OK : p281.wheel.CapTable c1996g15 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 55837 c1996g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g16Quotes : List (ℕ×ℕ) := [(2,52414),(3,52419),(0,52421),(20,52422),(1,52438),(13,52441),(0,52456),(5,52458),(7,52461),(9,52471),(2,52474),(19,52479),(0,52498),(0,52499)]
private def c1996g16 := absTableU 8 56007 c1996g16Quotes
private theorem c1996g16OK : p281.wheel.CapTable c1996g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 56007 c1996g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g17 := [(449360,52504),(449432,52517),(449464,52529),(449528,52544),(449568,52548),(449656,52565),(449736,52577),(449816,52595),(449960,52618),(450096,52641)]
private theorem c1996g17OK : p281.wheel.CapTable c1996g17 :=
  recover97 c1996g17 [(449360,51955),(449432,51968),(449464,51975),(449528,51990),(449568,51994),(449656,52011),(449736,52023),(449816,52041),(449960,52064),(450096,52086)] [(442,624),(8,442),(15,442),(23,442),(27,442),(38,442),(48,442),(51,442),(62,442),(72,442)] (by decide +kernel) (by decide +kernel)
private def c1996g18Quotes : List (ℕ×ℕ) := [(4,52649),(25,52656),(8,52672),(13,52678),(7,52695),(6,52702),(8,52708),(19,52719),(1,52731),(12,52734),(2,52748),(13,52752),(35,52764),(12,52794),(16,52801),(0,52816)]
private def c1996g18 := absTableU 8 56270 c1996g18Quotes
private theorem c1996g18OK : p281.wheel.CapTable c1996g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 56270 c1996g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g19Quotes : List (ℕ×ℕ) := [(3,52827),(38,52830),(5,52860),(15,52867),(15,52887),(11,52899),(27,52914),(23,52943),(26,52955),(0,52973),(3,52975),(17,52979),(1,52996),(8,52999),(31,53003),(0,53033)]
private def c1996g19 := absTableU 8 56478 c1996g19Quotes
private theorem c1996g19OK : p281.wheel.CapTable c1996g19 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 56478 c1996g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g20Quotes : List (ℕ×ℕ) := [(7,53061),(28,53065),(2,53090),(2,53095),(14,53098),(4,53121),(13,53124),(13,53145),(15,53158),(35,53176),(1,53207),(14,53210),(36,53220),(12,53247),(21,53258),(0,53271)]
private def c1996g20 := absTableU 8 56750 c1996g20Quotes
private theorem c1996g20OK : p281.wheel.CapTable c1996g20 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 56750 c1996g20Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g21Quotes : List (ℕ×ℕ) := [(18,53273),(1,53284),(20,53287),(0,53302)]
private def c1996g21 := absTableU 8 56983 c1996g21Quotes
private theorem c1996g21OK : p281.wheel.CapTable c1996g21 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 56983 c1996g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g22 := [(456696,53328),(456984,53349),(457160,53382),(457352,53416),(457464,53437)]
private theorem c1996g22OK : p281.wheel.CapTable c1996g22 :=
  recover97 c1996g22 [(456696,52768),(456984,52788),(457160,52820),(457352,52854),(457464,52875)] [(443,624),(15,443),(35,443),(51,443),(60,443)] (by decide +kernel) (by decide +kernel)
private def c1996g23Quotes : List (ℕ×ℕ) := [(24,53464),(11,53479),(7,53496),(14,53501),(33,53521),(6,53549),(23,53554),(4,53582),(6,53589),(7,53591),(21,53602),(2,53620),(37,53624),(11,53657),(29,53667),(0,53690)]
private def c1996g23 := absTableU 8 57207 c1996g23Quotes
private theorem c1996g23OK : p281.wheel.CapTable c1996g23 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 57207 c1996g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g24Quotes : List (ℕ×ℕ) := [(11,53712),(24,53723),(30,53739),(0,53753),(13,53756),(56,53771),(16,53830),(13,53845),(32,53853),(9,53874),(10,53888),(18,53898),(26,53918),(0,53949),(12,53950),(0,53960)]
private def c1996g24 := absTableU 8 57484 c1996g24Quotes
private theorem c1996g24OK : p281.wheel.CapTable c1996g24 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 57484 c1996g24Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g25Quotes : List (ℕ×ℕ) := [(11,53987),(44,54000),(41,54031),(45,54078),(0,54117)]
private def c1996g25 := absTableU 8 57801 c1996g25Quotes
private theorem c1996g25OK : p281.wheel.CapTable c1996g25 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 57801 c1996g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g26 := [(463984,54125),(464072,54130),(464256,54167),(464480,54212),(464648,54235)]
private theorem c1996g26OK : p281.wheel.CapTable c1996g26 :=
  recover97 c1996g26 [(463984,53556),(464072,53561),(464256,53597),(464480,53642),(464648,53665)] [(444,624),(0,444),(28,444),(51,444),(62,444)] (by decide +kernel) (by decide +kernel)
private def c1996g27Quotes : List (ℕ×ℕ) := [(40,54308),(14,54332),(5,54346),(0,54353),(9,54354),(48,54367),(77,54414),(36,54488),(14,54514),(22,54537),(24,54556),(67,54579),(39,54637),(19,54668),(28,54687),(0,54713)]
private def c1996g27 := absTableU 8 58165 c1996g27Quotes
private theorem c1996g27OK : p281.wheel.CapTable c1996g27 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 58165 c1996g27Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g28Quotes : List (ℕ×ℕ) := [(21,54726),(74,54746),(4,54805),(12,54813),(97,54829),(0,54906)]
private def c1996g28 := absTableU 8 58628 c1996g28Quotes
private theorem c1996g28OK : p281.wheel.CapTable c1996g28 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 58628 c1996g28Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g29 := [(471456,54925),(472160,55047)]
private theorem c1996g29OK : p281.wheel.CapTable c1996g29 :=
  recover97 c1996g29 [(471456,54349),(472160,54470)] [(445,624),(68,445)] (by decide +kernel) (by decide +kernel)
private def c1996g30Quotes : List (ℕ×ℕ) := [(11,55077),(37,55086),(56,55111),(27,55165),(8,55181),(127,55192),(44,55326),(21,55353),(55,55375),(52,55417),(146,55474),(15,55593),(51,55604),(31,55659),(0,55687)]
private def c1996g30 := absTableU 8 59050 c1996g30Quotes
private theorem c1996g30OK : p281.wheel.CapTable c1996g30 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 59050 c1996g30Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1996g31 := [(479144,55777),(479632,55864),(479912,55911)]
private theorem c1996g31OK : p281.wheel.CapTable c1996g31 :=
  recover97 c1996g31 [(479144,55192),(479632,55279),(479912,55326)] [(22,446),(65,446),(84,446)] (by decide +kernel) (by decide +kernel)
private def c1996g32Quotes : List (ℕ×ℕ) := [(4,56063),(127,56067),(162,56169),(151,56323),(0,56457)]
private def c1996g32 := absTableU 8 60169 c1996g32Quotes
private theorem c1996g32OK : p281.wheel.CapTable c1996g32 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 60169 c1996g32Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box1996 := (((((c1996g0 ++ c1996g1) ++ (c1996g2 ++ c1996g3)) ++ ((c1996g4 ++ c1996g5) ++ (c1996g6 ++ c1996g7))) ++ (((c1996g8 ++ c1996g9) ++ (c1996g10 ++ c1996g11)) ++ ((c1996g12 ++ c1996g13) ++ (c1996g14 ++ c1996g15)))) ++ ((((c1996g16 ++ c1996g17) ++ (c1996g18 ++ c1996g19)) ++ ((c1996g20 ++ c1996g21) ++ (c1996g22 ++ c1996g23))) ++ (((c1996g24 ++ c1996g25) ++ (c1996g26 ++ c1996g27)) ++ ((c1996g28 ++ c1996g29) ++ (c1996g30 ++ (c1996g31 ++ c1996g32))))))
theorem paid1996 : PrimeHeightJob row job step1996 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1996g0OK c1996g1OK) (PhysicalCap.append c1996g2OK c1996g3OK)) (PhysicalCap.append (PhysicalCap.append c1996g4OK c1996g5OK) (PhysicalCap.append c1996g6OK c1996g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1996g8OK c1996g9OK) (PhysicalCap.append c1996g10OK c1996g11OK)) (PhysicalCap.append (PhysicalCap.append c1996g12OK c1996g13OK) (PhysicalCap.append c1996g14OK c1996g15OK)))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1996g16OK c1996g17OK) (PhysicalCap.append c1996g18OK c1996g19OK)) (PhysicalCap.append (PhysicalCap.append c1996g20OK c1996g21OK) (PhysicalCap.append c1996g22OK c1996g23OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1996g24OK c1996g25OK) (PhysicalCap.append c1996g26OK c1996g27OK)) (PhysicalCap.append (PhysicalCap.append c1996g28OK c1996g29OK) (PhysicalCap.append c1996g30OK (PhysicalCap.append c1996g31OK c1996g32OK)))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1996 rfl (by decide +kernel) (by decide +kernel)
def step1998 := priorityStep (28268420000000000000000037/33280000000000000000000000) (254610186666666666666667/299520000000000000000000) 1323601661326000000 238493000000 763837953000000
private def c1998g0 := [(395848,46640),(396224,46718),(396664,46786)]
private theorem c1998g0OK : p281.wheel.CapTable c1998g0 :=
  recover97 c1998g0 [(395848,46159),(396224,46237),(396664,46305)] [(0,434),(50,434),(80,434)] (by decide +kernel) (by decide +kernel)
private def c1998g1Quotes : List (ℕ×ℕ) := [(32,46797),(0,46838),(36,46839),(13,46868),(26,46883),(24,46905),(10,46932),(8,46943),(28,46954),(1,46972),(2,46978),(24,46980),(20,47000),(11,47016),(5,47028),(0,47032)]
private def c1998g1 := absTableU 8 49596 c1998g1Quotes
private theorem c1998g1OK : p281.wheel.CapTable c1998g1 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 49596 c1998g1Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g2Quotes : List (ℕ×ℕ) := [(1,47060),(20,47062),(0,47092),(27,47093),(1,47109),(3,47111),(17,47115),(18,47130),(6,47143),(3,47147),(2,47151),(23,47156),(5,47180),(22,47189),(2,47206),(0,47210)]
private def c1998g2 := absTableU 8 49881 c1998g2Quotes
private theorem c1998g2OK : p281.wheel.CapTable c1998g2 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 49881 c1998g2Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g3Quotes : List (ℕ×ℕ) := [(14,47211),(7,47225),(30,47233),(2,47263),(5,47266),(2,47269),(12,47272),(3,47286),(14,47290),(14,47299),(6,47310),(2,47321),(0,47324)]
private def c1998g3 := absTableU 8 50056 c1998g3Quotes
private theorem c1998g3OK : p281.wheel.CapTable c1998g3 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 50056 c1998g3Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g4 := [(402064,47334),(402288,47360),(402408,47382),(402544,47407),(402624,47423),(402736,47443),(403008,47487)]
private theorem c1998g4OK : p281.wheel.CapTable c1998g4 :=
  recover97 c1998g4 [(402064,46846),(402288,46872),(402408,46894),(402544,46918),(402624,46934),(402736,46954),(403008,46999)] [(435,624),(21,435),(32,435),(50,435),(52,435),(61,435),(81,435)] (by decide +kernel) (by decide +kernel)
private def c1998g5Quotes : List (ℕ×ℕ) := [(24,47489),(9,47519),(9,47534),(26,47544),(4,47563),(20,47568),(7,47583),(11,47589),(4,47600),(15,47607),(4,47619),(13,47621),(6,47638),(6,47650),(0,47655),(0,47657)]
private def c1998g5 := absTableU 8 50377 c1998g5Quotes
private theorem c1998g5OK : p281.wheel.CapTable c1998g5 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 50377 c1998g5Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g6Quotes : List (ℕ×ℕ) := [(9,47670),(10,47684),(9,47690),(32,47699),(3,47721),(1,47725),(15,47728),(3,47743),(24,47746),(0,47765),(4,47766),(25,47773),(19,47794),(2,47807),(14,47810),(0,47823)]
private def c1998g6 := absTableU 8 50580 c1998g6Quotes
private theorem c1998g6OK : p281.wheel.CapTable c1998g6 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 50580 c1998g6Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g7Quotes : List (ℕ×ℕ) := [(1,47825),(28,47826),(3,47855),(32,47859),(3,47887),(5,47890),(9,47893),(12,47903),(1,47913),(17,47916),(2,47929),(22,47934),(3,47954),(4,47957),(5,47961),(0,47966)]
private def c1998g7 := absTableU 8 50766 c1998g7Quotes
private theorem c1998g7OK : p281.wheel.CapTable c1998g7 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 50766 c1998g7Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g8Quotes : List (ℕ×ℕ) := [(17,47977),(18,47994),(4,48011),(0,48016)]
private def c1998g8 := absTableU 8 50941 c1998g8Quotes
private theorem c1998g8OK : p281.wheel.CapTable c1998g8 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 50941 c1998g8Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g9 := [(408016,48025),(408456,48026),(408632,48052),(408776,48078),(408984,48115),(409048,48126)]
private theorem c1998g9OK : p281.wheel.CapTable c1998g9 :=
  recover97 c1998g9 [(408016,47530),(408456,47530),(408632,47556),(408776,47582),(408984,47619),(409048,47630)] [(436,624),(436,624),(21,436),(35,436),(53,436),(58,436)] (by decide +kernel) (by decide +kernel)
private def c1998g10Quotes : List (ℕ×ℕ) := [(7,48151),(6,48158),(11,48169),(2,48175),(34,48178),(9,48208),(5,48223),(32,48233),(2,48252),(5,48255),(17,48264),(3,48285),(21,48288),(16,48304),(31,48317),(0,48341)]
private def c1998g10 := absTableU 8 51150 c1998g10Quotes
private theorem c1998g10OK : p281.wheel.CapTable c1998g10 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 51150 c1998g10Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g11Quotes : List (ℕ×ℕ) := [(3,48352),(17,48353),(5,48380),(17,48386),(2,48395),(9,48399),(0,48404),(3,48406),(16,48411),(14,48425),(0,48434),(32,48435),(8,48462),(11,48466),(3,48478),(0,48482)]
private def c1998g11 := absTableU 8 51374 c1998g11Quotes
private theorem c1998g11OK : p281.wheel.CapTable c1998g11 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 51374 c1998g11Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g12Quotes : List (ℕ×ℕ) := [(19,48509),(2,48517),(1,48523),(16,48527),(6,48537),(0,48545),(23,48547),(8,48560),(8,48575),(7,48590),(1,48595),(11,48598),(11,48609),(17,48622),(10,48630),(0,48638)]
private def c1998g12 := absTableU 8 51551 c1998g12Quotes
private theorem c1998g12OK : p281.wheel.CapTable c1998g12 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 51551 c1998g12Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g13Quotes : List (ℕ×ℕ) := [(0,48654),(12,48656),(9,48667),(3,48677),(27,48680),(6,48709),(4,48713),(17,48719),(18,48730),(0,48746),(0,48748),(0,48749)]
private def c1998g13 := absTableU 8 51721 c1998g13Quotes
private theorem c1998g13OK : p281.wheel.CapTable c1998g13 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 51721 c1998g13Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g14 := [(415056,48755),(415240,48793),(415344,48812),(415384,48818),(415456,48840),(415528,48845),(415600,48856)]
private theorem c1998g14OK : p281.wheel.CapTable c1998g14 :=
  recover97 c1998g14 [(415056,48252),(415240,48290),(415344,48309),(415384,48315),(415456,48337),(415528,48342),(415600,48353)] [(437,624),(27,437),(39,437),(45,437),(51,437),(54,437),(59,437)] (by decide +kernel) (by decide +kernel)
private def c1998g15Quotes : List (ℕ×ℕ) := [(6,48864),(9,48872),(2,48888),(3,48892),(11,48898),(15,48906),(1,48920),(9,48922),(3,48931),(5,48935),(12,48942),(0,48951),(18,48953),(9,48969),(7,48975),(0,48982)]
private def c1998g15 := absTableU 8 51959 c1998g15Quotes
private theorem c1998g15OK : p281.wheel.CapTable c1998g15 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 51959 c1998g15Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g16Quotes : List (ℕ×ℕ) := [(34,48987),(1,49008),(4,49011),(5,49018),(16,49025),(8,49036),(2,49038),(12,49040),(0,49053),(6,49055),(15,49062),(0,49079),(21,49081),(0,49099),(11,49101),(0,49112)]
private def c1998g16 := absTableU 8 52088 c1998g16Quotes
private theorem c1998g16OK : p281.wheel.CapTable c1998g16 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 52088 c1998g16Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g17Quotes : List (ℕ×ℕ) := [(1,49113),(3,49115),(2,49119),(22,49124),(9,49145),(10,49151),(1,49164),(17,49166),(15,49177),(4,49187),(1,49190),(3,49194),(8,49198),(3,49209),(3,49214),(0,49220)]
private def c1998g17 := absTableU 8 52239 c1998g17Quotes
private theorem c1998g17OK : p281.wheel.CapTable c1998g17 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 52239 c1998g17Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g18Quotes : List (ℕ×ℕ) := [(3,49238),(27,49245),(1,49271),(4,49273),(1,49281),(1,49283),(19,49286),(2,49296),(0,49300),(15,49302),(2,49321),(2,49327),(5,49329),(9,49339),(3,49347),(0,49352)]
private def c1998g18 := absTableU 8 52380 c1998g18Quotes
private theorem c1998g18OK : p281.wheel.CapTable c1998g18 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 52380 c1998g18Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g19Quotes : List (ℕ×ℕ) := [(3,49361),(5,49366),(11,49371),(15,49378),(11,49390),(3,49396),(9,49399),(5,49409),(17,49416),(3,49431),(8,49436),(6,49442),(21,49447),(0,49472)]
private def c1998g19 := absTableU 8 52500 c1998g19Quotes
private theorem c1998g19OK : p281.wheel.CapTable c1998g19 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 52500 c1998g19Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g20 := [(421616,49483),(421784,49484),(421848,49498),(422016,49531),(422040,49534),(422184,49570),(422352,49589),(422480,49611),(422576,49629),(422632,49638)]
private theorem c1998g20OK : p281.wheel.CapTable c1998g20 :=
  recover97 c1998g20 [(421616,48972),(421784,48972),(421848,48986),(422016,49019),(422040,49022),(422184,49058),(422352,49077),(422480,49099),(422576,49116),(422632,49125)] [(438,624),(438,624),(9,438),(31,438),(33,438),(51,438),(60,438),(70,438),(78,438),(81,438)] (by decide +kernel) (by decide +kernel)
private def c1998g21Quotes : List (ℕ×ℕ) := [(13,49661),(27,49672),(25,49691),(23,49719),(6,49745),(41,49750),(16,49785),(14,49801),(0,49811),(2,49813),(38,49819),(37,49843),(24,49874),(12,49899),(36,49910),(0,49936)]
private def c1998g21 := absTableU 8 52858 c1998g21Quotes
private theorem c1998g21OK : p281.wheel.CapTable c1998g21 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 52858 c1998g21Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g22Quotes : List (ℕ×ℕ) := [(12,49966),(10,49985),(17,49994),(16,50008),(3,50022),(36,50027),(5,50057),(26,50060),(9,50086),(20,50091),(40,50113),(38,50138),(10,50169),(2,50180),(19,50185),(0,50203)]
private def c1998g22 := absTableU 8 53215 c1998g22Quotes
private theorem c1998g22OK : p281.wheel.CapTable c1998g22 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 53215 c1998g22Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g23Quotes : List (ℕ×ℕ) := [(3,50207),(0,50214)]
private def c1998g23 := absTableU 8 53498 c1998g23Quotes
private theorem c1998g23OK : p281.wheel.CapTable c1998g23 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 53498 c1998g23Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g24 := [(428408,50221),(428552,50246),(428720,50278),(428912,50312),(428976,50323),(429032,50331)]
private theorem c1998g24OK : p281.wheel.CapTable c1998g24 :=
  recover97 c1998g24 [(428408,49701),(428552,49726),(428720,49758),(428912,49792),(428976,49803),(429032,49812)] [(439,624),(20,439),(39,439),(53,439),(58,439),(63,439)] (by decide +kernel) (by decide +kernel)
private def c1998g25Quotes : List (ℕ×ℕ) := [(18,50381),(39,50399),(22,50429),(16,50450),(112,50468),(14,50547),(11,50566),(9,50579),(22,50583),(17,50602),(13,50625),(49,50640),(9,50685),(26,50691),(8,50726),(0,50730)]
private def c1998g25 := absTableU 8 53680 c1998g25Quotes
private theorem c1998g25OK : p281.wheel.CapTable c1998g25 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 53680 c1998g25Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g26Quotes : List (ℕ×ℕ) := [(28,50740),(44,50763),(42,50804),(1,50834),(58,50835),(4,50881),(49,50888),(0,50927)]
private def c1998g26 := absTableU 8 54088 c1998g26Quotes
private theorem c1998g26OK : p281.wheel.CapTable c1998g26 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54088 c1998g26Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g27 := [(435064,50962),(435432,51009),(435536,51026)]
private theorem c1998g27OK : p281.wheel.CapTable c1998g27 :=
  recover97 c1998g27 [(435064,50432),(435432,50477),(435536,50494)] [(440,624),(30,440),(43,440)] (by decide +kernel) (by decide +kernel)
private def c1998g28Quotes : List (ℕ×ℕ) := [(31,51062),(44,51087),(26,51128),(7,51153),(36,51160),(60,51196),(17,51247),(15,51267),(53,51284),(21,51331),(99,51349),(9,51445),(21,51454),(18,51469),(31,51486),(0,51505)]
private def c1998g28 := absTableU 8 54468 c1998g28Quotes
private theorem c1998g28OK : p281.wheel.CapTable c1998g28 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54468 c1998g28Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g29Quotes : List (ℕ×ℕ) := [(45,51511),(29,51551),(74,51578),(79,51643),(7,51705),(0,51710)]
private def c1998g29 := absTableU 8 54975 c1998g29Quotes
private theorem c1998g29OK : p281.wheel.CapTable c1998g29 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 54975 c1998g29Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g30 := [(442104,51726),(442400,51773)]
private theorem c1998g30OK : p281.wheel.CapTable c1998g30 :=
  recover97 c1998g30 [(442104,51185),(442400,51232)] [(441,624),(30,441)] (by decide +kernel) (by decide +kernel)
private def c1998g31Quotes : List (ℕ×ℕ) := [(35,51826),(63,51867),(26,51934),(27,51957),(143,51979),(1,52104),(53,52108),(69,52153),(166,52209),(39,52358),(0,52393)]
private def c1998g31 := absTableU 8 55347 c1998g31Quotes
private theorem c1998g31OK : p281.wheel.CapTable c1998g31 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 55347 c1998g31Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
private def c1998g32 := [(448896,52504)]
private theorem c1998g32OK : p281.wheel.CapTable c1998g32 :=
  recover97 c1998g32 [(448896,51955)] [(442,624)] (by decide +kernel) (by decide +kernel)
private def c1998g33Quotes : List (ℕ×ℕ) := [(44,52653),(0,52690)]
private def c1998g33 := absTableU 8 56272 c1998g33Quotes
private theorem c1998g33OK : p281.wheel.CapTable c1998g33 :=
  QuotientTable.certify_fast p281 8 QuotientTable.ShelfU8.book19 QuotientTable.ShelfU8.book281 56272 c1998g33Quotes QuotientTable.ShelfU8.registered19 QuotientTable.ShelfU8.registered281 (by decide +kernel)
def box1998 := (((((c1998g0 ++ c1998g1) ++ (c1998g2 ++ c1998g3)) ++ ((c1998g4 ++ c1998g5) ++ (c1998g6 ++ c1998g7))) ++ (((c1998g8 ++ c1998g9) ++ (c1998g10 ++ c1998g11)) ++ ((c1998g12 ++ c1998g13) ++ (c1998g14 ++ (c1998g15 ++ c1998g16))))) ++ ((((c1998g17 ++ c1998g18) ++ (c1998g19 ++ c1998g20)) ++ ((c1998g21 ++ c1998g22) ++ (c1998g23 ++ c1998g24))) ++ (((c1998g25 ++ c1998g26) ++ (c1998g27 ++ c1998g28)) ++ ((c1998g29 ++ c1998g30) ++ (c1998g31 ++ (c1998g32 ++ c1998g33))))))
theorem paid1998 : PrimeHeightJob row job step1998 :=
  RowWheel.cap_paid (domain:=p281.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g0OK c1998g1OK) (PhysicalCap.append c1998g2OK c1998g3OK)) (PhysicalCap.append (PhysicalCap.append c1998g4OK c1998g5OK) (PhysicalCap.append c1998g6OK c1998g7OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g8OK c1998g9OK) (PhysicalCap.append c1998g10OK c1998g11OK)) (PhysicalCap.append (PhysicalCap.append c1998g12OK c1998g13OK) (PhysicalCap.append c1998g14OK (PhysicalCap.append c1998g15OK c1998g16OK))))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g17OK c1998g18OK) (PhysicalCap.append c1998g19OK c1998g20OK)) (PhysicalCap.append (PhysicalCap.append c1998g21OK c1998g22OK) (PhysicalCap.append c1998g23OK c1998g24OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c1998g25OK c1998g26OK) (PhysicalCap.append c1998g27OK c1998g28OK)) (PhysicalCap.append (PhysicalCap.append c1998g29OK c1998g30OK) (PhysicalCap.append c1998g31OK (PhysicalCap.append c1998g32OK c1998g33OK)))))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step1998 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid1998
end ClosedCusp.SmallWheel217
