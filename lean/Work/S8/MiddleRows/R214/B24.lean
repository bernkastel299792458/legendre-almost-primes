import S8.MiddleRows.R214.B00
import S8.MiddleRows.R214.B19
import S8.MiddleRows.R214.B20
import S8.MiddleRows.R214.B21
import S8.MiddleRows.R214.B22
import S8.MiddleRows.R214.B23
import S8.SumWheel293
import Wheel.Shared.P109U2
import Wheel.Shared.P73U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import WindowUnion

-- SmoothPrices.MiddleAux.R214.Wheel01
section
section
namespace ClosedCusp.Aux214LightWAt1916t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow28At7Over125Curve13Over10Window214To215Span6Stop780 Aux214WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(209,8359),(222,8407),(237,8463),(245,8521),(275,8582),(317,8651),(324,8723),(364,8806),(357,8894),(383,8990),(406,9084),(408,9185),(202,9284),(0,9327)]
def C2044 := absTableU 2 31675 qs2044
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1251977022195000000 236002000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p113.wheel.CapTable C2044 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31675 qs2044 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl .leaf job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(185,7820),(192,7858),(226,7907),(229,7962),(282,8020),(286,8084),(324,8158),(319,8235),(363,8320),(375,8408),(385,8503),(389,8600),(102,8687),(0,8716)]
def C2046 := absTableU 2 29472 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1248447073430000000 235471000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p113.wheel.CapTable C2046 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 29472 qs2046 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl .leaf job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(64,7290),(27,7305),(24,7311),(21,7322),(16,7326),(25,7331),(12,7336),(7,7340),(26,7342),(2,7352),(2,7354),(12,7355),(39,7360),(6,7364),(0,7365),(19,7366),(21,7367),(31,7373),(12,7378),(14,7382),(7,7387),(8,7390),(15,7393),(3,7398),(21,7400),(7,7403),(40,7405),(14,7414),(3,7416),(15,7419),(39,7426),(3,7434),(2,7435),(34,7437),(29,7440),(6,7446),(2,7448),(9,7449),(12,7451),(7,7454),(28,7456),(11,7464),(6,7467),(15,7469),(1,7472),(2,7473),(9,7474),(4,7477),(2,7479),(2,7480),(0,7481),(43,7483),(5,7490),(0,7491),(20,7492),(17,7497),(7,7498),(11,7500),(2,7505),(5,7508),(5,7509),(5,7511),(8,7514),(20,7517),(20,7519),(5,7525),(1,7527),(6,7528),(3,7530),(9,7531),(9,7534),(2,7536),(6,7537),(2,7539),(20,7540),(8,7545),(8,7546),(1,7547),(12,7548),(16,7551),(25,7555),(3,7561),(2,7562),(0,7563),(3,7564),(18,7565),(10,7570),(7,7573),(1,7574),(17,7575),(1,7580),(1,7581),(9,7582),(9,7585),(4,7589),(2,7591),(21,7592),(2,7596),(2,7598),(0,7599),(0,7600),(7,7601),(10,7604),(2,7605),(0,7606),(11,7607),(11,7608),(14,7610),(1,7613),(2,7614),(2,7615),(2,7616),(23,7617),(0,7619),(4,7621),(3,7622),(4,7623),(7,7625),(10,7628),(7,7631),(2,7634),(4,7635),(7,7637),(13,7642),(12,7645),(12,7647),(12,7649),(2,7652),(9,7653),(4,7654),(16,7656),(1,7662),(28,7663),(17,7664),(0,7666),(1,7667),(2,7669),(3,7670),(7,7671),(2,7673),(3,7674),(14,7675),(1,7678),(24,7679),(8,7686),(8,7690),(1,7692),(2,7693),(0,7694),(29,7695),(4,7699),(2,7700),(2,7701),(2,7702),(2,7703),(8,7705),(15,7707),(1,7710),(4,7712),(11,7713),(5,7715),(12,7717),(13,7721),(25,7722),(10,7729),(0,7731),(1,7732),(42,7733),(1,7739),(0,7740),(10,7741),(11,7745),(0,7749),(16,7750),(7,7755),(11,7758),(10,7761),(22,7763),(10,7765),(0,7766),(21,7767),(4,7772),(5,7775),(5,7779),(3,7781),(5,7783),(17,7784),(8,7788),(4,7791),(0,7792),(42,7793),(4,7801),(1,7802),(18,7803),(7,7805),(5,7807),(0,7809),(7,7810),(14,7813),(3,7821),(14,7823),(13,7824),(0,7826),(0,7827),(49,7828),(14,7836),(15,7840),(10,7843),(16,7849),(1,7850),(7,7851),(32,7852),(20,7861),(9,7865),(0,7868),(5,7869),(3,7869),(1,7871),(34,7872),(1,7880),(1,7881),(27,7882),(13,7887),(5,7894),(2,7894),(45,7896),(3,7905),(12,7906),(1,7910),(6,7911),(11,7913),(9,7917),(5,7920),(4,7921),(71,7923),(12,7936),(18,7938),(5,7942),(1,7944),(25,7945),(27,7947),(3,7958),(11,7959),(76,7965),(7,7984),(14,7985),(3,7990),(60,7992),(6,8007),(3,8011),(74,8013),(14,8029),(2,8030),(11,8031),(71,8034),(7,8055),(85,8057),(1,8073),(6,8075),(26,8077),(67,8083),(73,8103),(11,8123),(9,8125),(95,8128),(0,8152)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(64,7290),(27,7305),(24,7311),(21,7322),(16,7326),(25,7331),(12,7336),(7,7340),(26,7342),(2,7352),(2,7354),(12,7355),(39,7360),(6,7364),(0,7365),(19,7366)]
private def wheel2048At0Caps := absTableU 2 27333 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27333 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(21,7367),(31,7373),(12,7378),(14,7382),(7,7387),(8,7390),(15,7393),(3,7398),(21,7400),(7,7403),(40,7405),(14,7414),(3,7416),(15,7419),(39,7426),(3,7434)]
private def wheel2048At16Caps := absTableU 2 27651 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27651 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(2,7435),(34,7437),(29,7440),(6,7446),(2,7448),(9,7449),(12,7451),(7,7454),(28,7456),(11,7464),(6,7467),(15,7469),(1,7472),(2,7473),(9,7474),(4,7477)]
private def wheel2048At32Caps := absTableU 2 27920 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27920 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(2,7479),(2,7480),(0,7481),(43,7483),(5,7490),(0,7491),(20,7492),(17,7497),(7,7498),(11,7500),(2,7505),(5,7508),(5,7509),(5,7511),(8,7514),(20,7517)]
private def wheel2048At48Caps := absTableU 2 28113 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28113 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(20,7519),(5,7525),(1,7527),(6,7528),(3,7530),(9,7531),(9,7534),(2,7536),(6,7537),(2,7539),(20,7540),(8,7545),(8,7546),(1,7547),(12,7548),(16,7551)]
private def wheel2048At64Caps := absTableU 2 28281 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28281 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(25,7555),(3,7561),(2,7562),(0,7563),(3,7564),(18,7565),(10,7570),(7,7573),(1,7574),(17,7575),(1,7580),(1,7581),(9,7582),(9,7585),(4,7589),(2,7591)]
private def wheel2048At80Caps := absTableU 2 28425 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28425 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(21,7592),(2,7596),(2,7598),(0,7599),(0,7600),(7,7601),(10,7604),(2,7605),(0,7606),(11,7607),(11,7608),(14,7610),(1,7613),(2,7614),(2,7615),(2,7616)]
private def wheel2048At96Caps := absTableU 2 28553 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28553 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(23,7617),(0,7619),(4,7621),(3,7622),(4,7623),(7,7625),(10,7628),(7,7631),(2,7634),(4,7635),(7,7637),(13,7642),(12,7645),(12,7647),(12,7649),(2,7652)]
private def wheel2048At112Caps := absTableU 2 28656 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28656 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(9,7653),(4,7654),(16,7656),(1,7662),(28,7663),(17,7664),(0,7666),(1,7667),(2,7669),(3,7670),(7,7671),(2,7673),(3,7674),(14,7675),(1,7678),(24,7679)]
private def wheel2048At128Caps := absTableU 2 28794 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28794 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(8,7686),(8,7690),(1,7692),(2,7693),(0,7694),(29,7695),(4,7699),(2,7700),(2,7701),(2,7702),(2,7703),(8,7705),(15,7707),(1,7710),(4,7712),(11,7713)]
private def wheel2048At144Caps := absTableU 2 28942 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28942 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(5,7715),(12,7717),(13,7721),(25,7722),(10,7729),(0,7731),(1,7732),(42,7733),(1,7739),(0,7740),(10,7741),(11,7745),(0,7749),(16,7750),(7,7755),(11,7758)]
private def wheel2048At160Caps := absTableU 2 29057 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29057 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(10,7761),(22,7763),(10,7765),(0,7766),(21,7767),(4,7772),(5,7775),(5,7779),(3,7781),(5,7783),(17,7784),(8,7788),(4,7791),(0,7792),(42,7793),(4,7801)]
private def wheel2048At176Caps := absTableU 2 29237 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29237 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(1,7802),(18,7803),(7,7805),(5,7807),(0,7809),(7,7810),(14,7813),(3,7821),(14,7823),(13,7824),(0,7826),(0,7827),(49,7828),(14,7836),(15,7840),(10,7843)]
private def wheel2048At192Caps := absTableU 2 29413 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29413 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(16,7849),(1,7850),(7,7851),(32,7852),(20,7861),(9,7865),(0,7868),(5,7869),(3,7869),(1,7871),(34,7872),(1,7880),(1,7881),(27,7882),(13,7887),(5,7894)]
private def wheel2048At208Caps := absTableU 2 29599 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29599 wheel2048At208Qs (by decide +kernel)
private def wheel2048At224Qs : List (ℕ×ℕ) := [(2,7894),(45,7896),(3,7905),(12,7906),(1,7910),(6,7911),(11,7913),(9,7917),(5,7920),(4,7921),(71,7923),(12,7936),(18,7938),(5,7942),(1,7944),(25,7945)]
private def wheel2048At224Caps := absTableU 2 29790 wheel2048At224Qs
private theorem wheel2048At224 : p109.wheel.CapTable wheel2048At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29790 wheel2048At224Qs (by decide +kernel)
private def wheel2048At240Qs : List (ℕ×ℕ) := [(27,7947),(3,7958),(11,7959),(76,7965),(7,7984),(14,7985),(3,7990),(60,7992),(6,8007),(3,8011),(74,8013),(14,8029),(2,8030),(11,8031),(71,8034),(7,8055)]
private def wheel2048At240Caps := absTableU 2 30036 wheel2048At240Qs
private theorem wheel2048At240 : p109.wheel.CapTable wheel2048At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30036 wheel2048At240Qs (by decide +kernel)
private def wheel2048At256Qs : List (ℕ×ℕ) := [(85,8057),(1,8073),(6,8075),(26,8077),(67,8083),(73,8103),(11,8123),(9,8125),(95,8128),(0,8152)]
private def wheel2048At256Caps := absTableU 2 30441 wheel2048At256Qs
private theorem wheel2048At256 : p109.wheel.CapTable wheel2048At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30441 wheel2048At256Qs (by decide +kernel)
def C2048 : List (ℕ×ℕ) := [wheel2048At0Caps,wheel2048At16Caps,wheel2048At32Caps,wheel2048At48Caps,wheel2048At64Caps,wheel2048At80Caps,wheel2048At96Caps,wheel2048At112Caps,wheel2048At128Caps,wheel2048At144Caps,wheel2048At160Caps,wheel2048At176Caps,wheel2048At192Caps,wheel2048At208Caps,wheel2048At224Caps,wheel2048At240Caps,wheel2048At256Caps].flatten
private theorem caps2048 : p109.wheel.CapTable C2048 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2048At0 item hit
  · exact wheel2048At16 item hit
  · exact wheel2048At32 item hit
  · exact wheel2048At48 item hit
  · exact wheel2048At64 item hit
  · exact wheel2048At80 item hit
  · exact wheel2048At96 item hit
  · exact wheel2048At112 item hit
  · exact wheel2048At128 item hit
  · exact wheel2048At144 item hit
  · exact wheel2048At160 item hit
  · exact wheel2048At176 item hit
  · exact wheel2048At192 item hit
  · exact wheel2048At208 item hit
  · exact wheel2048At224 item hit
  · exact wheel2048At240 item hit
  · exact wheel2048At256 item hit
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1235800967193000000 234941000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(35,6822),(29,6833),(3,6841),(17,6843),(7,6849),(6,6852),(30,6855),(2,6859),(55,6860),(0,6866),(8,6867),(50,6869),(3,6879),(6,6881),(28,6883),(28,6888),(4,6896),(3,6899),(32,6902),(2,6912),(8,6913),(0,6917),(20,6918),(28,6920),(6,6924),(4,6925),(26,6926),(17,6931),(5,6937),(2,6939),(17,6940),(33,6945),(11,6951),(2,6954),(3,6956),(0,6958),(18,6959),(5,6963),(19,6965),(3,6968),(20,6970),(17,6974),(1,6976),(18,6977),(17,6979),(4,6984),(1,6985),(4,6986),(20,6988),(1,6993),(0,6994),(41,6995),(17,7001),(7,7005),(10,7009),(0,7011),(6,7012),(6,7015),(12,7019),(38,7021),(0,7031),(4,7032),(3,7034),(35,7035),(4,7044),(1,7046),(7,7047),(10,7048),(10,7050),(12,7054),(3,7056),(4,7058),(0,7059),(2,7060),(15,7061),(4,7064),(7,7066),(6,7069),(12,7071),(6,7074),(2,7076),(4,7078),(9,7079),(15,7081),(23,7084),(7,7087),(6,7088),(2,7090),(1,7091),(1,7093),(6,7094),(27,7095),(1,7097),(17,7098),(11,7105),(2,7107),(0,7108),(1,7109),(14,7110),(16,7113),(6,7118),(5,7120),(12,7123),(14,7124),(1,7126),(2,7127),(2,7128),(2,7129),(3,7131),(3,7133),(2,7135),(33,7136),(6,7141),(0,7143),(4,7144),(5,7146),(1,7149),(12,7150),(23,7153),(2,7159),(1,7160),(5,7161),(6,7164),(4,7165),(6,7167),(5,7169),(13,7170),(0,7173),(1,7174),(2,7175),(9,7176),(7,7178),(11,7179),(16,7182),(15,7186),(2,7190),(6,7191),(4,7193),(11,7195),(6,7197),(4,7200),(36,7202),(4,7207),(2,7209),(2,7212),(9,7214),(20,7216),(2,7217),(10,7218),(5,7222),(8,7224),(4,7226),(4,7228),(1,7230),(3,7231),(13,7232),(10,7235),(2,7240),(13,7241),(4,7244),(8,7247),(42,7248),(17,7254),(11,7257),(4,7260),(8,7261),(14,7263),(2,7268),(6,7269),(1,7273),(0,7274),(0,7275),(30,7276),(7,7279),(14,7281),(18,7283),(3,7287),(32,7289),(0,7297),(2,7298),(24,7299),(2,7303),(16,7304),(12,7309),(5,7311),(2,7313),(4,7314),(2,7317),(6,7318),(0,7320),(59,7322),(10,7333),(6,7337),(5,7340),(0,7341),(3,7341),(0,7343),(4,7344),(2,7346),(6,7347),(63,7349),(2,7364),(7,7364),(22,7366),(7,7368),(25,7372),(17,7375),(0,7379),(1,7379),(8,7380),(1,7382),(0,7383),(11,7384),(26,7387),(31,7394),(38,7403),(1,7412),(9,7413),(18,7415),(7,7420),(7,7423),(11,7428),(2,7429),(11,7430),(10,7432),(41,7434),(5,7440),(46,7442),(26,7452),(6,7457),(5,7461),(13,7462),(0,7465),(38,7466),(13,7475),(18,7481),(73,7484),(12,7499),(16,7502),(2,7510),(3,7511),(15,7513),(47,7518),(86,7529),(19,7550),(27,7553),(9,7560),(29,7563),(88,7572),(69,7598),(17,7614),(0,7618)]
private def wheel2050At0Qs : List (ℕ×ℕ) := [(35,6822),(29,6833),(3,6841),(17,6843),(7,6849),(6,6852),(30,6855),(2,6859),(55,6860),(0,6866),(8,6867),(50,6869),(3,6879),(6,6881),(28,6883),(28,6888)]
private def wheel2050At0Caps := absTableU 2 25420 wheel2050At0Qs
private theorem wheel2050At0 : p109.wheel.CapTable wheel2050At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25420 wheel2050At0Qs (by decide +kernel)
private def wheel2050At16Qs : List (ℕ×ℕ) := [(4,6896),(3,6899),(32,6902),(2,6912),(8,6913),(0,6917),(20,6918),(28,6920),(6,6924),(4,6925),(26,6926),(17,6931),(5,6937),(2,6939),(17,6940),(33,6945)]
private def wheel2050At16Caps := absTableU 2 25743 wheel2050At16Qs
private theorem wheel2050At16 : p109.wheel.CapTable wheel2050At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25743 wheel2050At16Qs (by decide +kernel)
private def wheel2050At32Qs : List (ℕ×ℕ) := [(11,6951),(2,6954),(3,6956),(0,6958),(18,6959),(5,6963),(19,6965),(3,6968),(20,6970),(17,6974),(1,6976),(18,6977),(17,6979),(4,6984),(1,6985),(4,6986)]
private def wheel2050At32Caps := absTableU 2 25966 wheel2050At32Qs
private theorem wheel2050At32 : p109.wheel.CapTable wheel2050At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25966 wheel2050At32Qs (by decide +kernel)
private def wheel2050At48Qs : List (ℕ×ℕ) := [(20,6988),(1,6993),(0,6994),(41,6995),(17,7001),(7,7005),(10,7009),(0,7011),(6,7012),(6,7015),(12,7019),(38,7021),(0,7031),(4,7032),(3,7034),(35,7035)]
private def wheel2050At48Caps := absTableU 2 26125 wheel2050At48Qs
private theorem wheel2050At48 : p109.wheel.CapTable wheel2050At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26125 wheel2050At48Qs (by decide +kernel)
private def wheel2050At64Qs : List (ℕ×ℕ) := [(4,7044),(1,7046),(7,7047),(10,7048),(10,7050),(12,7054),(3,7056),(4,7058),(0,7059),(2,7060),(15,7061),(4,7064),(7,7066),(6,7069),(12,7071),(6,7074)]
private def wheel2050At64Caps := absTableU 2 26341 wheel2050At64Qs
private theorem wheel2050At64 : p109.wheel.CapTable wheel2050At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26341 wheel2050At64Qs (by decide +kernel)
private def wheel2050At80Qs : List (ℕ×ℕ) := [(2,7076),(4,7078),(9,7079),(15,7081),(23,7084),(7,7087),(6,7088),(2,7090),(1,7091),(1,7093),(6,7094),(27,7095),(1,7097),(17,7098),(11,7105),(2,7107)]
private def wheel2050At80Caps := absTableU 2 26460 wheel2050At80Qs
private theorem wheel2050At80 : p109.wheel.CapTable wheel2050At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26460 wheel2050At80Qs (by decide +kernel)
private def wheel2050At96Qs : List (ℕ×ℕ) := [(0,7108),(1,7109),(14,7110),(16,7113),(6,7118),(5,7120),(12,7123),(14,7124),(1,7126),(2,7127),(2,7128),(2,7129),(3,7131),(3,7133),(2,7135),(33,7136)]
private def wheel2050At96Caps := absTableU 2 26610 wheel2050At96Qs
private theorem wheel2050At96 : p109.wheel.CapTable wheel2050At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26610 wheel2050At96Qs (by decide +kernel)
private def wheel2050At112Qs : List (ℕ×ℕ) := [(6,7141),(0,7143),(4,7144),(5,7146),(1,7149),(12,7150),(23,7153),(2,7159),(1,7160),(5,7161),(6,7164),(4,7165),(6,7167),(5,7169),(13,7170),(0,7173)]
private def wheel2050At112Caps := absTableU 2 26742 wheel2050At112Qs
private theorem wheel2050At112 : p109.wheel.CapTable wheel2050At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26742 wheel2050At112Qs (by decide +kernel)
private def wheel2050At128Qs : List (ℕ×ℕ) := [(1,7174),(2,7175),(9,7176),(7,7178),(11,7179),(16,7182),(15,7186),(2,7190),(6,7191),(4,7193),(11,7195),(6,7197),(4,7200),(36,7202),(4,7207),(2,7209)]
private def wheel2050At128Caps := absTableU 2 26851 wheel2050At128Qs
private theorem wheel2050At128 : p109.wheel.CapTable wheel2050At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26851 wheel2050At128Qs (by decide +kernel)
private def wheel2050At144Qs : List (ℕ×ℕ) := [(2,7212),(9,7214),(20,7216),(2,7217),(10,7218),(5,7222),(8,7224),(4,7226),(4,7228),(1,7230),(3,7231),(13,7232),(10,7235),(2,7240),(13,7241),(4,7244)]
private def wheel2050At144Caps := absTableU 2 27003 wheel2050At144Qs
private theorem wheel2050At144 : p109.wheel.CapTable wheel2050At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27003 wheel2050At144Qs (by decide +kernel)
private def wheel2050At160Qs : List (ℕ×ℕ) := [(8,7247),(42,7248),(17,7254),(11,7257),(4,7260),(8,7261),(14,7263),(2,7268),(6,7269),(1,7273),(0,7274),(0,7275),(30,7276),(7,7279),(14,7281),(18,7283)]
private def wheel2050At160Caps := absTableU 2 27129 wheel2050At160Qs
private theorem wheel2050At160 : p109.wheel.CapTable wheel2050At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27129 wheel2050At160Qs (by decide +kernel)
private def wheel2050At176Qs : List (ℕ×ℕ) := [(3,7287),(32,7289),(0,7297),(2,7298),(24,7299),(2,7303),(16,7304),(12,7309),(5,7311),(2,7313),(4,7314),(2,7317),(6,7318),(0,7320),(59,7322),(10,7333)]
private def wheel2050At176Caps := absTableU 2 27327 wheel2050At176Qs
private theorem wheel2050At176 : p109.wheel.CapTable wheel2050At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27327 wheel2050At176Qs (by decide +kernel)
private def wheel2050At192Qs : List (ℕ×ℕ) := [(6,7337),(5,7340),(0,7341),(3,7341),(0,7343),(4,7344),(2,7346),(6,7347),(63,7349),(2,7364),(7,7364),(22,7366),(7,7368),(25,7372),(17,7375),(0,7379)]
private def wheel2050At192Caps := absTableU 2 27522 wheel2050At192Qs
private theorem wheel2050At192 : p109.wheel.CapTable wheel2050At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27522 wheel2050At192Qs (by decide +kernel)
private def wheel2050At208Qs : List (ℕ×ℕ) := [(1,7379),(8,7380),(1,7382),(0,7383),(11,7384),(26,7387),(31,7394),(38,7403),(1,7412),(9,7413),(18,7415),(7,7420),(7,7423),(11,7428),(2,7429),(11,7430)]
private def wheel2050At208Caps := absTableU 2 27707 wheel2050At208Qs
private theorem wheel2050At208 : p109.wheel.CapTable wheel2050At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27707 wheel2050At208Qs (by decide +kernel)
private def wheel2050At224Qs : List (ℕ×ℕ) := [(10,7432),(41,7434),(5,7440),(46,7442),(26,7452),(6,7457),(5,7461),(13,7462),(0,7465),(38,7466),(13,7475),(18,7481),(73,7484),(12,7499),(16,7502),(2,7510)]
private def wheel2050At224Caps := absTableU 2 27905 wheel2050At224Qs
private theorem wheel2050At224 : p109.wheel.CapTable wheel2050At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27905 wheel2050At224Qs (by decide +kernel)
private def wheel2050At240Qs : List (ℕ×ℕ) := [(3,7511),(15,7513),(47,7518),(86,7529),(19,7550),(27,7553),(9,7560),(29,7563),(88,7572),(69,7598),(17,7614),(0,7618)]
private def wheel2050At240Caps := absTableU 2 28245 wheel2050At240Qs
private theorem wheel2050At240 : p109.wheel.CapTable wheel2050At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28245 wheel2050At240Qs (by decide +kernel)
def C2050 : List (ℕ×ℕ) := [wheel2050At0Caps,wheel2050At16Caps,wheel2050At32Caps,wheel2050At48Caps,wheel2050At64Caps,wheel2050At80Caps,wheel2050At96Caps,wheel2050At112Caps,wheel2050At128Caps,wheel2050At144Caps,wheel2050At160Caps,wheel2050At176Caps,wheel2050At192Caps,wheel2050At208Caps,wheel2050At224Caps,wheel2050At240Caps].flatten
private theorem caps2050 : p109.wheel.CapTable C2050 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2050At0 item hit
  · exact wheel2050At16 item hit
  · exact wheel2050At32 item hit
  · exact wheel2050At48 item hit
  · exact wheel2050At64 item hit
  · exact wheel2050At80 item hit
  · exact wheel2050At96 item hit
  · exact wheel2050At112 item hit
  · exact wheel2050At128 item hit
  · exact wheel2050At144 item hit
  · exact wheel2050At160 item hit
  · exact wheel2050At176 item hit
  · exact wheel2050At192 item hit
  · exact wheel2050At208 item hit
  · exact wheel2050At224 item hit
  · exact wheel2050At240 item hit
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1233353218800000000 234414000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p109.wheel.CapTable C2050 := caps2050
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(68,6378),(57,6395),(6,6412),(2,6413),(67,6414),(4,6428),(3,6431),(70,6432),(9,6447),(14,6449),(44,6453),(1,6466),(2,6467),(0,6468),(8,6469),(21,6473),(36,6479),(4,6482),(1,6484),(4,6485),(7,6486),(10,6489),(26,6494),(1,6501),(18,6502),(8,6506),(16,6509),(9,6513),(2,6516),(9,6518),(22,6520),(2,6525),(1,6526),(3,6527),(4,6529),(17,6531),(4,6534),(9,6536),(14,6538),(6,6540),(5,6541),(1,6544),(8,6545),(3,6548),(4,6549),(12,6551),(11,6553),(1,6555),(11,6556),(8,6558),(30,6561),(1,6565),(4,6566),(7,6568),(5,6569),(14,6571),(17,6574),(2,6579),(7,6580),(5,6581),(11,6584),(9,6588),(4,6591),(11,6593),(12,6595),(1,6599),(3,6600),(2,6601),(10,6602),(2,6604),(9,6606),(1,6610),(6,6611),(1,6614),(26,6615),(5,6617),(12,6619),(2,6620),(1,6621),(2,6622),(12,6623),(3,6626),(1,6627),(5,6628),(1,6629),(9,6630),(4,6632),(2,6635),(0,6636),(4,6637),(3,6638),(4,6639),(6,6640),(11,6643),(1,6644),(8,6645),(2,6646),(0,6647),(14,6648),(5,6650),(7,6652),(2,6654),(5,6655),(2,6656),(6,6658),(6,6660),(13,6661),(8,6664),(7,6665),(5,6667),(1,6669),(0,6670),(4,6671),(2,6672),(11,6673),(5,6674),(4,6675),(1,6677),(41,6678),(0,6683),(13,6684),(0,6685),(2,6687),(2,6689),(2,6690),(2,6691),(26,6693),(5,6700),(9,6701),(6,6703),(0,6705),(11,6706),(6,6709),(6,6711),(0,6713),(19,6714),(8,6718),(3,6722),(18,6725),(0,6726),(13,6727),(10,6729),(5,6733),(16,6736),(14,6737),(3,6741),(8,6743),(1,6745),(0,6746),(4,6747),(6,6748),(16,6750),(3,6756),(16,6758),(2,6764),(5,6767),(3,6768),(6,6769),(12,6771),(9,6773),(1,6774),(9,6775),(4,6779),(3,6781),(19,6782),(3,6786),(22,6787),(0,6792),(10,6793),(2,6796),(5,6797),(0,6798),(2,6799),(4,6800),(7,6802),(1,6804),(6,6805),(7,6807),(8,6809),(17,6813),(0,6816),(13,6817),(13,6820),(0,6823),(1,6824),(6,6825),(2,6827),(6,6828),(4,6830),(4,6831),(1,6832),(0,6834),(11,6834),(4,6837),(1,6839),(10,6840),(1,6842),(4,6843),(12,6845),(7,6849),(1,6852),(4,6853),(12,6855),(9,6856),(1,6857),(5,6858),(2,6859),(6,6860),(1,6861),(23,6862),(23,6864),(9,6867),(0,6870),(10,6871),(22,6873),(18,6877),(4,6881),(8,6882),(0,6884),(17,6885),(2,6887),(26,6888),(4,6895),(2,6897),(2,6900),(14,6902),(4,6905),(1,6907),(77,6907),(7,6925),(11,6926),(6,6928),(7,6930),(2,6931),(2,6932),(0,6933),(5,6934),(5,6936),(19,6938),(4,6943),(52,6945),(20,6957),(5,6963),(19,6965),(3,6968),(8,6970),(10,6972),(0,6973),(17,6974),(16,6976),(44,6978),(11,6990),(23,6994),(36,6997),(22,7005),(2,7013),(16,7014),(42,7021),(0,7031),(36,7032),(42,7041),(29,7053),(7,7062),(27,7064),(10,7072),(41,7074),(81,7085),(41,7098),(39,7112),(0,7124)]
private def wheel2052At0Qs : List (ℕ×ℕ) := [(68,6378),(57,6395),(6,6412),(2,6413),(67,6414),(4,6428),(3,6431),(70,6432),(9,6447),(14,6449),(44,6453),(1,6466),(2,6467),(0,6468),(8,6469),(21,6473)]
private def wheel2052At0Caps := absTableU 2 23676 wheel2052At0Qs
private theorem wheel2052At0 : p109.wheel.CapTable wheel2052At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23676 wheel2052At0Qs (by decide +kernel)
private def wheel2052At16Qs : List (ℕ×ℕ) := [(36,6479),(4,6482),(1,6484),(4,6485),(7,6486),(10,6489),(26,6494),(1,6501),(18,6502),(8,6506),(16,6509),(9,6513),(2,6516),(9,6518),(22,6520),(2,6525)]
private def wheel2052At16Caps := absTableU 2 24068 wheel2052At16Qs
private theorem wheel2052At16 : p109.wheel.CapTable wheel2052At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24068 wheel2052At16Qs (by decide +kernel)
private def wheel2052At32Qs : List (ℕ×ℕ) := [(1,6526),(3,6527),(4,6529),(17,6531),(4,6534),(9,6536),(14,6538),(6,6540),(5,6541),(1,6544),(8,6545),(3,6548),(4,6549),(12,6551),(11,6553),(1,6555)]
private def wheel2052At32Caps := absTableU 2 24259 wheel2052At32Qs
private theorem wheel2052At32 : p109.wheel.CapTable wheel2052At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24259 wheel2052At32Qs (by decide +kernel)
private def wheel2052At48Qs : List (ℕ×ℕ) := [(11,6556),(8,6558),(30,6561),(1,6565),(4,6566),(7,6568),(5,6569),(14,6571),(17,6574),(2,6579),(7,6580),(5,6581),(11,6584),(9,6588),(4,6591),(11,6593)]
private def wheel2052At48Caps := absTableU 2 24378 wheel2052At48Qs
private theorem wheel2052At48 : p109.wheel.CapTable wheel2052At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24378 wheel2052At48Qs (by decide +kernel)
private def wheel2052At64Qs : List (ℕ×ℕ) := [(12,6595),(1,6599),(3,6600),(2,6601),(10,6602),(2,6604),(9,6606),(1,6610),(6,6611),(1,6614),(26,6615),(5,6617),(12,6619),(2,6620),(1,6621),(2,6622)]
private def wheel2052At64Caps := absTableU 2 24540 wheel2052At64Qs
private theorem wheel2052At64 : p109.wheel.CapTable wheel2052At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24540 wheel2052At64Qs (by decide +kernel)
private def wheel2052At80Qs : List (ℕ×ℕ) := [(12,6623),(3,6626),(1,6627),(5,6628),(1,6629),(9,6630),(4,6632),(2,6635),(0,6636),(4,6637),(3,6638),(4,6639),(6,6640),(11,6643),(1,6644),(8,6645)]
private def wheel2052At80Caps := absTableU 2 24651 wheel2052At80Qs
private theorem wheel2052At80 : p109.wheel.CapTable wheel2052At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24651 wheel2052At80Qs (by decide +kernel)
private def wheel2052At96Qs : List (ℕ×ℕ) := [(2,6646),(0,6647),(14,6648),(5,6650),(7,6652),(2,6654),(5,6655),(2,6656),(6,6658),(6,6660),(13,6661),(8,6664),(7,6665),(5,6667),(1,6669),(0,6670)]
private def wheel2052At96Caps := absTableU 2 24741 wheel2052At96Qs
private theorem wheel2052At96 : p109.wheel.CapTable wheel2052At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24741 wheel2052At96Qs (by decide +kernel)
private def wheel2052At112Qs : List (ℕ×ℕ) := [(4,6671),(2,6672),(11,6673),(5,6674),(4,6675),(1,6677),(41,6678),(0,6683),(13,6684),(0,6685),(2,6687),(2,6689),(2,6690),(2,6691),(26,6693),(5,6700)]
private def wheel2052At112Caps := absTableU 2 24840 wheel2052At112Qs
private theorem wheel2052At112 : p109.wheel.CapTable wheel2052At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24840 wheel2052At112Qs (by decide +kernel)
private def wheel2052At128Qs : List (ℕ×ℕ) := [(9,6701),(6,6703),(0,6705),(11,6706),(6,6709),(6,6711),(0,6713),(19,6714),(8,6718),(3,6722),(18,6725),(0,6726),(13,6727),(10,6729),(5,6733),(16,6736)]
private def wheel2052At128Caps := absTableU 2 24976 wheel2052At128Qs
private theorem wheel2052At128 : p109.wheel.CapTable wheel2052At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24976 wheel2052At128Qs (by decide +kernel)
private def wheel2052At144Qs : List (ℕ×ℕ) := [(14,6737),(3,6741),(8,6743),(1,6745),(0,6746),(4,6747),(6,6748),(16,6750),(3,6756),(16,6758),(2,6764),(5,6767),(3,6768),(6,6769),(12,6771),(9,6773)]
private def wheel2052At144Caps := absTableU 2 25122 wheel2052At144Qs
private theorem wheel2052At144 : p109.wheel.CapTable wheel2052At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25122 wheel2052At144Qs (by decide +kernel)
private def wheel2052At160Qs : List (ℕ×ℕ) := [(1,6774),(9,6775),(4,6779),(3,6781),(19,6782),(3,6786),(22,6787),(0,6792),(10,6793),(2,6796),(5,6797),(0,6798),(2,6799),(4,6800),(7,6802),(1,6804)]
private def wheel2052At160Caps := absTableU 2 25246 wheel2052At160Qs
private theorem wheel2052At160 : p109.wheel.CapTable wheel2052At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25246 wheel2052At160Qs (by decide +kernel)
private def wheel2052At176Qs : List (ℕ×ℕ) := [(6,6805),(7,6807),(8,6809),(17,6813),(0,6816),(13,6817),(13,6820),(0,6823),(1,6824),(6,6825),(2,6827),(6,6828),(4,6830),(4,6831),(1,6832),(0,6834)]
private def wheel2052At176Caps := absTableU 2 25354 wheel2052At176Qs
private theorem wheel2052At176 : p109.wheel.CapTable wheel2052At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25354 wheel2052At176Qs (by decide +kernel)
private def wheel2052At192Qs : List (ℕ×ℕ) := [(11,6834),(4,6837),(1,6839),(10,6840),(1,6842),(4,6843),(12,6845),(7,6849),(1,6852),(4,6853),(12,6855),(9,6856),(1,6857),(5,6858),(2,6859),(6,6860)]
private def wheel2052At192Caps := absTableU 2 25458 wheel2052At192Qs
private theorem wheel2052At192 : p109.wheel.CapTable wheel2052At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25458 wheel2052At192Qs (by decide +kernel)
private def wheel2052At208Qs : List (ℕ×ℕ) := [(1,6861),(23,6862),(23,6864),(9,6867),(0,6870),(10,6871),(22,6873),(18,6877),(4,6881),(8,6882),(0,6884),(17,6885),(2,6887),(26,6888),(4,6895),(2,6897)]
private def wheel2052At208Caps := absTableU 2 25564 wheel2052At208Qs
private theorem wheel2052At208 : p109.wheel.CapTable wheel2052At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25564 wheel2052At208Qs (by decide +kernel)
private def wheel2052At224Qs : List (ℕ×ℕ) := [(2,6900),(14,6902),(4,6905),(1,6907),(77,6907),(7,6925),(11,6926),(6,6928),(7,6930),(2,6931),(2,6932),(0,6933),(5,6934),(5,6936),(19,6938),(4,6943)]
private def wheel2052At224Caps := absTableU 2 25749 wheel2052At224Qs
private theorem wheel2052At224 : p109.wheel.CapTable wheel2052At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25749 wheel2052At224Qs (by decide +kernel)
private def wheel2052At240Qs : List (ℕ×ℕ) := [(52,6945),(20,6957),(5,6963),(19,6965),(3,6968),(8,6970),(10,6972),(0,6973),(17,6974),(16,6976),(44,6978),(11,6990),(23,6994),(36,6997),(22,7005),(2,7013)]
private def wheel2052At240Caps := absTableU 2 25931 wheel2052At240Qs
private theorem wheel2052At240 : p109.wheel.CapTable wheel2052At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25931 wheel2052At240Qs (by decide +kernel)
private def wheel2052At256Qs : List (ℕ×ℕ) := [(16,7014),(42,7021),(0,7031),(36,7032),(42,7041),(29,7053),(7,7062),(27,7064),(10,7072),(41,7074),(81,7085),(41,7098),(39,7112),(0,7124)]
private def wheel2052At256Caps := absTableU 2 26235 wheel2052At256Qs
private theorem wheel2052At256 : p109.wheel.CapTable wheel2052At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26235 wheel2052At256Qs (by decide +kernel)
def C2052 : List (ℕ×ℕ) := [wheel2052At0Caps,wheel2052At16Caps,wheel2052At32Caps,wheel2052At48Caps,wheel2052At64Caps,wheel2052At80Caps,wheel2052At96Caps,wheel2052At112Caps,wheel2052At128Caps,wheel2052At144Caps,wheel2052At160Caps,wheel2052At176Caps,wheel2052At192Caps,wheel2052At208Caps,wheel2052At224Caps,wheel2052At240Caps,wheel2052At256Caps].flatten
private theorem caps2052 : p109.wheel.CapTable C2052 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2052At0 item hit
  · exact wheel2052At16 item hit
  · exact wheel2052At32 item hit
  · exact wheel2052At48 item hit
  · exact wheel2052At64 item hit
  · exact wheel2052At80 item hit
  · exact wheel2052At96 item hit
  · exact wheel2052At112 item hit
  · exact wheel2052At128 item hit
  · exact wheel2052At144 item hit
  · exact wheel2052At160 item hit
  · exact wheel2052At176 item hit
  · exact wheel2052At192 item hit
  · exact wheel2052At208 item hit
  · exact wheel2052At224 item hit
  · exact wheel2052At240 item hit
  · exact wheel2052At256 item hit
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1229609568479000000 233888000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p109.wheel.CapTable C2052 := caps2052
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(59,5965),(2,5982),(81,5983),(5,5998),(41,6000),(23,6014),(4,6018),(9,6021),(26,6024),(7,6030),(33,6031),(7,6039),(11,6042),(0,6046),(1,6047),(1,6048),(53,6049),(1,6062),(2,6064),(13,6065),(23,6066),(24,6071),(4,6076),(9,6078),(4,6081),(5,6083),(15,6086),(22,6094),(0,6097),(30,6098),(15,6102),(2,6106),(3,6107),(8,6108),(8,6110),(32,6114),(1,6123),(11,6124),(0,6125),(5,6126),(10,6128),(4,6131),(18,6133),(8,6134),(1,6137),(2,6138),(7,6139),(5,6142),(5,6144),(5,6145),(19,6148),(10,6151),(7,6154),(3,6155),(7,6158),(9,6163),(18,6165),(3,6168),(4,6169),(9,6170),(4,6172),(11,6174),(4,6179),(1,6180),(20,6181),(1,6182),(0,6183),(1,6184),(5,6185),(14,6186),(0,6190),(1,6191),(7,6193),(1,6195),(5,6196),(18,6197),(1,6199),(5,6200),(2,6201),(1,6202),(4,6203),(7,6205),(14,6209),(1,6212),(20,6213),(5,6215),(0,6216),(4,6217),(8,6218),(1,6221),(8,6222),(6,6224),(2,6226),(2,6227),(15,6228),(8,6231),(11,6234),(5,6235),(0,6238),(1,6239),(2,6240),(16,6241),(2,6246),(1,6247),(9,6248),(0,6249),(3,6250),(19,6253),(10,6254),(9,6259),(1,6260),(14,6261),(2,6263),(26,6265),(15,6268),(5,6271),(4,6272),(2,6274),(1,6275),(21,6276),(3,6282),(29,6283),(5,6287),(2,6290),(2,6291),(1,6292),(8,6293),(3,6296),(5,6297),(25,6300),(2,6308),(9,6309),(2,6310),(13,6311),(3,6315),(34,6317),(14,6320),(2,6322),(2,6323),(2,6325),(2,6326),(6,6327),(26,6329),(19,6335),(23,6340),(2,6347),(0,6348),(4,6349),(21,6351),(14,6353),(7,6357),(1,6361),(15,6362),(1,6369),(6,6370),(30,6371),(10,6376),(0,6380),(32,6381),(13,6386),(0,6389),(1,6391),(0,6392),(20,6393),(5,6398),(10,6398),(0,6400),(5,6401),(4,6404),(28,6406),(14,6414),(10,6417),(7,6417),(32,6420),(9,6427),(10,6432),(5,6434),(3,6435),(1,6437),(1,6438),(26,6439),(15,6443),(15,6446),(10,6450),(12,6452),(17,6456),(10,6461),(3,6465),(9,6466),(5,6471),(16,6474),(3,6478),(52,6479),(3,6488),(26,6489),(31,6496),(4,6506),(5,6507),(27,6510),(13,6518),(23,6521),(7,6527),(1,6531),(31,6532),(21,6538),(7,6541),(9,6545),(4,6549),(68,6550),(0,6564),(11,6564),(47,6565),(5,6577),(7,6579),(11,6581),(62,6585),(8,6603),(3,6606),(49,6608),(11,6619),(74,6620),(75,6642),(0,6660)]
private def wheel2054At0Qs : List (ℕ×ℕ) := [(59,5965),(2,5982),(81,5983),(5,5998),(41,6000),(23,6014),(4,6018),(9,6021),(26,6024),(7,6030),(33,6031),(7,6039),(11,6042),(0,6046),(1,6047),(1,6048)]
private def wheel2054At0Caps := absTableU 2 22032 wheel2054At0Qs
private theorem wheel2054At0 : p109.wheel.CapTable wheel2054At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22032 wheel2054At0Qs (by decide +kernel)
private def wheel2054At16Qs : List (ℕ×ℕ) := [(53,6049),(1,6062),(2,6064),(13,6065),(23,6066),(24,6071),(4,6076),(9,6078),(4,6081),(5,6083),(15,6086),(22,6094),(0,6097),(30,6098),(15,6102),(2,6106)]
private def wheel2054At16Caps := absTableU 2 22358 wheel2054At16Qs
private theorem wheel2054At16 : p109.wheel.CapTable wheel2054At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22358 wheel2054At16Qs (by decide +kernel)
private def wheel2054At32Qs : List (ℕ×ℕ) := [(3,6107),(8,6108),(8,6110),(32,6114),(1,6123),(11,6124),(0,6125),(5,6126),(10,6128),(4,6131),(18,6133),(8,6134),(1,6137),(2,6138),(7,6139),(5,6142)]
private def wheel2054At32Caps := absTableU 2 22596 wheel2054At32Qs
private theorem wheel2054At32 : p109.wheel.CapTable wheel2054At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22596 wheel2054At32Qs (by decide +kernel)
private def wheel2054At48Qs : List (ℕ×ℕ) := [(5,6144),(5,6145),(19,6148),(10,6151),(7,6154),(3,6155),(7,6158),(9,6163),(18,6165),(3,6168),(4,6169),(9,6170),(4,6172),(11,6174),(4,6179),(1,6180)]
private def wheel2054At48Caps := absTableU 2 22735 wheel2054At48Qs
private theorem wheel2054At48 : p109.wheel.CapTable wheel2054At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22735 wheel2054At48Qs (by decide +kernel)
private def wheel2054At64Qs : List (ℕ×ℕ) := [(20,6181),(1,6182),(0,6183),(1,6184),(5,6185),(14,6186),(0,6190),(1,6191),(7,6193),(1,6195),(5,6196),(18,6197),(1,6199),(5,6200),(2,6201),(1,6202)]
private def wheel2054At64Caps := absTableU 2 22870 wheel2054At64Qs
private theorem wheel2054At64 : p109.wheel.CapTable wheel2054At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22870 wheel2054At64Qs (by decide +kernel)
private def wheel2054At80Qs : List (ℕ×ℕ) := [(4,6203),(7,6205),(14,6209),(1,6212),(20,6213),(5,6215),(0,6216),(4,6217),(8,6218),(1,6221),(8,6222),(6,6224),(2,6226),(2,6227),(15,6228),(8,6231)]
private def wheel2054At80Caps := absTableU 2 22968 wheel2054At80Qs
private theorem wheel2054At80 : p109.wheel.CapTable wheel2054At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22968 wheel2054At80Qs (by decide +kernel)
private def wheel2054At96Qs : List (ℕ×ℕ) := [(11,6234),(5,6235),(0,6238),(1,6239),(2,6240),(16,6241),(2,6246),(1,6247),(9,6248),(0,6249),(3,6250),(19,6253),(10,6254),(9,6259),(1,6260),(14,6261)]
private def wheel2054At96Caps := absTableU 2 23089 wheel2054At96Qs
private theorem wheel2054At96 : p109.wheel.CapTable wheel2054At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23089 wheel2054At96Qs (by decide +kernel)
private def wheel2054At112Qs : List (ℕ×ℕ) := [(2,6263),(26,6265),(15,6268),(5,6271),(4,6272),(2,6274),(1,6275),(21,6276),(3,6282),(29,6283),(5,6287),(2,6290),(2,6291),(1,6292),(8,6293),(3,6296)]
private def wheel2054At112Caps := absTableU 2 23208 wheel2054At112Qs
private theorem wheel2054At112 : p109.wheel.CapTable wheel2054At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23208 wheel2054At112Qs (by decide +kernel)
private def wheel2054At128Qs : List (ℕ×ℕ) := [(5,6297),(25,6300),(2,6308),(9,6309),(2,6310),(13,6311),(3,6315),(34,6317),(14,6320),(2,6322),(2,6323),(2,6325),(2,6326),(6,6327),(26,6329),(19,6335)]
private def wheel2054At128Caps := absTableU 2 23353 wheel2054At128Qs
private theorem wheel2054At128 : p109.wheel.CapTable wheel2054At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23353 wheel2054At128Qs (by decide +kernel)
private def wheel2054At144Qs : List (ℕ×ℕ) := [(23,6340),(2,6347),(0,6348),(4,6349),(21,6351),(14,6353),(7,6357),(1,6361),(15,6362),(1,6369),(6,6370),(30,6371),(10,6376),(0,6380),(32,6381),(13,6386)]
private def wheel2054At144Caps := absTableU 2 23535 wheel2054At144Qs
private theorem wheel2054At144 : p109.wheel.CapTable wheel2054At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23535 wheel2054At144Qs (by decide +kernel)
private def wheel2054At160Qs : List (ℕ×ℕ) := [(0,6389),(1,6391),(0,6392),(20,6393),(5,6398),(10,6398),(0,6400),(5,6401),(4,6404),(28,6406),(14,6414),(10,6417),(7,6417),(32,6420),(9,6427),(10,6432)]
private def wheel2054At160Caps := absTableU 2 23730 wheel2054At160Qs
private theorem wheel2054At160 : p109.wheel.CapTable wheel2054At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23730 wheel2054At160Qs (by decide +kernel)
private def wheel2054At176Qs : List (ℕ×ℕ) := [(5,6434),(3,6435),(1,6437),(1,6438),(26,6439),(15,6443),(15,6446),(10,6450),(12,6452),(17,6456),(10,6461),(3,6465),(9,6466),(5,6471),(16,6474),(3,6478)]
private def wheel2054At176Caps := absTableU 2 23901 wheel2054At176Qs
private theorem wheel2054At176 : p109.wheel.CapTable wheel2054At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23901 wheel2054At176Qs (by decide +kernel)
private def wheel2054At192Qs : List (ℕ×ℕ) := [(52,6479),(3,6488),(26,6489),(31,6496),(4,6506),(5,6507),(27,6510),(13,6518),(23,6521),(7,6527),(1,6531),(31,6532),(21,6538),(7,6541),(9,6545),(4,6549)]
private def wheel2054At192Caps := absTableU 2 24068 wheel2054At192Qs
private theorem wheel2054At192 : p109.wheel.CapTable wheel2054At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24068 wheel2054At192Qs (by decide +kernel)
private def wheel2054At208Qs : List (ℕ×ℕ) := [(68,6550),(0,6564),(11,6564),(47,6565),(5,6577),(7,6579),(11,6581),(62,6585),(8,6603),(3,6606),(49,6608),(11,6619),(74,6620),(75,6642),(0,6660)]
private def wheel2054At208Caps := absTableU 2 24348 wheel2054At208Qs
private theorem wheel2054At208 : p109.wheel.CapTable wheel2054At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24348 wheel2054At208Qs (by decide +kernel)
def C2054 : List (ℕ×ℕ) := [wheel2054At0Caps,wheel2054At16Caps,wheel2054At32Caps,wheel2054At48Caps,wheel2054At64Caps,wheel2054At80Caps,wheel2054At96Caps,wheel2054At112Caps,wheel2054At128Caps,wheel2054At144Caps,wheel2054At160Caps,wheel2054At176Caps,wheel2054At192Caps,wheel2054At208Caps].flatten
private theorem caps2054 : p109.wheel.CapTable C2054 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2054At0 item hit
  · exact wheel2054At16 item hit
  · exact wheel2054At32 item hit
  · exact wheel2054At48 item hit
  · exact wheel2054At64 item hit
  · exact wheel2054At80 item hit
  · exact wheel2054At96 item hit
  · exact wheel2054At112 item hit
  · exact wheel2054At128 item hit
  · exact wheel2054At144 item hit
  · exact wheel2054At160 item hit
  · exact wheel2054At176 item hit
  · exact wheel2054At192 item hit
  · exact wheel2054At208 item hit
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1226406084577000000 233363000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p109.wheel.CapTable C2054 := caps2054
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(35,5576),(3,5588),(29,5591),(28,5598),(2,5606),(17,5608),(8,5612),(17,5614),(6,5616),(16,5618),(0,5621),(11,5622),(12,5627),(3,5629),(10,5630),(1,5634),(5,5635),(14,5637),(10,5638),(2,5642),(5,5644),(17,5645),(3,5648),(18,5649),(1,5652),(14,5653),(1,5656),(1,5657),(15,5658),(15,5661),(5,5666),(10,5668),(9,5670),(2,5671),(9,5672),(4,5674),(7,5675),(4,5679),(12,5680),(30,5683),(13,5686),(3,5690),(7,5691),(4,5695),(2,5696),(8,5698),(10,5702),(6,5705),(7,5708),(11,5710),(1,5713),(0,5715),(19,5716),(8,5717),(8,5719),(0,5721),(2,5722),(1,5723),(14,5724),(2,5727),(26,5729),(2,5730),(0,5731),(1,5732),(9,5734),(1,5735),(6,5737),(4,5740),(6,5742),(1,5745),(9,5746),(1,5748),(5,5749),(15,5750),(2,5753),(1,5754),(5,5756),(0,5757),(2,5758),(17,5759),(1,5760),(0,5761),(11,5762),(7,5764),(11,5765),(0,5767),(10,5768),(0,5770),(28,5771),(11,5776),(5,5777),(4,5780),(13,5782),(13,5784),(5,5787),(5,5790),(6,5792),(4,5795),(0,5796),(15,5797),(6,5800),(18,5802),(1,5805),(12,5806),(8,5808),(0,5811),(10,5812),(1,5814),(9,5815),(1,5817),(6,5818),(4,5819),(6,5820),(2,5821),(14,5823),(4,5827),(4,5829),(6,5830),(18,5832),(7,5837),(12,5839),(4,5841),(0,5843),(2,5844),(1,5845),(1,5846),(6,5847),(0,5848),(2,5849),(1,5850),(14,5851),(9,5856),(10,5859),(5,5860),(24,5863),(1,5864),(2,5865),(6,5866),(4,5870),(15,5871),(11,5874),(2,5881),(13,5882),(33,5887),(1,5890),(5,5891),(10,5892),(10,5895),(12,5897),(3,5901),(11,5904),(6,5906),(2,5907),(6,5908),(2,5911),(1,5912),(20,5913),(1,5915),(14,5917),(2,5925),(2,5926),(7,5927),(3,5928),(6,5930),(1,5931),(41,5932),(4,5938),(5,5939),(22,5941),(7,5943),(0,5945),(2,5946),(1,5948),(7,5949),(1,5950),(4,5951),(2,5953),(0,5955),(7,5956),(2,5957),(19,5958),(6,5962),(25,5965),(9,5973),(2,5974),(2,5976),(6,5978),(17,5979),(13,5984),(16,5985),(10,5987),(16,5989),(6,5991),(0,5993),(4,5994),(17,5996),(8,6002),(4,6003),(11,6004),(9,6009),(8,6014),(28,6015),(0,6023),(16,6024),(3,6027),(15,6029),(0,6032),(14,6033),(0,6036),(13,6037),(5,6038),(14,6041),(2,6046),(12,6048),(31,6050),(6,6057),(5,6061),(2,6064),(19,6065),(3,6068),(34,6068),(6,6074),(16,6077),(4,6083),(7,6085),(5,6089),(7,6092),(38,6095),(6,6100),(19,6101),(23,6106),(20,6113),(3,6117),(4,6119),(17,6120),(45,6125),(6,6136),(52,6138),(6,6152),(1,6154),(8,6155),(8,6156),(47,6163),(2,6172),(67,6174),(0,6190),(61,6191),(7,6207),(69,6210),(0,6226)]
private def wheel2056At0Qs : List (ℕ×ℕ) := [(35,5576),(3,5588),(29,5591),(28,5598),(2,5606),(17,5608),(8,5612),(17,5614),(6,5616),(16,5618),(0,5621),(11,5622),(12,5627),(3,5629),(10,5630),(1,5634)]
private def wheel2056At0Caps := absTableU 2 20481 wheel2056At0Qs
private theorem wheel2056At0 : p109.wheel.CapTable wheel2056At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20481 wheel2056At0Qs (by decide +kernel)
private def wheel2056At16Qs : List (ℕ×ℕ) := [(5,5635),(14,5637),(10,5638),(2,5642),(5,5644),(17,5645),(3,5648),(18,5649),(1,5652),(14,5653),(1,5656),(1,5657),(15,5658),(15,5661),(5,5666),(10,5668)]
private def wheel2056At16Caps := absTableU 2 20695 wheel2056At16Qs
private theorem wheel2056At16 : p109.wheel.CapTable wheel2056At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20695 wheel2056At16Qs (by decide +kernel)
private def wheel2056At32Qs : List (ℕ×ℕ) := [(9,5670),(2,5671),(9,5672),(4,5674),(7,5675),(4,5679),(12,5680),(30,5683),(13,5686),(3,5690),(7,5691),(4,5695),(2,5696),(8,5698),(10,5702),(6,5705)]
private def wheel2056At32Caps := absTableU 2 20847 wheel2056At32Qs
private theorem wheel2056At32 : p109.wheel.CapTable wheel2056At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20847 wheel2056At32Qs (by decide +kernel)
private def wheel2056At48Qs : List (ℕ×ℕ) := [(7,5708),(11,5710),(1,5713),(0,5715),(19,5716),(8,5717),(8,5719),(0,5721),(2,5722),(1,5723),(14,5724),(2,5727),(26,5729),(2,5730),(0,5731),(1,5732)]
private def wheel2056At48Caps := absTableU 2 20993 wheel2056At48Qs
private theorem wheel2056At48 : p109.wheel.CapTable wheel2056At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20993 wheel2056At48Qs (by decide +kernel)
private def wheel2056At64Qs : List (ℕ×ℕ) := [(9,5734),(1,5735),(6,5737),(4,5740),(6,5742),(1,5745),(9,5746),(1,5748),(5,5749),(15,5750),(2,5753),(1,5754),(5,5756),(0,5757),(2,5758),(17,5759)]
private def wheel2056At64Caps := absTableU 2 21111 wheel2056At64Qs
private theorem wheel2056At64 : p109.wheel.CapTable wheel2056At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21111 wheel2056At64Qs (by decide +kernel)
private def wheel2056At80Qs : List (ℕ×ℕ) := [(1,5760),(0,5761),(11,5762),(7,5764),(11,5765),(0,5767),(10,5768),(0,5770),(28,5771),(11,5776),(5,5777),(4,5780),(13,5782),(13,5784),(5,5787),(5,5790)]
private def wheel2056At80Caps := absTableU 2 21211 wheel2056At80Qs
private theorem wheel2056At80 : p109.wheel.CapTable wheel2056At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21211 wheel2056At80Qs (by decide +kernel)
private def wheel2056At96Qs : List (ℕ×ℕ) := [(6,5792),(4,5795),(0,5796),(15,5797),(6,5800),(18,5802),(1,5805),(12,5806),(8,5808),(0,5811),(10,5812),(1,5814),(9,5815),(1,5817),(6,5818),(4,5819)]
private def wheel2056At96Caps := absTableU 2 21351 wheel2056At96Qs
private theorem wheel2056At96 : p109.wheel.CapTable wheel2056At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21351 wheel2056At96Qs (by decide +kernel)
private def wheel2056At112Qs : List (ℕ×ℕ) := [(6,5820),(2,5821),(14,5823),(4,5827),(4,5829),(6,5830),(18,5832),(7,5837),(12,5839),(4,5841),(0,5843),(2,5844),(1,5845),(1,5846),(6,5847),(0,5848)]
private def wheel2056At112Caps := absTableU 2 21468 wheel2056At112Qs
private theorem wheel2056At112 : p109.wheel.CapTable wheel2056At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21468 wheel2056At112Qs (by decide +kernel)
private def wheel2056At128Qs : List (ℕ×ℕ) := [(2,5849),(1,5850),(14,5851),(9,5856),(10,5859),(5,5860),(24,5863),(1,5864),(2,5865),(6,5866),(4,5870),(15,5871),(11,5874),(2,5881),(13,5882),(33,5887)]
private def wheel2056At128Caps := absTableU 2 21571 wheel2056At128Qs
private theorem wheel2056At128 : p109.wheel.CapTable wheel2056At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21571 wheel2056At128Qs (by decide +kernel)
private def wheel2056At144Qs : List (ℕ×ℕ) := [(1,5890),(5,5891),(10,5892),(10,5895),(12,5897),(3,5901),(11,5904),(6,5906),(2,5907),(6,5908),(2,5911),(1,5912),(20,5913),(1,5915),(14,5917),(2,5925)]
private def wheel2056At144Caps := absTableU 2 21739 wheel2056At144Qs
private theorem wheel2056At144 : p109.wheel.CapTable wheel2056At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21739 wheel2056At144Qs (by decide +kernel)
private def wheel2056At160Qs : List (ℕ×ℕ) := [(2,5926),(7,5927),(3,5928),(6,5930),(1,5931),(41,5932),(4,5938),(5,5939),(22,5941),(7,5943),(0,5945),(2,5946),(1,5948),(7,5949),(1,5950),(4,5951)]
private def wheel2056At160Caps := absTableU 2 21861 wheel2056At160Qs
private theorem wheel2056At160 : p109.wheel.CapTable wheel2056At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21861 wheel2056At160Qs (by decide +kernel)
private def wheel2056At176Qs : List (ℕ×ℕ) := [(2,5953),(0,5955),(7,5956),(2,5957),(19,5958),(6,5962),(25,5965),(9,5973),(2,5974),(2,5976),(6,5978),(17,5979),(13,5984),(16,5985),(10,5987),(16,5989)]
private def wheel2056At176Caps := absTableU 2 21990 wheel2056At176Qs
private theorem wheel2056At176 : p109.wheel.CapTable wheel2056At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21990 wheel2056At176Qs (by decide +kernel)
private def wheel2056At192Qs : List (ℕ×ℕ) := [(6,5991),(0,5993),(4,5994),(17,5996),(8,6002),(4,6003),(11,6004),(9,6009),(8,6014),(28,6015),(0,6023),(16,6024),(3,6027),(15,6029),(0,6032),(14,6033)]
private def wheel2056At192Caps := absTableU 2 22158 wheel2056At192Qs
private theorem wheel2056At192 : p109.wheel.CapTable wheel2056At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22158 wheel2056At192Qs (by decide +kernel)
private def wheel2056At208Qs : List (ℕ×ℕ) := [(0,6036),(13,6037),(5,6038),(14,6041),(2,6046),(12,6048),(31,6050),(6,6057),(5,6061),(2,6064),(19,6065),(3,6068),(34,6068),(6,6074),(16,6077),(4,6083)]
private def wheel2056At208Caps := absTableU 2 22317 wheel2056At208Qs
private theorem wheel2056At208 : p109.wheel.CapTable wheel2056At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22317 wheel2056At208Qs (by decide +kernel)
private def wheel2056At224Qs : List (ℕ×ℕ) := [(7,6085),(5,6089),(7,6092),(38,6095),(6,6100),(19,6101),(23,6106),(20,6113),(3,6117),(4,6119),(17,6120),(45,6125),(6,6136),(52,6138),(6,6152),(1,6154)]
private def wheel2056At224Caps := absTableU 2 22505 wheel2056At224Qs
private theorem wheel2056At224 : p109.wheel.CapTable wheel2056At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22505 wheel2056At224Qs (by decide +kernel)
private def wheel2056At240Qs : List (ℕ×ℕ) := [(8,6155),(8,6156),(47,6163),(2,6172),(67,6174),(0,6190),(61,6191),(7,6207),(69,6210),(0,6226)]
private def wheel2056At240Caps := absTableU 2 22780 wheel2056At240Qs
private theorem wheel2056At240 : p109.wheel.CapTable wheel2056At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22780 wheel2056At240Qs (by decide +kernel)
def C2056 : List (ℕ×ℕ) := [wheel2056At0Caps,wheel2056At16Caps,wheel2056At32Caps,wheel2056At48Caps,wheel2056At64Caps,wheel2056At80Caps,wheel2056At96Caps,wheel2056At112Caps,wheel2056At128Caps,wheel2056At144Caps,wheel2056At160Caps,wheel2056At176Caps,wheel2056At192Caps,wheel2056At208Caps,wheel2056At224Caps,wheel2056At240Caps].flatten
private theorem caps2056 : p109.wheel.CapTable C2056 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2056At0 item hit
  · exact wheel2056At16 item hit
  · exact wheel2056At32 item hit
  · exact wheel2056At48 item hit
  · exact wheel2056At64 item hit
  · exact wheel2056At80 item hit
  · exact wheel2056At96 item hit
  · exact wheel2056At112 item hit
  · exact wheel2056At128 item hit
  · exact wheel2056At144 item hit
  · exact wheel2056At160 item hit
  · exact wheel2056At176 item hit
  · exact wheel2056At192 item hit
  · exact wheel2056At208 item hit
  · exact wheel2056At224 item hit
  · exact wheel2056At240 item hit
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1222369802669000000 232840000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p109.wheel.CapTable C2056 := caps2056
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(54,5218),(10,5232),(48,5233),(14,5246),(46,5251),(0,5260),(5,5261),(14,5263),(37,5268),(13,5274),(9,5277),(8,5279),(14,5282),(0,5287),(14,5289),(10,5292),(20,5297),(8,5301),(2,5303),(0,5304),(14,5305),(4,5309),(18,5311),(4,5314),(17,5317),(0,5320),(29,5321),(3,5326),(1,5329),(4,5330),(0,5332),(1,5333),(17,5334),(11,5337),(8,5342),(2,5343),(12,5344),(3,5346),(13,5347),(1,5352),(8,5353),(0,5356),(2,5357),(6,5358),(1,5361),(8,5362),(14,5363),(11,5367),(1,5368),(5,5369),(13,5370),(7,5372),(1,5375),(1,5376),(1,5377),(14,5378),(2,5380),(2,5381),(11,5383),(1,5384),(5,5385),(7,5388),(7,5390),(3,5393),(7,5395),(10,5398),(3,5399),(3,5401),(1,5403),(0,5404),(3,5405),(2,5406),(3,5407),(1,5408),(3,5409),(4,5410),(14,5411),(1,5412),(2,5413),(6,5414),(2,5415),(0,5416),(11,5417),(1,5419),(0,5420),(1,5421),(4,5423),(4,5424),(1,5425),(0,5426),(5,5427),(17,5428),(1,5429),(0,5430),(16,5431),(0,5433),(3,5434),(2,5435),(1,5436),(1,5437),(3,5438),(14,5439),(2,5440),(19,5441),(6,5443),(1,5445),(2,5446),(1,5447),(3,5448),(7,5449),(3,5450),(7,5451),(1,5455),(1,5456),(2,5457),(11,5459),(3,5460),(0,5461),(0,5462),(11,5463),(0,5466),(5,5467),(2,5471),(5,5473),(4,5474),(0,5475),(35,5477),(7,5481),(2,5482),(3,5483),(2,5485),(1,5486),(6,5487),(16,5490),(3,5491),(4,5492),(27,5494),(11,5500),(2,5502),(2,5503),(7,5505),(2,5507),(0,5508),(2,5509),(2,5510),(13,5512),(4,5514),(1,5517),(20,5518),(4,5521),(2,5522),(8,5524),(0,5527),(20,5528),(14,5532),(4,5533),(3,5536),(7,5537),(5,5539),(3,5541),(4,5542),(7,5544),(9,5547),(0,5548),(17,5549),(1,5552),(8,5553),(0,5556),(21,5557),(4,5563),(2,5565),(2,5566),(1,5568),(16,5569),(14,5570),(6,5572),(24,5573),(2,5579),(2,5580),(4,5582),(0,5583),(12,5584),(2,5586),(9,5587),(6,5593),(14,5594),(5,5596),(7,5599),(2,5600),(18,5601),(1,5608),(0,5609),(18,5611),(6,5614),(10,5616),(6,5617),(0,5618),(7,5619),(14,5621),(7,5623),(17,5626),(3,5631),(0,5632),(2,5633),(4,5634),(3,5635),(2,5637),(22,5638),(0,5641),(22,5642),(17,5649),(1,5652),(17,5653),(7,5656),(2,5657),(13,5658),(5,5662),(5,5664),(2,5667),(33,5668),(12,5674),(17,5677),(37,5683),(1,5688),(3,5689),(0,5690),(16,5691),(12,5695),(1,5700),(25,5701),(4,5711),(46,5713),(10,5722),(5,5725),(7,5728),(3,5729),(5,5730),(42,5733),(1,5739),(30,5741),(23,5752),(4,5757),(3,5760),(5,5761),(53,5763),(3,5774),(48,5776),(8,5783),(5,5787),(63,5790),(64,5807),(0,5822)]
def C2058 := absTableU 2 19065 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1219663356505000000 232319000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19065 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux214LightWAt1916t2302Part8
end
section
namespace ClosedCusp.Aux214LightWAt1916t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow28At7Over125Curve13Over10Window214To215Span6Stop780 Aux214WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(33,4880),(10,4890),(20,4893),(17,4899),(21,4901),(13,4906),(9,4907),(12,4912),(10,4916),(7,4919),(18,4923),(1,4925),(2,4926),(11,4928),(20,4932),(12,4935),(2,4937),(2,4938),(14,4939),(20,4945),(1,4950),(6,4951),(17,4952),(1,4953),(28,4954),(4,4959),(1,4960),(8,4961),(2,4965),(32,4966),(0,4972),(10,4973),(9,4977),(1,4979),(17,4980),(10,4983),(3,4985),(5,4986),(23,4988),(7,4994),(6,4995),(0,4998),(4,4999),(26,5002),(17,5005),(1,5011),(2,5012),(4,5013),(1,5014),(2,5015),(18,5016),(4,5020),(9,5021),(4,5024),(9,5025),(14,5028),(5,5030),(3,5032),(6,5034),(3,5035),(8,5037),(5,5039),(1,5040),(2,5043),(6,5044),(1,5047),(0,5050),(10,5051),(3,5052),(10,5054),(0,5056),(1,5057),(12,5058),(1,5059),(19,5060),(2,5063),(6,5064),(1,5066),(15,5068),(0,5071),(4,5072),(0,5073),(2,5074),(10,5075),(0,5078),(2,5079),(1,5080),(7,5082),(1,5083),(1,5084),(22,5085),(1,5086),(4,5087),(0,5088),(2,5089),(10,5090),(3,5092),(4,5094),(1,5095),(7,5096),(1,5097),(4,5098),(7,5099),(7,5100),(2,5102),(11,5103),(9,5105),(5,5108),(9,5110),(27,5113),(7,5115),(6,5118),(1,5121),(7,5122),(7,5125),(0,5126),(8,5127),(2,5128),(7,5129),(3,5132),(1,5135),(9,5136),(31,5139),(0,5145),(7,5146),(0,5147),(4,5148),(2,5149),(2,5150),(2,5152),(0,5154),(7,5155),(16,5156),(13,5160),(13,5161),(6,5163),(13,5165),(6,5168),(1,5170),(6,5171),(5,5174),(1,5176),(9,5177),(4,5181),(17,5182),(12,5185),(13,5189),(0,5192),(5,5193),(2,5195),(2,5196),(1,5197),(14,5198),(2,5200),(12,5201),(1,5202),(3,5203),(6,5206),(2,5208),(21,5209),(0,5214),(16,5215),(2,5218),(1,5219),(17,5220),(12,5226),(2,5227),(3,5228),(16,5230),(5,5233),(3,5233),(13,5234),(9,5237),(7,5239),(5,5242),(6,5244),(1,5246),(12,5247),(22,5251),(4,5254),(11,5256),(4,5258),(2,5259),(16,5261),(0,5265),(1,5266),(34,5267),(3,5273),(8,5274),(9,5276),(19,5278),(13,5285),(10,5290),(7,5292),(3,5295),(19,5298),(14,5301),(4,5306),(2,5307),(24,5308),(5,5312),(18,5315),(1,5319),(30,5320),(25,5326),(9,5336),(4,5338),(15,5340),(17,5345),(1,5348),(6,5350),(26,5351),(31,5362),(12,5368),(20,5371),(5,5375),(18,5378),(37,5382),(20,5393),(11,5399),(11,5404),(34,5408),(58,5415),(29,5429),(29,5436),(0,5442)]
def C2060 := absTableU 2 17724 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1216074527264000000 231799000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17724 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(49,4561),(8,4573),(25,4576),(9,4585),(17,4588),(13,4592),(20,4597),(27,4601),(1,4607),(2,4608),(13,4609),(14,4614),(18,4620),(8,4622),(18,4625),(2,4628),(4,4630),(11,4632),(2,4634),(23,4636),(8,4642),(3,4644),(17,4646),(5,4651),(5,4653),(1,4654),(9,4655),(2,4658),(0,4659),(1,4660),(2,4662),(10,4663),(2,4664),(17,4665),(21,4666),(10,4671),(9,4673),(1,4676),(6,4677),(1,4680),(6,4681),(1,4682),(2,4683),(2,4684),(10,4686),(4,4688),(1,4689),(5,4690),(8,4693),(0,4696),(2,4697),(18,4698),(1,4700),(1,4701),(10,4702),(18,4704),(8,4706),(1,4708),(9,4709),(6,4711),(7,4712),(2,4713),(11,4714),(0,4716),(10,4717),(0,4719),(2,4720),(16,4721),(2,4724),(0,4727),(8,4728),(1,4729),(1,4730),(16,4731),(2,4733),(13,4734),(2,4740),(2,4741),(6,4743),(19,4744),(0,4745),(4,4746),(2,4748),(2,4750),(3,4751),(7,4752),(2,4754),(0,4755),(3,4757),(12,4759),(2,4762),(8,4763),(0,4764),(11,4765),(1,4766),(4,4767),(1,4769),(14,4770),(5,4772),(2,4774),(2,4775),(1,4776),(8,4777),(10,4780),(6,4782),(2,4783),(8,4785),(20,4789),(1,4790),(2,4791),(7,4792),(1,4795),(12,4796),(1,4797),(0,4798),(3,4799),(6,4801),(2,4802),(2,4803),(11,4804),(1,4807),(9,4808),(1,4812),(17,4813),(6,4816),(2,4817),(7,4819),(9,4821),(7,4824),(3,4826),(4,4827),(19,4828),(2,4831),(1,4832),(17,4833),(2,4836),(11,4838),(1,4840),(12,4841),(2,4847),(15,4848),(4,4855),(5,4857),(0,4858),(1,4859),(8,4860),(2,4861),(13,4863),(2,4866),(21,4867),(0,4873),(1,4874),(2,4875),(14,4877),(2,4878),(6,4879),(4,4882),(5,4883),(6,4885),(2,4886),(5,4887),(2,4889),(10,4890),(12,4893),(4,4896),(2,4897),(1,4899),(15,4900),(0,4901),(11,4902),(1,4904),(6,4905),(13,4906),(0,4907),(7,4909),(0,4911),(3,4912),(16,4915),(8,4917),(1,4922),(11,4923),(0,4924),(7,4924),(2,4926),(17,4928),(17,4934),(4,4936),(11,4937),(9,4940),(2,4943),(17,4944),(9,4948),(20,4952),(2,4953),(16,4955),(12,4956),(2,4960),(1,4960),(0,4961),(43,4962),(3,4972),(37,4975),(0,4983),(9,4984),(3,4985),(9,4986),(19,4989),(23,4994),(2,5003),(35,5003),(4,5009),(9,5012),(0,5015),(20,5016),(32,5020),(41,5029),(7,5039),(2,5043),(0,5044),(54,5045),(43,5061),(8,5070),(1,5074),(54,5075),(0,5087)]
def C2062 := absTableU 2 16508 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1211705838456000000 231281000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16508 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2064
def qs2064 : List (ℕ×ℕ) := [(58,4266),(3,4277),(31,4279),(15,4288),(5,4294),(10,4297),(14,4300),(21,4303),(7,4309),(5,4311),(22,4312),(16,4317),(4,4322),(17,4323),(12,4329),(1,4332),(2,4334),(4,4335),(12,4338),(14,4340),(0,4343),(16,4344),(3,4345),(8,4347),(1,4348),(12,4349),(5,4353),(2,4355),(24,4357),(7,4362),(9,4366),(3,4367),(0,4368),(10,4369),(2,4374),(18,4375),(1,4378),(4,4379),(7,4380),(5,4382),(10,4383),(1,4386),(3,4387),(7,4388),(1,4390),(8,4391),(13,4393),(0,4397),(4,4398),(18,4399),(1,4403),(3,4404),(3,4405),(2,4406),(6,4407),(0,4409),(8,4410),(2,4411),(4,4412),(4,4413),(1,4415),(1,4416),(3,4417),(13,4418),(0,4421),(6,4422),(3,4423),(3,4425),(1,4426),(2,4427),(16,4428),(1,4430),(12,4431),(1,4432),(5,4433),(4,4434),(18,4436),(1,4438),(0,4439),(2,4440),(1,4441),(1,4443),(2,4444),(7,4445),(23,4448),(7,4451),(5,4452),(2,4454),(6,4455),(8,4456),(1,4457),(10,4458),(6,4460),(2,4462),(5,4463),(0,4465),(4,4466),(5,4468),(5,4469),(7,4472),(1,4475),(4,4476),(3,4477),(1,4479),(3,4480),(27,4482),(3,4485),(2,4486),(0,4488),(3,4489),(9,4490),(4,4491),(1,4493),(4,4494),(5,4495),(4,4496),(6,4497),(2,4501),(3,4504),(31,4506),(6,4508),(1,4509),(5,4510),(7,4513),(1,4515),(1,4516),(6,4517),(1,4518),(39,4519),(12,4525),(7,4528),(3,4532),(1,4533),(8,4535),(11,4537),(11,4540),(4,4542),(4,4543),(12,4544),(9,4549),(10,4550),(2,4551),(17,4552),(2,4557),(4,4559),(7,4561),(17,4563),(13,4568),(2,4570),(5,4571),(9,4572),(2,4576),(17,4578),(2,4583),(1,4584),(2,4585),(3,4587),(7,4588),(11,4589),(28,4591),(4,4598),(1,4600),(11,4601),(11,4603),(0,4605),(7,4606),(2,4609),(5,4610),(2,4611),(35,4613),(5,4622),(2,4624),(1,4625),(1,4626),(20,4626),(9,4631),(6,4633),(8,4636),(6,4637),(7,4640),(12,4642),(0,4646),(18,4648),(1,4652),(19,4653),(8,4658),(10,4663),(9,4664),(13,4666),(1,4668),(16,4669),(10,4671),(4,4673),(7,4675),(7,4678),(33,4681),(1,4691),(34,4692),(13,4700),(28,4704),(20,4708),(20,4713),(28,4716),(50,4724),(45,4738),(4,4750),(0,4752)]
def C2064 := absTableU 2 15355 qs2064
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1208215787393000000 230764000000 745057546000000
theorem paid2064 : PrimeHeightJob row job step2064 := by
  have caps : p97.wheel.CapTable C2064 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15355 qs2064 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2066
def qs2066 : List (ℕ×ℕ) := [(38,3990),(15,4000),(20,4005),(7,4011),(15,4015),(4,4020),(7,4021),(5,4024),(25,4027),(2,4031),(1,4032),(2,4033),(12,4034),(19,4037),(16,4042),(7,4045),(17,4047),(1,4050),(5,4051),(0,4052),(19,4053),(9,4059),(2,4063),(21,4064),(9,4067),(11,4068),(11,4072),(8,4074),(23,4075),(2,4081),(6,4082),(1,4085),(3,4086),(5,4087),(23,4089),(11,4093),(4,4095),(2,4097),(3,4098),(1,4100),(2,4101),(9,4102),(4,4105),(2,4106),(2,4109),(6,4111),(16,4113),(0,4116),(1,4117),(8,4118),(8,4120),(1,4121),(9,4122),(0,4124),(8,4125),(5,4127),(1,4128),(1,4129),(1,4130),(12,4131),(9,4134),(0,4137),(1,4138),(8,4139),(6,4141),(4,4143),(0,4144),(9,4146),(1,4148),(5,4149),(8,4151),(10,4153),(1,4154),(1,4155),(4,4156),(2,4158),(2,4160),(14,4161),(5,4162),(0,4163),(1,4164),(1,4165),(3,4166),(8,4167),(2,4168),(8,4169),(0,4171),(16,4172),(2,4174),(0,4175),(11,4176),(1,4177),(0,4178),(1,4179),(1,4180),(7,4181),(8,4184),(7,4187),(6,4188),(1,4189),(3,4190),(1,4192),(8,4193),(7,4194),(1,4195),(4,4196),(0,4198),(9,4199),(4,4202),(12,4205),(4,4206),(0,4208),(1,4209),(1,4211),(0,4212),(0,4213),(22,4214),(15,4218),(1,4221),(5,4222),(2,4224),(6,4225),(17,4226),(3,4230),(3,4232),(1,4233),(2,4234),(1,4235),(19,4236),(20,4238),(1,4242),(6,4243),(1,4245),(0,4246),(1,4247),(11,4248),(2,4251),(14,4252),(17,4255),(0,4258),(13,4259),(9,4261),(1,4263),(3,4264),(1,4265),(29,4265),(3,4272),(7,4273),(0,4274),(5,4276),(17,4276),(16,4280),(2,4285),(1,4287),(7,4288),(10,4289),(5,4292),(2,4295),(11,4296),(4,4300),(12,4301),(3,4304),(5,4305),(4,4306),(9,4308),(6,4310),(12,4312),(3,4313),(6,4315),(16,4317),(4,4322),(6,4323),(28,4326),(4,4335),(3,4338),(11,4339),(11,4341),(21,4343),(13,4347),(3,4350),(5,4351),(8,4353),(12,4357),(6,4359),(6,4360),(25,4363),(5,4371),(21,4374),(6,4378),(6,4380),(9,4381),(19,4385),(1,4389),(24,4390),(30,4397),(14,4405),(23,4410),(22,4416),(36,4423),(9,4431),(46,4432),(0,4445)]
def C2066 := absTableU 2 14295 qs2066
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1204512495326000000 230249000000 744502848000000
theorem paid2066 : PrimeHeightJob row job step2066 := by
  have caps : p97.wheel.CapTable C2066 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14295 qs2066 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2068
def qs2068 : List (ℕ×ℕ) := [(43,3733),(2,3742),(42,3743),(1,3753),(33,3754),(12,3762),(3,3765),(2,3767),(14,3768),(2,3772),(26,3774),(3,3779),(1,3781),(0,3782),(8,3783),(21,3785),(1,3792),(7,3793),(1,3796),(6,3797),(5,3798),(4,3800),(2,3801),(9,3802),(3,3803),(2,3805),(1,3806),(2,3807),(4,3808),(14,3809),(0,3811),(5,3812),(11,3814),(0,3817),(4,3819),(6,3821),(5,3822),(6,3823),(9,3824),(4,3827),(2,3828),(7,3829),(1,3830),(9,3831),(4,3832),(5,3833),(8,3836),(8,3837),(2,3839),(11,3841),(2,3844),(1,3845),(14,3846),(2,3848),(1,3849),(1,3850),(5,3851),(6,3853),(7,3855),(12,3857),(10,3860),(2,3861),(0,3862),(2,3863),(1,3864),(6,3865),(14,3866),(1,3869),(8,3870),(2,3871),(0,3872),(6,3873),(6,3875),(21,3877),(1,3878),(3,3880),(2,3881),(4,3882),(2,3884),(3,3885),(9,3886),(2,3888),(3,3889),(3,3891),(10,3892),(15,3893),(4,3896),(1,3897),(6,3898),(2,3900),(0,3901),(4,3902),(1,3904),(7,3905),(1,3906),(20,3907),(5,3912),(0,3913),(1,3914),(3,3915),(1,3916),(9,3917),(1,3918),(20,3919),(2,3923),(7,3924),(1,3926),(1,3927),(2,3928),(6,3929),(8,3931),(1,3933),(6,3934),(4,3936),(5,3938),(0,3941),(20,3942),(1,3944),(2,3945),(11,3946),(4,3950),(2,3951),(1,3953),(23,3954),(1,3957),(0,3958),(11,3959),(5,3961),(19,3963),(0,3967),(7,3968),(2,3970),(4,3971),(18,3972),(5,3976),(0,3978),(2,3979),(14,3980),(2,3983),(0,3984),(11,3985),(1,3986),(1,3987),(11,3988),(2,3992),(5,3993),(9,3995),(6,3998),(4,3999),(16,3999),(9,4004),(1,4006),(2,4007),(4,4009),(3,4010),(2,4010),(0,4012),(10,4013),(2,4017),(6,4018),(4,4020),(7,4021),(1,4024),(29,4025),(7,4031),(0,4034),(15,4035),(9,4039),(5,4041),(6,4042),(2,4043),(1,4044),(32,4044),(7,4051),(4,4054),(5,4055),(1,4056),(9,4057),(18,4062),(0,4065),(3,4065),(29,4066),(6,4073),(40,4074),(1,4083),(3,4084),(5,4085),(6,4087),(25,4090),(10,4094),(30,4096),(26,4108),(1,4115),(2,4116),(10,4118),(42,4121),(42,4132),(2,4144),(40,4146),(0,4156)]
def C2068 := absTableU 2 13279 qs2068
def step2068 := priorityStep (130610006666666666666666839/149760000000000000000000000) (5809209333333333333333341/6656000000000000000000000) 1201323055273000000 229735000000 743948976000000
theorem paid2068 : PrimeHeightJob row job step2068 := by
  have caps : p97.wheel.CapTable C2068 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13279 qs2068 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2068 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2070
def qs2070 : List (ℕ×ℕ) := [(34,3491),(6,3500),(24,3502),(4,3509),(17,3511),(6,3514),(1,3518),(12,3519),(15,3522),(6,3527),(13,3528),(3,3533),(5,3535),(6,3536),(1,3537),(3,3538),(7,3540),(2,3542),(5,3543),(15,3544),(6,3546),(10,3548),(1,3550),(6,3551),(4,3553),(0,3554),(14,3555),(1,3560),(2,3561),(2,3562),(5,3563),(5,3564),(0,3566),(1,3567),(5,3568),(17,3570),(8,3572),(5,3573),(6,3575),(1,3578),(2,3579),(3,3580),(20,3582),(5,3584),(1,3585),(11,3586),(11,3589),(3,3592),(1,3593),(8,3594),(11,3596),(2,3597),(0,3599),(6,3600),(2,3601),(1,3602),(10,3603),(9,3607),(1,3609),(0,3610),(1,3611),(9,3612),(1,3613),(3,3614),(8,3615),(3,3616),(3,3618),(5,3619),(5,3620),(3,3623),(2,3624),(21,3625),(2,3629),(6,3630),(0,3631),(6,3632),(2,3633),(4,3634),(1,3635),(11,3636),(0,3637),(5,3638),(0,3639),(4,3640),(1,3642),(0,3643),(11,3644),(5,3646),(4,3648),(0,3649),(2,3650),(1,3651),(7,3652),(9,3654),(11,3655),(3,3657),(7,3659),(12,3661),(5,3663),(8,3664),(5,3665),(10,3668),(11,3669),(5,3673),(2,3675),(2,3676),(5,3677),(12,3678),(8,3682),(3,3683),(1,3684),(7,3685),(0,3688),(1,3689),(3,3690),(20,3693),(5,3698),(7,3700),(3,3701),(2,3702),(7,3703),(2,3705),(0,3706),(15,3707),(10,3710),(6,3712),(6,3714),(2,3716),(0,3717),(10,3718),(6,3721),(0,3724),(4,3725),(10,3727),(2,3728),(0,3729),(4,3730),(0,3732),(7,3733),(14,3735),(3,3736),(1,3738),(4,3739),(9,3740),(1,3742),(3,3743),(3,3744),(2,3746),(8,3748),(18,3749),(4,3753),(1,3753),(2,3754),(5,3755),(11,3756),(9,3760),(2,3762),(2,3762),(11,3763),(1,3766),(3,3767),(9,3769),(4,3771),(1,3773),(32,3774),(3,3782),(5,3785),(2,3785),(7,3786),(6,3789),(3,3790),(3,3792),(6,3794),(21,3797),(16,3802),(4,3806),(4,3808),(7,3809),(8,3810),(5,3813),(5,3815),(4,3817),(3,3817),(29,3820),(1,3827),(15,3827),(11,3830),(8,3832),(0,3834),(18,3835),(19,3839),(12,3846),(26,3847),(9,3856),(23,3859),(5,3864),(31,3866),(7,3872),(39,3875),(0,3883)]
def C2070 := absTableU 2 12363 qs2070
def step2070 := priorityStep (5809209333333333333333341/6656000000000000000000000) (65402206666666666666666753/74880000000000000000000000) 1197450460115000000 229223000000 743395927000000
theorem paid2070 : PrimeHeightJob row job step2070 := by
  have caps : p97.wheel.CapTable C2070 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12363 qs2070 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2070 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2072
def qs2072 : List (ℕ×ℕ) := [(54,3264),(7,3271),(16,3273),(11,3281),(7,3285),(7,3288),(3,3290),(29,3292),(2,3297),(1,3298),(4,3299),(30,3301),(4,3306),(11,3308),(1,3310),(1,3311),(9,3312),(10,3315),(4,3318),(6,3320),(9,3323),(4,3325),(1,3326),(3,3327),(6,3328),(2,3330),(3,3331),(9,3332),(2,3336),(2,3338),(8,3340),(2,3341),(5,3342),(1,3344),(2,3345),(9,3346),(4,3349),(0,3350),(4,3351),(2,3352),(6,3353),(5,3354),(1,3355),(15,3356),(4,3357),(0,3358),(1,3359),(6,3360),(4,3362),(5,3363),(5,3366),(15,3367),(4,3369),(8,3370),(2,3371),(3,3372),(1,3373),(2,3374),(1,3375),(0,3376),(6,3377),(2,3378),(8,3379),(4,3382),(0,3385),(1,3386),(4,3387),(12,3388),(9,3389),(4,3392),(2,3393),(2,3394),(3,3395),(1,3396),(9,3397),(1,3398),(3,3399),(2,3401),(7,3402),(0,3404),(2,3405),(11,3407),(1,3409),(8,3410),(3,3411),(10,3412),(30,3415),(1,3417),(0,3418),(2,3419),(1,3420),(2,3421),(3,3422),(2,3423),(2,3424),(5,3426),(12,3427),(3,3431),(3,3433),(6,3434),(2,3435),(3,3436),(8,3437),(9,3441),(10,3443),(8,3444),(23,3446),(3,3448),(4,3450),(14,3451),(10,3454),(1,3457),(1,3458),(10,3459),(3,3461),(10,3462),(7,3468),(13,3470),(3,3473),(3,3475),(3,3476),(2,3477),(0,3478),(2,3479),(5,3481),(4,3482),(7,3484),(7,3487),(1,3490),(2,3491),(1,3493),(3,3494),(23,3496),(1,3500),(1,3500),(10,3501),(1,3503),(1,3504),(1,3505),(3,3506),(2,3507),(7,3508),(3,3510),(17,3512),(7,3515),(5,3519),(4,3521),(7,3521),(1,3523),(7,3524),(6,3527),(2,3528),(1,3530),(8,3531),(18,3533),(1,3538),(5,3539),(3,3541),(2,3542),(26,3543),(1,3547),(24,3548),(0,3554),(9,3555),(1,3559),(7,3559),(8,3562),(8,3564),(7,3568),(24,3571),(0,3573),(10,3574),(0,3578),(4,3578),(18,3580),(10,3583),(5,3585),(24,3587),(1,3593),(2,3594),(17,3596),(2,3597),(15,3599),(36,3605),(10,3615),(15,3616),(9,3621),(35,3625),(0,3633)]
def C2072 := absTableU 2 11488 qs2072
def step2072 := priorityStep (65402206666666666666666753/74880000000000000000000000) (261803233333333333333333679/299520000000000000000000000) 1193202213449000000 228712000000 742843700000000
theorem paid2072 : PrimeHeightJob row job step2072 := by
  have caps : p97.wheel.CapTable C2072 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11488 qs2072 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2072 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2074
def qs2074 : List (ℕ×ℕ) := [(14,3055),(9,3061),(5,3063),(5,3066),(14,3068),(3,3070),(11,3071),(9,3076),(0,3078),(1,3079),(5,3080),(3,3081),(1,3082),(0,3083),(11,3084),(5,3085),(6,3086),(12,3087),(6,3089),(4,3090),(5,3092),(6,3093),(5,3094),(4,3096),(6,3097),(5,3101),(5,3102),(7,3104),(0,3105),(7,3106),(2,3108),(3,3109),(25,3110),(1,3114),(1,3115),(4,3116),(4,3118),(10,3120),(2,3123),(1,3124),(5,3125),(6,3126),(7,3129),(5,3130),(1,3131),(9,3132),(7,3133),(3,3135),(2,3136),(8,3137),(5,3140),(7,3141),(9,3144),(2,3145),(9,3147),(4,3149),(6,3150),(4,3152),(0,3153),(5,3154),(2,3155),(6,3157),(1,3158),(4,3159),(0,3160),(4,3161),(1,3162),(4,3163),(1,3164),(3,3165),(9,3166),(4,3168),(1,3169),(0,3170),(10,3172),(0,3173),(3,3174),(4,3175),(1,3176),(3,3177),(4,3178),(9,3179),(10,3180),(2,3183),(5,3184),(3,3185),(5,3187),(1,3188),(1,3189),(2,3190),(3,3191),(5,3192),(11,3194),(0,3196),(2,3197),(3,3198),(1,3200),(10,3201),(1,3203),(1,3204),(4,3205),(0,3207),(6,3208),(3,3209),(5,3210),(9,3211),(7,3212),(1,3214),(3,3215),(12,3216),(4,3218),(0,3219),(1,3220),(2,3221),(1,3222),(2,3223),(1,3224),(4,3225),(0,3227),(1,3228),(12,3229),(3,3230),(3,3232),(2,3234),(7,3235),(1,3236),(4,3237),(2,3238),(0,3240),(1,3241),(3,3242),(9,3243),(4,3244),(2,3245),(2,3247),(1,3248),(6,3249),(1,3250),(18,3251),(1,3253),(2,3254),(1,3255),(6,3256),(0,3259),(1,3260),(5,3261),(6,3262),(11,3264),(1,3267),(1,3268),(3,3269),(2,3270),(21,3271),(10,3271),(4,3272),(1,3272),(3,3273),(6,3274),(2,3275),(2,3277),(1,3279),(6,3280),(8,3283),(10,3285),(4,3290),(5,3292),(1,3293),(1,3294),(19,3295),(1,3297),(5,3298),(2,3300),(3,3302),(23,3303),(4,3309),(11,3310),(2,3312),(8,3313),(3,3314),(1,3316),(2,3317),(4,3318),(21,3319),(5,3326),(20,3329),(4,3333),(3,3335),(0,3336),(2,3337),(11,3338),(8,3343),(11,3344),(11,3349),(10,3352),(9,3355),(0,3357),(22,3358),(10,3361),(8,3365),(13,3367),(9,3372),(32,3373),(0,3381),(17,3382),(15,3386),(33,3393),(0,3400)]
def C2074 := absTableU 2 10689 qs2074
def step2074 := priorityStep (261803233333333333333333679/299520000000000000000000000) (43666273333333333333333391/49920000000000000000000000) 1189959155158000000 228203000000 742292293000000
theorem paid2074 : PrimeHeightJob row job step2074 := by
  have caps : p73.wheel.CapTable C2074 := QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10689 qs2074 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p73.wheel) caps row Aux214WheelTails.admiss Aux214WheelTails.degree 215 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2074 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux214LightWAt1916t2302Part9
end
end

-- SmoothPrices.MiddleAux.R214.Physical360
section
namespace ClosedCusp.Aux214Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214Receipt1700.paid pe
  · exact Aux214Receipt1704.paid pe
  · exact Aux214Receipt1708.paid pe
  · exact Aux214Receipt1712.paid pe
  · exact Aux214Receipt1716.paid pe
  · exact Aux214Receipt1720.paid pe
  · exact Aux214Receipt1724.paid pe
  · exact Aux214Receipt1728.paid pe
  · exact Aux214Receipt1732.paid pe
  · exact Aux214Receipt1736.paid pe
  · exact Aux214Receipt1740.paid pe
  · exact Aux214Receipt1744.paid pe
  · exact Aux214Receipt1748.paid pe
  · exact Aux214Receipt1752.paid pe
  · exact Aux214Receipt1756.paid pe
  · exact Aux214Receipt1760.paid pe
  · exact Aux214Receipt1764.paid pe
  · exact Aux214Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214Receipt1772.paid pe
  · exact Aux214Receipt1776.paid pe
  · exact Aux214Receipt1780.paid pe
  · exact Aux214Receipt1784.paid pe
  · exact Aux214Receipt1788.paid pe
  · exact Aux214Receipt1792.paid pe
  · exact Aux214Receipt1796.paid pe
  · exact Aux214Receipt1800.paid pe
  · exact Aux214Receipt1804.paid pe
  · exact Aux214PureFixed1808.paid pe
  · exact Aux214PureFixed1812.paid pe
  · exact Aux214PureFixed1816.paid pe
  · exact Aux214PureFixed1820.paid pe
  · exact Aux214PureFixed1824.paid pe
  · exact Aux214PureFixed1828.paid pe
  · exact Aux214PureFixed1832.paid pe
  · exact Aux214PureFixed1836.paid pe
  · exact Aux214PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214PureFixed1844.paid pe
  · exact Aux214PureFixed1848.paid pe
  · exact Aux214PureFixed1852.paid pe
  · exact Aux214PureFixed1856.paid pe
  · exact Aux214PureFixed1860.paid pe
  · exact Aux214PureFixed1864.paid pe
  · exact Aux214PureFixed1868.paid pe
  · exact Aux214PureFixed1872.paid pe
  · exact Aux214PureFixed1876.paid pe
  · exact Aux214PureFixed1880.paid pe
  · exact Aux214PureFixed1884.paid pe
  · exact Aux214PureFixed1888.paid pe
  · exact Aux214PureFixed1892.paid pe
  · exact Aux214PureFixed1896.paid pe
  · exact Aux214PureFixed1900.paid pe
  · exact Aux214PureFixed1904.paid pe
  · exact Aux214PureFixed1908.paid pe
  · exact Aux214PureFixed1912.paid pe
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part0.paid1916
  · exact Aux214LightWAt1916t2302Part0.paid1918
  · exact Aux214LightWAt1916t2302Part0.paid1920
  · exact Aux214LightWAt1916t2302Part0.paid1922
  · exact Aux214LightWAt1916t2302Part0.paid1924
  · exact Aux214LightWAt1916t2302Part0.paid1926
  · exact Aux214LightWAt1916t2302Part0.paid1928
  · exact Aux214LightWAt1916t2302Part0.paid1930
  · exact Aux214LightWAt1916t2302Part1.paid1932
  · exact Aux214LightWAt1916t2302Part1.paid1934
  · exact Aux214LightWAt1916t2302Part1.paid1936
  · exact Aux214LightWAt1916t2302Part1.paid1938
  · exact Aux214LightWAt1916t2302Part1.paid1940
  · exact Aux214LightWAt1916t2302Part1.paid1942
  · exact Aux214LightWAt1916t2302Part1.paid1944
  · exact Aux214LightWAt1916t2302Part1.paid1946
  · exact Aux214LightWAt1916t2302Part2.paid1948
  · exact Aux214LightWAt1916t2302Part2.paid1950
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part2.paid1952
  · exact Aux214LightWAt1916t2302Part2.paid1954
  · exact Aux214LightWAt1916t2302Part2.paid1956
  · exact Aux214LightWAt1916t2302Part2.paid1958
  · exact Aux214LightWAt1916t2302Part2.paid1960
  · exact Aux214LightWAt1916t2302Part2.paid1962
  · exact Aux214LightWAt1916t2302Part3.paid1964
  · exact Aux214LightWAt1916t2302Part3.paid1966
  · exact Aux214LightWAt1916t2302Part3.paid1968
  · exact Aux214LightWAt1916t2302Part3.paid1970
  · exact Aux214LightWAt1916t2302Part3.paid1972
  · exact Aux214LightWAt1916t2302Part3.paid1974
  · exact Aux214LightWAt1916t2302Part3.paid1976
  · exact Aux214LightWAt1916t2302Part3.paid1978
  · exact Aux214LightWAt1916t2302Part4.paid1980
  · exact Aux214LightWAt1916t2302Part4.paid1982
  · exact Aux214LightWAt1916t2302Part4.paid1984
  · exact Aux214LightWAt1916t2302Part4.paid1986
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part4.paid1988
  · exact Aux214LightWAt1916t2302Part4.paid1990
  · exact Aux214LightWAt1916t2302Part4.paid1992
  · exact Aux214LightWAt1916t2302Part4.paid1994
  · exact Aux214LightWAt1916t2302Part5.paid1996
  · exact Aux214LightWAt1916t2302Part5.paid1998
  · exact Aux214LightWAt1916t2302Part5.paid2000
  · exact Aux214LightWAt1916t2302Part5.paid2002
  · exact Aux214LightWAt1916t2302Part5.paid2004
  · exact Aux214LightWAt1916t2302Part5.paid2006
  · exact Aux214LightWAt1916t2302Part5.paid2008
  · exact Aux214LightWAt1916t2302Part5.paid2010
  · exact Aux214LightWAt1916t2302Part6.paid2012
  · exact Aux214LightWAt1916t2302Part6.paid2014
  · exact Aux214LightWAt1916t2302Part6.paid2016
  · exact Aux214LightWAt1916t2302Part6.paid2018
  · exact Aux214LightWAt1916t2302Part6.paid2020
  · exact Aux214LightWAt1916t2302Part6.paid2022
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part6.paid2024
  · exact Aux214LightWAt1916t2302Part6.paid2026
  · exact Aux214LightWAt1916t2302Part7.paid2028
  · exact Aux214LightWAt1916t2302Part7.paid2030
  · exact Aux214LightWAt1916t2302Part7.paid2032
  · exact Aux214LightWAt1916t2302Part7.paid2034
  · exact Aux214LightWAt1916t2302Part7.paid2036
  · exact Aux214LightWAt1916t2302Part7.paid2038
  · exact Aux214LightWAt1916t2302Part7.paid2040
  · exact Aux214LightWAt1916t2302Part7.paid2042
  · exact Aux214LightWAt1916t2302Part8.paid2044
  · exact Aux214LightWAt1916t2302Part8.paid2046
  · exact Aux214LightWAt1916t2302Part8.paid2048
  · exact Aux214LightWAt1916t2302Part8.paid2050
  · exact Aux214LightWAt1916t2302Part8.paid2052
  · exact Aux214LightWAt1916t2302Part8.paid2054
  · exact Aux214LightWAt1916t2302Part8.paid2056
  · exact Aux214LightWAt1916t2302Part8.paid2058
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part9.paid2060
  · exact Aux214LightWAt1916t2302Part9.paid2062
  · exact Aux214LightWAt1916t2302Part9.paid2064
  · exact Aux214LightWAt1916t2302Part9.paid2066
  · exact Aux214LightWAt1916t2302Part9.paid2068
  · exact Aux214LightWAt1916t2302Part9.paid2070
  · exact Aux214LightWAt1916t2302Part9.paid2072
  · exact Aux214LightWAt1916t2302Part9.paid2074
  · exact Aux214LightWAt1916t2302Part10.paid2076
  · exact Aux214LightWAt1916t2302Part10.paid2078
  · exact Aux214LightWAt1916t2302Part10.paid2080
  · exact Aux214LightWAt1916t2302Part10.paid2082
  · exact Aux214LightWAt1916t2302Part10.paid2084
  · exact Aux214LightWAt1916t2302Part10.paid2086
  · exact Aux214LightWAt1916t2302Part10.paid2088
  · exact Aux214LightWAt1916t2302Part10.paid2090
  · exact Aux214LightWAt1916t2302Part11.paid2092
  · exact Aux214LightWAt1916t2302Part11.paid2094
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part11.paid2096
  · exact Aux214LightWAt1916t2302Part11.paid2098
  · exact Aux214LightWAt1916t2302Part11.paid2100
  · exact Aux214LightWAt1916t2302Part11.paid2102
  · exact Aux214LightWAt1916t2302Part11.paid2104
  · exact Aux214LightWAt1916t2302Part11.paid2106
  · exact Aux214LightWAt1916t2302Part12.paid2108
  · exact Aux214LightWAt1916t2302Part12.paid2110
  · exact Aux214LightWAt1916t2302Part12.paid2112
  · exact Aux214LightWAt1916t2302Part12.paid2114
  · exact Aux214LightWAt1916t2302Part12.paid2116
  · exact Aux214LightWAt1916t2302Part12.paid2118
  · exact Aux214LightWAt1916t2302Part12.paid2120
  · exact Aux214LightWAt1916t2302Part12.paid2122
  · exact Aux214LightWAt1916t2302Part13.paid2124
  · exact Aux214LightWAt1916t2302Part13.paid2126
  · exact Aux214LightWAt1916t2302Part13.paid2128
  · exact Aux214LightWAt1916t2302Part13.paid2130
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part13.paid2132
  · exact Aux214LightWAt1916t2302Part13.paid2134
  · exact Aux214LightWAt1916t2302Part13.paid2136
  · exact Aux214LightWAt1916t2302Part13.paid2138
  · exact Aux214LightWAt1916t2302Part14.paid2140
  · exact Aux214LightWAt1916t2302Part14.paid2142
  · exact Aux214LightWAt1916t2302Part14.paid2144
  · exact Aux214LightWAt1916t2302Part14.paid2146
  · exact Aux214LightWAt1916t2302Part14.paid2148
  · exact Aux214LightWAt1916t2302Part14.paid2150
  · exact Aux214LightWAt1916t2302Part14.paid2152
  · exact Aux214LightWAt1916t2302Part14.paid2154
  · exact Aux214LightWAt1916t2302Part15.paid2156
  · exact Aux214LightWAt1916t2302Part15.paid2158
  · exact Aux214LightWAt1916t2302Part15.paid2160
  · exact Aux214LightWAt1916t2302Part15.paid2162
  · exact Aux214LightWAt1916t2302Part15.paid2164
  · exact Aux214LightWAt1916t2302Part15.paid2166
end ClosedCusp.Aux214Funding
end

-- SmoothPrices.MiddleAux.R214.Physical540
section
namespace ClosedCusp.Aux214Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part15.paid2168
  · exact Aux214LightWAt1916t2302Part15.paid2170
  · exact Aux214LightWAt1916t2302Part16.paid2172
  · exact Aux214LightWAt1916t2302Part16.paid2174
  · exact Aux214LightWAt1916t2302Part16.paid2176
  · exact Aux214LightWAt1916t2302Part16.paid2178
  · exact Aux214LightWAt1916t2302Part16.paid2180
  · exact Aux214LightWAt1916t2302Part16.paid2182
  · exact Aux214LightWAt1916t2302Part16.paid2184
  · exact Aux214LightWAt1916t2302Part16.paid2186
  · exact Aux214LightWAt1916t2302Part17.paid2188
  · exact Aux214LightWAt1916t2302Part17.paid2190
  · exact Aux214LightWAt1916t2302Part17.paid2192
  · exact Aux214LightWAt1916t2302Part17.paid2194
  · exact Aux214LightWAt1916t2302Part17.paid2196
  · exact Aux214LightWAt1916t2302Part17.paid2198
  · exact Aux214LightWAt1916t2302Part17.paid2200
  · exact Aux214LightWAt1916t2302Part17.paid2202
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part18.paid2204
  · exact Aux214LightWAt1916t2302Part18.paid2206
  · exact Aux214LightWAt1916t2302Part18.paid2208
  · exact Aux214LightWAt1916t2302Part18.paid2210
  · exact Aux214LightWAt1916t2302Part18.paid2212
  · exact Aux214LightWAt1916t2302Part18.paid2214
  · exact Aux214LightWAt1916t2302Part18.paid2216
  · exact Aux214LightWAt1916t2302Part18.paid2218
  · exact Aux214LightWAt1916t2302Part19.paid2220
  · exact Aux214LightWAt1916t2302Part19.paid2222
  · exact Aux214LightWAt1916t2302Part19.paid2224
  · exact Aux214LightWAt1916t2302Part19.paid2226
  · exact Aux214LightWAt1916t2302Part19.paid2228
  · exact Aux214LightWAt1916t2302Part19.paid2230
  · exact Aux214LightWAt1916t2302Part19.paid2232
  · exact Aux214LightWAt1916t2302Part19.paid2234
  · exact Aux214LightWAt1916t2302Part20.paid2236
  · exact Aux214LightWAt1916t2302Part20.paid2238
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part20.paid2240
  · exact Aux214LightWAt1916t2302Part20.paid2242
  · exact Aux214LightWAt1916t2302Part20.paid2244
  · exact Aux214LightWAt1916t2302Part20.paid2246
  · exact Aux214LightWAt1916t2302Part20.paid2248
  · exact Aux214LightWAt1916t2302Part20.paid2250
  · exact Aux214LightWAt1916t2302Part21.paid2252
  · exact Aux214LightWAt1916t2302Part21.paid2254
  · exact Aux214LightWAt1916t2302Part21.paid2256
  · exact Aux214LightWAt1916t2302Part21.paid2258
  · exact Aux214LightWAt1916t2302Part21.paid2260
  · exact Aux214LightWAt1916t2302Part21.paid2262
  · exact Aux214LightWAt1916t2302Part21.paid2264
  · exact Aux214LightWAt1916t2302Part21.paid2266
  · exact Aux214LightWAt1916t2302Part22.paid2268
  · exact Aux214LightWAt1916t2302Part22.paid2270
  · exact Aux214LightWAt1916t2302Part22.paid2272
  · exact Aux214LightWAt1916t2302Part22.paid2274
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 608) :
    PrimeHeightJob Aux214.row Aux214.job (Aux214.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux214LightWAt1916t2302Part22.paid2276
  · exact Aux214LightWAt1916t2302Part22.paid2278
  · exact Aux214LightWAt1916t2302Part22.paid2280
  · exact Aux214LightWAt1916t2302Part22.paid2282
  · exact Aux214LightWAt1916t2302Part23.paid2284
  · exact Aux214LightWAt1916t2302Part23.paid2286
  · exact Aux214LightWAt1916t2302Part23.paid2288
  · exact Aux214LightWAt1916t2302Part23.paid2290
  · exact Aux214LightWAt1916t2302Part23.paid2292
  · exact Aux214LightWAt1916t2302Part23.paid2294
  · exact Aux214LightWAt1916t2302Part23.paid2296
  · exact Aux214LightWAt1916t2302Part23.paid2298
  · exact Aux214LightWAt1916t2302Part24.paid2300
  · exact Aux214LightWAt1916t2302Part24.paid2302
end ClosedCusp.Aux214Funding
end

-- SmoothPrices.MiddleAux.R214.Complete
section
namespace ClosedCusp.Aux214Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux214
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=608 := by decide +kernel
  have claim : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
    by_cases c : i < 18
    · exact block0 pe i (by omega) c
    by_cases c : i < 36
    · exact block18 pe i (by omega) c
    by_cases c : i < 54
    · exact block36 pe i (by omega) c
    by_cases c : i < 72
    · exact block54 pe i (by omega) c
    by_cases c : i < 90
    · exact block72 pe i (by omega) c
    by_cases c : i < 108
    · exact block90 pe i (by omega) c
    by_cases c : i < 126
    · exact block108 pe i (by omega) c
    by_cases c : i < 144
    · exact block126 pe i (by omega) c
    by_cases c : i < 162
    · exact block144 pe i (by omega) c
    by_cases c : i < 180
    · exact block162 pe i (by omega) c
    by_cases c : i < 198
    · exact block180 pe i (by omega) c
    by_cases c : i < 216
    · exact block198 pe i (by omega) c
    by_cases c : i < 234
    · exact block216 pe i (by omega) c
    by_cases c : i < 252
    · exact block234 pe i (by omega) c
    by_cases c : i < 270
    · exact block252 pe i (by omega) c
    by_cases c : i < 288
    · exact block270 pe i (by omega) c
    by_cases c : i < 306
    · exact block288 pe i (by omega) c
    by_cases c : i < 324
    · exact block306 pe i (by omega) c
    by_cases c : i < 342
    · exact block324 pe i (by omega) c
    by_cases c : i < 360
    · exact block342 pe i (by omega) c
    by_cases c : i < 378
    · exact block360 pe i (by omega) c
    by_cases c : i < 396
    · exact block378 pe i (by omega) c
    by_cases c : i < 414
    · exact block396 pe i (by omega) c
    by_cases c : i < 432
    · exact block414 pe i (by omega) c
    by_cases c : i < 450
    · exact block432 pe i (by omega) c
    by_cases c : i < 468
    · exact block450 pe i (by omega) c
    by_cases c : i < 486
    · exact block468 pe i (by omega) c
    by_cases c : i < 504
    · exact block486 pe i (by omega) c
    by_cases c : i < 522
    · exact block504 pe i (by omega) c
    by_cases c : i < 540
    · exact block522 pe i (by omega) c
    by_cases c : i < 558
    · exact block540 pe i (by omega) c
    by_cases c : i < 576
    · exact block558 pe i (by omega) c
    by_cases c : i < 594
    · exact block576 pe i (by omega) c
    exact block594 pe i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using claim
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row CutRow28At7Over125Curve13Over10.gain :=
  Aux214.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (CutRow28At7Over125Curve13Over10.credit pe) (by decide +kernel) CutRow28At7Over125Curve13Over10.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (216:ℚ) at ht
  have e : 216=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux214Funding
namespace ClosedCusp.Aux214Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 214 215 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux214Funding
end
