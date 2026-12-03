import S8.MiddleRows.R212.B00
import S8.MiddleRows.R212.B16
import S8.MiddleRows.R212.B17
import S8.MiddleRows.R212.B18
import S8.MiddleRows.R212.B19
import S8.MiddleRows.R212.B20
import S8.SumWheel293
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import WindowUnion

-- SmoothPrices.MiddleAux.R212.Wheel01
section
section
namespace ClosedCusp.Aux212LightWAt1912t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow27At7Over125Curve13Over10Window212To213Span6Stop780 Aux212WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(512,8778),(569,8909),(613,9052),(686,9204),(734,9368),(665,9549),(0,9709)]
def C2040 := absTableU 2 33406 qs2040
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1266245140227000000 243841000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p113.wheel.CapTable C2040 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33406 qs2040 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl .leaf job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(508,8210),(556,8345),(567,8482),(665,8629),(676,8781),(504,8961),(0,9084)]
def C2042 := absTableU 2 31129 qs2042
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1262529865404000000 243292000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p113.wheel.CapTable C2042 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31129 qs2042 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl .leaf job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(37,7592),(55,7604),(53,7614),(3,7627),(20,7629),(10,7636),(14,7641),(5,7645),(29,7646),(15,7651),(4,7654),(58,7656),(6,7665),(0,7666),(11,7667),(28,7672),(11,7679),(12,7683),(17,7686),(4,7692),(22,7694),(15,7698),(5,7701),(0,7703),(5,7704),(27,7706),(2,7713),(14,7714),(12,7717),(21,7721),(1,7723),(9,7724),(5,7726),(10,7729),(35,7731),(9,7736),(13,7739),(6,7745),(1,7747),(3,7748),(10,7750),(9,7752),(3,7757),(45,7758),(10,7765),(0,7766),(0,7767),(20,7768),(2,7772),(8,7773),(4,7780),(15,7781),(13,7785),(6,7789),(4,7791),(0,7792),(20,7793),(16,7796),(0,7799),(15,7800),(7,7803),(5,7804),(8,7805),(4,7808),(2,7809),(3,7811),(1,7812),(6,7813),(0,7816),(4,7818),(1,7820),(23,7821),(8,7825),(17,7826),(6,7831),(8,7833),(22,7834),(0,7837),(6,7838),(1,7839),(10,7840),(12,7841),(21,7848),(7,7851),(24,7852),(3,7856),(5,7857),(14,7862),(3,7863),(5,7865),(1,7866),(8,7867),(3,7869),(10,7871),(3,7874),(6,7876),(6,7878),(9,7879),(4,7881),(19,7883),(7,7886),(4,7888),(3,7890),(19,7892),(3,7897),(6,7899),(9,7901),(0,7902),(1,7903),(12,7904),(3,7905),(1,7906),(1,7907),(10,7908),(6,7911),(0,7913),(8,7915),(7,7916),(1,7918),(10,7919),(1,7922),(6,7923),(4,7924),(0,7926),(19,7927),(9,7928),(1,7931),(24,7932),(3,7935),(3,7936),(6,7937),(4,7938),(8,7939),(0,7940),(3,7941),(0,7942),(39,7943),(16,7950),(2,7956),(4,7957),(3,7959),(27,7961),(1,7966),(7,7967),(10,7970),(17,7974),(1,7977),(1,7978),(4,7979),(1,7980),(15,7981),(1,7986),(9,7987),(3,7989),(12,7991),(7,7994),(1,7996),(14,7997),(7,7999),(4,8000),(2,8003),(4,8004),(3,8006),(4,8007),(5,8010),(31,8013),(6,8018),(2,8019),(22,8020),(2,8025),(3,8026),(2,8027),(17,8029),(5,8031),(5,8032),(13,8034),(16,8038),(12,8041),(2,8046),(8,8047),(0,8049),(10,8050),(0,8053),(2,8054),(37,8055),(20,8060),(2,8063),(17,8064),(0,8066),(1,8067),(9,8069),(0,8071),(1,8073),(16,8075),(31,8080),(19,8085),(2,8090),(2,8091),(5,8094),(7,8096),(4,8098),(6,8100),(2,8102),(4,8104),(6,8106),(12,8108),(19,8110),(2,8118),(17,8119),(17,8121),(0,8125),(1,8126),(6,8127),(16,8128),(3,8132),(1,8134),(15,8135),(4,8138),(8,8141),(7,8143),(6,8145),(10,8148),(10,8150),(10,8152),(34,8152),(7,8158),(6,8160),(4,8161),(13,8163),(2,8167),(7,8168),(6,8171),(5,8173),(3,8174),(22,8175),(49,8181),(13,8185),(0,8188),(1,8188),(22,8189),(18,8195),(2,8197),(27,8198),(21,8206),(18,8212),(6,8213),(15,8215),(3,8222),(2,8224),(49,8226),(0,8239),(2,8239),(6,8240),(49,8244),(7,8255),(7,8258),(11,8261),(9,8264),(28,8267),(32,8273),(27,8281),(8,8288),(15,8292),(11,8296),(2,8301),(16,8303),(50,8308),(9,8320),(32,8323),(10,8332),(12,8335),(32,8337),(5,8343),(19,8343),(36,8348),(20,8361),(15,8365),(20,8372),(21,8374),(36,8378),(19,8389),(29,8395),(56,8401),(13,8415),(78,8420),(16,8441),(4,8446),(43,8449),(56,8459),(47,8469),(53,8481),(0,8492)]
private def wheel2044At0Qs : List (ℕ×ℕ) := [(37,7592),(55,7604),(53,7614),(3,7627),(20,7629),(10,7636),(14,7641),(5,7645),(29,7646),(15,7651),(4,7654),(58,7656),(6,7665),(0,7666),(11,7667),(28,7672)]
private def wheel2044At0Caps := absTableU 2 28553 wheel2044At0Qs
private theorem wheel2044At0 : p109.wheel.CapTable wheel2044At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28553 wheel2044At0Qs (by decide +kernel)
private def wheel2044At16Qs : List (ℕ×ℕ) := [(11,7679),(12,7683),(17,7686),(4,7692),(22,7694),(15,7698),(5,7701),(0,7703),(5,7704),(27,7706),(2,7713),(14,7714),(12,7717),(21,7721),(1,7723),(9,7724)]
private def wheel2044At16Caps := absTableU 2 28917 wheel2044At16Qs
private theorem wheel2044At16 : p109.wheel.CapTable wheel2044At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28917 wheel2044At16Qs (by decide +kernel)
private def wheel2044At32Qs : List (ℕ×ℕ) := [(5,7726),(10,7729),(35,7731),(9,7736),(13,7739),(6,7745),(1,7747),(3,7748),(10,7750),(9,7752),(3,7757),(45,7758),(10,7765),(0,7766),(0,7767),(20,7768)]
private def wheel2044At32Caps := absTableU 2 29110 wheel2044At32Qs
private theorem wheel2044At32 : p109.wheel.CapTable wheel2044At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29110 wheel2044At32Qs (by decide +kernel)
private def wheel2044At48Qs : List (ℕ×ℕ) := [(2,7772),(8,7773),(4,7780),(15,7781),(13,7785),(6,7789),(4,7791),(0,7792),(20,7793),(16,7796),(0,7799),(15,7800),(7,7803),(5,7804),(8,7805),(4,7808)]
private def wheel2044At48Caps := absTableU 2 29305 wheel2044At48Qs
private theorem wheel2044At48 : p109.wheel.CapTable wheel2044At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29305 wheel2044At48Qs (by decide +kernel)
private def wheel2044At64Qs : List (ℕ×ℕ) := [(2,7809),(3,7811),(1,7812),(6,7813),(0,7816),(4,7818),(1,7820),(23,7821),(8,7825),(17,7826),(6,7831),(8,7833),(22,7834),(0,7837),(6,7838),(1,7839)]
private def wheel2044At64Caps := absTableU 2 29448 wheel2044At64Qs
private theorem wheel2044At64 : p109.wheel.CapTable wheel2044At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29448 wheel2044At64Qs (by decide +kernel)
private def wheel2044At80Qs : List (ℕ×ℕ) := [(10,7840),(12,7841),(21,7848),(7,7851),(24,7852),(3,7856),(5,7857),(14,7862),(3,7863),(5,7865),(1,7866),(8,7867),(3,7869),(10,7871),(3,7874),(6,7876)]
private def wheel2044At80Caps := absTableU 2 29572 wheel2044At80Qs
private theorem wheel2044At80 : p109.wheel.CapTable wheel2044At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29572 wheel2044At80Qs (by decide +kernel)
private def wheel2044At96Qs : List (ℕ×ℕ) := [(6,7878),(9,7879),(4,7881),(19,7883),(7,7886),(4,7888),(3,7890),(19,7892),(3,7897),(6,7899),(9,7901),(0,7902),(1,7903),(12,7904),(3,7905),(1,7906)]
private def wheel2044At96Caps := absTableU 2 29723 wheel2044At96Qs
private theorem wheel2044At96 : p109.wheel.CapTable wheel2044At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29723 wheel2044At96Qs (by decide +kernel)
private def wheel2044At112Qs : List (ℕ×ℕ) := [(1,7907),(10,7908),(6,7911),(0,7913),(8,7915),(7,7916),(1,7918),(10,7919),(1,7922),(6,7923),(4,7924),(0,7926),(19,7927),(9,7928),(1,7931),(24,7932)]
private def wheel2044At112Caps := absTableU 2 29845 wheel2044At112Qs
private theorem wheel2044At112 : p109.wheel.CapTable wheel2044At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29845 wheel2044At112Qs (by decide +kernel)
private def wheel2044At128Qs : List (ℕ×ℕ) := [(3,7935),(3,7936),(6,7937),(4,7938),(8,7939),(0,7940),(3,7941),(0,7942),(39,7943),(16,7950),(2,7956),(4,7957),(3,7959),(27,7961),(1,7966),(7,7967)]
private def wheel2044At128Caps := absTableU 2 29968 wheel2044At128Qs
private theorem wheel2044At128 : p109.wheel.CapTable wheel2044At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29968 wheel2044At128Qs (by decide +kernel)
private def wheel2044At144Qs : List (ℕ×ℕ) := [(10,7970),(17,7974),(1,7977),(1,7978),(4,7979),(1,7980),(15,7981),(1,7986),(9,7987),(3,7989),(12,7991),(7,7994),(1,7996),(14,7997),(7,7999),(4,8000)]
private def wheel2044At144Caps := absTableU 2 30110 wheel2044At144Qs
private theorem wheel2044At144 : p109.wheel.CapTable wheel2044At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30110 wheel2044At144Qs (by decide +kernel)
private def wheel2044At160Qs : List (ℕ×ℕ) := [(2,8003),(4,8004),(3,8006),(4,8007),(5,8010),(31,8013),(6,8018),(2,8019),(22,8020),(2,8025),(3,8026),(2,8027),(17,8029),(5,8031),(5,8032),(13,8034)]
private def wheel2044At160Caps := absTableU 2 30233 wheel2044At160Qs
private theorem wheel2044At160 : p109.wheel.CapTable wheel2044At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30233 wheel2044At160Qs (by decide +kernel)
private def wheel2044At176Qs : List (ℕ×ℕ) := [(16,8038),(12,8041),(2,8046),(8,8047),(0,8049),(10,8050),(0,8053),(2,8054),(37,8055),(20,8060),(2,8063),(17,8064),(0,8066),(1,8067),(9,8069),(0,8071)]
private def wheel2044At176Caps := absTableU 2 30375 wheel2044At176Qs
private theorem wheel2044At176 : p109.wheel.CapTable wheel2044At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30375 wheel2044At176Qs (by decide +kernel)
private def wheel2044At192Qs : List (ℕ×ℕ) := [(1,8073),(16,8075),(31,8080),(19,8085),(2,8090),(2,8091),(5,8094),(7,8096),(4,8098),(6,8100),(2,8102),(4,8104),(6,8106),(12,8108),(19,8110),(2,8118)]
private def wheel2044At192Caps := absTableU 2 30527 wheel2044At192Qs
private theorem wheel2044At192 : p109.wheel.CapTable wheel2044At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30527 wheel2044At192Qs (by decide +kernel)
private def wheel2044At208Qs : List (ℕ×ℕ) := [(17,8119),(17,8121),(0,8125),(1,8126),(6,8127),(16,8128),(3,8132),(1,8134),(15,8135),(4,8138),(8,8141),(7,8143),(6,8145),(10,8148),(10,8150),(10,8152)]
private def wheel2044At208Caps := absTableU 2 30681 wheel2044At208Qs
private theorem wheel2044At208 : p109.wheel.CapTable wheel2044At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30681 wheel2044At208Qs (by decide +kernel)
private def wheel2044At224Qs : List (ℕ×ℕ) := [(34,8152),(7,8158),(6,8160),(4,8161),(13,8163),(2,8167),(7,8168),(6,8171),(5,8173),(3,8174),(22,8175),(49,8181),(13,8185),(0,8188),(1,8188),(22,8189)]
private def wheel2044At224Caps := absTableU 2 30828 wheel2044At224Qs
private theorem wheel2044At224 : p109.wheel.CapTable wheel2044At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30828 wheel2044At224Qs (by decide +kernel)
private def wheel2044At240Qs : List (ℕ×ℕ) := [(18,8195),(2,8197),(27,8198),(21,8206),(18,8212),(6,8213),(15,8215),(3,8222),(2,8224),(49,8226),(0,8239),(2,8239),(6,8240),(49,8244),(7,8255),(7,8258)]
private def wheel2044At240Caps := absTableU 2 31038 wheel2044At240Qs
private theorem wheel2044At240 : p109.wheel.CapTable wheel2044At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31038 wheel2044At240Qs (by decide +kernel)
private def wheel2044At256Qs : List (ℕ×ℕ) := [(11,8261),(9,8264),(28,8267),(32,8273),(27,8281),(8,8288),(15,8292),(11,8296),(2,8301),(16,8303),(50,8308),(9,8320),(32,8323),(10,8332),(12,8335),(32,8337)]
private def wheel2044At256Caps := absTableU 2 31286 wheel2044At256Qs
private theorem wheel2044At256 : p109.wheel.CapTable wheel2044At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31286 wheel2044At256Qs (by decide +kernel)
private def wheel2044At272Qs : List (ℕ×ℕ) := [(5,8343),(19,8343),(36,8348),(20,8361),(15,8365),(20,8372),(21,8374),(36,8378),(19,8389),(29,8395),(56,8401),(13,8415),(78,8420),(16,8441),(4,8446),(43,8449)]
private def wheel2044At272Caps := absTableU 2 31606 wheel2044At272Qs
private theorem wheel2044At272 : p109.wheel.CapTable wheel2044At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31606 wheel2044At272Qs (by decide +kernel)
private def wheel2044At288Qs : List (ℕ×ℕ) := [(56,8459),(47,8469),(53,8481),(0,8492)]
private def wheel2044At288Caps := absTableU 2 32052 wheel2044At288Qs
private theorem wheel2044At288 : p109.wheel.CapTable wheel2044At288Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 32052 wheel2044At288Qs (by decide +kernel)
def C2044 : List (ℕ×ℕ) := [wheel2044At0Caps,wheel2044At16Caps,wheel2044At32Caps,wheel2044At48Caps,wheel2044At64Caps,wheel2044At80Caps,wheel2044At96Caps,wheel2044At112Caps,wheel2044At128Caps,wheel2044At144Caps,wheel2044At160Caps,wheel2044At176Caps,wheel2044At192Caps,wheel2044At208Caps,wheel2044At224Caps,wheel2044At240Caps,wheel2044At256Caps,wheel2044At272Caps,wheel2044At288Caps].flatten
private theorem caps2044 : p109.wheel.CapTable C2044 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2044At0 item hit
  · exact wheel2044At16 item hit
  · exact wheel2044At32 item hit
  · exact wheel2044At48 item hit
  · exact wheel2044At64 item hit
  · exact wheel2044At80 item hit
  · exact wheel2044At96 item hit
  · exact wheel2044At112 item hit
  · exact wheel2044At128 item hit
  · exact wheel2044At144 item hit
  · exact wheel2044At160 item hit
  · exact wheel2044At176 item hit
  · exact wheel2044At192 item hit
  · exact wheel2044At208 item hit
  · exact wheel2044At224 item hit
  · exact wheel2044At240 item hit
  · exact wheel2044At256 item hit
  · exact wheel2044At272 item hit
  · exact wheel2044At288 item hit
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1239088966807000000 242744000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p109.wheel.CapTable C2044 := caps2044
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(81,7111),(68,7131),(9,7151),(46,7153),(6,7167),(6,7169),(13,7171),(37,7174),(0,7183),(12,7184),(21,7186),(6,7192),(17,7194),(2,7198),(37,7200),(11,7206),(5,7212),(6,7215),(20,7216),(16,7217),(2,7223),(18,7224),(5,7230),(20,7232),(3,7239),(12,7240),(17,7243),(26,7248),(2,7251),(12,7253),(23,7254),(14,7259),(5,7262),(2,7264),(10,7265),(3,7268),(5,7270),(1,7273),(25,7274),(12,7277),(20,7280),(2,7284),(11,7285),(2,7287),(0,7288),(14,7289),(2,7292),(14,7294),(18,7297),(25,7301),(1,7307),(1,7308),(16,7309),(4,7312),(4,7314),(2,7317),(6,7318),(20,7320),(1,7325),(6,7326),(25,7329),(7,7332),(7,7335),(2,7337),(0,7338),(9,7339),(0,7341),(3,7342),(4,7344),(2,7346),(0,7347),(26,7348),(0,7356),(1,7357),(1,7358),(12,7359),(7,7361),(19,7363),(7,7364),(19,7366),(6,7367),(1,7370),(1,7371),(18,7372),(6,7374),(11,7375),(1,7376),(4,7377),(13,7379),(11,7384),(7,7387),(3,7390),(14,7391),(4,7394),(4,7397),(17,7400),(1,7401),(1,7402),(25,7403),(10,7409),(11,7410),(14,7414),(1,7416),(1,7418),(1,7419),(4,7420),(2,7422),(12,7423),(11,7428),(9,7431),(17,7432),(7,7437),(26,7438),(1,7440),(3,7441),(30,7442),(4,7448),(7,7450),(15,7451),(4,7455),(8,7456),(2,7457),(2,7459),(11,7460),(1,7463),(11,7464),(21,7467),(2,7471),(2,7473),(12,7474),(4,7478),(3,7480),(20,7483),(4,7484),(3,7486),(5,7487),(32,7488),(2,7496),(17,7497),(1,7498),(5,7499),(12,7500),(10,7507),(12,7510),(4,7515),(20,7517),(26,7519),(6,7527),(38,7529),(11,7540),(1,7542),(5,7543),(9,7544),(10,7546),(12,7548),(13,7551),(2,7554),(29,7555),(2,7562),(0,7563),(14,7564),(0,7568),(9,7569),(18,7571),(7,7576),(12,7578),(1,7582),(7,7584),(34,7585),(5,7594),(1,7597),(3,7598),(7,7600),(7,7603),(6,7605),(24,7606),(5,7610),(43,7612),(0,7619),(6,7621),(1,7623),(20,7623),(2,7630),(2,7631),(2,7632),(11,7633),(4,7639),(7,7641),(6,7644),(25,7645),(1,7649),(36,7650),(1,7659),(37,7660),(10,7664),(7,7665),(4,7667),(6,7670),(11,7672),(2,7675),(9,7676),(6,7677),(26,7680),(11,7688),(0,7692),(46,7692),(5,7702),(17,7705),(13,7708),(4,7713),(9,7715),(2,7716),(26,7717),(36,7722),(14,7731),(36,7736),(41,7742),(5,7757),(1,7759),(3,7760),(34,7761),(13,7764),(42,7766),(17,7783),(6,7786),(39,7788),(26,7797),(2,7803),(7,7803),(38,7804),(42,7819),(10,7829),(17,7830),(32,7834),(29,7840),(41,7849),(50,7855),(25,7869),(24,7877),(29,7884),(12,7889),(92,7894),(93,7918),(0,7937)]
private def wheel2046At0Qs : List (ℕ×ℕ) := [(81,7111),(68,7131),(9,7151),(46,7153),(6,7167),(6,7169),(13,7171),(37,7174),(0,7183),(12,7184),(21,7186),(6,7192),(17,7194),(2,7198),(37,7200),(11,7206)]
private def wheel2046At0Caps := absTableU 2 26615 wheel2046At0Qs
private theorem wheel2046At0 : p109.wheel.CapTable wheel2046At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26615 wheel2046At0Qs (by decide +kernel)
private def wheel2046At16Qs : List (ℕ×ℕ) := [(5,7212),(6,7215),(20,7216),(16,7217),(2,7223),(18,7224),(5,7230),(20,7232),(3,7239),(12,7240),(17,7243),(26,7248),(2,7251),(12,7253),(23,7254),(14,7259)]
private def wheel2046At16Caps := absTableU 2 27003 wheel2046At16Qs
private theorem wheel2046At16 : p109.wheel.CapTable wheel2046At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27003 wheel2046At16Qs (by decide +kernel)
private def wheel2046At32Qs : List (ℕ×ℕ) := [(5,7262),(2,7264),(10,7265),(3,7268),(5,7270),(1,7273),(25,7274),(12,7277),(20,7280),(2,7284),(11,7285),(2,7287),(0,7288),(14,7289),(2,7292),(14,7294)]
private def wheel2046At32Caps := absTableU 2 27220 wheel2046At32Qs
private theorem wheel2046At32 : p109.wheel.CapTable wheel2046At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27220 wheel2046At32Qs (by decide +kernel)
private def wheel2046At48Qs : List (ℕ×ℕ) := [(18,7297),(25,7301),(1,7307),(1,7308),(16,7309),(4,7312),(4,7314),(2,7317),(6,7318),(20,7320),(1,7325),(6,7326),(25,7329),(7,7332),(7,7335),(2,7337)]
private def wheel2046At48Caps := absTableU 2 27364 wheel2046At48Qs
private theorem wheel2046At48 : p109.wheel.CapTable wheel2046At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27364 wheel2046At48Qs (by decide +kernel)
private def wheel2046At64Qs : List (ℕ×ℕ) := [(0,7338),(9,7339),(0,7341),(3,7342),(4,7344),(2,7346),(0,7347),(26,7348),(0,7356),(1,7357),(1,7358),(12,7359),(7,7361),(19,7363),(7,7364),(19,7366)]
private def wheel2046At64Caps := absTableU 2 27525 wheel2046At64Qs
private theorem wheel2046At64 : p109.wheel.CapTable wheel2046At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27525 wheel2046At64Qs (by decide +kernel)
private def wheel2046At80Qs : List (ℕ×ℕ) := [(6,7367),(1,7370),(1,7371),(18,7372),(6,7374),(11,7375),(1,7376),(4,7377),(13,7379),(11,7384),(7,7387),(3,7390),(14,7391),(4,7394),(4,7397),(17,7400)]
private def wheel2046At80Caps := absTableU 2 27651 wheel2046At80Qs
private theorem wheel2046At80 : p109.wheel.CapTable wheel2046At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27651 wheel2046At80Qs (by decide +kernel)
private def wheel2046At96Qs : List (ℕ×ℕ) := [(1,7401),(1,7402),(25,7403),(10,7409),(11,7410),(14,7414),(1,7416),(1,7418),(1,7419),(4,7420),(2,7422),(12,7423),(11,7428),(9,7431),(17,7432),(7,7437)]
private def wheel2046At96Caps := absTableU 2 27788 wheel2046At96Qs
private theorem wheel2046At96 : p109.wheel.CapTable wheel2046At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27788 wheel2046At96Qs (by decide +kernel)
private def wheel2046At112Qs : List (ℕ×ℕ) := [(26,7438),(1,7440),(3,7441),(30,7442),(4,7448),(7,7450),(15,7451),(4,7455),(8,7456),(2,7457),(2,7459),(11,7460),(1,7463),(11,7464),(21,7467),(2,7471)]
private def wheel2046At112Caps := absTableU 2 27931 wheel2046At112Qs
private theorem wheel2046At112 : p109.wheel.CapTable wheel2046At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27931 wheel2046At112Qs (by decide +kernel)
private def wheel2046At128Qs : List (ℕ×ℕ) := [(2,7473),(12,7474),(4,7478),(3,7480),(20,7483),(4,7484),(3,7486),(5,7487),(32,7488),(2,7496),(17,7497),(1,7498),(5,7499),(12,7500),(10,7507),(12,7510)]
private def wheel2046At128Caps := absTableU 2 28095 wheel2046At128Qs
private theorem wheel2046At128 : p109.wheel.CapTable wheel2046At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28095 wheel2046At128Qs (by decide +kernel)
private def wheel2046At144Qs : List (ℕ×ℕ) := [(4,7515),(20,7517),(26,7519),(6,7527),(38,7529),(11,7540),(1,7542),(5,7543),(9,7544),(10,7546),(12,7548),(13,7551),(2,7554),(29,7555),(2,7562),(0,7563)]
private def wheel2046At144Caps := absTableU 2 28255 wheel2046At144Qs
private theorem wheel2046At144 : p109.wheel.CapTable wheel2046At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28255 wheel2046At144Qs (by decide +kernel)
private def wheel2046At160Qs : List (ℕ×ℕ) := [(14,7564),(0,7568),(9,7569),(18,7571),(7,7576),(12,7578),(1,7582),(7,7584),(34,7585),(5,7594),(1,7597),(3,7598),(7,7600),(7,7603),(6,7605),(24,7606)]
private def wheel2046At160Caps := absTableU 2 28459 wheel2046At160Qs
private theorem wheel2046At160 : p109.wheel.CapTable wheel2046At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28459 wheel2046At160Qs (by decide +kernel)
private def wheel2046At176Qs : List (ℕ×ℕ) := [(5,7610),(43,7612),(0,7619),(6,7621),(1,7623),(20,7623),(2,7630),(2,7631),(2,7632),(11,7633),(4,7639),(7,7641),(6,7644),(25,7645),(1,7649),(36,7650)]
private def wheel2046At176Caps := absTableU 2 28630 wheel2046At176Qs
private theorem wheel2046At176 : p109.wheel.CapTable wheel2046At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28630 wheel2046At176Qs (by decide +kernel)
private def wheel2046At192Qs : List (ℕ×ℕ) := [(1,7659),(37,7660),(10,7664),(7,7665),(4,7667),(6,7670),(11,7672),(2,7675),(9,7676),(6,7677),(26,7680),(11,7688),(0,7692),(46,7692),(5,7702),(17,7705)]
private def wheel2046At192Caps := absTableU 2 28817 wheel2046At192Qs
private theorem wheel2046At192 : p109.wheel.CapTable wheel2046At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28817 wheel2046At192Qs (by decide +kernel)
private def wheel2046At208Qs : List (ℕ×ℕ) := [(13,7708),(4,7713),(9,7715),(2,7716),(26,7717),(36,7722),(14,7731),(36,7736),(41,7742),(5,7757),(1,7759),(3,7760),(34,7761),(13,7764),(42,7766),(17,7783)]
private def wheel2046At208Caps := absTableU 2 29031 wheel2046At208Qs
private theorem wheel2046At208 : p109.wheel.CapTable wheel2046At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29031 wheel2046At208Qs (by decide +kernel)
private def wheel2046At224Qs : List (ℕ×ℕ) := [(6,7786),(39,7788),(26,7797),(2,7803),(7,7803),(38,7804),(42,7819),(10,7829),(17,7830),(32,7834),(29,7840),(41,7849),(50,7855),(25,7869),(24,7877),(29,7884)]
private def wheel2046At224Caps := absTableU 2 29343 wheel2046At224Qs
private theorem wheel2046At224 : p109.wheel.CapTable wheel2046At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29343 wheel2046At224Qs (by decide +kernel)
private def wheel2046At240Qs : List (ℕ×ℕ) := [(12,7889),(92,7894),(93,7918),(0,7937)]
private def wheel2046At240Caps := absTableU 2 29776 wheel2046At240Qs
private theorem wheel2046At240 : p109.wheel.CapTable wheel2046At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29776 wheel2046At240Qs (by decide +kernel)
def C2046 : List (ℕ×ℕ) := [wheel2046At0Caps,wheel2046At16Caps,wheel2046At32Caps,wheel2046At48Caps,wheel2046At64Caps,wheel2046At80Caps,wheel2046At96Caps,wheel2046At112Caps,wheel2046At128Caps,wheel2046At144Caps,wheel2046At160Caps,wheel2046At176Caps,wheel2046At192Caps,wheel2046At208Caps,wheel2046At224Caps,wheel2046At240Caps].flatten
private theorem caps2046 : p109.wheel.CapTable C2046 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel2046At0 item hit
  · exact wheel2046At16 item hit
  · exact wheel2046At32 item hit
  · exact wheel2046At48 item hit
  · exact wheel2046At64 item hit
  · exact wheel2046At80 item hit
  · exact wheel2046At96 item hit
  · exact wheel2046At112 item hit
  · exact wheel2046At128 item hit
  · exact wheel2046At144 item hit
  · exact wheel2046At160 item hit
  · exact wheel2046At176 item hit
  · exact wheel2046At192 item hit
  · exact wheel2046At208 item hit
  · exact wheel2046At224 item hit
  · exact wheel2046At240 item hit
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1237011588464000000 242198000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p109.wheel.CapTable C2046 := caps2046
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(84,6659),(29,6678),(57,6681),(19,6697),(35,6702),(20,6712),(14,6715),(41,6724),(5,6731),(38,6734),(0,6742),(21,6743),(7,6749),(13,6753),(11,6757),(23,6762),(3,6770),(20,6772),(2,6774),(7,6776),(2,6778),(30,6780),(14,6787),(6,6789),(0,6791),(5,6792),(18,6794),(8,6800),(5,6803),(14,6805),(1,6809),(13,6810),(11,6814),(12,6817),(9,6819),(5,6822),(11,6824),(4,6828),(11,6829),(2,6832),(6,6834),(9,6835),(14,6839),(9,6843),(2,6847),(11,6848),(0,6851),(4,6852),(17,6854),(6,6856),(1,6857),(8,6858),(8,6860),(25,6862),(20,6865),(0,6866),(1,6867),(6,6868),(1,6869),(10,6871),(22,6873),(15,6877),(7,6880),(1,6882),(25,6883),(7,6887),(3,6890),(11,6891),(13,6894),(2,6900),(14,6902),(2,6905),(20,6906),(3,6915),(2,6916),(4,6918),(15,6919),(11,6920),(4,6921),(23,6923),(6,6926),(4,6927),(14,6928),(5,6931),(0,6933),(5,6934),(10,6936),(11,6939),(0,6941),(1,6942),(5,6943),(6,6945),(5,6946),(19,6947),(12,6950),(6,6954),(0,6958),(8,6959),(9,6960),(1,6963),(18,6964),(16,6966),(11,6971),(0,6973),(19,6974),(18,6977),(1,6979),(14,6980),(5,6983),(1,6985),(4,6986),(1,6988),(13,6989),(4,6992),(1,6993),(4,6994),(37,6996),(2,7001),(33,7003),(7,7011),(6,7015),(12,7019),(18,7021),(5,7026),(8,7027),(4,7028),(2,7031),(2,7033),(3,7034),(14,7035),(5,7038),(1,7039),(8,7040),(3,7041),(4,7044),(44,7046),(30,7056),(10,7065),(4,7069),(1,7070),(5,7071),(6,7073),(9,7074),(12,7078),(7,7080),(26,7082),(14,7085),(6,7088),(2,7090),(13,7091),(24,7096),(5,7097),(29,7101),(1,7109),(9,7110),(8,7113),(10,7115),(8,7117),(2,7120),(41,7121),(2,7131),(0,7132),(3,7133),(0,7135),(2,7136),(32,7137),(18,7141),(6,7149),(19,7152),(0,7156),(1,7157),(14,7158),(11,7162),(4,7165),(12,7167),(0,7170),(13,7171),(4,7174),(16,7176),(15,7179),(13,7183),(15,7186),(33,7190),(3,7200),(28,7202),(4,7203),(6,7206),(10,7208),(6,7215),(24,7216),(40,7219),(13,7232),(28,7235),(3,7246),(8,7247),(26,7248),(32,7251),(11,7256),(0,7260),(38,7260),(3,7273),(40,7276),(8,7282),(7,7282),(50,7284),(16,7296),(51,7301),(2,7313),(15,7314),(14,7322),(6,7324),(37,7326),(39,7333),(4,7349),(66,7349),(13,7364),(24,7367),(61,7372),(85,7386),(59,7409),(26,7423),(0,7432)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(84,6659),(29,6678),(57,6681),(19,6697),(35,6702),(20,6712),(14,6715),(41,6724),(5,6731),(38,6734),(0,6742),(21,6743),(7,6749),(13,6753),(11,6757),(23,6762)]
private def wheel2048At0Caps := absTableU 2 24788 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24788 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(3,6770),(20,6772),(2,6774),(7,6776),(2,6778),(30,6780),(14,6787),(6,6789),(0,6791),(5,6792),(18,6794),(8,6800),(5,6803),(14,6805),(1,6809),(13,6810)]
private def wheel2048At16Caps := absTableU 2 25221 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25221 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(11,6814),(12,6817),(9,6819),(5,6822),(11,6824),(4,6828),(11,6829),(2,6832),(6,6834),(9,6835),(14,6839),(9,6843),(2,6847),(11,6848),(0,6851),(4,6852)]
private def wheel2048At32Caps := absTableU 2 25385 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25385 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(17,6854),(6,6856),(1,6857),(8,6858),(8,6860),(25,6862),(20,6865),(0,6866),(1,6867),(6,6868),(1,6869),(10,6871),(22,6873),(15,6877),(7,6880),(1,6882)]
private def wheel2048At48Caps := absTableU 2 25521 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25521 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(25,6883),(7,6887),(3,6890),(11,6891),(13,6894),(2,6900),(14,6902),(2,6905),(20,6906),(3,6915),(2,6916),(4,6918),(15,6919),(11,6920),(4,6921),(23,6923)]
private def wheel2048At64Caps := absTableU 2 25685 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25685 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(6,6926),(4,6927),(14,6928),(5,6931),(0,6933),(5,6934),(10,6936),(11,6939),(0,6941),(1,6942),(5,6943),(6,6945),(5,6946),(19,6947),(12,6950),(6,6954)]
private def wheel2048At80Caps := absTableU 2 25860 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25860 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(0,6958),(8,6959),(9,6960),(1,6963),(18,6964),(16,6966),(11,6971),(0,6973),(19,6974),(18,6977),(1,6979),(14,6980),(5,6983),(1,6985),(4,6986),(1,6988)]
private def wheel2048At96Caps := absTableU 2 25985 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25985 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(13,6989),(4,6992),(1,6993),(4,6994),(37,6996),(2,7001),(33,7003),(7,7011),(6,7015),(12,7019),(18,7021),(5,7026),(8,7027),(4,7028),(2,7031),(2,7033)]
private def wheel2048At112Caps := absTableU 2 26127 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26127 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(3,7034),(14,7035),(5,7038),(1,7039),(8,7040),(3,7041),(4,7044),(44,7046),(30,7056),(10,7065),(4,7069),(1,7070),(5,7071),(6,7073),(9,7074),(12,7078)]
private def wheel2048At128Caps := absTableU 2 26301 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26301 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(7,7080),(26,7082),(14,7085),(6,7088),(2,7090),(13,7091),(24,7096),(5,7097),(29,7101),(1,7109),(9,7110),(8,7113),(10,7115),(8,7117),(2,7120),(41,7121)]
private def wheel2048At144Caps := absTableU 2 26476 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26476 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(2,7131),(0,7132),(3,7133),(0,7135),(2,7136),(32,7137),(18,7141),(6,7149),(19,7152),(0,7156),(1,7157),(14,7158),(11,7162),(4,7165),(12,7167),(0,7170)]
private def wheel2048At160Caps := absTableU 2 26697 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26697 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(13,7171),(4,7174),(16,7176),(15,7179),(13,7183),(15,7186),(33,7190),(3,7200),(28,7202),(4,7203),(6,7206),(10,7208),(6,7215),(24,7216),(40,7219),(13,7232)]
private def wheel2048At176Caps := absTableU 2 26837 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26837 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(28,7235),(3,7246),(8,7247),(26,7248),(32,7251),(11,7256),(0,7260),(38,7260),(3,7273),(40,7276),(8,7282),(7,7282),(50,7284),(16,7296),(51,7301),(2,7313)]
private def wheel2048At192Caps := absTableU 2 27096 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27096 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(15,7314),(14,7322),(6,7324),(37,7326),(39,7333),(4,7349),(66,7349),(13,7364),(24,7367),(61,7372),(85,7386),(59,7409),(26,7423),(0,7432)]
private def wheel2048At208Caps := absTableU 2 27435 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27435 wheel2048At208Qs (by decide +kernel)
def C2048 : List (ℕ×ℕ) := [wheel2048At0Caps,wheel2048At16Caps,wheel2048At32Caps,wheel2048At48Caps,wheel2048At64Caps,wheel2048At80Caps,wheel2048At96Caps,wheel2048At112Caps,wheel2048At128Caps,wheel2048At144Caps,wheel2048At160Caps,wheel2048At176Caps,wheel2048At192Caps,wheel2048At208Caps].flatten
private theorem caps2048 : p109.wheel.CapTable C2048 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1234719509393000000 241654000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(42,6222),(22,6233),(15,6239),(20,6245),(24,6249),(2,6254),(7,6257),(29,6259),(26,6265),(3,6268),(22,6269),(2,6274),(44,6275),(4,6285),(11,6286),(4,6288),(2,6291),(39,6292),(1,6305),(4,6306),(2,6308),(30,6309),(26,6317),(22,6318),(2,6322),(5,6323),(2,6326),(0,6327),(40,6328),(12,6337),(1,6341),(12,6342),(1,6344),(3,6345),(1,6346),(8,6347),(32,6351),(5,6356),(7,6358),(3,6362),(11,6364),(8,6369),(15,6371),(11,6373),(5,6375),(7,6377),(18,6380),(3,6382),(10,6384),(7,6386),(5,6388),(3,6389),(10,6393),(2,6395),(24,6397),(1,6401),(2,6402),(0,6403),(4,6404),(10,6406),(17,6409),(1,6414),(25,6415),(8,6418),(9,6421),(5,6423),(19,6425),(3,6431),(1,6432),(14,6433),(3,6435),(1,6437),(1,6438),(20,6439),(1,6440),(3,6441),(18,6443),(1,6447),(16,6448),(1,6450),(2,6451),(0,6452),(1,6453),(2,6454),(26,6455),(8,6463),(9,6465),(3,6469),(3,6471),(0,6472),(4,6473),(8,6475),(0,6476),(2,6477),(3,6478),(24,6479),(2,6480),(8,6481),(11,6482),(0,6486),(4,6487),(1,6488),(4,6489),(4,6490),(0,6493),(14,6494),(0,6495),(0,6496),(2,6497),(6,6498),(1,6501),(5,6502),(5,6504),(11,6505),(2,6507),(2,6508),(3,6510),(10,6511),(9,6513),(1,6516),(0,6517),(9,6518),(21,6520),(0,6524),(2,6525),(1,6526),(1,6527),(4,6528),(1,6530),(0,6531),(16,6532),(1,6534),(2,6535),(7,6536),(1,6537),(1,6538),(21,6539),(0,6542),(2,6543),(1,6544),(6,6545),(7,6547),(3,6550),(11,6552),(11,6553),(14,6555),(1,6559),(5,6560),(7,6561),(1,6562),(8,6563),(11,6564),(4,6565),(14,6567),(0,6570),(9,6571),(6,6573),(9,6575),(16,6577),(0,6581),(2,6582),(4,6583),(2,6585),(5,6586),(9,6588),(1,6591),(15,6592),(11,6596),(1,6599),(6,6600),(4,6602),(11,6603),(0,6607),(12,6608),(1,6613),(1,6614),(23,6615),(24,6616),(1,6621),(6,6622),(2,6624),(5,6625),(3,6626),(7,6627),(16,6629),(22,6635),(1,6641),(11,6643),(1,6644),(8,6645),(2,6646),(17,6647),(4,6651),(15,6653),(0,6656),(8,6657),(17,6660),(2,6663),(13,6664),(8,6666),(2,6669),(20,6671),(4,6675),(3,6675),(45,6676),(14,6684),(1,6687),(0,6688),(3,6689),(1,6691),(1,6691),(0,6692),(17,6693),(0,6697),(0,6698),(12,6699),(38,6701),(1,6712),(23,6712),(5,6718),(2,6720),(2,6722),(34,6724),(4,6729),(1,6731),(3,6731),(3,6733),(18,6735),(7,6737),(22,6740),(4,6747),(11,6748),(0,6752),(10,6753),(23,6756),(14,6767),(1,6770),(22,6771),(1,6774),(0,6775),(7,6776),(2,6778),(24,6780),(28,6785),(6,6792),(5,6795),(1,6797),(6,6797),(24,6799),(23,6807),(10,6814),(8,6816),(14,6819),(5,6822),(11,6824),(6,6828),(12,6830),(25,6834),(13,6841),(4,6846),(53,6848),(5,6860),(0,6861),(58,6861),(1,6869),(10,6871),(5,6873),(68,6874),(10,6887),(27,6891),(2,6901),(48,6903),(79,6919),(16,6931),(62,6935),(0,6950)]
private def wheel2050At0Qs : List (ℕ×ℕ) := [(42,6222),(22,6233),(15,6239),(20,6245),(24,6249),(2,6254),(7,6257),(29,6259),(26,6265),(3,6268),(22,6269),(2,6274),(44,6275),(4,6285),(11,6286),(4,6288)]
private def wheel2050At0Caps := absTableU 2 23042 wheel2050At0Qs
private theorem wheel2050At0 : p109.wheel.CapTable wheel2050At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23042 wheel2050At0Qs (by decide +kernel)
private def wheel2050At16Qs : List (ℕ×ℕ) := [(2,6291),(39,6292),(1,6305),(4,6306),(2,6308),(30,6309),(26,6317),(22,6318),(2,6322),(5,6323),(2,6326),(0,6327),(40,6328),(12,6337),(1,6341),(12,6342)]
private def wheel2050At16Caps := absTableU 2 23335 wheel2050At16Qs
private theorem wheel2050At16 : p109.wheel.CapTable wheel2050At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23335 wheel2050At16Qs (by decide +kernel)
private def wheel2050At32Qs : List (ℕ×ℕ) := [(1,6344),(3,6345),(1,6346),(8,6347),(32,6351),(5,6356),(7,6358),(3,6362),(11,6364),(8,6369),(15,6371),(11,6373),(5,6375),(7,6377),(18,6380),(3,6382)]
private def wheel2050At32Caps := absTableU 2 23551 wheel2050At32Qs
private theorem wheel2050At32 : p109.wheel.CapTable wheel2050At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23551 wheel2050At32Qs (by decide +kernel)
private def wheel2050At48Qs : List (ℕ×ℕ) := [(10,6384),(7,6386),(5,6388),(3,6389),(10,6393),(2,6395),(24,6397),(1,6401),(2,6402),(0,6403),(4,6404),(10,6406),(17,6409),(1,6414),(25,6415),(8,6418)]
private def wheel2050At48Caps := absTableU 2 23705 wheel2050At48Qs
private theorem wheel2050At48 : p109.wheel.CapTable wheel2050At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23705 wheel2050At48Qs (by decide +kernel)
private def wheel2050At64Qs : List (ℕ×ℕ) := [(9,6421),(5,6423),(19,6425),(3,6431),(1,6432),(14,6433),(3,6435),(1,6437),(1,6438),(20,6439),(1,6440),(3,6441),(18,6443),(1,6447),(16,6448),(1,6450)]
private def wheel2050At64Caps := absTableU 2 23850 wheel2050At64Qs
private theorem wheel2050At64 : p109.wheel.CapTable wheel2050At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23850 wheel2050At64Qs (by decide +kernel)
private def wheel2050At80Qs : List (ℕ×ℕ) := [(2,6451),(0,6452),(1,6453),(2,6454),(26,6455),(8,6463),(9,6465),(3,6469),(3,6471),(0,6472),(4,6473),(8,6475),(0,6476),(2,6477),(3,6478),(24,6479)]
private def wheel2050At80Caps := absTableU 2 23982 wheel2050At80Qs
private theorem wheel2050At80 : p109.wheel.CapTable wheel2050At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23982 wheel2050At80Qs (by decide +kernel)
private def wheel2050At96Qs : List (ℕ×ℕ) := [(2,6480),(8,6481),(11,6482),(0,6486),(4,6487),(1,6488),(4,6489),(4,6490),(0,6493),(14,6494),(0,6495),(0,6496),(2,6497),(6,6498),(1,6501),(5,6502)]
private def wheel2050At96Caps := absTableU 2 24093 wheel2050At96Qs
private theorem wheel2050At96 : p109.wheel.CapTable wheel2050At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24093 wheel2050At96Qs (by decide +kernel)
private def wheel2050At112Qs : List (ℕ×ℕ) := [(5,6504),(11,6505),(2,6507),(2,6508),(3,6510),(10,6511),(9,6513),(1,6516),(0,6517),(9,6518),(21,6520),(0,6524),(2,6525),(1,6526),(1,6527),(4,6528)]
private def wheel2050At112Caps := absTableU 2 24171 wheel2050At112Qs
private theorem wheel2050At112 : p109.wheel.CapTable wheel2050At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24171 wheel2050At112Qs (by decide +kernel)
private def wheel2050At128Qs : List (ℕ×ℕ) := [(1,6530),(0,6531),(16,6532),(1,6534),(2,6535),(7,6536),(1,6537),(1,6538),(21,6539),(0,6542),(2,6543),(1,6544),(6,6545),(7,6547),(3,6550),(11,6552)]
private def wheel2050At128Caps := absTableU 2 24268 wheel2050At128Qs
private theorem wheel2050At128 : p109.wheel.CapTable wheel2050At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24268 wheel2050At128Qs (by decide +kernel)
private def wheel2050At144Qs : List (ℕ×ℕ) := [(11,6553),(14,6555),(1,6559),(5,6560),(7,6561),(1,6562),(8,6563),(11,6564),(4,6565),(14,6567),(0,6570),(9,6571),(6,6573),(9,6575),(16,6577),(0,6581)]
private def wheel2050At144Caps := absTableU 2 24364 wheel2050At144Qs
private theorem wheel2050At144 : p109.wheel.CapTable wheel2050At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24364 wheel2050At144Qs (by decide +kernel)
private def wheel2050At160Qs : List (ℕ×ℕ) := [(2,6582),(4,6583),(2,6585),(5,6586),(9,6588),(1,6591),(15,6592),(11,6596),(1,6599),(6,6600),(4,6602),(11,6603),(0,6607),(12,6608),(1,6613),(1,6614)]
private def wheel2050At160Caps := absTableU 2 24496 wheel2050At160Qs
private theorem wheel2050At160 : p109.wheel.CapTable wheel2050At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24496 wheel2050At160Qs (by decide +kernel)
private def wheel2050At176Qs : List (ℕ×ℕ) := [(23,6615),(24,6616),(1,6621),(6,6622),(2,6624),(5,6625),(3,6626),(7,6627),(16,6629),(22,6635),(1,6641),(11,6643),(1,6644),(8,6645),(2,6646),(17,6647)]
private def wheel2050At176Caps := absTableU 2 24597 wheel2050At176Qs
private theorem wheel2050At176 : p109.wheel.CapTable wheel2050At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24597 wheel2050At176Qs (by decide +kernel)
private def wheel2050At192Qs : List (ℕ×ℕ) := [(4,6651),(15,6653),(0,6656),(8,6657),(17,6660),(2,6663),(13,6664),(8,6666),(2,6669),(20,6671),(4,6675),(3,6675),(45,6676),(14,6684),(1,6687),(0,6688)]
private def wheel2050At192Caps := absTableU 2 24762 wheel2050At192Qs
private theorem wheel2050At192 : p109.wheel.CapTable wheel2050At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24762 wheel2050At192Qs (by decide +kernel)
private def wheel2050At208Qs : List (ℕ×ℕ) := [(3,6689),(1,6691),(1,6691),(0,6692),(17,6693),(0,6697),(0,6698),(12,6699),(38,6701),(1,6712),(23,6712),(5,6718),(2,6720),(2,6722),(34,6724),(4,6729)]
private def wheel2050At208Caps := absTableU 2 24934 wheel2050At208Qs
private theorem wheel2050At208 : p109.wheel.CapTable wheel2050At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24934 wheel2050At208Qs (by decide +kernel)
private def wheel2050At224Qs : List (ℕ×ℕ) := [(1,6731),(3,6731),(3,6733),(18,6735),(7,6737),(22,6740),(4,6747),(11,6748),(0,6752),(10,6753),(23,6756),(14,6767),(1,6770),(22,6771),(1,6774),(0,6775)]
private def wheel2050At224Caps := absTableU 2 25093 wheel2050At224Qs
private theorem wheel2050At224 : p109.wheel.CapTable wheel2050At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25093 wheel2050At224Qs (by decide +kernel)
private def wheel2050At240Qs : List (ℕ×ℕ) := [(7,6776),(2,6778),(24,6780),(28,6785),(6,6792),(5,6795),(1,6797),(6,6797),(24,6799),(23,6807),(10,6814),(8,6816),(14,6819),(5,6822),(11,6824),(6,6828)]
private def wheel2050At240Caps := absTableU 2 25249 wheel2050At240Qs
private theorem wheel2050At240 : p109.wheel.CapTable wheel2050At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25249 wheel2050At240Qs (by decide +kernel)
private def wheel2050At256Qs : List (ℕ×ℕ) := [(12,6830),(25,6834),(13,6841),(4,6846),(53,6848),(5,6860),(0,6861),(58,6861),(1,6869),(10,6871),(5,6873),(68,6874),(10,6887),(27,6891),(2,6901),(48,6903)]
private def wheel2050At256Caps := absTableU 2 25445 wheel2050At256Qs
private theorem wheel2050At256 : p109.wheel.CapTable wheel2050At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25445 wheel2050At256Qs (by decide +kernel)
private def wheel2050At272Qs : List (ℕ×ℕ) := [(79,6919),(16,6931),(62,6935),(0,6950)]
private def wheel2050At272Caps := absTableU 2 25802 wheel2050At272Qs
private theorem wheel2050At272 : p109.wheel.CapTable wheel2050At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25802 wheel2050At272Qs (by decide +kernel)
def C2050 : List (ℕ×ℕ) := [wheel2050At0Caps,wheel2050At16Caps,wheel2050At32Caps,wheel2050At48Caps,wheel2050At64Caps,wheel2050At80Caps,wheel2050At96Caps,wheel2050At112Caps,wheel2050At128Caps,wheel2050At144Caps,wheel2050At160Caps,wheel2050At176Caps,wheel2050At192Caps,wheel2050At208Caps,wheel2050At224Caps,wheel2050At240Caps,wheel2050At256Caps,wheel2050At272Caps].flatten
private theorem caps2050 : p109.wheel.CapTable C2050 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2050At256 item hit
  · exact wheel2050At272 item hit
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1229556958320000000 241111000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p109.wheel.CapTable C2050 := caps2050
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(58,5823),(12,5839),(38,5841),(1,5855),(23,5856),(37,5861),(1,5868),(5,5870),(19,5872),(18,5877),(1,5885),(3,5886),(58,5888),(3,5896),(3,5897),(8,5898),(3,5901),(31,5904),(22,5912),(6,5915),(0,5918),(2,5919),(0,5921),(10,5922),(18,5927),(1,5931),(17,5932),(16,5935),(6,5937),(4,5938),(5,5939),(16,5941),(5,5942),(13,5943),(9,5949),(4,5951),(3,5953),(10,5956),(12,5958),(11,5960),(1,5964),(3,5965),(14,5966),(1,5970),(14,5971),(2,5974),(9,5976),(3,5979),(6,5981),(20,5982),(8,5985),(7,5986),(20,5987),(6,5990),(6,5991),(4,5993),(0,5995),(5,5996),(2,5998),(17,5999),(14,6003),(5,6007),(2,6010),(2,6012),(20,6014),(1,6016),(0,6017),(7,6018),(5,6022),(0,6023),(1,6024),(14,6025),(3,6027),(5,6029),(7,6030),(17,6031),(14,6036),(0,6038),(4,6039),(2,6041),(6,6042),(4,6045),(15,6046),(5,6050),(4,6051),(2,6052),(11,6053),(2,6054),(3,6056),(5,6058),(3,6061),(1,6062),(2,6064),(23,6065),(1,6068),(8,6069),(3,6070),(10,6072),(10,6073),(1,6075),(2,6076),(1,6077),(2,6078),(6,6080),(2,6081),(1,6082),(11,6083),(3,6088),(4,6090),(5,6093),(2,6095),(14,6096),(0,6097),(19,6098),(9,6100),(0,6101),(1,6102),(10,6103),(2,6104),(6,6106),(8,6108),(4,6110),(9,6112),(8,6115),(4,6116),(9,6117),(4,6121),(11,6124),(5,6125),(0,6127),(0,6128),(2,6129),(7,6130),(26,6132),(4,6136),(4,6137),(6,6139),(0,6141),(1,6142),(3,6143),(8,6144),(2,6146),(2,6148),(20,6150),(6,6152),(7,6154),(2,6155),(4,6156),(0,6160),(14,6161),(1,6166),(14,6167),(3,6168),(16,6169),(6,6173),(1,6176),(2,6177),(2,6178),(29,6179),(0,6183),(1,6184),(9,6185),(8,6187),(1,6189),(0,6190),(9,6191),(18,6195),(15,6198),(2,6201),(1,6202),(4,6203),(6,6205),(0,6207),(6,6209),(27,6210),(17,6214),(3,6219),(1,6220),(12,6221),(4,6225),(13,6226),(7,6230),(8,6231),(11,6234),(4,6235),(0,6237),(0,6238),(1,6239),(2,6240),(16,6241),(2,6246),(1,6247),(7,6248),(6,6249),(22,6253),(7,6257),(14,6259),(17,6262),(20,6266),(0,6266),(13,6267),(14,6270),(4,6274),(4,6276),(10,6278),(26,6281),(4,6285),(22,6286),(4,6294),(11,6295),(6,6299),(2,6301),(4,6302),(1,6303),(43,6304),(9,6317),(22,6318),(22,6319),(12,6325),(11,6329),(1,6331),(5,6332),(12,6333),(2,6336),(49,6338),(26,6353),(9,6356),(8,6360),(26,6365),(23,6372),(4,6376),(23,6378),(18,6381),(10,6387),(15,6389),(1,6396),(43,6397),(46,6409),(26,6417),(23,6425),(14,6432),(1,6434),(31,6435),(73,6442),(2,6460),(21,6461),(48,6470),(73,6480),(0,6501)]
private def wheel2052At0Qs : List (ℕ×ℕ) := [(58,5823),(12,5839),(38,5841),(1,5855),(23,5856),(37,5861),(1,5868),(5,5870),(19,5872),(18,5877),(1,5885),(3,5886),(58,5888),(3,5896),(3,5897),(8,5898)]
private def wheel2052At0Caps := absTableU 2 21478 wheel2052At0Qs
private theorem wheel2052At0 : p109.wheel.CapTable wheel2052At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21478 wheel2052At0Qs (by decide +kernel)
private def wheel2052At16Qs : List (ℕ×ℕ) := [(3,5901),(31,5904),(22,5912),(6,5915),(0,5918),(2,5919),(0,5921),(10,5922),(18,5927),(1,5931),(17,5932),(16,5935),(6,5937),(4,5938),(5,5939),(16,5941)]
private def wheel2052At16Caps := absTableU 2 21782 wheel2052At16Qs
private theorem wheel2052At16 : p109.wheel.CapTable wheel2052At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21782 wheel2052At16Qs (by decide +kernel)
private def wheel2052At32Qs : List (ℕ×ℕ) := [(5,5942),(13,5943),(9,5949),(4,5951),(3,5953),(10,5956),(12,5958),(11,5960),(1,5964),(3,5965),(14,5966),(1,5970),(14,5971),(2,5974),(9,5976),(3,5979)]
private def wheel2052At32Caps := absTableU 2 21955 wheel2052At32Qs
private theorem wheel2052At32 : p109.wheel.CapTable wheel2052At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21955 wheel2052At32Qs (by decide +kernel)
private def wheel2052At48Qs : List (ℕ×ℕ) := [(6,5981),(20,5982),(8,5985),(7,5986),(20,5987),(6,5990),(6,5991),(4,5993),(0,5995),(5,5996),(2,5998),(17,5999),(14,6003),(5,6007),(2,6010),(2,6012)]
private def wheel2052At48Caps := absTableU 2 22085 wheel2052At48Qs
private theorem wheel2052At48 : p109.wheel.CapTable wheel2052At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22085 wheel2052At48Qs (by decide +kernel)
private def wheel2052At64Qs : List (ℕ×ℕ) := [(20,6014),(1,6016),(0,6017),(7,6018),(5,6022),(0,6023),(1,6024),(14,6025),(3,6027),(5,6029),(7,6030),(17,6031),(14,6036),(0,6038),(4,6039),(2,6041)]
private def wheel2052At64Caps := absTableU 2 22225 wheel2052At64Qs
private theorem wheel2052At64 : p109.wheel.CapTable wheel2052At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22225 wheel2052At64Qs (by decide +kernel)
private def wheel2052At80Qs : List (ℕ×ℕ) := [(6,6042),(4,6045),(15,6046),(5,6050),(4,6051),(2,6052),(11,6053),(2,6054),(3,6056),(5,6058),(3,6061),(1,6062),(2,6064),(23,6065),(1,6068),(8,6069)]
private def wheel2052At80Caps := absTableU 2 22341 wheel2052At80Qs
private theorem wheel2052At80 : p109.wheel.CapTable wheel2052At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22341 wheel2052At80Qs (by decide +kernel)
private def wheel2052At96Qs : List (ℕ×ℕ) := [(3,6070),(10,6072),(10,6073),(1,6075),(2,6076),(1,6077),(2,6078),(6,6080),(2,6081),(1,6082),(11,6083),(3,6088),(4,6090),(5,6093),(2,6095),(14,6096)]
private def wheel2052At96Caps := absTableU 2 22452 wheel2052At96Qs
private theorem wheel2052At96 : p109.wheel.CapTable wheel2052At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22452 wheel2052At96Qs (by decide +kernel)
private def wheel2052At112Qs : List (ℕ×ℕ) := [(0,6097),(19,6098),(9,6100),(0,6101),(1,6102),(10,6103),(2,6104),(6,6106),(8,6108),(4,6110),(9,6112),(8,6115),(4,6116),(9,6117),(4,6121),(11,6124)]
private def wheel2052At112Caps := absTableU 2 22545 wheel2052At112Qs
private theorem wheel2052At112 : p109.wheel.CapTable wheel2052At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22545 wheel2052At112Qs (by decide +kernel)
private def wheel2052At128Qs : List (ℕ×ℕ) := [(5,6125),(0,6127),(0,6128),(2,6129),(7,6130),(26,6132),(4,6136),(4,6137),(6,6139),(0,6141),(1,6142),(3,6143),(8,6144),(2,6146),(2,6148),(20,6150)]
private def wheel2052At128Caps := absTableU 2 22665 wheel2052At128Qs
private theorem wheel2052At128 : p109.wheel.CapTable wheel2052At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22665 wheel2052At128Qs (by decide +kernel)
private def wheel2052At144Qs : List (ℕ×ℕ) := [(6,6152),(7,6154),(2,6155),(4,6156),(0,6160),(14,6161),(1,6166),(14,6167),(3,6168),(16,6169),(6,6173),(1,6176),(2,6177),(2,6178),(29,6179),(0,6183)]
private def wheel2052At144Caps := absTableU 2 22771 wheel2052At144Qs
private theorem wheel2052At144 : p109.wheel.CapTable wheel2052At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22771 wheel2052At144Qs (by decide +kernel)
private def wheel2052At160Qs : List (ℕ×ℕ) := [(1,6184),(9,6185),(8,6187),(1,6189),(0,6190),(9,6191),(18,6195),(15,6198),(2,6201),(1,6202),(4,6203),(6,6205),(0,6207),(6,6209),(27,6210),(17,6214)]
private def wheel2052At160Caps := absTableU 2 22894 wheel2052At160Qs
private theorem wheel2052At160 : p109.wheel.CapTable wheel2052At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22894 wheel2052At160Qs (by decide +kernel)
private def wheel2052At176Qs : List (ℕ×ℕ) := [(3,6219),(1,6220),(12,6221),(4,6225),(13,6226),(7,6230),(8,6231),(11,6234),(4,6235),(0,6237),(0,6238),(1,6239),(2,6240),(16,6241),(2,6246),(1,6247)]
private def wheel2052At176Caps := absTableU 2 23034 wheel2052At176Qs
private theorem wheel2052At176 : p109.wheel.CapTable wheel2052At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23034 wheel2052At176Qs (by decide +kernel)
private def wheel2052At192Qs : List (ℕ×ℕ) := [(7,6248),(6,6249),(22,6253),(7,6257),(14,6259),(17,6262),(20,6266),(0,6266),(13,6267),(14,6270),(4,6274),(4,6276),(10,6278),(26,6281),(4,6285),(22,6286)]
private def wheel2052At192Caps := absTableU 2 23135 wheel2052At192Qs
private theorem wheel2052At192 : p109.wheel.CapTable wheel2052At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23135 wheel2052At192Qs (by decide +kernel)
private def wheel2052At208Qs : List (ℕ×ℕ) := [(4,6294),(11,6295),(6,6299),(2,6301),(4,6302),(1,6303),(43,6304),(9,6317),(22,6318),(22,6319),(12,6325),(11,6329),(1,6331),(5,6332),(12,6333),(2,6336)]
private def wheel2052At208Caps := absTableU 2 23341 wheel2052At208Qs
private theorem wheel2052At208 : p109.wheel.CapTable wheel2052At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23341 wheel2052At208Qs (by decide +kernel)
private def wheel2052At224Qs : List (ℕ×ℕ) := [(49,6338),(26,6353),(9,6356),(8,6360),(26,6365),(23,6372),(4,6376),(23,6378),(18,6381),(10,6387),(15,6389),(1,6396),(43,6397),(46,6409),(26,6417),(23,6425)]
private def wheel2052At224Caps := absTableU 2 23524 wheel2052At224Qs
private theorem wheel2052At224 : p109.wheel.CapTable wheel2052At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23524 wheel2052At224Qs (by decide +kernel)
private def wheel2052At240Qs : List (ℕ×ℕ) := [(14,6432),(1,6434),(31,6435),(73,6442),(2,6460),(21,6461),(48,6470),(73,6480),(0,6501)]
private def wheel2052At240Caps := absTableU 2 23890 wheel2052At240Qs
private theorem wheel2052At240 : p109.wheel.CapTable wheel2052At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23890 wheel2052At240Qs (by decide +kernel)
def C2052 : List (ℕ×ℕ) := [wheel2052At0Caps,wheel2052At16Caps,wheel2052At32Caps,wheel2052At48Caps,wheel2052At64Caps,wheel2052At80Caps,wheel2052At96Caps,wheel2052At112Caps,wheel2052At128Caps,wheel2052At144Caps,wheel2052At160Caps,wheel2052At176Caps,wheel2052At192Caps,wheel2052At208Caps,wheel2052At224Caps,wheel2052At240Caps].flatten
private theorem caps2052 : p109.wheel.CapTable C2052 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1226409972502000000 240570000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p109.wheel.CapTable C2052 := caps2052
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(42,5452),(20,5467),(1,5477),(33,5479),(10,5481),(6,5483),(29,5486),(7,5492),(8,5496),(15,5497),(17,5500),(10,5505),(0,5508),(5,5509),(18,5512),(3,5517),(5,5519),(20,5520),(8,5524),(0,5527),(13,5528),(6,5530),(17,5532),(5,5535),(7,5537),(9,5539),(4,5542),(5,5544),(12,5546),(16,5549),(4,5551),(6,5555),(0,5556),(3,5557),(2,5559),(12,5560),(4,5562),(1,5564),(4,5565),(19,5567),(3,5570),(10,5571),(6,5572),(24,5573),(2,5579),(1,5580),(14,5581),(0,5584),(6,5585),(1,5587),(3,5588),(0,5590),(0,5591),(8,5592),(14,5594),(4,5596),(9,5598),(1,5600),(3,5601),(1,5602),(0,5603),(1,5604),(8,5605),(0,5607),(1,5608),(0,5609),(14,5611),(1,5612),(1,5613),(1,5614),(4,5615),(15,5616),(1,5617),(6,5618),(7,5620),(8,5622),(0,5623),(6,5624),(4,5626),(1,5629),(14,5630),(3,5632),(4,5634),(3,5635),(2,5637),(2,5638),(14,5639),(5,5640),(1,5642),(2,5643),(2,5644),(5,5646),(14,5647),(6,5649),(4,5651),(1,5652),(11,5653),(1,5654),(3,5655),(7,5656),(2,5657),(1,5658),(14,5659),(2,5662),(0,5664),(7,5665),(6,5668),(4,5669),(0,5670),(10,5671),(18,5673),(3,5676),(4,5677),(1,5678),(3,5679),(6,5681),(7,5683),(4,5684),(24,5686),(1,5688),(3,5689),(7,5690),(1,5691),(1,5692),(1,5693),(11,5694),(6,5699),(1,5701),(2,5703),(4,5704),(4,5706),(5,5707),(4,5709),(1,5711),(7,5712),(3,5714),(4,5715),(2,5716),(1,5717),(0,5719),(26,5720),(1,5722),(3,5723),(4,5724),(0,5725),(2,5726),(13,5727),(3,5730),(1,5732),(29,5733),(1,5735),(0,5737),(9,5738),(1,5739),(4,5741),(1,5743),(5,5744),(5,5747),(9,5749),(1,5751),(1,5752),(11,5753),(12,5755),(8,5758),(2,5762),(16,5763),(0,5764),(2,5765),(11,5767),(7,5770),(2,5771),(8,5772),(0,5773),(10,5774),(14,5776),(2,5780),(11,5781),(11,5782),(2,5783),(2,5785),(4,5786),(0,5788),(10,5789),(4,5790),(9,5792),(6,5793),(0,5797),(7,5798),(2,5800),(0,5801),(4,5802),(14,5803),(32,5806),(16,5814),(1,5817),(0,5818),(6,5819),(5,5820),(0,5822),(8,5823),(13,5824),(9,5827),(8,5830),(10,5832),(4,5836),(7,5837),(25,5840),(3,5845),(2,5846),(7,5847),(2,5848),(0,5849),(2,5850),(11,5851),(2,5855),(1,5856),(11,5857),(2,5860),(18,5862),(4,5866),(0,5867),(34,5868),(1,5874),(22,5875),(1,5881),(2,5883),(3,5884),(5,5886),(47,5889),(2,5897),(22,5899),(3,5903),(13,5904),(0,5909),(1,5910),(18,5911),(3,5914),(1,5916),(6,5916),(3,5919),(27,5921),(21,5927),(1,5935),(1,5936),(8,5937),(20,5939),(27,5943),(7,5948),(12,5949),(31,5949),(3,5959),(13,5961),(2,5965),(1,5966),(42,5967),(17,5978),(5,5983),(17,5986),(22,5990),(3,5993),(21,5994),(13,5998),(17,5999),(35,6005),(10,6015),(25,6020),(4,6025),(25,6028),(18,6034),(48,6038),(31,6052),(33,6060),(1,6072),(68,6073),(0,6087)]
def C2054 := absTableU 2 19992 qs2054
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1223492817859000000 240030000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p97.wheel.CapTable C2054 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19992 qs2054 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux212LightWAt1912t2302Part8
end
section
namespace ClosedCusp.Aux212LightWAt1912t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow27At7Over125Curve13Over10Window212To213Span6Stop780 Aux212WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(42,5099),(13,5109),(42,5113),(1,5121),(16,5122),(23,5127),(1,5135),(8,5136),(18,5138),(22,5141),(0,5147),(4,5148),(5,5149),(3,5152),(24,5155),(13,5160),(16,5161),(21,5164),(4,5169),(0,5171),(3,5172),(7,5173),(11,5176),(4,5181),(12,5182),(1,5183),(11,5184),(3,5187),(13,5189),(9,5192),(2,5196),(1,5197),(12,5198),(4,5199),(12,5201),(1,5202),(8,5203),(4,5207),(4,5209),(5,5210),(7,5211),(3,5213),(16,5215),(4,5218),(4,5220),(1,5221),(7,5222),(2,5225),(16,5226),(2,5229),(5,5230),(5,5231),(14,5232),(8,5234),(4,5236),(9,5237),(5,5239),(2,5241),(8,5243),(2,5245),(9,5246),(2,5249),(7,5250),(16,5252),(3,5254),(0,5255),(9,5256),(1,5257),(13,5258),(10,5263),(0,5265),(2,5266),(10,5268),(3,5269),(3,5270),(3,5271),(20,5272),(17,5275),(6,5279),(1,5281),(5,5282),(8,5285),(7,5287),(7,5291),(8,5292),(1,5296),(0,5297),(17,5298),(1,5300),(17,5301),(1,5306),(2,5307),(4,5308),(1,5309),(2,5310),(14,5311),(1,5312),(1,5313),(2,5314),(1,5316),(11,5317),(8,5318),(8,5322),(18,5324),(0,5326),(2,5328),(6,5329),(0,5332),(6,5333),(7,5335),(4,5336),(3,5337),(4,5338),(11,5340),(2,5343),(0,5344),(15,5345),(3,5347),(6,5350),(2,5351),(4,5352),(5,5355),(0,5356),(6,5357),(2,5360),(1,5361),(8,5362),(3,5363),(9,5364),(12,5366),(1,5368),(6,5369),(12,5371),(1,5372),(5,5373),(1,5375),(5,5376),(12,5379),(2,5380),(2,5381),(13,5383),(2,5385),(0,5386),(1,5387),(2,5388),(9,5389),(6,5391),(7,5395),(13,5398),(0,5400),(1,5401),(1,5402),(2,5403),(6,5405),(3,5407),(1,5408),(3,5409),(4,5410),(14,5411),(1,5412),(2,5413),(9,5414),(0,5416),(1,5417),(9,5418),(2,5419),(1,5421),(4,5423),(4,5424),(1,5425),(0,5426),(23,5427),(14,5429),(4,5432),(0,5433),(3,5434),(2,5435),(1,5436),(1,5437),(18,5438),(19,5440),(2,5442),(0,5443),(7,5444),(2,5446),(1,5447),(3,5448),(16,5449),(0,5453),(25,5454),(9,5462),(5,5465),(0,5468),(4,5469),(6,5472),(4,5474),(0,5475),(1,5477),(14,5479),(18,5480),(7,5481),(2,5482),(3,5483),(9,5485),(1,5489),(16,5490),(5,5491),(3,5493),(1,5495),(11,5496),(5,5498),(11,5499),(9,5501),(1,5503),(12,5504),(24,5509),(1,5517),(8,5518),(11,5521),(11,5521),(1,5525),(23,5526),(0,5531),(9,5532),(6,5533),(0,5534),(14,5535),(8,5540),(4,5542),(7,5544),(16,5547),(10,5550),(4,5551),(6,5555),(0,5556),(29,5557),(4,5566),(2,5569),(13,5570),(21,5570),(5,5573),(16,5575),(2,5578),(1,5580),(30,5580),(1,5590),(26,5592),(2,5598),(19,5599),(11,5605),(26,5609),(15,5616),(8,5617),(7,5620),(21,5622),(7,5629),(19,5631),(36,5636),(5,5646),(42,5647),(19,5655),(47,5661),(14,5673),(62,5676),(0,5688)]
def C2056 := absTableU 2 18593 qs2056
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1219424800650000000 239492000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p97.wheel.CapTable C2056 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18593 qs2056 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(43,4774),(25,4787),(30,4791),(1,4800),(28,4801),(9,4810),(17,4813),(6,4816),(28,4817),(3,4826),(27,4827),(10,4832),(18,4835),(6,4839),(10,4841),(7,4846),(6,4851),(5,4852),(1,4855),(11,4856),(11,4860),(6,4863),(6,4865),(2,4866),(1,4867),(4,4868),(2,4871),(17,4872),(14,4877),(2,4878),(3,4879),(2,4881),(4,4882),(6,4883),(10,4885),(3,4888),(5,4889),(4,4891),(11,4892),(3,4895),(4,4896),(20,4897),(6,4901),(5,4903),(1,4904),(6,4905),(13,4906),(2,4907),(5,4909),(1,4911),(2,4913),(16,4915),(2,4917),(1,4919),(5,4920),(12,4923),(5,4924),(1,4925),(2,4926),(9,4928),(7,4931),(14,4934),(2,4935),(9,4936),(2,4937),(3,4938),(1,4940),(7,4941),(2,4943),(0,4944),(11,4945),(1,4946),(5,4947),(0,4949),(8,4950),(17,4952),(1,4953),(0,4954),(22,4955),(4,4958),(4,4959),(4,4960),(1,4963),(3,4964),(3,4965),(6,4967),(17,4968),(4,4970),(4,4971),(3,4974),(1,4975),(2,4976),(3,4977),(15,4978),(10,4982),(13,4984),(9,4986),(2,4989),(1,4991),(7,4992),(14,4993),(7,4995),(1,4999),(2,5001),(26,5002),(11,5005),(2,5007),(4,5009),(2,5012),(4,5013),(4,5014),(9,5016),(2,5017),(14,5018),(5,5022),(4,5024),(2,5025),(0,5026),(17,5027),(2,5029),(2,5030),(13,5031),(1,5035),(10,5036),(5,5039),(11,5040),(1,5047),(0,5050),(14,5051),(11,5054),(1,5057),(14,5058),(2,5060),(2,5061),(16,5062),(3,5064),(2,5065),(1,5066),(12,5068),(0,5069),(1,5070),(0,5071),(13,5072),(5,5077),(0,5078),(14,5079),(24,5084),(1,5086),(5,5087),(13,5089),(2,5092),(0,5093),(21,5094),(7,5099),(12,5100),(7,5104),(4,5104),(8,5106),(8,5109),(7,5112),(16,5114),(12,5115),(9,5117),(1,5121),(7,5122),(17,5125),(4,5128),(6,5130),(1,5133),(2,5134),(0,5136),(26,5137),(14,5141),(1,5146),(5,5147),(0,5147),(8,5148),(5,5151),(16,5155),(7,5157),(8,5160),(4,5161),(23,5161),(14,5166),(4,5169),(0,5171),(6,5172),(9,5175),(11,5178),(18,5182),(15,5186),(6,5190),(15,5191),(1,5197),(30,5198),(0,5202),(4,5203),(6,5206),(7,5208),(17,5210),(19,5215),(6,5219),(5,5221),(43,5223),(23,5233),(23,5237),(6,5244),(2,5246),(2,5247),(14,5248),(21,5252),(17,5256),(45,5260),(11,5272),(26,5274),(14,5279),(15,5285),(57,5291),(39,5306),(18,5317),(0,5321)]
def C2058 := absTableU 2 17335 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1216595663426000000 238956000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17335 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(32,4467),(25,4479),(29,4483),(24,4491),(5,4499),(4,4502),(0,4505),(44,4506),(4,4512),(4,4514),(1,4515),(56,4516),(1,4526),(4,4527),(4,4528),(2,4530),(22,4532),(20,4539),(7,4543),(3,4545),(15,4546),(10,4550),(2,4551),(5,4552),(14,4554),(12,4559),(5,4563),(4,4564),(17,4567),(5,4569),(14,4571),(0,4575),(1,4576),(3,4577),(9,4579),(4,4581),(4,4583),(2,4585),(6,4587),(4,4588),(2,4589),(16,4590),(3,4594),(0,4595),(16,4596),(3,4598),(1,4600),(3,4601),(7,4602),(2,4603),(20,4604),(5,4610),(0,4611),(1,4612),(1,4613),(6,4614),(2,4616),(4,4618),(6,4620),(17,4621),(2,4624),(3,4625),(14,4626),(2,4628),(2,4630),(9,4631),(6,4633),(11,4636),(0,4637),(2,4638),(7,4640),(5,4642),(6,4643),(0,4646),(4,4648),(10,4649),(0,4650),(1,4651),(3,4652),(5,4653),(1,4654),(0,4655),(3,4656),(8,4657),(0,4660),(0,4661),(16,4662),(17,4665),(2,4666),(1,4668),(7,4669),(8,4670),(8,4671),(1,4672),(8,4673),(0,4675),(4,4676),(3,4679),(1,4680),(6,4681),(1,4682),(3,4683),(12,4685),(7,4688),(4,4691),(4,4693),(1,4694),(1,4695),(0,4696),(2,4697),(22,4698),(10,4702),(9,4704),(8,4705),(10,4706),(9,4709),(6,4711),(7,4712),(2,4713),(9,4714),(2,4715),(10,4717),(0,4719),(13,4720),(7,4723),(1,4726),(10,4728),(3,4730),(14,4732),(12,4733),(1,4738),(7,4739),(6,4743),(19,4744),(0,4745),(1,4746),(2,4747),(2,4748),(17,4750),(0,4755),(19,4757),(21,4763),(4,4766),(3,4768),(13,4770),(4,4771),(1,4773),(2,4774),(2,4775),(10,4776),(20,4780),(6,4785),(27,4789),(3,4792),(3,4794),(15,4795),(0,4798),(0,4798),(3,4799),(6,4801),(2,4802),(2,4803),(23,4804),(8,4812),(17,4815),(18,4817),(6,4823),(2,4825),(5,4826),(13,4828),(11,4829),(1,4832),(17,4833),(5,4836),(10,4839),(6,4841),(5,4843),(15,4847),(7,4853),(4,4857),(3,4858),(18,4860),(11,4865),(1,4868),(15,4870),(1,4873),(26,4873),(21,4880),(1,4886),(2,4887),(3,4888),(13,4889),(12,4893),(5,4896),(12,4898),(42,4901),(8,4907),(0,4911),(25,4912),(5,4920),(21,4923),(19,4928),(30,4934),(1,4938),(29,4939),(23,4947),(30,4953),(22,4957),(53,4965),(0,4978)]
def C2060 := absTableU 2 16141 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1212675654352000000 238421000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16141 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(37,4179),(3,4190),(31,4192),(6,4201),(22,4203),(0,4210),(1,4211),(1,4212),(22,4214),(3,4218),(13,4220),(1,4222),(6,4223),(6,4225),(6,4226),(7,4228),(6,4229),(5,4232),(2,4234),(18,4235),(4,4237),(0,4239),(25,4240),(2,4244),(0,4246),(8,4247),(7,4249),(4,4252),(12,4254),(9,4256),(4,4257),(14,4258),(8,4261),(8,4262),(0,4265),(4,4266),(6,4268),(20,4270),(14,4273),(10,4276),(3,4277),(2,4279),(2,4280),(11,4283),(4,4284),(17,4287),(2,4291),(2,4292),(2,4293),(3,4295),(24,4297),(0,4302),(2,4303),(3,4304),(7,4305),(14,4307),(5,4311),(11,4312),(1,4313),(1,4314),(6,4315),(12,4317),(0,4320),(7,4321),(3,4323),(5,4325),(1,4327),(5,4328),(7,4329),(4,4331),(1,4332),(2,4334),(0,4335),(16,4337),(2,4340),(29,4341),(2,4345),(0,4346),(8,4347),(1,4348),(2,4349),(3,4350),(8,4351),(2,4354),(1,4355),(0,4356),(8,4357),(8,4358),(1,4359),(6,4360),(5,4363),(9,4366),(4,4367),(4,4369),(1,4371),(2,4372),(3,4373),(0,4375),(14,4376),(2,4377),(1,4378),(4,4379),(13,4380),(10,4383),(1,4386),(3,4387),(5,4388),(12,4389),(6,4393),(6,4395),(5,4397),(1,4399),(4,4400),(11,4402),(1,4403),(3,4404),(6,4405),(3,4407),(2,4408),(17,4409),(4,4413),(1,4415),(5,4416),(10,4418),(10,4420),(3,4423),(8,4425),(5,4428),(12,4429),(12,4431),(1,4432),(5,4433),(23,4434),(1,4438),(3,4439),(3,4441),(4,4444),(4,4446),(0,4447),(19,4448),(3,4450),(7,4451),(2,4452),(5,4453),(15,4455),(1,4457),(12,4458),(7,4461),(9,4463),(10,4467),(4,4471),(1,4473),(5,4474),(4,4476),(2,4477),(5,4478),(28,4482),(7,4485),(10,4489),(2,4491),(2,4491),(14,4492),(4,4496),(7,4497),(4,4502),(9,4505),(29,4508),(3,4509),(3,4511),(7,4513),(1,4515),(1,4516),(8,4517),(37,4519),(1,4524),(5,4525),(14,4526),(3,4532),(9,4533),(8,4536),(1,4539),(13,4540),(4,4542),(29,4543),(24,4551),(5,4556),(4,4558),(12,4560),(2,4564),(1,4564),(20,4566),(20,4569),(1,4575),(19,4577),(5,4583),(22,4586),(14,4591),(0,4595),(20,4596),(12,4600),(21,4603),(9,4609),(16,4612),(49,4620),(33,4630),(9,4637),(5,4641),(49,4643),(0,4658)]
def C2062 := absTableU 2 15019 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1208659620092000000 237888000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15019 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2064
def qs2064 : List (ℕ×ℕ) := [(34,3910),(16,3921),(24,3923),(0,3931),(21,3932),(5,3938),(9,3941),(11,3943),(16,3944),(4,3950),(4,3951),(25,3954),(5,3958),(6,3960),(4,3961),(0,3962),(14,3963),(21,3965),(1,3972),(20,3973),(20,3977),(2,3983),(13,3984),(9,3986),(7,3989),(2,3993),(2,3994),(8,3995),(24,3997),(1,4002),(2,4003),(3,4004),(7,4005),(2,4007),(8,4009),(5,4010),(2,4014),(5,4015),(2,4017),(6,4018),(4,4020),(1,4021),(5,4022),(1,4024),(3,4025),(12,4027),(0,4028),(7,4029),(6,4030),(1,4032),(4,4033),(9,4035),(0,4036),(3,4037),(9,4039),(5,4041),(16,4042),(6,4045),(0,4046),(4,4047),(12,4048),(1,4050),(6,4051),(1,4053),(11,4054),(0,4057),(4,4058),(3,4059),(5,4062),(2,4063),(10,4064),(10,4065),(9,4067),(0,4068),(1,4069),(1,4070),(6,4071),(0,4072),(10,4073),(8,4074),(11,4075),(0,4077),(1,4078),(5,4079),(5,4080),(0,4082),(1,4083),(3,4084),(5,4085),(3,4087),(2,4088),(7,4090),(14,4092),(8,4093),(2,4094),(4,4095),(4,4097),(1,4099),(5,4100),(3,4103),(9,4104),(2,4106),(6,4109),(2,4112),(16,4113),(0,4116),(1,4117),(17,4118),(1,4121),(2,4122),(6,4123),(0,4124),(7,4125),(6,4126),(7,4128),(5,4132),(14,4133),(0,4137),(1,4138),(5,4139),(7,4140),(6,4142),(0,4144),(2,4146),(14,4147),(8,4151),(10,4153),(1,4154),(1,4155),(4,4156),(5,4158),(14,4161),(5,4162),(2,4163),(1,4165),(3,4166),(11,4167),(5,4169),(2,4170),(15,4171),(4,4173),(13,4175),(0,4178),(0,4178),(1,4179),(1,4180),(6,4181),(0,4183),(8,4184),(14,4187),(5,4189),(1,4192),(16,4193),(4,4195),(2,4197),(13,4199),(3,4204),(9,4206),(3,4206),(2,4207),(2,4210),(14,4212),(2,4215),(5,4216),(0,4217),(17,4218),(8,4222),(13,4225),(2,4228),(4,4229),(2,4229),(3,4230),(10,4232),(19,4236),(1,4238),(0,4239),(5,4240),(25,4241),(6,4248),(4,4249),(4,4251),(12,4253),(2,4255),(9,4256),(13,4257),(5,4261),(8,4261),(11,4262),(9,4267),(7,4270),(39,4271),(2,4278),(2,4279),(19,4280),(17,4287),(2,4291),(3,4292),(1,4294),(36,4295),(6,4305),(44,4307),(0,4317),(9,4318),(10,4319),(24,4323),(0,4331),(44,4331),(45,4345),(0,4354)]
def C2064 := absTableU 2 13985 qs2064
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1204890631207000000 237357000000 745057546000000
theorem paid2064 : PrimeHeightJob row job step2064 := by
  have caps : p97.wheel.CapTable C2064 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13985 qs2064 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2066
def qs2066 : List (ℕ×ℕ) := [(41,3662),(14,3672),(18,3677),(22,3682),(2,3688),(9,3690),(13,3694),(14,3697),(6,3701),(4,3703),(20,3704),(2,3709),(11,3711),(11,3713),(12,3716),(1,3720),(7,3721),(1,3725),(2,3726),(14,3727),(2,3730),(2,3731),(25,3733),(0,3737),(1,3738),(4,3739),(7,3740),(1,3741),(5,3742),(6,3744),(8,3748),(5,3749),(1,3750),(15,3751),(1,3753),(2,3754),(5,3755),(3,3756),(5,3758),(1,3759),(18,3760),(10,3764),(2,3767),(0,3768),(9,3769),(4,3771),(18,3773),(4,3776),(1,3777),(2,3778),(0,3779),(2,3780),(1,3781),(1,3782),(16,3784),(1,3788),(6,3789),(3,3790),(1,3792),(1,3793),(3,3794),(1,3795),(1,3796),(10,3797),(1,3799),(7,3800),(9,3802),(1,3803),(1,3804),(7,3805),(4,3808),(14,3809),(0,3811),(0,3812),(4,3813),(0,3814),(4,3815),(5,3816),(0,3817),(2,3819),(8,3820),(5,3822),(6,3823),(6,3824),(2,3826),(4,3827),(10,3828),(1,3830),(9,3831),(4,3832),(18,3833),(4,3838),(0,3839),(1,3840),(8,3841),(5,3843),(14,3845),(1,3847),(2,3848),(1,3849),(1,3850),(5,3851),(4,3853),(9,3854),(2,3857),(3,3858),(16,3859),(15,3861),(12,3866),(1,3868),(1,3869),(11,3870),(5,3872),(6,3874),(25,3876),(3,3880),(5,3881),(8,3883),(7,3886),(1,3887),(2,3888),(1,3889),(26,3890),(12,3894),(2,3898),(3,3899),(2,3900),(7,3901),(7,3905),(13,3906),(4,3910),(3,3910),(8,3912),(5,3915),(12,3917),(3,3920),(23,3922),(2,3925),(6,3926),(6,3929),(0,3931),(7,3932),(1,3933),(1,3934),(4,3935),(4,3936),(5,3938),(9,3941),(1,3943),(21,3944),(9,3949),(4,3951),(1,3954),(2,3955),(20,3956),(5,3958),(11,3960),(1,3962),(13,3965),(13,3965),(7,3970),(3,3972),(1,3974),(12,3975),(5,3976),(21,3978),(16,3984),(11,3988),(5,3992),(2,3994),(3,3995),(4,3996),(0,3997),(32,3998),(2,4005),(4,4006),(26,4007),(9,4017),(6,4020),(2,4022),(31,4023),(22,4031),(19,4036),(17,4042),(12,4045),(10,4048),(42,4050),(41,4064),(0,4072)]
def C2066 := absTableU 2 13029 qs2066
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1202162134151000000 236827000000 744502848000000
theorem paid2066 : PrimeHeightJob row job step2066 := by
  have caps : p97.wheel.CapTable C2066 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13029 qs2066 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2068
def qs2068 : List (ℕ×ℕ) := [(30,3429),(28,3438),(9,3444),(32,3447),(14,3452),(24,3455),(3,3461),(5,3462),(26,3464),(3,3473),(20,3475),(4,3482),(2,3484),(12,3485),(1,3490),(2,3491),(1,3493),(3,3494),(25,3496),(1,3500),(4,3501),(5,3502),(3,3503),(5,3505),(8,3507),(1,3509),(2,3510),(17,3511),(0,3514),(5,3515),(1,3518),(10,3519),(1,3521),(7,3522),(7,3524),(6,3527),(2,3528),(5,3530),(2,3531),(5,3532),(5,3535),(6,3536),(1,3537),(11,3538),(2,3542),(5,3543),(14,3544),(0,3545),(4,3546),(4,3547),(7,3549),(6,3550),(6,3552),(0,3554),(11,3555),(2,3559),(1,3560),(2,3561),(2,3562),(6,3563),(4,3565),(2,3566),(5,3568),(14,3570),(2,3571),(8,3572),(0,3573),(4,3574),(1,3575),(4,3577),(1,3578),(4,3579),(1,3581),(14,3582),(5,3583),(5,3584),(1,3585),(2,3586),(3,3587),(4,3588),(9,3589),(1,3591),(5,3592),(1,3594),(18,3595),(0,3597),(1,3598),(7,3599),(2,3601),(1,3602),(1,3603),(3,3604),(16,3606),(0,3610),(13,3611),(3,3614),(10,3615),(1,3617),(3,3618),(7,3619),(1,3621),(17,3622),(9,3626),(2,3628),(2,3629),(7,3630),(14,3632),(1,3635),(18,3636),(5,3639),(1,3642),(5,3643),(12,3645),(4,3648),(3,3649),(9,3651),(19,3654),(1,3656),(8,3657),(2,3660),(12,3661),(5,3663),(10,3664),(2,3666),(0,3667),(0,3668),(10,3669),(5,3670),(1,3671),(2,3672),(5,3673),(9,3675),(14,3678),(14,3682),(7,3685),(0,3688),(22,3689),(3,3696),(9,3698),(3,3701),(14,3701),(19,3705),(0,3710),(9,3711),(16,3712),(9,3717),(1,3720),(4,3721),(21,3723),(6,3729),(2,3733),(12,3735),(9,3735),(0,3737),(6,3738),(6,3740),(14,3741),(15,3747),(7,3750),(11,3753),(20,3754),(5,3760),(6,3762),(31,3762),(33,3772),(4,3780),(18,3782),(8,3788),(10,3790),(39,3795),(34,3805),(3,3814),(0,3816)]
def C2068 := absTableU 2 12135 qs2068
def step2068 := priorityStep (130610006666666666666666839/149760000000000000000000000) (5809209333333333333333341/6656000000000000000000000) 1198767172482000000 236298000000 743948976000000
theorem paid2068 : PrimeHeightJob row job step2068 := by
  have caps : p97.wheel.CapTable C2068 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12135 qs2068 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2068 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2070
def qs2070 : List (ℕ×ℕ) := [(27,3206),(13,3211),(20,3214),(7,3219),(22,3222),(3,3228),(1,3230),(20,3231),(1,3237),(0,3238),(20,3239),(1,3243),(3,3244),(1,3246),(8,3247),(3,3249),(14,3250),(4,3251),(1,3253),(6,3254),(11,3256),(3,3260),(10,3261),(0,3263),(1,3264),(1,3265),(28,3266),(15,3268),(1,3269),(3,3270),(6,3271),(2,3272),(0,3274),(3,3275),(6,3277),(2,3280),(9,3281),(1,3284),(4,3285),(2,3287),(1,3288),(5,3289),(3,3290),(3,3292),(17,3293),(0,3294),(4,3295),(1,3296),(2,3297),(3,3298),(2,3300),(14,3301),(0,3303),(2,3304),(11,3305),(1,3306),(2,3307),(11,3308),(5,3310),(7,3313),(1,3315),(12,3316),(0,3319),(5,3320),(0,3322),(1,3323),(12,3324),(1,3326),(8,3327),(1,3329),(2,3330),(3,3331),(0,3332),(3,3333),(2,3334),(1,3335),(2,3336),(1,3338),(9,3339),(2,3341),(1,3342),(5,3343),(2,3345),(3,3346),(1,3347),(3,3348),(4,3349),(0,3350),(4,3351),(2,3352),(6,3353),(5,3354),(1,3355),(15,3356),(4,3357),(2,3358),(11,3360),(5,3363),(5,3366),(1,3367),(13,3368),(13,3369),(2,3371),(3,3372),(1,3373),(2,3374),(9,3375),(7,3378),(6,3381),(1,3384),(0,3385),(1,3386),(4,3387),(12,3388),(9,3389),(7,3392),(2,3394),(5,3395),(9,3397),(1,3398),(3,3399),(2,3401),(8,3402),(1,3405),(0,3406),(13,3407),(12,3410),(4,3412),(5,3413),(27,3415),(2,3416),(2,3417),(7,3419),(0,3422),(2,3423),(4,3423),(6,3425),(1,3427),(2,3428),(7,3429),(6,3431),(0,3434),(6,3434),(6,3435),(2,3437),(2,3439),(2,3440),(11,3441),(9,3444),(8,3445),(15,3447),(7,3448),(7,3449),(0,3451),(4,3452),(9,3453),(2,3455),(8,3456),(25,3458),(8,3466),(0,3469),(14,3470),(2,3474),(7,3475),(2,3477),(2,3478),(0,3480),(10,3481),(2,3484),(14,3485),(8,3491),(3,3496),(1,3497),(19,3498),(6,3500),(9,3502),(5,3505),(8,3507),(3,3509),(0,3511),(0,3511),(33,3512),(10,3521),(16,3523),(0,3528),(6,3529),(0,3531),(34,3531),(9,3542),(20,3544),(4,3547),(9,3549),(26,3551),(23,3560),(11,3568),(0,3571)]
def C2070 := absTableU 2 11265 qs2070
def step2070 := priorityStep (5809209333333333333333341/6656000000000000000000000) (65402206666666666666666753/74880000000000000000000000) 1193768190885000000 235772000000 743395927000000
theorem paid2070 : PrimeHeightJob row job step2070 := by
  have caps : p97.wheel.CapTable C2070 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11265 qs2070 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux212WheelTails.admiss Aux212WheelTails.degree 213 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2070 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux212LightWAt1912t2302Part9
end
end

-- SmoothPrices.MiddleAux.R212.Physical360
section
namespace ClosedCusp.Aux212Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212Receipt1700.paid pe
  · exact Aux212Receipt1704.paid pe
  · exact Aux212Receipt1708.paid pe
  · exact Aux212Receipt1712.paid pe
  · exact Aux212Receipt1716.paid pe
  · exact Aux212Receipt1720.paid pe
  · exact Aux212Receipt1724.paid pe
  · exact Aux212Receipt1728.paid pe
  · exact Aux212Receipt1732.paid pe
  · exact Aux212Receipt1736.paid pe
  · exact Aux212Receipt1740.paid pe
  · exact Aux212Receipt1744.paid pe
  · exact Aux212Receipt1748.paid pe
  · exact Aux212Receipt1752.paid pe
  · exact Aux212Receipt1756.paid pe
  · exact Aux212Receipt1760.paid pe
  · exact Aux212Receipt1764.paid pe
  · exact Aux212Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212Receipt1772.paid pe
  · exact Aux212Receipt1776.paid pe
  · exact Aux212Receipt1780.paid pe
  · exact Aux212Receipt1784.paid pe
  · exact Aux212Receipt1788.paid pe
  · exact Aux212Receipt1792.paid pe
  · exact Aux212Receipt1796.paid pe
  · exact Aux212Receipt1800.paid pe
  · exact Aux212PureFixed1804.paid pe
  · exact Aux212PureFixed1808.paid pe
  · exact Aux212PureFixed1812.paid pe
  · exact Aux212PureFixed1816.paid pe
  · exact Aux212PureFixed1820.paid pe
  · exact Aux212PureFixed1824.paid pe
  · exact Aux212PureFixed1828.paid pe
  · exact Aux212PureFixed1832.paid pe
  · exact Aux212PureFixed1836.paid pe
  · exact Aux212PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212PureFixed1844.paid pe
  · exact Aux212PureFixed1848.paid pe
  · exact Aux212PureFixed1852.paid pe
  · exact Aux212PureFixed1856.paid pe
  · exact Aux212PureFixed1860.paid pe
  · exact Aux212PureFixed1864.paid pe
  · exact Aux212PureFixed1868.paid pe
  · exact Aux212PureFixed1872.paid pe
  · exact Aux212PureFixed1876.paid pe
  · exact Aux212PureFixed1880.paid pe
  · exact Aux212PureFixed1884.paid pe
  · exact Aux212PureFixed1888.paid pe
  · exact Aux212PureFixed1892.paid pe
  · exact Aux212PureFixed1896.paid pe
  · exact Aux212PureFixed1900.paid pe
  · exact Aux212PureFixed1904.paid pe
  · exact Aux212PureFixed1908.paid pe
  · exact Aux212LightWAt1912t2302Part0.paid1912
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part0.paid1914
  · exact Aux212LightWAt1912t2302Part0.paid1916
  · exact Aux212LightWAt1912t2302Part0.paid1918
  · exact Aux212LightWAt1912t2302Part0.paid1920
  · exact Aux212LightWAt1912t2302Part0.paid1922
  · exact Aux212LightWAt1912t2302Part0.paid1924
  · exact Aux212LightWAt1912t2302Part0.paid1926
  · exact Aux212LightWAt1912t2302Part1.paid1928
  · exact Aux212LightWAt1912t2302Part1.paid1930
  · exact Aux212LightWAt1912t2302Part1.paid1932
  · exact Aux212LightWAt1912t2302Part1.paid1934
  · exact Aux212LightWAt1912t2302Part1.paid1936
  · exact Aux212LightWAt1912t2302Part1.paid1938
  · exact Aux212LightWAt1912t2302Part1.paid1940
  · exact Aux212LightWAt1912t2302Part1.paid1942
  · exact Aux212LightWAt1912t2302Part2.paid1944
  · exact Aux212LightWAt1912t2302Part2.paid1946
  · exact Aux212LightWAt1912t2302Part2.paid1948
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part2.paid1950
  · exact Aux212LightWAt1912t2302Part2.paid1952
  · exact Aux212LightWAt1912t2302Part2.paid1954
  · exact Aux212LightWAt1912t2302Part2.paid1956
  · exact Aux212LightWAt1912t2302Part2.paid1958
  · exact Aux212LightWAt1912t2302Part3.paid1960
  · exact Aux212LightWAt1912t2302Part3.paid1962
  · exact Aux212LightWAt1912t2302Part3.paid1964
  · exact Aux212LightWAt1912t2302Part3.paid1966
  · exact Aux212LightWAt1912t2302Part3.paid1968
  · exact Aux212LightWAt1912t2302Part3.paid1970
  · exact Aux212LightWAt1912t2302Part3.paid1972
  · exact Aux212LightWAt1912t2302Part3.paid1974
  · exact Aux212LightWAt1912t2302Part4.paid1976
  · exact Aux212LightWAt1912t2302Part4.paid1978
  · exact Aux212LightWAt1912t2302Part4.paid1980
  · exact Aux212LightWAt1912t2302Part4.paid1982
  · exact Aux212LightWAt1912t2302Part4.paid1984
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part4.paid1986
  · exact Aux212LightWAt1912t2302Part4.paid1988
  · exact Aux212LightWAt1912t2302Part4.paid1990
  · exact Aux212LightWAt1912t2302Part5.paid1992
  · exact Aux212LightWAt1912t2302Part5.paid1994
  · exact Aux212LightWAt1912t2302Part5.paid1996
  · exact Aux212LightWAt1912t2302Part5.paid1998
  · exact Aux212LightWAt1912t2302Part5.paid2000
  · exact Aux212LightWAt1912t2302Part5.paid2002
  · exact Aux212LightWAt1912t2302Part5.paid2004
  · exact Aux212LightWAt1912t2302Part5.paid2006
  · exact Aux212LightWAt1912t2302Part6.paid2008
  · exact Aux212LightWAt1912t2302Part6.paid2010
  · exact Aux212LightWAt1912t2302Part6.paid2012
  · exact Aux212LightWAt1912t2302Part6.paid2014
  · exact Aux212LightWAt1912t2302Part6.paid2016
  · exact Aux212LightWAt1912t2302Part6.paid2018
  · exact Aux212LightWAt1912t2302Part6.paid2020
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part6.paid2022
  · exact Aux212LightWAt1912t2302Part7.paid2024
  · exact Aux212LightWAt1912t2302Part7.paid2026
  · exact Aux212LightWAt1912t2302Part7.paid2028
  · exact Aux212LightWAt1912t2302Part7.paid2030
  · exact Aux212LightWAt1912t2302Part7.paid2032
  · exact Aux212LightWAt1912t2302Part7.paid2034
  · exact Aux212LightWAt1912t2302Part7.paid2036
  · exact Aux212LightWAt1912t2302Part7.paid2038
  · exact Aux212LightWAt1912t2302Part8.paid2040
  · exact Aux212LightWAt1912t2302Part8.paid2042
  · exact Aux212LightWAt1912t2302Part8.paid2044
  · exact Aux212LightWAt1912t2302Part8.paid2046
  · exact Aux212LightWAt1912t2302Part8.paid2048
  · exact Aux212LightWAt1912t2302Part8.paid2050
  · exact Aux212LightWAt1912t2302Part8.paid2052
  · exact Aux212LightWAt1912t2302Part8.paid2054
  · exact Aux212LightWAt1912t2302Part9.paid2056
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part9.paid2058
  · exact Aux212LightWAt1912t2302Part9.paid2060
  · exact Aux212LightWAt1912t2302Part9.paid2062
  · exact Aux212LightWAt1912t2302Part9.paid2064
  · exact Aux212LightWAt1912t2302Part9.paid2066
  · exact Aux212LightWAt1912t2302Part9.paid2068
  · exact Aux212LightWAt1912t2302Part9.paid2070
  · exact Aux212LightWAt1912t2302Part10.paid2072
  · exact Aux212LightWAt1912t2302Part10.paid2074
  · exact Aux212LightWAt1912t2302Part10.paid2076
  · exact Aux212LightWAt1912t2302Part10.paid2078
  · exact Aux212LightWAt1912t2302Part10.paid2080
  · exact Aux212LightWAt1912t2302Part10.paid2082
  · exact Aux212LightWAt1912t2302Part10.paid2084
  · exact Aux212LightWAt1912t2302Part10.paid2086
  · exact Aux212LightWAt1912t2302Part11.paid2088
  · exact Aux212LightWAt1912t2302Part11.paid2090
  · exact Aux212LightWAt1912t2302Part11.paid2092
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part11.paid2094
  · exact Aux212LightWAt1912t2302Part11.paid2096
  · exact Aux212LightWAt1912t2302Part11.paid2098
  · exact Aux212LightWAt1912t2302Part11.paid2100
  · exact Aux212LightWAt1912t2302Part11.paid2102
  · exact Aux212LightWAt1912t2302Part12.paid2104
  · exact Aux212LightWAt1912t2302Part12.paid2106
  · exact Aux212LightWAt1912t2302Part12.paid2108
  · exact Aux212LightWAt1912t2302Part12.paid2110
  · exact Aux212LightWAt1912t2302Part12.paid2112
  · exact Aux212LightWAt1912t2302Part12.paid2114
  · exact Aux212LightWAt1912t2302Part12.paid2116
  · exact Aux212LightWAt1912t2302Part12.paid2118
  · exact Aux212LightWAt1912t2302Part13.paid2120
  · exact Aux212LightWAt1912t2302Part13.paid2122
  · exact Aux212LightWAt1912t2302Part13.paid2124
  · exact Aux212LightWAt1912t2302Part13.paid2126
  · exact Aux212LightWAt1912t2302Part13.paid2128
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part13.paid2130
  · exact Aux212LightWAt1912t2302Part13.paid2132
  · exact Aux212LightWAt1912t2302Part13.paid2134
  · exact Aux212LightWAt1912t2302Part14.paid2136
  · exact Aux212LightWAt1912t2302Part14.paid2138
  · exact Aux212LightWAt1912t2302Part14.paid2140
  · exact Aux212LightWAt1912t2302Part14.paid2142
  · exact Aux212LightWAt1912t2302Part14.paid2144
  · exact Aux212LightWAt1912t2302Part14.paid2146
  · exact Aux212LightWAt1912t2302Part14.paid2148
  · exact Aux212LightWAt1912t2302Part14.paid2150
  · exact Aux212LightWAt1912t2302Part15.paid2152
  · exact Aux212LightWAt1912t2302Part15.paid2154
  · exact Aux212LightWAt1912t2302Part15.paid2156
  · exact Aux212LightWAt1912t2302Part15.paid2158
  · exact Aux212LightWAt1912t2302Part15.paid2160
  · exact Aux212LightWAt1912t2302Part15.paid2162
  · exact Aux212LightWAt1912t2302Part15.paid2164
end ClosedCusp.Aux212Funding
end

-- SmoothPrices.MiddleAux.R212.Physical540
section
namespace ClosedCusp.Aux212Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part15.paid2166
  · exact Aux212LightWAt1912t2302Part16.paid2168
  · exact Aux212LightWAt1912t2302Part16.paid2170
  · exact Aux212LightWAt1912t2302Part16.paid2172
  · exact Aux212LightWAt1912t2302Part16.paid2174
  · exact Aux212LightWAt1912t2302Part16.paid2176
  · exact Aux212LightWAt1912t2302Part16.paid2178
  · exact Aux212LightWAt1912t2302Part16.paid2180
  · exact Aux212LightWAt1912t2302Part16.paid2182
  · exact Aux212LightWAt1912t2302Part17.paid2184
  · exact Aux212LightWAt1912t2302Part17.paid2186
  · exact Aux212LightWAt1912t2302Part17.paid2188
  · exact Aux212LightWAt1912t2302Part17.paid2190
  · exact Aux212LightWAt1912t2302Part17.paid2192
  · exact Aux212LightWAt1912t2302Part17.paid2194
  · exact Aux212LightWAt1912t2302Part17.paid2196
  · exact Aux212LightWAt1912t2302Part17.paid2198
  · exact Aux212LightWAt1912t2302Part18.paid2200
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part18.paid2202
  · exact Aux212LightWAt1912t2302Part18.paid2204
  · exact Aux212LightWAt1912t2302Part18.paid2206
  · exact Aux212LightWAt1912t2302Part18.paid2208
  · exact Aux212LightWAt1912t2302Part18.paid2210
  · exact Aux212LightWAt1912t2302Part18.paid2212
  · exact Aux212LightWAt1912t2302Part18.paid2214
  · exact Aux212LightWAt1912t2302Part19.paid2216
  · exact Aux212LightWAt1912t2302Part19.paid2218
  · exact Aux212LightWAt1912t2302Part19.paid2220
  · exact Aux212LightWAt1912t2302Part19.paid2222
  · exact Aux212LightWAt1912t2302Part19.paid2224
  · exact Aux212LightWAt1912t2302Part19.paid2226
  · exact Aux212LightWAt1912t2302Part19.paid2228
  · exact Aux212LightWAt1912t2302Part19.paid2230
  · exact Aux212LightWAt1912t2302Part20.paid2232
  · exact Aux212LightWAt1912t2302Part20.paid2234
  · exact Aux212LightWAt1912t2302Part20.paid2236
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part20.paid2238
  · exact Aux212LightWAt1912t2302Part20.paid2240
  · exact Aux212LightWAt1912t2302Part20.paid2242
  · exact Aux212LightWAt1912t2302Part20.paid2244
  · exact Aux212LightWAt1912t2302Part20.paid2246
  · exact Aux212LightWAt1912t2302Part21.paid2248
  · exact Aux212LightWAt1912t2302Part21.paid2250
  · exact Aux212LightWAt1912t2302Part21.paid2252
  · exact Aux212LightWAt1912t2302Part21.paid2254
  · exact Aux212LightWAt1912t2302Part21.paid2256
  · exact Aux212LightWAt1912t2302Part21.paid2258
  · exact Aux212LightWAt1912t2302Part21.paid2260
  · exact Aux212LightWAt1912t2302Part21.paid2262
  · exact Aux212LightWAt1912t2302Part22.paid2264
  · exact Aux212LightWAt1912t2302Part22.paid2266
  · exact Aux212LightWAt1912t2302Part22.paid2268
  · exact Aux212LightWAt1912t2302Part22.paid2270
  · exact Aux212LightWAt1912t2302Part22.paid2272
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 609) :
    PrimeHeightJob Aux212.row Aux212.job (Aux212.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux212LightWAt1912t2302Part22.paid2274
  · exact Aux212LightWAt1912t2302Part22.paid2276
  · exact Aux212LightWAt1912t2302Part22.paid2278
  · exact Aux212LightWAt1912t2302Part23.paid2280
  · exact Aux212LightWAt1912t2302Part23.paid2282
  · exact Aux212LightWAt1912t2302Part23.paid2284
  · exact Aux212LightWAt1912t2302Part23.paid2286
  · exact Aux212LightWAt1912t2302Part23.paid2288
  · exact Aux212LightWAt1912t2302Part23.paid2290
  · exact Aux212LightWAt1912t2302Part23.paid2292
  · exact Aux212LightWAt1912t2302Part23.paid2294
  · exact Aux212LightWAt1912t2302Part24.paid2296
  · exact Aux212LightWAt1912t2302Part24.paid2298
  · exact Aux212LightWAt1912t2302Part24.paid2300
  · exact Aux212LightWAt1912t2302Part24.paid2302
end ClosedCusp.Aux212Funding
end

-- SmoothPrices.MiddleAux.R212.Complete
section
namespace ClosedCusp.Aux212Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux212
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have sz : steps.length=609 := by decide +kernel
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
theorem debit (pe : LegendreInputs.PrimeEstimates) : LocalFunds.Debited row CutRow27At7Over125Curve13Over10.gain :=
  Aux212.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (CutRow27At7Over125Curve13Over10.credit pe) (by decide +kernel) CutRow27At7Over125Curve13Over10.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (214:ℚ) at ht
  have e : 214=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux212Funding
namespace ClosedCusp.Aux212Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 212 213 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux212Funding
end
