import S8.MiddleRows.R215.B00
import S8.MiddleRows.R215.B21
import S8.MiddleRows.R215.B22
import S8.MiddleRows.R215.B23
import S8.MiddleRows.R215.B24
import S8.MiddleRows.R215.B25
import S8.SumWheel293
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import WindowUnion

-- SmoothPrices.MiddleAux.R215.Wheel01
section
section
namespace ClosedCusp.Aux215LightWAt1916t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow28At7Over125Curve13Over10Window215To216Span6Stop780 Aux215WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(219,8766),(234,8824),(240,8883),(244,8946),(276,9010),(307,9075),(336,9147),(372,9229),(390,9317),(415,9417),(444,9514),(522,9628),(117,9749),(0,9775)]
def C2044 := absTableU 2 33355 qs2044
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1253973147437000000 232724000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p113.wheel.CapTable C2044 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 33355 qs2044 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl .leaf job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(214,8187),(219,8245),(223,8302),(248,8358),(286,8417),(271,8486),(313,8562),(346,8635),(361,8716),(392,8804),(391,8901),(439,9008),(118,9111),(0,9145)]
def C2046 := absTableU 2 31015 qs2046
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1250079980229000000 232200000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p113.wheel.CapTable C2046 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 31015 qs2046 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl .leaf job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(34,7632),(41,7645),(11,7653),(50,7655),(20,7664),(17,7669),(24,7674),(25,7681),(0,7688),(27,7689),(11,7696),(18,7698),(14,7702),(8,7707),(25,7708),(7,7715),(24,7718),(22,7722),(2,7727),(16,7729),(35,7734),(3,7738),(6,7739),(27,7743),(2,7751),(1,7752),(6,7754),(6,7756),(1,7759),(7,7760),(46,7761),(14,7768),(5,7770),(2,7772),(1,7773),(0,7775),(14,7776),(11,7783),(5,7785),(19,7787),(8,7792),(12,7794),(3,7796),(12,7797),(4,7799),(4,7801),(14,7802),(5,7804),(16,7805),(5,7811),(2,7813),(3,7815),(0,7816),(4,7818),(34,7820),(0,7826),(8,7827),(7,7829),(6,7831),(22,7833),(8,7835),(0,7837),(8,7838),(10,7840),(6,7841),(5,7844),(14,7848),(6,7849),(7,7851),(28,7852),(2,7857),(0,7859),(18,7861),(11,7864),(6,7868),(3,7869),(6,7871),(3,7873),(0,7874),(2,7875),(13,7876),(11,7879),(20,7882),(1,7885),(7,7886),(4,7888),(3,7890),(7,7892),(15,7894),(6,7899),(9,7901),(0,7902),(1,7903),(12,7904),(5,7905),(1,7907),(8,7908),(8,7910),(0,7913),(10,7915),(7,7917),(7,7919),(2,7921),(8,7922),(1,7924),(2,7925),(20,7926),(3,7928),(5,7929),(30,7931),(3,7936),(6,7937),(13,7938),(4,7940),(5,7942),(29,7944),(4,7948),(10,7950),(5,7955),(2,7956),(6,7957),(1,7960),(7,7961),(21,7965),(7,7967),(2,7970),(3,7971),(3,7973),(4,7974),(11,7975),(2,7976),(6,7978),(2,7980),(16,7982),(1,7987),(7,7988),(3,7989),(1,7991),(3,7992),(6,7993),(7,7994),(1,7996),(14,7997),(7,7999),(2,8000),(1,8002),(11,8003),(10,8007),(5,8013),(17,8014),(7,8016),(9,8018),(32,8020),(17,8029),(5,8031),(4,8032),(0,8033),(28,8034),(1,8040),(1,8041),(8,8042),(1,8045),(2,8046),(17,8047),(6,8052),(31,8055),(2,8057),(26,8059),(17,8064),(0,8066),(1,8067),(3,8069),(5,8070),(2,8071),(1,8075),(12,8076),(18,8079),(37,8083),(1,8091),(2,8093),(3,8095),(7,8096),(1,8098),(2,8099),(6,8100),(2,8102),(4,8104),(19,8106),(2,8110),(16,8112),(2,8118),(17,8119),(18,8121),(8,8126),(5,8128),(14,8129),(1,8134),(14,8135),(0,8137),(21,8138),(6,8145),(32,8148),(14,8152),(19,8154),(6,8158),(0,8159),(6,8160),(14,8161),(1,8165),(1,8166),(2,8167),(18,8168),(1,8174),(3,8174),(16,8175),(5,8178),(45,8181),(3,8184),(14,8185),(1,8188),(22,8189),(21,8195),(14,8198),(5,8203),(6,8204),(23,8206),(16,8212),(6,8213),(1,8215),(1,8217),(5,8218),(12,8221),(41,8226),(7,8237),(0,8239),(4,8239),(45,8241),(6,8252),(9,8254),(7,8258),(11,8261),(8,8264),(29,8267),(12,8273),(16,8277),(5,8280),(12,8282),(13,8285),(3,8289),(5,8290),(24,8292),(2,8301),(16,8303),(23,8308),(23,8313),(19,8318),(6,8324),(18,8326),(31,8332),(19,8338),(10,8343),(13,8343),(23,8347),(2,8354),(20,8356),(24,8363),(35,8370),(5,8375),(38,8376),(5,8386),(3,8389),(7,8391),(37,8394),(61,8401),(7,8418),(28,8419),(20,8427),(40,8436),(5,8444),(69,8446),(23,8463),(10,8467),(88,8468),(52,8488),(31,8502),(15,8514),(100,8516),(0,8542)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(34,7632),(41,7645),(11,7653),(50,7655),(20,7664),(17,7669),(24,7674),(25,7681),(0,7688),(27,7689),(11,7696),(18,7698),(14,7702),(8,7707),(25,7708),(7,7715)]
private def wheel2048At0Caps := absTableU 2 28717 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28717 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(24,7718),(22,7722),(2,7727),(16,7729),(35,7734),(3,7738),(6,7739),(27,7743),(2,7751),(1,7752),(6,7754),(6,7756),(1,7759),(7,7760),(46,7761),(14,7768)]
private def wheel2048At16Caps := absTableU 2 29065 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29065 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(5,7770),(2,7772),(1,7773),(0,7775),(14,7776),(11,7783),(5,7785),(19,7787),(8,7792),(12,7794),(3,7796),(12,7797),(4,7799),(4,7801),(14,7802),(5,7804)]
private def wheel2048At32Caps := absTableU 2 29299 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29299 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(16,7805),(5,7811),(2,7813),(3,7815),(0,7816),(4,7818),(34,7820),(0,7826),(8,7827),(7,7829),(6,7831),(22,7833),(8,7835),(0,7837),(8,7838),(10,7840)]
private def wheel2048At48Caps := absTableU 2 29434 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29434 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(6,7841),(5,7844),(14,7848),(6,7849),(7,7851),(28,7852),(2,7857),(0,7859),(18,7861),(11,7864),(6,7868),(3,7869),(6,7871),(3,7873),(0,7874),(2,7875)]
private def wheel2048At64Caps := absTableU 2 29583 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29583 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(13,7876),(11,7879),(20,7882),(1,7885),(7,7886),(4,7888),(3,7890),(7,7892),(15,7894),(6,7899),(9,7901),(0,7902),(1,7903),(12,7904),(5,7905),(1,7907)]
private def wheel2048At80Caps := absTableU 2 29716 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29716 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(8,7908),(8,7910),(0,7913),(10,7915),(7,7917),(7,7919),(2,7921),(8,7922),(1,7924),(2,7925),(20,7926),(3,7928),(5,7929),(30,7931),(3,7936),(6,7937)]
private def wheel2048At96Caps := absTableU 2 29847 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29847 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(13,7938),(4,7940),(5,7942),(29,7944),(4,7948),(10,7950),(5,7955),(2,7956),(6,7957),(1,7960),(7,7961),(21,7965),(7,7967),(2,7970),(3,7971),(3,7973)]
private def wheel2048At112Caps := absTableU 2 29983 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29983 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(4,7974),(11,7975),(2,7976),(6,7978),(2,7980),(16,7982),(1,7987),(7,7988),(3,7989),(1,7991),(3,7992),(6,7993),(7,7994),(1,7996),(14,7997),(7,7999)]
private def wheel2048At128Caps := absTableU 2 30121 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30121 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(2,8000),(1,8002),(11,8003),(10,8007),(5,8013),(17,8014),(7,8016),(9,8018),(32,8020),(17,8029),(5,8031),(4,8032),(0,8033),(28,8034),(1,8040),(1,8041)]
private def wheel2048At144Caps := absTableU 2 30228 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30228 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(8,8042),(1,8045),(2,8046),(17,8047),(6,8052),(31,8055),(2,8057),(26,8059),(17,8064),(0,8066),(1,8067),(3,8069),(5,8070),(2,8071),(1,8075),(12,8076)]
private def wheel2048At160Caps := absTableU 2 30394 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30394 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(18,8079),(37,8083),(1,8091),(2,8093),(3,8095),(7,8096),(1,8098),(2,8099),(6,8100),(2,8102),(4,8104),(19,8106),(2,8110),(16,8112),(2,8118),(17,8119)]
private def wheel2048At176Caps := absTableU 2 30544 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30544 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(18,8121),(8,8126),(5,8128),(14,8129),(1,8134),(14,8135),(0,8137),(21,8138),(6,8145),(32,8148),(14,8152),(19,8154),(6,8158),(0,8159),(6,8160),(14,8161)]
private def wheel2048At192Caps := absTableU 2 30699 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30699 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(1,8165),(1,8166),(2,8167),(18,8168),(1,8174),(3,8174),(16,8175),(5,8178),(45,8181),(3,8184),(14,8185),(1,8188),(22,8189),(21,8195),(14,8198),(5,8203)]
private def wheel2048At208Caps := absTableU 2 30893 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30893 wheel2048At208Qs (by decide +kernel)
private def wheel2048At224Qs : List (ℕ×ℕ) := [(6,8204),(23,8206),(16,8212),(6,8213),(1,8215),(1,8217),(5,8218),(12,8221),(41,8226),(7,8237),(0,8239),(4,8239),(45,8241),(6,8252),(9,8254),(7,8258)]
private def wheel2048At224Caps := absTableU 2 31081 wheel2048At224Qs
private theorem wheel2048At224 : p109.wheel.CapTable wheel2048At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31081 wheel2048At224Qs (by decide +kernel)
private def wheel2048At240Qs : List (ℕ×ℕ) := [(11,8261),(8,8264),(29,8267),(12,8273),(16,8277),(5,8280),(12,8282),(13,8285),(3,8289),(5,8290),(24,8292),(2,8301),(16,8303),(23,8308),(23,8313),(19,8318)]
private def wheel2048At240Caps := absTableU 2 31286 wheel2048At240Qs
private theorem wheel2048At240 : p109.wheel.CapTable wheel2048At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31286 wheel2048At240Qs (by decide +kernel)
private def wheel2048At256Qs : List (ℕ×ℕ) := [(6,8324),(18,8326),(31,8332),(19,8338),(10,8343),(13,8343),(23,8347),(2,8354),(20,8356),(24,8363),(35,8370),(5,8375),(38,8376),(5,8386),(3,8389),(7,8391)]
private def wheel2048At256Caps := absTableU 2 31523 wheel2048At256Qs
private theorem wheel2048At256 : p109.wheel.CapTable wheel2048At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31523 wheel2048At256Qs (by decide +kernel)
private def wheel2048At272Qs : List (ℕ×ℕ) := [(37,8394),(61,8401),(7,8418),(28,8419),(20,8427),(40,8436),(5,8444),(69,8446),(23,8463),(10,8467),(88,8468),(52,8488),(31,8502),(15,8514),(100,8516),(0,8542)]
private def wheel2048At272Caps := absTableU 2 31798 wheel2048At272Qs
private theorem wheel2048At272 : p109.wheel.CapTable wheel2048At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31798 wheel2048At272Qs (by decide +kernel)
def C2048 : List (ℕ×ℕ) := [wheel2048At0Caps,wheel2048At16Caps,wheel2048At32Caps,wheel2048At48Caps,wheel2048At64Caps,wheel2048At80Caps,wheel2048At96Caps,wheel2048At112Caps,wheel2048At128Caps,wheel2048At144Caps,wheel2048At160Caps,wheel2048At176Caps,wheel2048At192Caps,wheel2048At208Caps,wheel2048At224Caps,wheel2048At240Caps,wheel2048At256Caps,wheel2048At272Caps].flatten
private theorem caps2048 : p109.wheel.CapTable C2048 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2048At272 item hit
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1236876259707000000 231678000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(64,7140),(1,7160),(59,7161),(8,7177),(54,7179),(2,7193),(17,7194),(2,7198),(46,7200),(2,7209),(36,7212),(4,7218),(20,7220),(0,7226),(4,7227),(23,7229),(10,7235),(5,7240),(6,7242),(3,7243),(28,7244),(8,7249),(36,7250),(11,7257),(4,7260),(3,7261),(5,7262),(17,7264),(8,7270),(31,7275),(7,7279),(10,7281),(7,7282),(2,7284),(11,7285),(5,7287),(23,7290),(25,7295),(3,7301),(14,7302),(6,7306),(20,7307),(9,7312),(9,7317),(20,7320),(1,7325),(6,7326),(25,7329),(4,7332),(25,7333),(6,7342),(4,7345),(6,7347),(1,7349),(5,7350),(2,7352),(9,7354),(5,7356),(11,7360),(1,7361),(25,7362),(30,7364),(3,7368),(1,7370),(1,7371),(39,7372),(4,7377),(5,7379),(6,7381),(0,7383),(2,7384),(16,7386),(6,7390),(13,7392),(5,7396),(19,7399),(3,7401),(0,7403),(6,7404),(28,7405),(1,7410),(1,7412),(22,7413),(3,7416),(6,7419),(2,7422),(3,7423),(8,7425),(6,7428),(24,7429),(0,7433),(14,7434),(26,7438),(5,7440),(14,7442),(8,7445),(4,7446),(1,7447),(2,7448),(21,7449),(3,7453),(13,7455),(6,7457),(5,7461),(6,7462),(6,7464),(4,7465),(3,7467),(17,7468),(15,7471),(4,7477),(5,7479),(21,7481),(2,7484),(1,7485),(3,7486),(5,7487),(7,7488),(6,7490),(4,7492),(12,7495),(2,7496),(52,7497),(5,7511),(3,7514),(2,7515),(1,7516),(4,7517),(22,7518),(11,7522),(14,7524),(14,7529),(0,7533),(9,7534),(8,7536),(0,7538),(8,7539),(7,7541),(26,7543),(24,7548),(4,7553),(7,7555),(7,7557),(6,7559),(6,7560),(2,7562),(16,7563),(25,7569),(1,7574),(2,7575),(14,7577),(3,7580),(9,7582),(2,7585),(2,7586),(33,7587),(5,7596),(0,7599),(22,7600),(22,7606),(1,7609),(5,7610),(43,7612),(14,7619),(5,7625),(1,7627),(1,7628),(14,7629),(4,7633),(0,7635),(3,7636),(1,7637),(5,7639),(2,7642),(12,7643),(64,7646),(6,7660),(1,7662),(14,7663),(13,7664),(23,7664),(11,7670),(2,7673),(16,7674),(3,7677),(14,7679),(0,7684),(6,7685),(6,7685),(12,7688),(4,7692),(22,7694),(33,7698),(22,7707),(2,7713),(16,7714),(1,7718),(42,7719),(1,7726),(0,7727),(2,7727),(10,7729),(2,7731),(32,7733),(39,7736),(4,7751),(8,7751),(3,7755),(49,7757),(12,7765),(8,7768),(5,7769),(8,7770),(7,7773),(9,7779),(25,7783),(31,7789),(19,7796),(23,7800),(28,7804),(6,7813),(2,7816),(7,7819),(30,7822),(60,7827),(48,7839),(41,7850),(29,7859),(8,7867),(52,7869),(91,7885),(15,7906),(6,7911),(19,7913),(49,7919),(92,7929),(81,7946),(10,7970),(0,7974)]
private def wheel2050At0Qs : List (ℕ×ℕ) := [(64,7140),(1,7160),(59,7161),(8,7177),(54,7179),(2,7193),(17,7194),(2,7198),(46,7200),(2,7209),(36,7212),(4,7218),(20,7220),(0,7226),(4,7227),(23,7229)]
private def wheel2050At0Caps := absTableU 2 26738 wheel2050At0Qs
private theorem wheel2050At0 : p109.wheel.CapTable wheel2050At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26738 wheel2050At0Qs (by decide +kernel)
private def wheel2050At16Qs : List (ℕ×ℕ) := [(10,7235),(5,7240),(6,7242),(3,7243),(28,7244),(8,7249),(36,7250),(11,7257),(4,7260),(3,7261),(5,7262),(17,7264),(8,7270),(31,7275),(7,7279),(10,7281)]
private def wheel2050At16Caps := absTableU 2 27096 wheel2050At16Qs
private theorem wheel2050At16 : p109.wheel.CapTable wheel2050At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27096 wheel2050At16Qs (by decide +kernel)
private def wheel2050At32Qs : List (ℕ×ℕ) := [(7,7282),(2,7284),(11,7285),(5,7287),(23,7290),(25,7295),(3,7301),(14,7302),(6,7306),(20,7307),(9,7312),(9,7317),(20,7320),(1,7325),(6,7326),(25,7329)]
private def wheel2050At32Caps := absTableU 2 27304 wheel2050At32Qs
private theorem wheel2050At32 : p109.wheel.CapTable wheel2050At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27304 wheel2050At32Qs (by decide +kernel)
private def wheel2050At48Qs : List (ℕ×ℕ) := [(4,7332),(25,7333),(6,7342),(4,7345),(6,7347),(1,7349),(5,7350),(2,7352),(9,7354),(5,7356),(11,7360),(1,7361),(25,7362),(30,7364),(3,7368),(1,7370)]
private def wheel2050At48Caps := absTableU 2 27506 wheel2050At48Qs
private theorem wheel2050At48 : p109.wheel.CapTable wheel2050At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27506 wheel2050At48Qs (by decide +kernel)
private def wheel2050At64Qs : List (ℕ×ℕ) := [(1,7371),(39,7372),(4,7377),(5,7379),(6,7381),(0,7383),(2,7384),(16,7386),(6,7390),(13,7392),(5,7396),(19,7399),(3,7401),(0,7403),(6,7404),(28,7405)]
private def wheel2050At64Caps := absTableU 2 27660 wheel2050At64Qs
private theorem wheel2050At64 : p109.wheel.CapTable wheel2050At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27660 wheel2050At64Qs (by decide +kernel)
private def wheel2050At80Qs : List (ℕ×ℕ) := [(1,7410),(1,7412),(22,7413),(3,7416),(6,7419),(2,7422),(3,7423),(8,7425),(6,7428),(24,7429),(0,7433),(14,7434),(26,7438),(5,7440),(14,7442),(8,7445)]
private def wheel2050At80Caps := absTableU 2 27829 wheel2050At80Qs
private theorem wheel2050At80 : p109.wheel.CapTable wheel2050At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27829 wheel2050At80Qs (by decide +kernel)
private def wheel2050At96Qs : List (ℕ×ℕ) := [(4,7446),(1,7447),(2,7448),(21,7449),(3,7453),(13,7455),(6,7457),(5,7461),(6,7462),(6,7464),(4,7465),(3,7467),(17,7468),(15,7471),(4,7477),(5,7479)]
private def wheel2050At96Caps := absTableU 2 27988 wheel2050At96Qs
private theorem wheel2050At96 : p109.wheel.CapTable wheel2050At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27988 wheel2050At96Qs (by decide +kernel)
private def wheel2050At112Qs : List (ℕ×ℕ) := [(21,7481),(2,7484),(1,7485),(3,7486),(5,7487),(7,7488),(6,7490),(4,7492),(12,7495),(2,7496),(52,7497),(5,7511),(3,7514),(2,7515),(1,7516),(4,7517)]
private def wheel2050At112Caps := absTableU 2 28119 wheel2050At112Qs
private theorem wheel2050At112 : p109.wheel.CapTable wheel2050At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28119 wheel2050At112Qs (by decide +kernel)
private def wheel2050At128Qs : List (ℕ×ℕ) := [(22,7518),(11,7522),(14,7524),(14,7529),(0,7533),(9,7534),(8,7536),(0,7538),(8,7539),(7,7541),(26,7543),(24,7548),(4,7553),(7,7555),(7,7557),(6,7559)]
private def wheel2050At128Caps := absTableU 2 28265 wheel2050At128Qs
private theorem wheel2050At128 : p109.wheel.CapTable wheel2050At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28265 wheel2050At128Qs (by decide +kernel)
private def wheel2050At144Qs : List (ℕ×ℕ) := [(6,7560),(2,7562),(16,7563),(25,7569),(1,7574),(2,7575),(14,7577),(3,7580),(9,7582),(2,7585),(2,7586),(33,7587),(5,7596),(0,7599),(22,7600),(22,7606)]
private def wheel2050At144Caps := absTableU 2 28448 wheel2050At144Qs
private theorem wheel2050At144 : p109.wheel.CapTable wheel2050At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28448 wheel2050At144Qs (by decide +kernel)
private def wheel2050At160Qs : List (ℕ×ℕ) := [(1,7609),(5,7610),(43,7612),(14,7619),(5,7625),(1,7627),(1,7628),(14,7629),(4,7633),(0,7635),(3,7636),(1,7637),(5,7639),(2,7642),(12,7643),(64,7646)]
private def wheel2050At160Caps := absTableU 2 28628 wheel2050At160Qs
private theorem wheel2050At160 : p109.wheel.CapTable wheel2050At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28628 wheel2050At160Qs (by decide +kernel)
private def wheel2050At176Qs : List (ℕ×ℕ) := [(6,7660),(1,7662),(14,7663),(13,7664),(23,7664),(11,7670),(2,7673),(16,7674),(3,7677),(14,7679),(0,7684),(6,7685),(6,7685),(12,7688),(4,7692),(22,7694)]
private def wheel2050At176Caps := absTableU 2 28819 wheel2050At176Qs
private theorem wheel2050At176 : p109.wheel.CapTable wheel2050At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28819 wheel2050At176Qs (by decide +kernel)
private def wheel2050At192Qs : List (ℕ×ℕ) := [(33,7698),(22,7707),(2,7713),(16,7714),(1,7718),(42,7719),(1,7726),(0,7727),(2,7727),(10,7729),(2,7731),(32,7733),(39,7736),(4,7751),(8,7751),(3,7755)]
private def wheel2050At192Caps := absTableU 2 28988 wheel2050At192Qs
private theorem wheel2050At192 : p109.wheel.CapTable wheel2050At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28988 wheel2050At192Qs (by decide +kernel)
private def wheel2050At208Qs : List (ℕ×ℕ) := [(49,7757),(12,7765),(8,7768),(5,7769),(8,7770),(7,7773),(9,7779),(25,7783),(31,7789),(19,7796),(23,7800),(28,7804),(6,7813),(2,7816),(7,7819),(30,7822)]
private def wheel2050At208Caps := absTableU 2 29221 wheel2050At208Qs
private theorem wheel2050At208 : p109.wheel.CapTable wheel2050At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29221 wheel2050At208Qs (by decide +kernel)
private def wheel2050At224Qs : List (ℕ×ℕ) := [(60,7827),(48,7839),(41,7850),(29,7859),(8,7867),(52,7869),(91,7885),(15,7906),(6,7911),(19,7913),(49,7919),(92,7929),(81,7946),(10,7970),(0,7974)]
private def wheel2050At224Caps := absTableU 2 29506 wheel2050At224Qs
private theorem wheel2050At224 : p109.wheel.CapTable wheel2050At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29506 wheel2050At224Qs (by decide +kernel)
def C2050 : List (ℕ×ℕ) := [wheel2050At0Caps,wheel2050At16Caps,wheel2050At32Caps,wheel2050At48Caps,wheel2050At64Caps,wheel2050At80Caps,wheel2050At96Caps,wheel2050At112Caps,wheel2050At128Caps,wheel2050At144Caps,wheel2050At160Caps,wheel2050At176Caps,wheel2050At192Caps,wheel2050At208Caps,wheel2050At224Caps].flatten
private theorem caps2050 : p109.wheel.CapTable C2050 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1234597661545000000 231158000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p109.wheel.CapTable C2050 := caps2050
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(83,6680),(22,6699),(52,6703),(13,6717),(42,6724),(8,6732),(35,6736),(16,6743),(14,6748),(12,6754),(10,6758),(23,6762),(14,6770),(11,6773),(0,6775),(10,6776),(45,6780),(1,6789),(5,6790),(6,6792),(17,6795),(1,6800),(27,6801),(4,6809),(20,6811),(1,6815),(1,6817),(17,6818),(7,6821),(2,6823),(2,6825),(11,6826),(14,6829),(11,6834),(4,6837),(10,6839),(1,6841),(1,6842),(12,6843),(4,6848),(2,6849),(3,6850),(0,6851),(4,6852),(17,6854),(6,6856),(1,6857),(5,6858),(2,6859),(6,6860),(1,6861),(25,6862),(20,6865),(0,6866),(1,6867),(8,6868),(2,6871),(7,6872),(14,6873),(22,6875),(3,6879),(4,6881),(1,6882),(12,6883),(20,6886),(14,6890),(11,6893),(1,6897),(3,6899),(0,6902),(13,6903),(20,6905),(6,6913),(1,6916),(5,6917),(15,6919),(16,6920),(11,6923),(6,6924),(4,6925),(6,6926),(4,6927),(14,6928),(12,6931),(4,6936),(0,6937),(4,6938),(12,6939),(4,6942),(2,6944),(6,6945),(5,6946),(7,6947),(24,6949),(6,6954),(0,6958),(8,6959),(9,6960),(1,6963),(18,6964),(8,6966),(7,6970),(11,6971),(18,6973),(17,6976),(2,6978),(2,6979),(19,6981),(4,6985),(1,6987),(12,6988),(2,6991),(4,6992),(1,6993),(0,6994),(3,6995),(37,6996),(36,7001),(7,7011),(6,7015),(12,7019),(1,7021),(13,7022),(2,7025),(14,7026),(1,7028),(3,7030),(1,7032),(21,7033),(7,7038),(8,7040),(3,7041),(4,7044),(24,7046),(19,7052),(12,7056),(17,7061),(5,7065),(9,7067),(1,7070),(5,7071),(8,7073),(7,7075),(12,7078),(7,7080),(6,7082),(19,7083),(21,7085),(2,7090),(38,7091),(5,7097),(25,7101),(2,7107),(0,7108),(1,7109),(18,7110),(10,7115),(1,7117),(4,7118),(1,7119),(41,7120),(2,7129),(2,7131),(0,7132),(1,7133),(5,7134),(11,7137),(19,7138),(21,7141),(4,7150),(7,7152),(11,7153),(1,7156),(15,7157),(16,7162),(5,7167),(0,7168),(6,7169),(13,7171),(37,7174),(0,7183),(15,7184),(12,7189),(5,7190),(20,7192),(6,7197),(32,7200),(2,7203),(1,7205),(24,7206),(25,7216),(29,7219),(9,7229),(13,7232),(32,7235),(25,7247),(6,7250),(35,7250),(12,7256),(13,7260),(13,7263),(10,7268),(1,7273),(1,7274),(57,7276),(10,7284),(7,7287),(64,7289),(10,7304),(24,7307),(2,7313),(9,7314),(5,7319),(39,7322),(19,7332),(1,7333),(44,7334),(17,7350),(46,7356),(36,7364),(0,7371),(58,7372),(12,7383),(12,7387),(3,7392),(80,7393),(85,7412),(61,7435),(23,7445),(0,7451)]
private def wheel2052At0Qs : List (ℕ×ℕ) := [(83,6680),(22,6699),(52,6703),(13,6717),(42,6724),(8,6732),(35,6736),(16,6743),(14,6748),(12,6754),(10,6758),(23,6762),(14,6770),(11,6773),(0,6775),(10,6776)]
private def wheel2052At0Caps := absTableU 2 24879 wheel2052At0Qs
private theorem wheel2052At0 : p109.wheel.CapTable wheel2052At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24879 wheel2052At0Qs (by decide +kernel)
private def wheel2052At16Qs : List (ℕ×ℕ) := [(45,6780),(1,6789),(5,6790),(6,6792),(17,6795),(1,6800),(27,6801),(4,6809),(20,6811),(1,6815),(1,6817),(17,6818),(7,6821),(2,6823),(2,6825),(11,6826)]
private def wheel2052At16Caps := absTableU 2 25260 wheel2052At16Qs
private theorem wheel2052At16 : p109.wheel.CapTable wheel2052At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25260 wheel2052At16Qs (by decide +kernel)
private def wheel2052At32Qs : List (ℕ×ℕ) := [(14,6829),(11,6834),(4,6837),(10,6839),(1,6841),(1,6842),(12,6843),(4,6848),(2,6849),(3,6850),(0,6851),(4,6852),(17,6854),(6,6856),(1,6857),(5,6858)]
private def wheel2052At32Caps := absTableU 2 25443 wheel2052At32Qs
private theorem wheel2052At32 : p109.wheel.CapTable wheel2052At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25443 wheel2052At32Qs (by decide +kernel)
private def wheel2052At48Qs : List (ℕ×ℕ) := [(2,6859),(6,6860),(1,6861),(25,6862),(20,6865),(0,6866),(1,6867),(8,6868),(2,6871),(7,6872),(14,6873),(22,6875),(3,6879),(4,6881),(1,6882),(12,6883)]
private def wheel2052At48Caps := absTableU 2 25554 wheel2052At48Qs
private theorem wheel2052At48 : p109.wheel.CapTable wheel2052At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25554 wheel2052At48Qs (by decide +kernel)
private def wheel2052At64Qs : List (ℕ×ℕ) := [(20,6886),(14,6890),(11,6893),(1,6897),(3,6899),(0,6902),(13,6903),(20,6905),(6,6913),(1,6916),(5,6917),(15,6919),(16,6920),(11,6923),(6,6924),(4,6925)]
private def wheel2052At64Caps := absTableU 2 25698 wheel2052At64Qs
private theorem wheel2052At64 : p109.wheel.CapTable wheel2052At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25698 wheel2052At64Qs (by decide +kernel)
private def wheel2052At80Qs : List (ℕ×ℕ) := [(6,6926),(4,6927),(14,6928),(12,6931),(4,6936),(0,6937),(4,6938),(12,6939),(4,6942),(2,6944),(6,6945),(5,6946),(7,6947),(24,6949),(6,6954),(0,6958)]
private def wheel2052At80Caps := absTableU 2 25860 wheel2052At80Qs
private theorem wheel2052At80 : p109.wheel.CapTable wheel2052At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25860 wheel2052At80Qs (by decide +kernel)
private def wheel2052At96Qs : List (ℕ×ℕ) := [(8,6959),(9,6960),(1,6963),(18,6964),(8,6966),(7,6970),(11,6971),(18,6973),(17,6976),(2,6978),(2,6979),(19,6981),(4,6985),(1,6987),(12,6988),(2,6991)]
private def wheel2052At96Caps := absTableU 2 25986 wheel2052At96Qs
private theorem wheel2052At96 : p109.wheel.CapTable wheel2052At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25986 wheel2052At96Qs (by decide +kernel)
private def wheel2052At112Qs : List (ℕ×ℕ) := [(4,6992),(1,6993),(0,6994),(3,6995),(37,6996),(36,7001),(7,7011),(6,7015),(12,7019),(1,7021),(13,7022),(2,7025),(14,7026),(1,7028),(3,7030),(1,7032)]
private def wheel2052At112Caps := absTableU 2 26141 wheel2052At112Qs
private theorem wheel2052At112 : p109.wheel.CapTable wheel2052At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26141 wheel2052At112Qs (by decide +kernel)
private def wheel2052At128Qs : List (ℕ×ℕ) := [(21,7033),(7,7038),(8,7040),(3,7041),(4,7044),(24,7046),(19,7052),(12,7056),(17,7061),(5,7065),(9,7067),(1,7070),(5,7071),(8,7073),(7,7075),(12,7078)]
private def wheel2052At128Caps := absTableU 2 26298 wheel2052At128Qs
private theorem wheel2052At128 : p109.wheel.CapTable wheel2052At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26298 wheel2052At128Qs (by decide +kernel)
private def wheel2052At144Qs : List (ℕ×ℕ) := [(7,7080),(6,7082),(19,7083),(21,7085),(2,7090),(38,7091),(5,7097),(25,7101),(2,7107),(0,7108),(1,7109),(18,7110),(10,7115),(1,7117),(4,7118),(1,7119)]
private def wheel2052At144Caps := absTableU 2 26476 wheel2052At144Qs
private theorem wheel2052At144 : p109.wheel.CapTable wheel2052At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26476 wheel2052At144Qs (by decide +kernel)
private def wheel2052At160Qs : List (ℕ×ℕ) := [(41,7120),(2,7129),(2,7131),(0,7132),(1,7133),(5,7134),(11,7137),(19,7138),(21,7141),(4,7150),(7,7152),(11,7153),(1,7156),(15,7157),(16,7162),(5,7167)]
private def wheel2052At160Caps := absTableU 2 26652 wheel2052At160Qs
private theorem wheel2052At160 : p109.wheel.CapTable wheel2052At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26652 wheel2052At160Qs (by decide +kernel)
private def wheel2052At176Qs : List (ℕ×ℕ) := [(0,7168),(6,7169),(13,7171),(37,7174),(0,7183),(15,7184),(12,7189),(5,7190),(20,7192),(6,7197),(32,7200),(2,7203),(1,7205),(24,7206),(25,7216),(29,7219)]
private def wheel2052At176Caps := absTableU 2 26829 wheel2052At176Qs
private theorem wheel2052At176 : p109.wheel.CapTable wheel2052At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26829 wheel2052At176Qs (by decide +kernel)
private def wheel2052At192Qs : List (ℕ×ℕ) := [(9,7229),(13,7232),(32,7235),(25,7247),(6,7250),(35,7250),(12,7256),(13,7260),(13,7263),(10,7268),(1,7273),(1,7274),(57,7276),(10,7284),(7,7287),(64,7289)]
private def wheel2052At192Caps := absTableU 2 27072 wheel2052At192Qs
private theorem wheel2052At192 : p109.wheel.CapTable wheel2052At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27072 wheel2052At192Qs (by decide +kernel)
private def wheel2052At208Qs : List (ℕ×ℕ) := [(10,7304),(24,7307),(2,7313),(9,7314),(5,7319),(39,7322),(19,7332),(1,7333),(44,7334),(17,7350),(46,7356),(36,7364),(0,7371),(58,7372),(12,7383),(12,7387)]
private def wheel2052At208Caps := absTableU 2 27396 wheel2052At208Qs
private theorem wheel2052At208 : p109.wheel.CapTable wheel2052At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27396 wheel2052At208Qs (by decide +kernel)
private def wheel2052At224Qs : List (ℕ×ℕ) := [(3,7392),(80,7393),(85,7412),(61,7435),(23,7445),(0,7451)]
private def wheel2052At224Caps := absTableU 2 27746 wheel2052At224Qs
private theorem wheel2052At224 : p109.wheel.CapTable wheel2052At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27746 wheel2052At224Qs (by decide +kernel)
def C2052 : List (ℕ×ℕ) := [wheel2052At0Caps,wheel2052At16Caps,wheel2052At32Caps,wheel2052At48Caps,wheel2052At64Caps,wheel2052At80Caps,wheel2052At96Caps,wheel2052At112Caps,wheel2052At128Caps,wheel2052At144Caps,wheel2052At160Caps,wheel2052At176Caps,wheel2052At192Caps,wheel2052At208Caps,wheel2052At224Caps].flatten
private theorem caps2052 : p109.wheel.CapTable C2052 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1232213698430000000 230639000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p109.wheel.CapTable C2052 := caps2052
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(39,6237),(23,6250),(22,6254),(41,6261),(18,6266),(10,6271),(30,6274),(21,6283),(11,6286),(9,6288),(18,6293),(15,6300),(2,6304),(1,6305),(29,6306),(8,6313),(26,6317),(5,6318),(19,6319),(8,6323),(21,6327),(4,6332),(14,6333),(11,6337),(15,6340),(44,6344),(8,6355),(1,6357),(7,6358),(0,6362),(31,6363),(7,6372),(11,6373),(2,6375),(10,6376),(17,6380),(2,6381),(1,6383),(2,6384),(7,6385),(4,6386),(12,6387),(37,6393),(2,6400),(2,6402),(0,6403),(8,6404),(8,6408),(4,6410),(7,6411),(4,6413),(1,6415),(23,6416),(8,6418),(9,6421),(5,6423),(13,6425),(0,6427),(2,6428),(1,6429),(20,6431),(7,6435),(20,6439),(1,6440),(2,6441),(6,6442),(9,6444),(2,6446),(1,6447),(16,6448),(1,6450),(2,6451),(2,6452),(9,6454),(2,6456),(14,6458),(1,6461),(8,6463),(10,6465),(2,6470),(3,6471),(0,6472),(1,6473),(2,6474),(8,6475),(3,6476),(28,6478),(2,6480),(8,6481),(6,6482),(4,6485),(0,6486),(4,6487),(6,6488),(4,6490),(0,6493),(14,6494),(1,6495),(4,6497),(1,6499),(2,6500),(4,6501),(2,6503),(5,6504),(6,6505),(4,6506),(5,6507),(3,6510),(1,6511),(8,6512),(11,6513),(0,6517),(4,6518),(4,6519),(3,6520),(17,6521),(0,6524),(2,6525),(1,6526),(8,6527),(17,6531),(1,6534),(2,6535),(7,6536),(23,6537),(1,6541),(3,6542),(1,6544),(4,6545),(12,6546),(0,6551),(15,6552),(7,6554),(13,6555),(0,6558),(1,6559),(15,6560),(20,6563),(4,6565),(1,6567),(7,6568),(10,6569),(4,6572),(4,6573),(11,6574),(2,6577),(5,6578),(11,6580),(1,6583),(5,6584),(15,6586),(1,6591),(14,6592),(0,6595),(11,6596),(1,6599),(3,6600),(20,6601),(7,6608),(4,6611),(3,6613),(23,6615),(6,6616),(1,6618),(12,6619),(2,6620),(4,6621),(3,6623),(2,6624),(5,6625),(13,6626),(27,6630),(9,6639),(1,6641),(11,6643),(1,6644),(27,6645),(5,6650),(0,6652),(6,6653),(8,6654),(2,6656),(24,6658),(2,6663),(16,6664),(5,6667),(7,6669),(23,6672),(0,6676),(45,6676),(13,6684),(0,6685),(5,6687),(2,6690),(4,6691),(15,6694),(14,6697),(13,6701),(11,6704),(14,6708),(3,6712),(17,6714),(1,6717),(11,6718),(37,6724),(4,6730),(1,6732),(6,6733),(16,6736),(7,6737),(15,6740),(11,6744),(15,6748),(16,6755),(11,6761),(0,6764),(1,6765),(9,6767),(4,6769),(3,6770),(22,6772),(0,6775),(1,6776),(5,6778),(2,6778),(59,6780),(0,6794),(4,6795),(2,6796),(5,6797),(5,6798),(19,6801),(23,6807),(10,6814),(9,6816),(3,6819),(9,6819),(7,6822),(14,6825),(14,6829),(6,6834),(4,6835),(13,6837),(8,6841),(9,6844),(4,6848),(12,6849),(35,6854),(4,6860),(50,6861),(2,6866),(8,6868),(14,6871),(33,6874),(36,6879),(6,6887),(28,6890),(5,6898),(43,6903),(75,6917),(2,6929),(17,6930),(11,6934),(48,6938),(78,6950),(0,6969)]
private def wheel2054At0Qs : List (ℕ×ℕ) := [(39,6237),(23,6250),(22,6254),(41,6261),(18,6266),(10,6271),(30,6274),(21,6283),(11,6286),(9,6288),(18,6293),(15,6300),(2,6304),(1,6305),(29,6306),(8,6313)]
private def wheel2054At0Caps := absTableU 2 23106 wheel2054At0Qs
private theorem wheel2054At0 : p109.wheel.CapTable wheel2054At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23106 wheel2054At0Qs (by decide +kernel)
private def wheel2054At16Qs : List (ℕ×ℕ) := [(26,6317),(5,6318),(19,6319),(8,6323),(21,6327),(4,6332),(14,6333),(11,6337),(15,6340),(44,6344),(8,6355),(1,6357),(7,6358),(0,6362),(31,6363),(7,6372)]
private def wheel2054At16Caps := absTableU 2 23419 wheel2054At16Qs
private theorem wheel2054At16 : p109.wheel.CapTable wheel2054At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23419 wheel2054At16Qs (by decide +kernel)
private def wheel2054At32Qs : List (ℕ×ℕ) := [(11,6373),(2,6375),(10,6376),(17,6380),(2,6381),(1,6383),(2,6384),(7,6385),(4,6386),(12,6387),(37,6393),(2,6400),(2,6402),(0,6403),(8,6404),(8,6408)]
private def wheel2054At32Caps := absTableU 2 23656 wheel2054At32Qs
private theorem wheel2054At32 : p109.wheel.CapTable wheel2054At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23656 wheel2054At32Qs (by decide +kernel)
private def wheel2054At48Qs : List (ℕ×ℕ) := [(4,6410),(7,6411),(4,6413),(1,6415),(23,6416),(8,6418),(9,6421),(5,6423),(13,6425),(0,6427),(2,6428),(1,6429),(20,6431),(7,6435),(20,6439),(1,6440)]
private def wheel2054At48Caps := absTableU 2 23797 wheel2054At48Qs
private theorem wheel2054At48 : p109.wheel.CapTable wheel2054At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23797 wheel2054At48Qs (by decide +kernel)
private def wheel2054At64Qs : List (ℕ×ℕ) := [(2,6441),(6,6442),(9,6444),(2,6446),(1,6447),(16,6448),(1,6450),(2,6451),(2,6452),(9,6454),(2,6456),(14,6458),(1,6461),(8,6463),(10,6465),(2,6470)]
private def wheel2054At64Caps := absTableU 2 23938 wheel2054At64Qs
private theorem wheel2054At64 : p109.wheel.CapTable wheel2054At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23938 wheel2054At64Qs (by decide +kernel)
private def wheel2054At80Qs : List (ℕ×ℕ) := [(3,6471),(0,6472),(1,6473),(2,6474),(8,6475),(3,6476),(28,6478),(2,6480),(8,6481),(6,6482),(4,6485),(0,6486),(4,6487),(6,6488),(4,6490),(0,6493)]
private def wheel2054At80Caps := absTableU 2 24041 wheel2054At80Qs
private theorem wheel2054At80 : p109.wheel.CapTable wheel2054At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24041 wheel2054At80Qs (by decide +kernel)
private def wheel2054At96Qs : List (ℕ×ℕ) := [(14,6494),(1,6495),(4,6497),(1,6499),(2,6500),(4,6501),(2,6503),(5,6504),(6,6505),(4,6506),(5,6507),(3,6510),(1,6511),(8,6512),(11,6513),(0,6517)]
private def wheel2054At96Caps := absTableU 2 24136 wheel2054At96Qs
private theorem wheel2054At96 : p109.wheel.CapTable wheel2054At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24136 wheel2054At96Qs (by decide +kernel)
private def wheel2054At112Qs : List (ℕ×ℕ) := [(4,6518),(4,6519),(3,6520),(17,6521),(0,6524),(2,6525),(1,6526),(8,6527),(17,6531),(1,6534),(2,6535),(7,6536),(23,6537),(1,6541),(3,6542),(1,6544)]
private def wheel2054At112Caps := absTableU 2 24223 wheel2054At112Qs
private theorem wheel2054At112 : p109.wheel.CapTable wheel2054At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24223 wheel2054At112Qs (by decide +kernel)
private def wheel2054At128Qs : List (ℕ×ℕ) := [(4,6545),(12,6546),(0,6551),(15,6552),(7,6554),(13,6555),(0,6558),(1,6559),(15,6560),(20,6563),(4,6565),(1,6567),(7,6568),(10,6569),(4,6572),(4,6573)]
private def wheel2054At128Caps := absTableU 2 24333 wheel2054At128Qs
private theorem wheel2054At128 : p109.wheel.CapTable wheel2054At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24333 wheel2054At128Qs (by decide +kernel)
private def wheel2054At144Qs : List (ℕ×ℕ) := [(11,6574),(2,6577),(5,6578),(11,6580),(1,6583),(5,6584),(15,6586),(1,6591),(14,6592),(0,6595),(11,6596),(1,6599),(3,6600),(20,6601),(7,6608),(4,6611)]
private def wheel2054At144Caps := absTableU 2 24466 wheel2054At144Qs
private theorem wheel2054At144 : p109.wheel.CapTable wheel2054At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24466 wheel2054At144Qs (by decide +kernel)
private def wheel2054At160Qs : List (ℕ×ℕ) := [(3,6613),(23,6615),(6,6616),(1,6618),(12,6619),(2,6620),(4,6621),(3,6623),(2,6624),(5,6625),(13,6626),(27,6630),(9,6639),(1,6641),(11,6643),(1,6644)]
private def wheel2054At160Caps := absTableU 2 24593 wheel2054At160Qs
private theorem wheel2054At160 : p109.wheel.CapTable wheel2054At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24593 wheel2054At160Qs (by decide +kernel)
private def wheel2054At176Qs : List (ℕ×ℕ) := [(27,6645),(5,6650),(0,6652),(6,6653),(8,6654),(2,6656),(24,6658),(2,6663),(16,6664),(5,6667),(7,6669),(23,6672),(0,6676),(45,6676),(13,6684),(0,6685)]
private def wheel2054At176Caps := absTableU 2 24732 wheel2054At176Qs
private theorem wheel2054At176 : p109.wheel.CapTable wheel2054At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24732 wheel2054At176Qs (by decide +kernel)
private def wheel2054At192Qs : List (ℕ×ℕ) := [(5,6687),(2,6690),(4,6691),(15,6694),(14,6697),(13,6701),(11,6704),(14,6708),(3,6712),(17,6714),(1,6717),(11,6718),(37,6724),(4,6730),(1,6732),(6,6733)]
private def wheel2054At192Caps := absTableU 2 24931 wheel2054At192Qs
private theorem wheel2054At192 : p109.wheel.CapTable wheel2054At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24931 wheel2054At192Qs (by decide +kernel)
private def wheel2054At208Qs : List (ℕ×ℕ) := [(16,6736),(7,6737),(15,6740),(11,6744),(15,6748),(16,6755),(11,6761),(0,6764),(1,6765),(9,6767),(4,6769),(3,6770),(22,6772),(0,6775),(1,6776),(5,6778)]
private def wheel2054At208Caps := absTableU 2 25105 wheel2054At208Qs
private theorem wheel2054At208 : p109.wheel.CapTable wheel2054At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25105 wheel2054At208Qs (by decide +kernel)
private def wheel2054At224Qs : List (ℕ×ℕ) := [(2,6778),(59,6780),(0,6794),(4,6795),(2,6796),(5,6797),(5,6798),(19,6801),(23,6807),(10,6814),(9,6816),(3,6819),(9,6819),(7,6822),(14,6825),(14,6829)]
private def wheel2054At224Caps := absTableU 2 25257 wheel2054At224Qs
private theorem wheel2054At224 : p109.wheel.CapTable wheel2054At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25257 wheel2054At224Qs (by decide +kernel)
private def wheel2054At240Qs : List (ℕ×ℕ) := [(6,6834),(4,6835),(13,6837),(8,6841),(9,6844),(4,6848),(12,6849),(35,6854),(4,6860),(50,6861),(2,6866),(8,6868),(14,6871),(33,6874),(36,6879),(6,6887)]
private def wheel2054At240Caps := absTableU 2 25458 wheel2054At240Qs
private theorem wheel2054At240 : p109.wheel.CapTable wheel2054At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25458 wheel2054At240Qs (by decide +kernel)
private def wheel2054At256Qs : List (ℕ×ℕ) := [(28,6890),(5,6898),(43,6903),(75,6917),(2,6929),(17,6930),(11,6934),(48,6938),(78,6950),(0,6969)]
private def wheel2054At256Caps := absTableU 2 25718 wheel2054At256Qs
private theorem wheel2054At256 : p109.wheel.CapTable wheel2054At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25718 wheel2054At256Qs (by decide +kernel)
def C2054 : List (ℕ×ℕ) := [wheel2054At0Caps,wheel2054At16Caps,wheel2054At32Caps,wheel2054At48Caps,wheel2054At64Caps,wheel2054At80Caps,wheel2054At96Caps,wheel2054At112Caps,wheel2054At128Caps,wheel2054At144Caps,wheel2054At160Caps,wheel2054At176Caps,wheel2054At192Caps,wheel2054At208Caps,wheel2054At224Caps,wheel2054At240Caps,wheel2054At256Caps].flatten
private theorem caps2054 : p109.wheel.CapTable C2054 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2054At224 item hit
  · exact wheel2054At240 item hit
  · exact wheel2054At256 item hit
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1227238842396000000 230122000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p109.wheel.CapTable C2054 := caps2054
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(57,5830),(50,5846),(3,5860),(59,5862),(4,5874),(57,5877),(7,5890),(3,5892),(6,5894),(33,5895),(12,5905),(7,5907),(1,5910),(25,5911),(8,5915),(2,5920),(4,5922),(2,5925),(12,5926),(16,5929),(11,5933),(2,5935),(20,5936),(4,5938),(5,5939),(16,5941),(5,5942),(7,5943),(3,5945),(11,5948),(5,5951),(10,5954),(2,5957),(12,5958),(6,5960),(12,5962),(4,5967),(7,5969),(1,5970),(0,5971),(13,5972),(12,5974),(1,5979),(11,5980),(12,5983),(4,5984),(23,5985),(13,5988),(6,5990),(9,5991),(1,5994),(5,5995),(26,5997),(0,6004),(8,6005),(1,6007),(6,6009),(22,6012),(3,6015),(2,6018),(4,6020),(6,6022),(1,6024),(11,6025),(12,6026),(7,6030),(1,6031),(0,6032),(4,6033),(9,6034),(15,6036),(2,6039),(1,6040),(2,6041),(2,6042),(0,6043),(8,6044),(3,6047),(10,6049),(10,6050),(2,6052),(11,6053),(0,6054),(1,6055),(3,6056),(3,6058),(0,6059),(0,6060),(5,6061),(2,6064),(25,6065),(8,6069),(14,6070),(8,6073),(1,6074),(4,6075),(1,6077),(1,6078),(0,6079),(9,6080),(1,6082),(4,6083),(3,6085),(3,6087),(2,6089),(1,6090),(2,6091),(5,6093),(2,6095),(15,6096),(1,6098),(17,6099),(9,6100),(2,6101),(11,6103),(1,6105),(2,6106),(3,6107),(8,6108),(1,6110),(2,6111),(2,6112),(0,6113),(14,6114),(4,6116),(8,6117),(0,6120),(2,6121),(1,6123),(11,6124),(6,6125),(0,6128),(9,6129),(0,6131),(22,6132),(8,6134),(1,6137),(2,6138),(4,6139),(1,6140),(12,6141),(2,6145),(2,6146),(0,6148),(1,6149),(16,6150),(3,6151),(14,6152),(2,6155),(4,6156),(0,6160),(2,6161),(7,6163),(20,6164),(15,6168),(2,6171),(4,6172),(11,6174),(4,6179),(25,6180),(1,6184),(5,6185),(12,6186),(1,6189),(0,6190),(11,6191),(5,6196),(10,6197),(7,6198),(1,6199),(5,6200),(4,6201),(11,6203),(0,6207),(6,6209),(27,6210),(2,6214),(11,6215),(12,6218),(6,6223),(1,6224),(4,6225),(2,6226),(2,6227),(15,6228),(23,6231),(1,6236),(0,6237),(7,6238),(5,6242),(6,6244),(4,6246),(1,6247),(36,6248),(20,6256),(2,6261),(1,6262),(9,6263),(0,6263),(26,6264),(1,6267),(15,6268),(13,6271),(8,6275),(18,6279),(21,6283),(7,6286),(12,6287),(9,6293),(3,6296),(11,6297),(2,6301),(4,6302),(1,6303),(4,6304),(29,6306),(7,6313),(27,6316),(22,6318),(8,6322),(2,6326),(6,6327),(34,6329),(11,6337),(3,6340),(12,6343),(54,6345),(5,6358),(10,6361),(46,6366),(2,6376),(5,6377),(15,6379),(34,6381),(1,6391),(27,6392),(5,6398),(4,6399),(30,6400),(36,6412),(19,6418),(19,6423),(31,6427),(0,6438),(47,6438),(23,6447),(20,6452),(24,6459),(26,6466),(72,6476),(26,6492),(45,6499),(0,6513)]
private def wheel2056At0Qs : List (ℕ×ℕ) := [(57,5830),(50,5846),(3,5860),(59,5862),(4,5874),(57,5877),(7,5890),(3,5892),(6,5894),(33,5895),(12,5905),(7,5907),(1,5910),(25,5911),(8,5915),(2,5920)]
private def wheel2056At0Caps := absTableU 2 21503 wheel2056At0Qs
private theorem wheel2056At0 : p109.wheel.CapTable wheel2056At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21503 wheel2056At0Qs (by decide +kernel)
private def wheel2056At16Qs : List (ℕ×ℕ) := [(4,5922),(2,5925),(12,5926),(16,5929),(11,5933),(2,5935),(20,5936),(4,5938),(5,5939),(16,5941),(5,5942),(7,5943),(3,5945),(11,5948),(5,5951),(10,5954)]
private def wheel2056At16Caps := absTableU 2 21853 wheel2056At16Qs
private theorem wheel2056At16 : p109.wheel.CapTable wheel2056At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21853 wheel2056At16Qs (by decide +kernel)
private def wheel2056At32Qs : List (ℕ×ℕ) := [(2,5957),(12,5958),(6,5960),(12,5962),(4,5967),(7,5969),(1,5970),(0,5971),(13,5972),(12,5974),(1,5979),(11,5980),(12,5983),(4,5984),(23,5985),(13,5988)]
private def wheel2056At32Caps := absTableU 2 22002 wheel2056At32Qs
private theorem wheel2056At32 : p109.wheel.CapTable wheel2056At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22002 wheel2056At32Qs (by decide +kernel)
private def wheel2056At48Qs : List (ℕ×ℕ) := [(6,5990),(9,5991),(1,5994),(5,5995),(26,5997),(0,6004),(8,6005),(1,6007),(6,6009),(22,6012),(3,6015),(2,6018),(4,6020),(6,6022),(1,6024),(11,6025)]
private def wheel2056At48Caps := absTableU 2 22151 wheel2056At48Qs
private theorem wheel2056At48 : p109.wheel.CapTable wheel2056At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22151 wheel2056At48Qs (by decide +kernel)
private def wheel2056At64Qs : List (ℕ×ℕ) := [(12,6026),(7,6030),(1,6031),(0,6032),(4,6033),(9,6034),(15,6036),(2,6039),(1,6040),(2,6041),(2,6042),(0,6043),(8,6044),(3,6047),(10,6049),(10,6050)]
private def wheel2056At64Caps := absTableU 2 22278 wheel2056At64Qs
private theorem wheel2056At64 : p109.wheel.CapTable wheel2056At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22278 wheel2056At64Qs (by decide +kernel)
private def wheel2056At80Qs : List (ℕ×ℕ) := [(2,6052),(11,6053),(0,6054),(1,6055),(3,6056),(3,6058),(0,6059),(0,6060),(5,6061),(2,6064),(25,6065),(8,6069),(14,6070),(8,6073),(1,6074),(4,6075)]
private def wheel2056At80Caps := absTableU 2 22380 wheel2056At80Qs
private theorem wheel2056At80 : p109.wheel.CapTable wheel2056At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22380 wheel2056At80Qs (by decide +kernel)
private def wheel2056At96Qs : List (ℕ×ℕ) := [(1,6077),(1,6078),(0,6079),(9,6080),(1,6082),(4,6083),(3,6085),(3,6087),(2,6089),(1,6090),(2,6091),(5,6093),(2,6095),(15,6096),(1,6098),(17,6099)]
private def wheel2056At96Caps := absTableU 2 22483 wheel2056At96Qs
private theorem wheel2056At96 : p109.wheel.CapTable wheel2056At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22483 wheel2056At96Qs (by decide +kernel)
private def wheel2056At112Qs : List (ℕ×ℕ) := [(9,6100),(2,6101),(11,6103),(1,6105),(2,6106),(3,6107),(8,6108),(1,6110),(2,6111),(2,6112),(0,6113),(14,6114),(4,6116),(8,6117),(0,6120),(2,6121)]
private def wheel2056At112Caps := absTableU 2 22566 wheel2056At112Qs
private theorem wheel2056At112 : p109.wheel.CapTable wheel2056At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22566 wheel2056At112Qs (by decide +kernel)
private def wheel2056At128Qs : List (ℕ×ℕ) := [(1,6123),(11,6124),(6,6125),(0,6128),(9,6129),(0,6131),(22,6132),(8,6134),(1,6137),(2,6138),(4,6139),(1,6140),(12,6141),(2,6145),(2,6146),(0,6148)]
private def wheel2056At128Caps := absTableU 2 22651 wheel2056At128Qs
private theorem wheel2056At128 : p109.wheel.CapTable wheel2056At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22651 wheel2056At128Qs (by decide +kernel)
private def wheel2056At144Qs : List (ℕ×ℕ) := [(1,6149),(16,6150),(3,6151),(14,6152),(2,6155),(4,6156),(0,6160),(2,6161),(7,6163),(20,6164),(15,6168),(2,6171),(4,6172),(11,6174),(4,6179),(25,6180)]
private def wheel2056At144Caps := absTableU 2 22748 wheel2056At144Qs
private theorem wheel2056At144 : p109.wheel.CapTable wheel2056At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22748 wheel2056At144Qs (by decide +kernel)
private def wheel2056At160Qs : List (ℕ×ℕ) := [(1,6184),(5,6185),(12,6186),(1,6189),(0,6190),(11,6191),(5,6196),(10,6197),(7,6198),(1,6199),(5,6200),(4,6201),(11,6203),(0,6207),(6,6209),(27,6210)]
private def wheel2056At160Caps := absTableU 2 22894 wheel2056At160Qs
private theorem wheel2056At160 : p109.wheel.CapTable wheel2056At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22894 wheel2056At160Qs (by decide +kernel)
private def wheel2056At176Qs : List (ℕ×ℕ) := [(2,6214),(11,6215),(12,6218),(6,6223),(1,6224),(4,6225),(2,6226),(2,6227),(15,6228),(23,6231),(1,6236),(0,6237),(7,6238),(5,6242),(6,6244),(4,6246)]
private def wheel2056At176Caps := absTableU 2 23016 wheel2056At176Qs
private theorem wheel2056At176 : p109.wheel.CapTable wheel2056At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23016 wheel2056At176Qs (by decide +kernel)
private def wheel2056At192Qs : List (ℕ×ℕ) := [(1,6247),(36,6248),(20,6256),(2,6261),(1,6262),(9,6263),(0,6263),(26,6264),(1,6267),(15,6268),(13,6271),(8,6275),(18,6279),(21,6283),(7,6286),(12,6287)]
private def wheel2056At192Caps := absTableU 2 23133 wheel2056At192Qs
private theorem wheel2056At192 : p109.wheel.CapTable wheel2056At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23133 wheel2056At192Qs (by decide +kernel)
private def wheel2056At208Qs : List (ℕ×ℕ) := [(9,6293),(3,6296),(11,6297),(2,6301),(4,6302),(1,6303),(4,6304),(29,6306),(7,6313),(27,6316),(22,6318),(8,6322),(2,6326),(6,6327),(34,6329),(11,6337)]
private def wheel2056At208Caps := absTableU 2 23339 wheel2056At208Qs
private theorem wheel2056At208 : p109.wheel.CapTable wheel2056At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23339 wheel2056At208Qs (by decide +kernel)
private def wheel2056At224Qs : List (ℕ×ℕ) := [(3,6340),(12,6343),(54,6345),(5,6358),(10,6361),(46,6366),(2,6376),(5,6377),(15,6379),(34,6381),(1,6391),(27,6392),(5,6398),(4,6399),(30,6400),(36,6412)]
private def wheel2056At224Caps := absTableU 2 23535 wheel2056At224Qs
private theorem wheel2056At224 : p109.wheel.CapTable wheel2056At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23535 wheel2056At224Qs (by decide +kernel)
private def wheel2056At240Qs : List (ℕ×ℕ) := [(19,6418),(19,6423),(31,6427),(0,6438),(47,6438),(23,6447),(20,6452),(24,6459),(26,6466),(72,6476),(26,6492),(45,6499),(0,6513)]
private def wheel2056At240Caps := absTableU 2 23840 wheel2056At240Qs
private theorem wheel2056At240 : p109.wheel.CapTable wheel2056At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23840 wheel2056At240Qs (by decide +kernel)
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
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1223676256199000000 229606000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p109.wheel.CapTable C2056 := caps2056
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(41,5454),(0,5468),(17,5469),(16,5477),(29,5480),(15,5483),(26,5490),(1,5495),(11,5496),(24,5498),(8,5502),(7,5506),(0,5508),(7,5509),(20,5513),(5,5519),(12,5520),(4,5521),(12,5522),(13,5528),(6,5530),(17,5532),(8,5535),(14,5538),(2,5542),(1,5543),(5,5544),(29,5546),(2,5551),(1,5553),(6,5555),(0,5556),(19,5557),(4,5562),(1,5564),(2,5565),(21,5566),(3,5570),(10,5571),(6,5572),(20,5573),(3,5577),(4,5579),(0,5581),(13,5582),(7,5584),(1,5587),(1,5588),(1,5589),(0,5590),(2,5591),(6,5593),(7,5594),(6,5595),(5,5596),(8,5599),(5,5600),(1,5602),(0,5603),(1,5604),(8,5605),(0,5607),(1,5608),(0,5609),(16,5611),(3,5613),(4,5615),(17,5616),(6,5618),(7,5620),(8,5622),(5,5623),(1,5625),(4,5626),(1,5629),(14,5630),(2,5632),(0,5633),(8,5634),(2,5637),(2,5638),(14,5639),(4,5640),(0,5641),(1,5642),(3,5643),(1,5645),(5,5646),(14,5647),(2,5649),(22,5650),(1,5654),(3,5655),(7,5656),(2,5657),(1,5658),(9,5659),(7,5661),(3,5664),(1,5666),(9,5667),(5,5669),(3,5671),(6,5672),(9,5673),(2,5674),(5,5675),(8,5676),(1,5678),(5,5679),(4,5682),(10,5683),(1,5685),(20,5686),(9,5687),(7,5690),(3,5691),(1,5693),(3,5694),(7,5695),(4,5699),(1,5700),(0,5701),(3,5702),(1,5704),(9,5705),(3,5708),(1,5709),(4,5710),(6,5712),(0,5713),(3,5714),(4,5715),(2,5716),(2,5717),(19,5720),(6,5721),(1,5722),(3,5723),(4,5724),(0,5725),(4,5726),(7,5728),(3,5729),(3,5730),(1,5732),(30,5733),(0,5736),(0,5737),(9,5738),(1,5739),(4,5741),(1,5743),(4,5744),(0,5746),(5,5747),(1,5749),(7,5750),(3,5751),(11,5753),(8,5755),(3,5756),(1,5758),(6,5760),(2,5762),(16,5763),(2,5764),(11,5766),(0,5769),(7,5770),(2,5771),(9,5772),(10,5774),(3,5776),(4,5778),(5,5779),(2,5780),(23,5781),(0,5783),(1,5784),(2,5785),(4,5786),(13,5788),(2,5791),(9,5792),(0,5793),(5,5794),(0,5797),(10,5798),(0,5801),(4,5802),(19,5803),(11,5808),(12,5811),(2,5813),(9,5814),(6,5815),(1,5817),(7,5818),(3,5820),(1,5821),(0,5822),(8,5823),(23,5824),(8,5830),(4,5832),(5,5833),(4,5836),(4,5837),(2,5839),(6,5840),(31,5841),(5,5847),(2,5850),(1,5851),(9,5852),(1,5855),(14,5856),(2,5860),(3,5862),(1,5863),(18,5864),(21,5868),(4,5871),(9,5871),(0,5875),(5,5876),(15,5878),(4,5881),(3,5884),(1,5886),(8,5887),(5,5891),(1,5893),(36,5894),(23,5898),(3,5903),(3,5904),(7,5905),(1,5907),(8,5909),(12,5912),(9,5914),(2,5918),(16,5919),(5,5922),(14,5922),(7,5931),(11,5934),(24,5937),(53,5941),(5,5949),(4,5950),(0,5951),(15,5952),(9,5957),(11,5962),(22,5965),(4,5970),(24,5973),(9,5980),(23,5981),(2,5989),(3,5990),(22,5991),(40,5994),(2,6000),(9,6002),(6,6005),(2,6008),(35,6009),(10,6019),(23,6022),(42,6029),(6,6039),(6,6041),(38,6042),(13,6054),(63,6058),(3,6074),(66,6076),(0,6094)]
def C2058 := absTableU 2 19995 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1220928448759000000 229092000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19995 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux215LightWAt1916t2302Part8
end
section
namespace ClosedCusp.Aux215LightWAt1916t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow28At7Over125Curve13Over10Window215To216Span6Stop780 Aux215WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(43,5096),(13,5104),(44,5109),(5,5116),(7,5119),(37,5122),(1,5133),(3,5134),(34,5137),(5,5144),(8,5145),(9,5147),(4,5151),(17,5154),(2,5157),(0,5158),(19,5159),(14,5162),(6,5164),(10,5166),(8,5168),(4,5171),(6,5173),(5,5175),(26,5178),(2,5184),(0,5185),(10,5186),(14,5188),(5,5192),(0,5194),(7,5195),(12,5198),(1,5199),(17,5200),(1,5203),(1,5205),(6,5206),(7,5208),(10,5210),(5,5212),(0,5214),(2,5215),(16,5216),(1,5219),(6,5220),(5,5222),(1,5224),(2,5225),(12,5226),(6,5227),(5,5230),(5,5231),(14,5232),(8,5234),(10,5236),(3,5238),(2,5239),(4,5240),(0,5242),(14,5243),(2,5247),(3,5248),(4,5249),(20,5251),(5,5253),(0,5255),(9,5256),(6,5257),(4,5259),(3,5262),(3,5263),(10,5264),(10,5268),(7,5269),(3,5271),(10,5272),(3,5273),(8,5274),(4,5276),(4,5277),(8,5278),(4,5280),(2,5282),(2,5283),(5,5285),(2,5286),(0,5287),(3,5289),(2,5290),(16,5291),(1,5296),(0,5297),(7,5298),(9,5299),(1,5300),(8,5301),(3,5303),(4,5305),(1,5306),(2,5307),(4,5308),(1,5309),(2,5310),(14,5311),(3,5312),(1,5314),(0,5315),(1,5316),(11,5317),(3,5318),(2,5319),(1,5321),(5,5322),(2,5323),(18,5324),(3,5326),(3,5329),(2,5331),(0,5332),(14,5333),(8,5336),(2,5338),(1,5339),(0,5340),(1,5341),(8,5342),(3,5343),(15,5345),(3,5347),(6,5350),(13,5351),(0,5356),(11,5357),(8,5362),(3,5363),(7,5364),(1,5365),(0,5366),(11,5367),(1,5368),(5,5369),(0,5370),(12,5371),(1,5372),(1,5373),(5,5374),(1,5376),(1,5377),(1,5378),(12,5379),(2,5380),(2,5381),(11,5383),(1,5384),(3,5385),(4,5387),(9,5389),(2,5391),(1,5393),(1,5394),(7,5395),(10,5398),(2,5399),(0,5400),(1,5401),(3,5402),(13,5404),(3,5409),(4,5410),(14,5411),(1,5412),(2,5413),(10,5414),(1,5417),(12,5418),(1,5421),(4,5423),(6,5424),(0,5426),(5,5427),(17,5428),(2,5429),(11,5431),(4,5432),(0,5433),(3,5434),(2,5435),(3,5436),(18,5438),(22,5440),(13,5443),(3,5448),(7,5449),(8,5450),(0,5453),(1,5454),(1,5455),(3,5456),(16,5459),(2,5461),(7,5464),(2,5465),(2,5466),(0,5468),(11,5469),(4,5474),(6,5475),(10,5480),(18,5480),(7,5481),(6,5482),(4,5485),(2,5487),(2,5488),(0,5489),(3,5490),(18,5491),(14,5493),(2,5497),(5,5498),(16,5499),(6,5501),(12,5504),(2,5509),(1,5510),(16,5511),(2,5516),(1,5517),(12,5518),(21,5521),(23,5526),(0,5531),(13,5532),(2,5533),(0,5534),(1,5535),(11,5536),(20,5539),(1,5546),(19,5547),(12,5551),(7,5555),(6,5557),(17,5560),(4,5564),(4,5566),(4,5569),(15,5570),(23,5571),(16,5575),(1,5578),(1,5579),(27,5580),(3,5588),(1,5590),(26,5592),(2,5598),(19,5599),(11,5605),(26,5609),(24,5616),(7,5620),(21,5622),(5,5629),(21,5631),(27,5636),(11,5641),(2,5647),(42,5647),(15,5655),(51,5659),(10,5673),(61,5675),(0,5687)]
def C2060 := absTableU 2 18578 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1216654642084000000 228580000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18578 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(42,4768),(19,4781),(36,4785),(5,4793),(28,4795),(15,4802),(5,4806),(9,4810),(27,4813),(11,4819),(13,4822),(25,4826),(5,4830),(1,4832),(20,4833),(18,4838),(1,4842),(2,4843),(5,4845),(0,4848),(8,4850),(10,4852),(6,4857),(11,4859),(4,4862),(3,4864),(6,4865),(5,4866),(0,4869),(2,4870),(14,4871),(2,4873),(17,4875),(2,4878),(3,4879),(2,4881),(4,4882),(0,4883),(5,4884),(5,4885),(2,4886),(1,4887),(3,4888),(5,4889),(16,4891),(3,4895),(4,4896),(0,4897),(1,4898),(3,4899),(13,4900),(6,4901),(5,4903),(22,4904),(2,4907),(7,4909),(19,4913),(5,4917),(2,4921),(1,4922),(12,4923),(5,4924),(1,4925),(7,4926),(4,4930),(4,4931),(2,4933),(14,4934),(2,4935),(12,4936),(2,4938),(0,4939),(1,4940),(5,4941),(1,4942),(15,4943),(1,4946),(2,4947),(2,4948),(0,4949),(8,4950),(19,4952),(0,4954),(16,4955),(0,4956),(4,4957),(4,4958),(6,4959),(0,4961),(1,4962),(5,4963),(12,4965),(20,4969),(1,4971),(0,4972),(1,4973),(3,4974),(4,4975),(11,4977),(7,4980),(9,4982),(0,4983),(13,4984),(5,4986),(8,4988),(7,4992),(16,4993),(7,4996),(8,5001),(14,5003),(5,5004),(11,5005),(2,5007),(2,5009),(4,5011),(4,5013),(43,5014),(2,5025),(6,5026),(14,5028),(2,5030),(13,5031),(1,5035),(16,5036),(1,5040),(4,5043),(1,5045),(2,5046),(2,5047),(10,5051),(3,5052),(11,5054),(1,5057),(14,5058),(5,5060),(13,5062),(2,5063),(3,5064),(18,5065),(2,5070),(4,5072),(0,5073),(7,5074),(5,5077),(3,5078),(1,5080),(11,5082),(22,5085),(24,5086),(15,5093),(1,5097),(4,5098),(8,5099),(0,5101),(5,5101),(2,5102),(9,5103),(11,5104),(5,5108),(4,5110),(7,5112),(3,5114),(25,5115),(2,5117),(8,5118),(7,5122),(7,5125),(0,5126),(0,5127),(18,5128),(0,5132),(2,5133),(2,5135),(28,5137),(0,5142),(11,5143),(8,5146),(13,5148),(17,5154),(1,5157),(0,5158),(4,5158),(49,5160),(8,5169),(16,5172),(3,5178),(7,5180),(17,5182),(12,5185),(13,5189),(0,5192),(26,5193),(1,5199),(15,5200),(12,5202),(2,5208),(23,5209),(31,5216),(1,5223),(17,5224),(4,5227),(34,5230),(7,5235),(13,5237),(1,5241),(1,5241),(52,5242),(12,5255),(43,5257),(5,5270),(3,5271),(46,5272),(33,5282),(23,5293),(56,5300),(0,5314)]
def C2062 := absTableU 2 17310 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1214036490764000000 228068000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17310 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2064
def qs2064 : List (ℕ×ℕ) := [(43,4456),(11,4468),(18,4472),(25,4479),(11,4483),(7,4486),(9,4490),(24,4491),(5,4499),(1,4502),(48,4504),(1,4512),(2,4513),(4,4514),(3,4515),(54,4517),(1,4526),(4,4527),(4,4528),(1,4530),(6,4531),(16,4535),(20,4539),(4,4543),(2,4544),(7,4545),(22,4548),(5,4551),(9,4553),(7,4556),(4,4559),(7,4561),(10,4563),(6,4567),(31,4568),(0,4575),(2,4576),(2,4578),(5,4579),(5,4580),(2,4582),(7,4583),(6,4587),(7,4588),(16,4590),(3,4594),(2,4595),(14,4597),(2,4598),(2,4599),(3,4601),(19,4602),(0,4605),(2,4606),(4,4607),(2,4609),(5,4610),(0,4611),(3,4612),(6,4614),(2,4616),(4,4618),(6,4620),(11,4621),(0,4622),(7,4623),(18,4625),(2,4628),(2,4630),(1,4631),(7,4632),(3,4633),(2,4634),(12,4636),(1,4638),(0,4639),(5,4640),(1,4641),(5,4642),(2,4643),(2,4644),(0,4645),(5,4646),(10,4649),(0,4650),(5,4651),(7,4653),(0,4655),(8,4656),(2,4658),(1,4659),(0,4661),(13,4662),(2,4664),(17,4665),(4,4666),(7,4669),(8,4670),(8,4671),(3,4672),(6,4674),(0,4675),(1,4676),(6,4677),(8,4680),(1,4682),(5,4683),(3,4686),(6,4687),(6,4688),(0,4690),(1,4691),(2,4692),(4,4693),(4,4694),(2,4697),(18,4698),(3,4700),(10,4702),(9,4704),(8,4705),(8,4706),(1,4708),(9,4709),(6,4711),(7,4712),(2,4713),(11,4714),(0,4716),(7,4717),(2,4718),(0,4719),(10,4720),(10,4722),(1,4726),(8,4728),(3,4729),(19,4731),(16,4734),(0,4741),(8,4742),(19,4744),(5,4745),(17,4748),(2,4754),(2,4755),(3,4758),(7,4760),(2,4761),(2,4762),(9,4763),(6,4765),(6,4766),(2,4767),(17,4768),(14,4771),(5,4777),(0,4778),(0,4779),(1,4780),(17,4781),(7,4784),(2,4787),(19,4789),(9,4790),(18,4794),(1,4797),(0,4798),(10,4799),(5,4802),(1,4804),(0,4805),(6,4805),(3,4806),(22,4808),(16,4815),(7,4819),(7,4821),(13,4823),(4,4827),(10,4828),(5,4829),(2,4830),(2,4831),(2,4832),(31,4834),(9,4840),(1,4845),(2,4845),(15,4847),(25,4853),(0,4861),(1,4862),(1,4863),(11,4864),(24,4866),(2,4873),(12,4875),(4,4878),(2,4878),(11,4879),(15,4883),(5,4887),(9,4889),(12,4892),(3,4895),(32,4896),(1,4903),(37,4904),(11,4913),(2,4916),(4,4917),(2,4917),(36,4919),(7,4930),(52,4933),(12,4944),(39,4946),(52,4956),(0,4968)]
def C2064 := absTableU 2 16099 qs2064
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1209876052667000000 227559000000 745057546000000
theorem paid2064 : PrimeHeightJob row job step2064 := by
  have caps : p97.wheel.CapTable C2064 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16099 qs2064 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2066
def qs2066 : List (ℕ×ℕ) := [(47,4165),(0,4175),(35,4176),(7,4187),(33,4188),(2,4196),(7,4197),(27,4201),(1,4208),(3,4210),(16,4213),(6,4216),(1,4218),(1,4219),(11,4220),(3,4221),(6,4223),(6,4225),(6,4226),(10,4228),(1,4230),(5,4231),(4,4233),(18,4235),(4,4237),(18,4239),(7,4242),(0,4244),(1,4245),(2,4246),(6,4248),(4,4249),(2,4251),(1,4252),(12,4253),(17,4255),(0,4258),(13,4259),(11,4261),(5,4264),(2,4265),(2,4267),(20,4268),(6,4271),(7,4273),(6,4274),(10,4276),(3,4277),(2,4279),(14,4280),(1,4284),(0,4285),(10,4286),(11,4288),(2,4292),(2,4293),(2,4295),(0,4296),(4,4297),(0,4298),(22,4299),(3,4304),(7,4305),(2,4307),(3,4308),(5,4309),(7,4310),(11,4312),(3,4313),(2,4315),(14,4316),(1,4319),(0,4320),(2,4321),(4,4322),(6,4323),(2,4326),(1,4327),(5,4328),(7,4329),(4,4331),(1,4332),(2,4334),(0,4335),(3,4337),(12,4338),(12,4340),(1,4342),(20,4343),(0,4346),(10,4347),(2,4349),(8,4350),(0,4352),(2,4353),(2,4354),(11,4355),(8,4358),(3,4359),(2,4361),(6,4362),(0,4365),(9,4366),(7,4367),(3,4370),(3,4372),(3,4374),(14,4376),(2,4377),(1,4378),(11,4379),(0,4381),(7,4382),(6,4384),(1,4385),(1,4386),(3,4387),(9,4388),(4,4391),(3,4392),(14,4393),(4,4398),(1,4399),(4,4400),(11,4402),(1,4403),(3,4404),(3,4405),(2,4406),(6,4407),(0,4409),(8,4410),(12,4411),(1,4415),(5,4416),(14,4418),(6,4422),(3,4423),(3,4425),(1,4426),(2,4427),(5,4428),(10,4429),(1,4430),(12,4431),(1,4432),(5,4433),(2,4434),(20,4435),(7,4438),(1,4443),(2,4444),(7,4445),(23,4448),(7,4451),(5,4452),(2,4454),(6,4455),(8,4456),(1,4457),(20,4458),(4,4463),(4,4465),(13,4467),(1,4472),(5,4473),(1,4475),(8,4476),(8,4479),(24,4483),(3,4485),(2,4486),(4,4488),(9,4490),(4,4491),(1,4493),(10,4494),(4,4496),(24,4497),(35,4508),(7,4513),(1,4515),(1,4516),(6,4517),(1,4518),(32,4519),(5,4523),(0,4525),(26,4525),(19,4535),(0,4540),(11,4540),(4,4542),(29,4543),(23,4551),(8,4555),(14,4559),(15,4564),(13,4568),(8,4570),(8,4572),(29,4575),(14,4587),(3,4590),(34,4591),(5,4598),(7,4601),(36,4603),(10,4613),(48,4617),(49,4628),(0,4642)]
def C2066 := absTableU 2 14955 qs2066
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1205832957383000000 227051000000 744502848000000
theorem paid2066 : PrimeHeightJob row job step2066 := by
  have caps : p97.wheel.CapTable C2066 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14955 qs2066 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2068
def qs2068 : List (ℕ×ℕ) := [(28,3894),(14,3904),(24,3909),(5,3914),(17,3916),(24,3921),(2,3925),(6,3926),(19,3929),(10,3935),(4,3939),(21,3941),(1,3944),(2,3945),(11,3946),(4,3950),(2,3951),(3,3953),(5,3955),(17,3956),(5,3958),(12,3960),(14,3963),(1,3965),(2,3966),(16,3967),(10,3972),(7,3975),(3,3976),(1,3977),(3,3978),(17,3980),(13,3984),(0,3986),(1,3987),(9,3988),(7,3991),(2,3994),(8,3995),(12,3997),(5,3999),(7,4001),(6,4003),(7,4005),(2,4007),(9,4009),(1,4011),(2,4012),(8,4014),(2,4017),(0,4018),(5,4019),(9,4020),(2,4023),(1,4024),(2,4025),(0,4026),(12,4027),(8,4028),(3,4030),(2,4031),(1,4032),(2,4033),(11,4034),(2,4036),(1,4038),(5,4039),(3,4040),(5,4041),(6,4042),(4,4043),(4,4044),(6,4045),(0,4046),(14,4047),(2,4049),(8,4050),(1,4053),(3,4054),(5,4055),(1,4056),(0,4057),(4,4058),(3,4059),(5,4062),(2,4063),(10,4064),(3,4065),(6,4066),(9,4067),(4,4068),(6,4071),(0,4072),(10,4073),(8,4074),(1,4075),(12,4076),(5,4079),(2,4080),(2,4081),(0,4082),(1,4083),(9,4084),(5,4087),(0,4089),(31,4090),(2,4094),(4,4095),(2,4097),(8,4098),(0,4102),(8,4103),(4,4105),(0,4106),(1,4108),(2,4109),(6,4111),(11,4113),(4,4114),(0,4116),(1,4117),(38,4118),(0,4126),(5,4127),(1,4128),(1,4129),(3,4130),(10,4132),(18,4134),(2,4140),(6,4141),(4,4143),(0,4144),(2,4146),(13,4147),(0,4150),(1,4151),(6,4152),(14,4153),(2,4156),(2,4157),(1,4159),(26,4160),(5,4165),(0,4167),(10,4168),(5,4169),(2,4170),(0,4171),(14,4172),(1,4173),(5,4174),(11,4177),(4,4178),(7,4181),(1,4184),(2,4185),(12,4186),(10,4189),(2,4191),(8,4193),(7,4194),(4,4195),(7,4197),(4,4201),(4,4202),(17,4205),(0,4208),(1,4209),(3,4211),(8,4214),(3,4215),(8,4215),(2,4217),(17,4219),(3,4223),(5,4224),(3,4226),(6,4226),(14,4228),(3,4232),(1,4233),(2,4234),(8,4235),(21,4237),(20,4241),(1,4245),(0,4246),(1,4247),(14,4248),(4,4252),(12,4254),(7,4256),(44,4257),(1,4268),(19,4269),(6,4271),(14,4273),(20,4276),(23,4283),(17,4288),(16,4294),(9,4300),(19,4302),(24,4307),(40,4313),(3,4323),(5,4325),(39,4327),(0,4339)]
def C2068 := absTableU 2 13927 qs2068
def step2068 := priorityStep (130610006666666666666666839/149760000000000000000000000) (5809209333333333333333341/6656000000000000000000000) 1202207201045000000 226544000000 743948976000000
theorem paid2068 : PrimeHeightJob row job step2068 := by
  have caps : p97.wheel.CapTable C2068 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13927 qs2068 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2068 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2070
def qs2070 : List (ℕ×ℕ) := [(34,3643),(12,3653),(35,3655),(6,3662),(25,3664),(6,3669),(16,3671),(9,3677),(4,3680),(24,3681),(1,3687),(2,3688),(3,3690),(10,3693),(8,3695),(6,3697),(11,3700),(2,3702),(11,3703),(1,3707),(11,3708),(1,3709),(12,3710),(4,3713),(9,3714),(6,3717),(2,3719),(1,3720),(6,3721),(16,3724),(2,3728),(0,3729),(2,3730),(1,3731),(0,3732),(15,3733),(10,3735),(1,3738),(12,3739),(1,3741),(2,3742),(6,3743),(1,3746),(0,3747),(8,3748),(5,3749),(17,3750),(1,3753),(2,3754),(5,3755),(2,3756),(6,3757),(2,3759),(11,3761),(2,3762),(2,3763),(6,3764),(1,3765),(1,3766),(2,3767),(10,3768),(3,3771),(2,3772),(16,3774),(4,3776),(1,3777),(2,3778),(6,3779),(0,3783),(7,3784),(2,3785),(1,3786),(5,3787),(12,3789),(1,3793),(5,3794),(8,3796),(3,3798),(1,3799),(4,3800),(2,3801),(9,3802),(1,3803),(1,3804),(2,3805),(4,3806),(12,3808),(6,3810),(0,3811),(0,3812),(5,3813),(10,3815),(3,3817),(8,3820),(5,3822),(6,3823),(6,3824),(2,3826),(4,3827),(10,3828),(1,3830),(9,3831),(4,3832),(3,3833),(0,3834),(0,3835),(8,3836),(8,3837),(3,3839),(10,3842),(4,3844),(17,3846),(1,3849),(1,3850),(12,3851),(7,3855),(6,3857),(16,3859),(2,3861),(0,3862),(4,3863),(6,3865),(14,3866),(1,3869),(19,3870),(4,3875),(23,3876),(1,3878),(6,3880),(4,3882),(2,3884),(3,3885),(7,3886),(1,3887),(2,3888),(16,3889),(34,3893),(2,3901),(1,3903),(2,3904),(7,3905),(1,3906),(0,3907),(1,3908),(14,3909),(8,3911),(2,3913),(18,3915),(18,3920),(3,3923),(9,3924),(4,3927),(6,3929),(0,3931),(7,3932),(1,3933),(2,3934),(14,3936),(25,3941),(6,3946),(5,3948),(9,3950),(7,3954),(9,3956),(5,3957),(19,3957),(0,3962),(12,3963),(23,3965),(16,3972),(7,3976),(15,3978),(6,3982),(10,3985),(19,3986),(15,3993),(4,3998),(6,3999),(28,3999),(4,4007),(15,4010),(25,4015),(4,4023),(25,4025),(9,4030),(41,4034),(37,4043),(3,4051),(0,4052)]
def C2070 := absTableU 2 12945 qs2070
def step2070 := priorityStep (5809209333333333333333341/6656000000000000000000000) (65402206666666666666666753/74880000000000000000000000) 1199122388823000000 226039000000 743395927000000
theorem paid2070 : PrimeHeightJob row job step2070 := by
  have caps : p97.wheel.CapTable C2070 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12945 qs2070 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2070 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2072
def qs2072 : List (ℕ×ℕ) := [(38,3406),(27,3415),(20,3416),(2,3424),(20,3426),(12,3432),(9,3435),(5,3439),(21,3441),(35,3445),(4,3450),(0,3451),(14,3452),(13,3455),(24,3459),(0,3467),(7,3468),(8,3470),(5,3472),(6,3474),(3,3476),(3,3477),(8,3479),(4,3482),(2,3484),(6,3485),(7,3488),(1,3491),(2,3492),(3,3494),(3,3496),(1,3497),(12,3498),(8,3499),(10,3501),(1,3503),(1,3504),(8,3505),(7,3508),(3,3510),(1,3512),(14,3513),(4,3514),(1,3517),(1,3518),(10,3519),(1,3521),(10,3522),(1,3525),(2,3526),(7,3527),(1,3529),(8,3530),(1,3532),(1,3533),(1,3534),(5,3535),(8,3536),(1,3538),(7,3539),(1,3541),(2,3542),(5,3543),(14,3544),(5,3545),(1,3547),(2,3548),(7,3549),(1,3550),(4,3551),(1,3552),(4,3553),(0,3554),(4,3555),(1,3557),(4,3558),(7,3559),(2,3562),(6,3563),(5,3565),(1,3567),(5,3568),(26,3570),(0,3573),(4,3574),(1,3575),(6,3577),(2,3579),(1,3580),(1,3581),(14,3582),(5,3583),(5,3584),(4,3585),(3,3587),(4,3588),(15,3589),(3,3593),(6,3595),(11,3596),(0,3597),(1,3598),(7,3599),(2,3601),(3,3602),(2,3604),(15,3605),(1,3609),(0,3610),(11,3611),(1,3613),(3,3614),(10,3615),(1,3617),(9,3618),(3,3620),(1,3622),(3,3623),(11,3624),(9,3626),(2,3628),(9,3629),(7,3631),(2,3633),(4,3634),(1,3635),(11,3636),(6,3637),(2,3639),(5,3641),(11,3644),(1,3646),(8,3647),(0,3649),(2,3650),(4,3651),(14,3653),(11,3655),(9,3657),(13,3661),(6,3662),(8,3664),(1,3665),(4,3666),(9,3669),(8,3669),(5,3672),(2,3674),(2,3675),(2,3676),(3,3677),(1,3678),(25,3678),(1,3684),(5,3685),(0,3687),(0,3688),(2,3688),(33,3690),(4,3701),(3,3701),(2,3702),(4,3703),(19,3704),(0,3709),(1,3709),(17,3710),(6,3714),(9,3716),(14,3719),(16,3726),(5,3729),(0,3732),(36,3733),(4,3741),(14,3741),(18,3748),(13,3752),(1,3753),(21,3754),(37,3761),(38,3770),(37,3779),(0,3792)]
def C2072 := absTableU 2 12033 qs2072
def step2072 := priorityStep (65402206666666666666666753/74880000000000000000000000) (261803233333333333333333679/299520000000000000000000000) 1195236195832000000 225536000000 742843700000000
theorem paid2072 : PrimeHeightJob row job step2072 := by
  have caps : p97.wheel.CapTable C2072 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12033 qs2072 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2072 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2074
def qs2074 : List (ℕ×ℕ) := [(22,3184),(13,3192),(9,3195),(16,3200),(2,3205),(0,3206),(6,3207),(27,3208),(1,3212),(16,3213),(15,3216),(3,3222),(2,3224),(0,3225),(18,3226),(1,3230),(1,3231),(2,3232),(7,3233),(6,3234),(0,3236),(2,3237),(1,3239),(3,3240),(14,3241),(1,3243),(0,3244),(2,3245),(8,3246),(1,3248),(18,3249),(1,3251),(2,3252),(1,3253),(4,3254),(2,3255),(1,3257),(5,3258),(2,3259),(3,3260),(7,3261),(2,3262),(2,3263),(1,3265),(28,3266),(15,3268),(5,3269),(6,3271),(0,3272),(1,3273),(0,3274),(3,3275),(15,3277),(0,3282),(2,3283),(1,3284),(4,3285),(2,3287),(7,3288),(3,3290),(3,3292),(17,3293),(0,3294),(4,3295),(1,3296),(4,3297),(1,3299),(3,3300),(13,3302),(3,3303),(11,3305),(1,3306),(2,3307),(2,3308),(14,3309),(2,3313),(4,3314),(1,3315),(8,3316),(3,3318),(2,3319),(3,3321),(0,3322),(1,3323),(7,3324),(10,3325),(4,3328),(1,3329),(2,3330),(4,3331),(3,3333),(2,3334),(1,3335),(4,3336),(9,3339),(4,3341),(5,3343),(2,3345),(3,3346),(1,3347),(8,3348),(0,3350),(4,3351),(15,3352),(1,3355),(15,3356),(4,3357),(0,3358),(1,3359),(6,3360),(4,3362),(0,3363),(4,3365),(5,3366),(1,3367),(18,3368),(11,3370),(3,3372),(4,3373),(2,3375),(6,3377),(2,3378),(1,3379),(6,3380),(2,3382),(1,3384),(0,3385),(1,3386),(17,3387),(3,3389),(5,3390),(7,3392),(2,3394),(5,3395),(11,3397),(3,3399),(5,3401),(5,3403),(1,3405),(0,3406),(10,3407),(0,3408),(1,3409),(8,3410),(3,3411),(4,3412),(2,3413),(33,3414),(2,3417),(2,3419),(4,3420),(3,3422),(5,3423),(5,3426),(1,3427),(5,3428),(1,3430),(6,3430),(23,3433),(0,3440),(1,3441),(9,3441),(19,3443),(0,3446),(1,3447),(20,3448),(0,3448),(7,3449),(0,3451),(2,3452),(16,3453),(6,3456),(10,3458),(11,3461),(22,3464),(7,3473),(11,3475),(1,3479),(11,3480),(0,3484),(1,3485),(17,3485),(14,3493),(18,3499),(16,3501),(3,3506),(2,3507),(27,3508),(30,3514),(3,3524),(10,3526),(2,3528),(21,3530),(35,3537),(0,3545)]
def C2074 := absTableU 2 11198 qs2074
def step2074 := priorityStep (261803233333333333333333679/299520000000000000000000000) (43666273333333333333333391/49920000000000000000000000) 1190876646292000000 225034000000 742292293000000
theorem paid2074 : PrimeHeightJob row job step2074 := by
  have caps : p97.wheel.CapTable C2074 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11198 qs2074 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux215WheelTails.admiss Aux215WheelTails.degree 216 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2074 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux215LightWAt1916t2302Part9
end
end

-- SmoothPrices.MiddleAux.R215.Physical360
section
namespace ClosedCusp.Aux215Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215Receipt1700.paid pe
  · exact Aux215Receipt1704.paid pe
  · exact Aux215Receipt1708.paid pe
  · exact Aux215Receipt1712.paid pe
  · exact Aux215Receipt1716.paid pe
  · exact Aux215Receipt1720.paid pe
  · exact Aux215Receipt1724.paid pe
  · exact Aux215Receipt1728.paid pe
  · exact Aux215Receipt1732.paid pe
  · exact Aux215Receipt1736.paid pe
  · exact Aux215Receipt1740.paid pe
  · exact Aux215Receipt1744.paid pe
  · exact Aux215Receipt1748.paid pe
  · exact Aux215Receipt1752.paid pe
  · exact Aux215Receipt1756.paid pe
  · exact Aux215Receipt1760.paid pe
  · exact Aux215Receipt1764.paid pe
  · exact Aux215Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215Receipt1772.paid pe
  · exact Aux215Receipt1776.paid pe
  · exact Aux215Receipt1780.paid pe
  · exact Aux215Receipt1784.paid pe
  · exact Aux215Receipt1788.paid pe
  · exact Aux215Receipt1792.paid pe
  · exact Aux215Receipt1796.paid pe
  · exact Aux215Receipt1800.paid pe
  · exact Aux215Receipt1804.paid pe
  · exact Aux215Receipt1808.paid pe
  · exact Aux215PureFixed1812.paid pe
  · exact Aux215PureFixed1816.paid pe
  · exact Aux215PureFixed1820.paid pe
  · exact Aux215PureFixed1824.paid pe
  · exact Aux215PureFixed1828.paid pe
  · exact Aux215PureFixed1832.paid pe
  · exact Aux215PureFixed1836.paid pe
  · exact Aux215PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215PureFixed1844.paid pe
  · exact Aux215PureFixed1848.paid pe
  · exact Aux215PureFixed1852.paid pe
  · exact Aux215PureFixed1856.paid pe
  · exact Aux215PureFixed1860.paid pe
  · exact Aux215PureFixed1864.paid pe
  · exact Aux215PureFixed1868.paid pe
  · exact Aux215PureFixed1872.paid pe
  · exact Aux215PureFixed1876.paid pe
  · exact Aux215PureFixed1880.paid pe
  · exact Aux215PureFixed1884.paid pe
  · exact Aux215PureFixed1888.paid pe
  · exact Aux215PureFixed1892.paid pe
  · exact Aux215PureFixed1896.paid pe
  · exact Aux215PureFixed1900.paid pe
  · exact Aux215PureFixed1904.paid pe
  · exact Aux215PureFixed1908.paid pe
  · exact Aux215PureFixed1912.paid pe
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part0.paid1916
  · exact Aux215LightWAt1916t2302Part0.paid1918
  · exact Aux215LightWAt1916t2302Part0.paid1920
  · exact Aux215LightWAt1916t2302Part0.paid1922
  · exact Aux215LightWAt1916t2302Part0.paid1924
  · exact Aux215LightWAt1916t2302Part0.paid1926
  · exact Aux215LightWAt1916t2302Part0.paid1928
  · exact Aux215LightWAt1916t2302Part0.paid1930
  · exact Aux215LightWAt1916t2302Part1.paid1932
  · exact Aux215LightWAt1916t2302Part1.paid1934
  · exact Aux215LightWAt1916t2302Part1.paid1936
  · exact Aux215LightWAt1916t2302Part1.paid1938
  · exact Aux215LightWAt1916t2302Part1.paid1940
  · exact Aux215LightWAt1916t2302Part1.paid1942
  · exact Aux215LightWAt1916t2302Part1.paid1944
  · exact Aux215LightWAt1916t2302Part1.paid1946
  · exact Aux215LightWAt1916t2302Part2.paid1948
  · exact Aux215LightWAt1916t2302Part2.paid1950
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part2.paid1952
  · exact Aux215LightWAt1916t2302Part2.paid1954
  · exact Aux215LightWAt1916t2302Part2.paid1956
  · exact Aux215LightWAt1916t2302Part2.paid1958
  · exact Aux215LightWAt1916t2302Part2.paid1960
  · exact Aux215LightWAt1916t2302Part2.paid1962
  · exact Aux215LightWAt1916t2302Part3.paid1964
  · exact Aux215LightWAt1916t2302Part3.paid1966
  · exact Aux215LightWAt1916t2302Part3.paid1968
  · exact Aux215LightWAt1916t2302Part3.paid1970
  · exact Aux215LightWAt1916t2302Part3.paid1972
  · exact Aux215LightWAt1916t2302Part3.paid1974
  · exact Aux215LightWAt1916t2302Part3.paid1976
  · exact Aux215LightWAt1916t2302Part3.paid1978
  · exact Aux215LightWAt1916t2302Part4.paid1980
  · exact Aux215LightWAt1916t2302Part4.paid1982
  · exact Aux215LightWAt1916t2302Part4.paid1984
  · exact Aux215LightWAt1916t2302Part4.paid1986
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part4.paid1988
  · exact Aux215LightWAt1916t2302Part4.paid1990
  · exact Aux215LightWAt1916t2302Part4.paid1992
  · exact Aux215LightWAt1916t2302Part4.paid1994
  · exact Aux215LightWAt1916t2302Part5.paid1996
  · exact Aux215LightWAt1916t2302Part5.paid1998
  · exact Aux215LightWAt1916t2302Part5.paid2000
  · exact Aux215LightWAt1916t2302Part5.paid2002
  · exact Aux215LightWAt1916t2302Part5.paid2004
  · exact Aux215LightWAt1916t2302Part5.paid2006
  · exact Aux215LightWAt1916t2302Part5.paid2008
  · exact Aux215LightWAt1916t2302Part5.paid2010
  · exact Aux215LightWAt1916t2302Part6.paid2012
  · exact Aux215LightWAt1916t2302Part6.paid2014
  · exact Aux215LightWAt1916t2302Part6.paid2016
  · exact Aux215LightWAt1916t2302Part6.paid2018
  · exact Aux215LightWAt1916t2302Part6.paid2020
  · exact Aux215LightWAt1916t2302Part6.paid2022
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part6.paid2024
  · exact Aux215LightWAt1916t2302Part6.paid2026
  · exact Aux215LightWAt1916t2302Part7.paid2028
  · exact Aux215LightWAt1916t2302Part7.paid2030
  · exact Aux215LightWAt1916t2302Part7.paid2032
  · exact Aux215LightWAt1916t2302Part7.paid2034
  · exact Aux215LightWAt1916t2302Part7.paid2036
  · exact Aux215LightWAt1916t2302Part7.paid2038
  · exact Aux215LightWAt1916t2302Part7.paid2040
  · exact Aux215LightWAt1916t2302Part7.paid2042
  · exact Aux215LightWAt1916t2302Part8.paid2044
  · exact Aux215LightWAt1916t2302Part8.paid2046
  · exact Aux215LightWAt1916t2302Part8.paid2048
  · exact Aux215LightWAt1916t2302Part8.paid2050
  · exact Aux215LightWAt1916t2302Part8.paid2052
  · exact Aux215LightWAt1916t2302Part8.paid2054
  · exact Aux215LightWAt1916t2302Part8.paid2056
  · exact Aux215LightWAt1916t2302Part8.paid2058
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part9.paid2060
  · exact Aux215LightWAt1916t2302Part9.paid2062
  · exact Aux215LightWAt1916t2302Part9.paid2064
  · exact Aux215LightWAt1916t2302Part9.paid2066
  · exact Aux215LightWAt1916t2302Part9.paid2068
  · exact Aux215LightWAt1916t2302Part9.paid2070
  · exact Aux215LightWAt1916t2302Part9.paid2072
  · exact Aux215LightWAt1916t2302Part9.paid2074
  · exact Aux215LightWAt1916t2302Part10.paid2076
  · exact Aux215LightWAt1916t2302Part10.paid2078
  · exact Aux215LightWAt1916t2302Part10.paid2080
  · exact Aux215LightWAt1916t2302Part10.paid2082
  · exact Aux215LightWAt1916t2302Part10.paid2084
  · exact Aux215LightWAt1916t2302Part10.paid2086
  · exact Aux215LightWAt1916t2302Part10.paid2088
  · exact Aux215LightWAt1916t2302Part10.paid2090
  · exact Aux215LightWAt1916t2302Part11.paid2092
  · exact Aux215LightWAt1916t2302Part11.paid2094
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part11.paid2096
  · exact Aux215LightWAt1916t2302Part11.paid2098
  · exact Aux215LightWAt1916t2302Part11.paid2100
  · exact Aux215LightWAt1916t2302Part11.paid2102
  · exact Aux215LightWAt1916t2302Part11.paid2104
  · exact Aux215LightWAt1916t2302Part11.paid2106
  · exact Aux215LightWAt1916t2302Part12.paid2108
  · exact Aux215LightWAt1916t2302Part12.paid2110
  · exact Aux215LightWAt1916t2302Part12.paid2112
  · exact Aux215LightWAt1916t2302Part12.paid2114
  · exact Aux215LightWAt1916t2302Part12.paid2116
  · exact Aux215LightWAt1916t2302Part12.paid2118
  · exact Aux215LightWAt1916t2302Part12.paid2120
  · exact Aux215LightWAt1916t2302Part12.paid2122
  · exact Aux215LightWAt1916t2302Part13.paid2124
  · exact Aux215LightWAt1916t2302Part13.paid2126
  · exact Aux215LightWAt1916t2302Part13.paid2128
  · exact Aux215LightWAt1916t2302Part13.paid2130
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part13.paid2132
  · exact Aux215LightWAt1916t2302Part13.paid2134
  · exact Aux215LightWAt1916t2302Part13.paid2136
  · exact Aux215LightWAt1916t2302Part13.paid2138
  · exact Aux215LightWAt1916t2302Part14.paid2140
  · exact Aux215LightWAt1916t2302Part14.paid2142
  · exact Aux215LightWAt1916t2302Part14.paid2144
  · exact Aux215LightWAt1916t2302Part14.paid2146
  · exact Aux215LightWAt1916t2302Part14.paid2148
  · exact Aux215LightWAt1916t2302Part14.paid2150
  · exact Aux215LightWAt1916t2302Part14.paid2152
  · exact Aux215LightWAt1916t2302Part14.paid2154
  · exact Aux215LightWAt1916t2302Part15.paid2156
  · exact Aux215LightWAt1916t2302Part15.paid2158
  · exact Aux215LightWAt1916t2302Part15.paid2160
  · exact Aux215LightWAt1916t2302Part15.paid2162
  · exact Aux215LightWAt1916t2302Part15.paid2164
  · exact Aux215LightWAt1916t2302Part15.paid2166
end ClosedCusp.Aux215Funding
end

-- SmoothPrices.MiddleAux.R215.Physical540
section
namespace ClosedCusp.Aux215Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part15.paid2168
  · exact Aux215LightWAt1916t2302Part15.paid2170
  · exact Aux215LightWAt1916t2302Part16.paid2172
  · exact Aux215LightWAt1916t2302Part16.paid2174
  · exact Aux215LightWAt1916t2302Part16.paid2176
  · exact Aux215LightWAt1916t2302Part16.paid2178
  · exact Aux215LightWAt1916t2302Part16.paid2180
  · exact Aux215LightWAt1916t2302Part16.paid2182
  · exact Aux215LightWAt1916t2302Part16.paid2184
  · exact Aux215LightWAt1916t2302Part16.paid2186
  · exact Aux215LightWAt1916t2302Part17.paid2188
  · exact Aux215LightWAt1916t2302Part17.paid2190
  · exact Aux215LightWAt1916t2302Part17.paid2192
  · exact Aux215LightWAt1916t2302Part17.paid2194
  · exact Aux215LightWAt1916t2302Part17.paid2196
  · exact Aux215LightWAt1916t2302Part17.paid2198
  · exact Aux215LightWAt1916t2302Part17.paid2200
  · exact Aux215LightWAt1916t2302Part17.paid2202
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part18.paid2204
  · exact Aux215LightWAt1916t2302Part18.paid2206
  · exact Aux215LightWAt1916t2302Part18.paid2208
  · exact Aux215LightWAt1916t2302Part18.paid2210
  · exact Aux215LightWAt1916t2302Part18.paid2212
  · exact Aux215LightWAt1916t2302Part18.paid2214
  · exact Aux215LightWAt1916t2302Part18.paid2216
  · exact Aux215LightWAt1916t2302Part18.paid2218
  · exact Aux215LightWAt1916t2302Part19.paid2220
  · exact Aux215LightWAt1916t2302Part19.paid2222
  · exact Aux215LightWAt1916t2302Part19.paid2224
  · exact Aux215LightWAt1916t2302Part19.paid2226
  · exact Aux215LightWAt1916t2302Part19.paid2228
  · exact Aux215LightWAt1916t2302Part19.paid2230
  · exact Aux215LightWAt1916t2302Part19.paid2232
  · exact Aux215LightWAt1916t2302Part19.paid2234
  · exact Aux215LightWAt1916t2302Part20.paid2236
  · exact Aux215LightWAt1916t2302Part20.paid2238
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part20.paid2240
  · exact Aux215LightWAt1916t2302Part20.paid2242
  · exact Aux215LightWAt1916t2302Part20.paid2244
  · exact Aux215LightWAt1916t2302Part20.paid2246
  · exact Aux215LightWAt1916t2302Part20.paid2248
  · exact Aux215LightWAt1916t2302Part20.paid2250
  · exact Aux215LightWAt1916t2302Part21.paid2252
  · exact Aux215LightWAt1916t2302Part21.paid2254
  · exact Aux215LightWAt1916t2302Part21.paid2256
  · exact Aux215LightWAt1916t2302Part21.paid2258
  · exact Aux215LightWAt1916t2302Part21.paid2260
  · exact Aux215LightWAt1916t2302Part21.paid2262
  · exact Aux215LightWAt1916t2302Part21.paid2264
  · exact Aux215LightWAt1916t2302Part21.paid2266
  · exact Aux215LightWAt1916t2302Part22.paid2268
  · exact Aux215LightWAt1916t2302Part22.paid2270
  · exact Aux215LightWAt1916t2302Part22.paid2272
  · exact Aux215LightWAt1916t2302Part22.paid2274
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 608) :
    PrimeHeightJob Aux215.row Aux215.job (Aux215.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux215LightWAt1916t2302Part22.paid2276
  · exact Aux215LightWAt1916t2302Part22.paid2278
  · exact Aux215LightWAt1916t2302Part22.paid2280
  · exact Aux215LightWAt1916t2302Part22.paid2282
  · exact Aux215LightWAt1916t2302Part23.paid2284
  · exact Aux215LightWAt1916t2302Part23.paid2286
  · exact Aux215LightWAt1916t2302Part23.paid2288
  · exact Aux215LightWAt1916t2302Part23.paid2290
  · exact Aux215LightWAt1916t2302Part23.paid2292
  · exact Aux215LightWAt1916t2302Part23.paid2294
  · exact Aux215LightWAt1916t2302Part23.paid2296
  · exact Aux215LightWAt1916t2302Part23.paid2298
  · exact Aux215LightWAt1916t2302Part24.paid2300
  · exact Aux215LightWAt1916t2302Part24.paid2302
end ClosedCusp.Aux215Funding
end

-- SmoothPrices.MiddleAux.R215.Complete
section
namespace ClosedCusp.Aux215Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux215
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
  Aux215.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (CutRow28At7Over125Curve13Over10.credit pe) (by decide +kernel) CutRow28At7Over125Curve13Over10.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (216:ℚ) at ht
  have e : 216=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux215Funding
namespace ClosedCusp.Aux215Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 215 216 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux215Funding
end
