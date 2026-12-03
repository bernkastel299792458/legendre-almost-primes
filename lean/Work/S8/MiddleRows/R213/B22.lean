import S8.MiddleRows.R213.B00
import S8.MiddleRows.R213.B17
import S8.MiddleRows.R213.B18
import S8.MiddleRows.R213.B19
import S8.MiddleRows.R213.B20
import S8.MiddleRows.R213.B21
import S8.SumWheel293
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shelves.U2To149
import Wheel.ShortShelves.U2
import WindowUnion

-- SmoothPrices.MiddleAux.R213.Wheel01
section
section
namespace ClosedCusp.Aux213LightWAt1912t2302Part8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow27At7Over125Curve13Over10Window213To214Span6Stop780 Aux213WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2040
def qs2040 : List (ℕ×ℕ) := [(186,9119),(194,9160),(226,9208),(261,9260),(262,9321),(306,9391),(314,9461),(355,9542),(387,9624),(418,9718),(453,9820),(476,9932),(544,10051),(0,10177)]
def C2040 := absTableU 2 34751 qs2040
def step2040 := priorityStep (4308305333333333333333339/4992000000000000000000000) (258692726666666666666667007/299520000000000000000000000) 1256907752727000000 240423000000 751778969000000
theorem paid2040 : PrimeHeightJob row job step2040 := by
  have caps : p491.wheel.CapTable C2040 := QuotientTable.certify_fast p491 2 QuotientTable.ShortU2.book19 QuotientTable.ShortU2.book491 34751 qs2040 QuotientTable.ShortU2.registered19 QuotientTable.ShortU2.registered491 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p491.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl .leaf job step2040 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2042
def qs2042 : List (ℕ×ℕ) := [(211,8531),(171,8582),(257,8630),(274,8683),(279,8752),(310,8825),(316,8899),(345,8982),(356,9067),(381,9158),(439,9250),(456,9350),(230,9464),(0,9520)]
def C2042 := absTableU 2 32380 qs2042
def step2042 := priorityStep (258692726666666666666667007/299520000000000000000000000) (129443566666666666666666837/149760000000000000000000000) 1254070658766000000 239881000000 751214222000000
theorem paid2042 : PrimeHeightJob row job step2042 := by
  have caps : p113.wheel.CapTable C2042 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 32380 qs2042 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl .leaf job step2042 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2044
def qs2044 : List (ℕ×ℕ) := [(171,7973),(215,8018),(200,8064),(229,8121),(264,8176),(262,8236),(291,8308),(290,8378),(325,8456),(348,8532),(347,8620),(375,8700),(424,8791),(0,8895)]
def C2044 := absTableU 2 30126 qs2044
def step2044 := priorityStep (129443566666666666666666837/149760000000000000000000000) (86360513333333333333333447/99840000000000000000000000) 1249803757307000000 239341000000 750650323000000
theorem paid2044 : PrimeHeightJob row job step2044 := by
  have caps : p113.wheel.CapTable C2044 := QuotientTable.certify_fast p113 2 QuotientTable.ShelfU2.book19 QuotientTable.ShelfU2.book113 30126 qs2044 QuotientTable.ShelfU2.registered19 QuotientTable.ShelfU2.registered113 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p113.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl .leaf job step2044 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2046
def qs2046 : List (ℕ×ℕ) := [(81,7443),(6,7462),(82,7464),(2,7484),(82,7485),(2,7504),(2,7505),(68,7508),(5,7525),(8,7527),(12,7530),(43,7533),(20,7544),(3,7548),(20,7549),(16,7553),(13,7558),(7,7561),(7,7564),(14,7566),(2,7570),(35,7571),(3,7580),(1,7582),(10,7584),(2,7586),(8,7587),(22,7591),(8,7595),(0,7600),(1,7601),(20,7602),(28,7607),(9,7611),(1,7613),(2,7614),(17,7615),(11,7618),(11,7619),(2,7624),(9,7625),(5,7629),(5,7630),(4,7632),(7,7634),(1,7637),(2,7639),(5,7640),(3,7643),(6,7644),(12,7645),(7,7647),(4,7648),(1,7649),(28,7650),(3,7656),(14,7658),(28,7663),(17,7664),(0,7666),(1,7667),(2,7669),(3,7670),(10,7671),(6,7674),(9,7676),(1,7677),(16,7678),(7,7684),(1,7685),(8,7686),(1,7690),(8,7691),(13,7693),(19,7696),(4,7699),(2,7700),(2,7701),(3,7702),(1,7704),(21,7705),(2,7709),(18,7710),(2,7715),(2,7716),(3,7717),(8,7719),(13,7721),(24,7722),(11,7728),(0,7731),(1,7732),(2,7733),(29,7734),(2,7736),(2,7737),(5,7738),(0,7740),(2,7741),(0,7742),(15,7743),(11,7748),(2,7751),(8,7752),(0,7756),(25,7757),(20,7762),(2,7764),(10,7765),(0,7766),(0,7767),(13,7768),(0,7769),(1,7770),(3,7771),(2,7772),(1,7773),(5,7775),(15,7779),(10,7784),(8,7786),(5,7789),(0,7790),(4,7791),(8,7792),(12,7794),(3,7796),(0,7797),(21,7798),(6,7802),(7,7803),(5,7804),(8,7805),(4,7808),(0,7809),(7,7810),(7,7813),(6,7818),(3,7821),(14,7823),(4,7824),(8,7825),(2,7826),(14,7828),(15,7831),(13,7834),(8,7835),(9,7837),(10,7840),(1,7841),(2,7842),(1,7843),(25,7844),(1,7850),(7,7851),(17,7852),(11,7855),(21,7858),(1,7864),(7,7865),(12,7867),(1,7871),(8,7872),(3,7874),(4,7876),(23,7877),(19,7883),(7,7886),(2,7888),(4,7889),(9,7891),(10,7895),(23,7897),(18,7904),(5,7907),(4,7909),(26,7910),(1,7918),(7,7919),(11,7921),(1,7924),(3,7925),(19,7927),(3,7928),(7,7929),(32,7932),(21,7937),(4,7941),(6,7943),(25,7945),(6,7947),(1,7950),(8,7952),(15,7955),(5,7960),(1,7963),(23,7964),(10,7967),(7,7971),(17,7974),(3,7977),(4,7979),(16,7980),(22,7985),(11,7993),(6,7995),(20,7998),(2,8000),(9,8002),(3,8006),(2,8007),(11,8009),(1,8014),(32,8014),(2,8019),(50,8020),(5,8031),(4,8032),(0,8033),(13,8034),(0,8038),(28,8039),(17,8046),(5,8051),(20,8053),(32,8057),(26,8062),(2,8065),(12,8066),(0,8071),(0,8073),(17,8074),(23,8080),(7,8084),(51,8085),(0,8102),(1,8103),(8,8104),(2,8107),(12,8108),(5,8110),(16,8114),(17,8119),(25,8121),(12,8127),(26,8131),(2,8137),(11,8139),(25,8143),(28,8150),(27,8154),(6,8158),(26,8159),(3,8167),(8,8169),(21,8172),(12,8176),(67,8179),(15,8188),(68,8195),(2,8210),(24,8211),(9,8213),(15,8215),(65,8222),(5,8243),(61,8247),(35,8261),(27,8272),(70,8277),(49,8296),(48,8311),(0,8324)]
private def wheel2046At0Qs : List (ℕ×ℕ) := [(81,7443),(6,7462),(82,7464),(2,7484),(82,7485),(2,7504),(2,7505),(68,7508),(5,7525),(8,7527),(12,7530),(43,7533),(20,7544),(3,7548),(20,7549),(16,7553)]
private def wheel2046At0Caps := absTableU 2 27969 wheel2046At0Qs
private theorem wheel2046At0 : p109.wheel.CapTable wheel2046At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27969 wheel2046At0Qs (by decide +kernel)
private def wheel2046At16Qs : List (ℕ×ℕ) := [(13,7558),(7,7561),(7,7564),(14,7566),(2,7570),(35,7571),(3,7580),(1,7582),(10,7584),(2,7586),(8,7587),(22,7591),(8,7595),(0,7600),(1,7601),(20,7602)]
private def wheel2046At16Caps := absTableU 2 28437 wheel2046At16Qs
private theorem wheel2046At16 : p109.wheel.CapTable wheel2046At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28437 wheel2046At16Qs (by decide +kernel)
private def wheel2046At32Qs : List (ℕ×ℕ) := [(28,7607),(9,7611),(1,7613),(2,7614),(17,7615),(11,7618),(11,7619),(2,7624),(9,7625),(5,7629),(5,7630),(4,7632),(7,7634),(1,7637),(2,7639),(5,7640)]
private def wheel2046At32Caps := absTableU 2 28606 wheel2046At32Qs
private theorem wheel2046At32 : p109.wheel.CapTable wheel2046At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28606 wheel2046At32Qs (by decide +kernel)
private def wheel2046At48Qs : List (ℕ×ℕ) := [(3,7643),(6,7644),(12,7645),(7,7647),(4,7648),(1,7649),(28,7650),(3,7656),(14,7658),(28,7663),(17,7664),(0,7666),(1,7667),(2,7669),(3,7670),(10,7671)]
private def wheel2046At48Caps := absTableU 2 28741 wheel2046At48Qs
private theorem wheel2046At48 : p109.wheel.CapTable wheel2046At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28741 wheel2046At48Qs (by decide +kernel)
private def wheel2046At64Qs : List (ℕ×ℕ) := [(6,7674),(9,7676),(1,7677),(16,7678),(7,7684),(1,7685),(8,7686),(1,7690),(8,7691),(13,7693),(19,7696),(4,7699),(2,7700),(2,7701),(3,7702),(1,7704)]
private def wheel2046At64Caps := absTableU 2 28896 wheel2046At64Qs
private theorem wheel2046At64 : p109.wheel.CapTable wheel2046At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28896 wheel2046At64Qs (by decide +kernel)
private def wheel2046At80Qs : List (ℕ×ℕ) := [(21,7705),(2,7709),(18,7710),(2,7715),(2,7716),(3,7717),(8,7719),(13,7721),(24,7722),(11,7728),(0,7731),(1,7732),(2,7733),(29,7734),(2,7736),(2,7737)]
private def wheel2046At80Caps := absTableU 2 29013 wheel2046At80Qs
private theorem wheel2046At80 : p109.wheel.CapTable wheel2046At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29013 wheel2046At80Qs (by decide +kernel)
private def wheel2046At96Qs : List (ℕ×ℕ) := [(5,7738),(0,7740),(2,7741),(0,7742),(15,7743),(11,7748),(2,7751),(8,7752),(0,7756),(25,7757),(20,7762),(2,7764),(10,7765),(0,7766),(0,7767),(13,7768)]
private def wheel2046At96Caps := absTableU 2 29169 wheel2046At96Qs
private theorem wheel2046At96 : p109.wheel.CapTable wheel2046At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29169 wheel2046At96Qs (by decide +kernel)
private def wheel2046At112Qs : List (ℕ×ℕ) := [(0,7769),(1,7770),(3,7771),(2,7772),(1,7773),(5,7775),(15,7779),(10,7784),(8,7786),(5,7789),(0,7790),(4,7791),(8,7792),(12,7794),(3,7796),(0,7797)]
private def wheel2046At112Caps := absTableU 2 29298 wheel2046At112Qs
private theorem wheel2046At112 : p109.wheel.CapTable wheel2046At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29298 wheel2046At112Qs (by decide +kernel)
private def wheel2046At128Qs : List (ℕ×ℕ) := [(21,7798),(6,7802),(7,7803),(5,7804),(8,7805),(4,7808),(0,7809),(7,7810),(7,7813),(6,7818),(3,7821),(14,7823),(4,7824),(8,7825),(2,7826),(14,7828)]
private def wheel2046At128Caps := absTableU 2 29391 wheel2046At128Qs
private theorem wheel2046At128 : p109.wheel.CapTable wheel2046At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29391 wheel2046At128Qs (by decide +kernel)
private def wheel2046At144Qs : List (ℕ×ℕ) := [(15,7831),(13,7834),(8,7835),(9,7837),(10,7840),(1,7841),(2,7842),(1,7843),(25,7844),(1,7850),(7,7851),(17,7852),(11,7855),(21,7858),(1,7864),(7,7865)]
private def wheel2046At144Caps := absTableU 2 29523 wheel2046At144Qs
private theorem wheel2046At144 : p109.wheel.CapTable wheel2046At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29523 wheel2046At144Qs (by decide +kernel)
private def wheel2046At160Qs : List (ℕ×ℕ) := [(12,7867),(1,7871),(8,7872),(3,7874),(4,7876),(23,7877),(19,7883),(7,7886),(2,7888),(4,7889),(9,7891),(10,7895),(23,7897),(18,7904),(5,7907),(4,7909)]
private def wheel2046At160Caps := absTableU 2 29688 wheel2046At160Qs
private theorem wheel2046At160 : p109.wheel.CapTable wheel2046At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29688 wheel2046At160Qs (by decide +kernel)
private def wheel2046At176Qs : List (ℕ×ℕ) := [(26,7910),(1,7918),(7,7919),(11,7921),(1,7924),(3,7925),(19,7927),(3,7928),(7,7929),(32,7932),(21,7937),(4,7941),(6,7943),(25,7945),(6,7947),(1,7950)]
private def wheel2046At176Caps := absTableU 2 29856 wheel2046At176Qs
private theorem wheel2046At176 : p109.wheel.CapTable wheel2046At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 29856 wheel2046At176Qs (by decide +kernel)
private def wheel2046At192Qs : List (ℕ×ℕ) := [(8,7952),(15,7955),(5,7960),(1,7963),(23,7964),(10,7967),(7,7971),(17,7974),(3,7977),(4,7979),(16,7980),(22,7985),(11,7993),(6,7995),(20,7998),(2,8000)]
private def wheel2046At192Caps := absTableU 2 30045 wheel2046At192Qs
private theorem wheel2046At192 : p109.wheel.CapTable wheel2046At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30045 wheel2046At192Qs (by decide +kernel)
private def wheel2046At208Qs : List (ℕ×ℕ) := [(9,8002),(3,8006),(2,8007),(11,8009),(1,8014),(32,8014),(2,8019),(50,8020),(5,8031),(4,8032),(0,8033),(13,8034),(0,8038),(28,8039),(17,8046),(5,8051)]
private def wheel2046At208Caps := absTableU 2 30231 wheel2046At208Qs
private theorem wheel2046At208 : p109.wheel.CapTable wheel2046At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30231 wheel2046At208Qs (by decide +kernel)
private def wheel2046At224Qs : List (ℕ×ℕ) := [(20,8053),(32,8057),(26,8062),(2,8065),(12,8066),(0,8071),(0,8073),(17,8074),(23,8080),(7,8084),(51,8085),(0,8102),(1,8103),(8,8104),(2,8107),(12,8108)]
private def wheel2046At224Caps := absTableU 2 30429 wheel2046At224Qs
private theorem wheel2046At224 : p109.wheel.CapTable wheel2046At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30429 wheel2046At224Qs (by decide +kernel)
private def wheel2046At240Qs : List (ℕ×ℕ) := [(5,8110),(16,8114),(17,8119),(25,8121),(12,8127),(26,8131),(2,8137),(11,8139),(25,8143),(28,8150),(27,8154),(6,8158),(26,8159),(3,8167),(8,8169),(21,8172)]
private def wheel2046At240Caps := absTableU 2 30658 wheel2046At240Qs
private theorem wheel2046At240 : p109.wheel.CapTable wheel2046At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30658 wheel2046At240Qs (by decide +kernel)
private def wheel2046At256Qs : List (ℕ×ℕ) := [(12,8176),(67,8179),(15,8188),(68,8195),(2,8210),(24,8211),(9,8213),(15,8215),(65,8222),(5,8243),(61,8247),(35,8261),(27,8272),(70,8277),(49,8296),(48,8311)]
private def wheel2046At256Caps := absTableU 2 30932 wheel2046At256Qs
private theorem wheel2046At256 : p109.wheel.CapTable wheel2046At256Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 30932 wheel2046At256Qs (by decide +kernel)
private def wheel2046At272Qs : List (ℕ×ℕ) := [(0,8324)]
private def wheel2046At272Caps := absTableU 2 31520 wheel2046At272Qs
private theorem wheel2046At272 : p109.wheel.CapTable wheel2046At272Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 31520 wheel2046At272Qs (by decide +kernel)
def C2046 : List (ℕ×ℕ) := [wheel2046At0Caps,wheel2046At16Caps,wheel2046At32Caps,wheel2046At48Caps,wheel2046At64Caps,wheel2046At80Caps,wheel2046At96Caps,wheel2046At112Caps,wheel2046At128Caps,wheel2046At144Caps,wheel2046At160Caps,wheel2046At176Caps,wheel2046At192Caps,wheel2046At208Caps,wheel2046At224Caps,wheel2046At240Caps,wheel2046At256Caps,wheel2046At272Caps].flatten
private theorem caps2046 : p109.wheel.CapTable C2046 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact wheel2046At256 item hit
  · exact wheel2046At272 item hit
def step2046 := priorityStep (86360513333333333333333447/99840000000000000000000000) (253199166666666666666667/292500000000000000000000) 1237568109845000000 238803000000 750087270000000
theorem paid2046 : PrimeHeightJob row job step2046 := by
  have caps : p109.wheel.CapTable C2046 := caps2046
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2046 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2048
def qs2048 : List (ℕ×ℕ) := [(92,6969),(89,6989),(11,7009),(5,7012),(54,7014),(10,7028),(24,7034),(13,7039),(15,7042),(13,7048),(20,7051),(30,7056),(5,7065),(2,7067),(8,7068),(5,7071),(31,7073),(32,7081),(4,7085),(9,7086),(9,7088),(1,7091),(38,7093),(12,7098),(16,7104),(2,7107),(2,7108),(31,7110),(10,7118),(31,7122),(2,7127),(5,7128),(2,7131),(2,7132),(1,7134),(2,7135),(48,7136),(2,7147),(5,7148),(11,7151),(11,7154),(14,7157),(5,7161),(11,7164),(5,7167),(0,7168),(6,7169),(18,7171),(8,7176),(8,7177),(8,7179),(6,7181),(12,7184),(1,7186),(13,7188),(9,7190),(4,7193),(8,7195),(2,7196),(6,7197),(4,7200),(27,7202),(4,7203),(6,7206),(2,7208),(1,7211),(2,7212),(38,7214),(3,7220),(1,7221),(9,7222),(4,7225),(4,7226),(0,7228),(21,7229),(1,7234),(6,7235),(3,7239),(2,7240),(9,7241),(3,7243),(1,7244),(11,7246),(14,7248),(44,7249),(0,7256),(3,7257),(1,7258),(5,7259),(4,7260),(3,7261),(4,7262),(0,7263),(4,7264),(11,7266),(0,7269),(4,7270),(28,7272),(3,7277),(8,7278),(1,7280),(10,7281),(3,7282),(6,7283),(14,7285),(3,7288),(11,7291),(10,7292),(8,7295),(1,7298),(3,7299),(10,7300),(9,7301),(4,7303),(10,7305),(5,7307),(10,7310),(3,7311),(14,7312),(5,7319),(14,7322),(13,7324),(2,7329),(6,7330),(25,7331),(12,7336),(6,7340),(3,7341),(5,7343),(2,7346),(0,7347),(5,7348),(1,7349),(2,7350),(2,7351),(2,7352),(9,7354),(19,7356),(5,7362),(56,7363),(12,7371),(7,7373),(18,7374),(4,7376),(3,7378),(10,7380),(2,7383),(0,7385),(20,7386),(4,7391),(9,7393),(31,7394),(0,7403),(6,7404),(3,7405),(0,7407),(23,7408),(26,7410),(17,7416),(1,7425),(6,7426),(9,7428),(22,7430),(3,7434),(10,7435),(1,7438),(24,7439),(5,7440),(4,7442),(5,7443),(8,7444),(15,7446),(23,7450),(14,7455),(18,7458),(6,7464),(5,7465),(2,7468),(2,7468),(15,7469),(14,7472),(4,7477),(5,7479),(24,7481),(14,7485),(4,7490),(56,7490),(3,7501),(5,7502),(13,7507),(1,7511),(12,7512),(4,7517),(18,7518),(15,7521),(9,7524),(10,7528),(13,7531),(39,7535),(47,7545),(4,7555),(12,7556),(26,7559),(6,7567),(17,7569),(9,7573),(2,7575),(5,7577),(25,7578),(62,7586),(0,7605),(2,7605),(22,7606),(21,7609),(39,7615),(1,7623),(12,7624),(5,7629),(68,7630),(7,7650),(2,7651),(78,7652),(32,7666),(11,7676),(44,7678),(5,7692),(16,7695),(20,7697),(45,7701),(62,7715),(27,7727),(37,7736),(52,7742),(90,7761),(0,7783)]
private def wheel2048At0Qs : List (ℕ×ℕ) := [(92,6969),(89,6989),(11,7009),(5,7012),(54,7014),(10,7028),(24,7034),(13,7039),(15,7042),(13,7048),(20,7051),(30,7056),(5,7065),(2,7067),(8,7068),(5,7071)]
private def wheel2048At0Caps := absTableU 2 26034 wheel2048At0Qs
private theorem wheel2048At0 : p109.wheel.CapTable wheel2048At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26034 wheel2048At0Qs (by decide +kernel)
private def wheel2048At16Qs : List (ℕ×ℕ) := [(31,7073),(32,7081),(4,7085),(9,7086),(9,7088),(1,7091),(38,7093),(12,7098),(16,7104),(2,7107),(2,7108),(31,7110),(10,7118),(31,7122),(2,7127),(5,7128)]
private def wheel2048At16Caps := absTableU 2 26446 wheel2048At16Qs
private theorem wheel2048At16 : p109.wheel.CapTable wheel2048At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26446 wheel2048At16Qs (by decide +kernel)
private def wheel2048At32Qs : List (ℕ×ℕ) := [(2,7131),(2,7132),(1,7134),(2,7135),(48,7136),(2,7147),(5,7148),(11,7151),(11,7154),(14,7157),(5,7161),(11,7164),(5,7167),(0,7168),(6,7169),(18,7171)]
private def wheel2048At32Caps := absTableU 2 26697 wheel2048At32Qs
private theorem wheel2048At32 : p109.wheel.CapTable wheel2048At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26697 wheel2048At32Qs (by decide +kernel)
private def wheel2048At48Qs : List (ℕ×ℕ) := [(8,7176),(8,7177),(8,7179),(6,7181),(12,7184),(1,7186),(13,7188),(9,7190),(4,7193),(8,7195),(2,7196),(6,7197),(4,7200),(27,7202),(4,7203),(6,7206)]
private def wheel2048At48Caps := absTableU 2 26856 wheel2048At48Qs
private theorem wheel2048At48 : p109.wheel.CapTable wheel2048At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26856 wheel2048At48Qs (by decide +kernel)
private def wheel2048At64Qs : List (ℕ×ℕ) := [(2,7208),(1,7211),(2,7212),(38,7214),(3,7220),(1,7221),(9,7222),(4,7225),(4,7226),(0,7228),(21,7229),(1,7234),(6,7235),(3,7239),(2,7240),(9,7241)]
private def wheel2048At64Caps := absTableU 2 26998 wheel2048At64Qs
private theorem wheel2048At64 : p109.wheel.CapTable wheel2048At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26998 wheel2048At64Qs (by decide +kernel)
private def wheel2048At80Qs : List (ℕ×ℕ) := [(3,7243),(1,7244),(11,7246),(14,7248),(44,7249),(0,7256),(3,7257),(1,7258),(5,7259),(4,7260),(3,7261),(4,7262),(0,7263),(4,7264),(11,7266),(0,7269)]
private def wheel2048At80Caps := absTableU 2 27120 wheel2048At80Qs
private theorem wheel2048At80 : p109.wheel.CapTable wheel2048At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27120 wheel2048At80Qs (by decide +kernel)
private def wheel2048At96Qs : List (ℕ×ℕ) := [(4,7270),(28,7272),(3,7277),(8,7278),(1,7280),(10,7281),(3,7282),(6,7283),(14,7285),(3,7288),(11,7291),(10,7292),(8,7295),(1,7298),(3,7299),(10,7300)]
private def wheel2048At96Caps := absTableU 2 27244 wheel2048At96Qs
private theorem wheel2048At96 : p109.wheel.CapTable wheel2048At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27244 wheel2048At96Qs (by decide +kernel)
private def wheel2048At112Qs : List (ℕ×ℕ) := [(9,7301),(4,7303),(10,7305),(5,7307),(10,7310),(3,7311),(14,7312),(5,7319),(14,7322),(13,7324),(2,7329),(6,7330),(25,7331),(12,7336),(6,7340),(3,7341)]
private def wheel2048At112Caps := absTableU 2 27383 wheel2048At112Qs
private theorem wheel2048At112 : p109.wheel.CapTable wheel2048At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27383 wheel2048At112Qs (by decide +kernel)
private def wheel2048At128Qs : List (ℕ×ℕ) := [(5,7343),(2,7346),(0,7347),(5,7348),(1,7349),(2,7350),(2,7351),(2,7352),(9,7354),(19,7356),(5,7362),(56,7363),(12,7371),(7,7373),(18,7374),(4,7376)]
private def wheel2048At128Caps := absTableU 2 27540 wheel2048At128Qs
private theorem wheel2048At128 : p109.wheel.CapTable wheel2048At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27540 wheel2048At128Qs (by decide +kernel)
private def wheel2048At144Qs : List (ℕ×ℕ) := [(3,7378),(10,7380),(2,7383),(0,7385),(20,7386),(4,7391),(9,7393),(31,7394),(0,7403),(6,7404),(3,7405),(0,7407),(23,7408),(26,7410),(17,7416),(1,7425)]
private def wheel2048At144Caps := absTableU 2 27705 wheel2048At144Qs
private theorem wheel2048At144 : p109.wheel.CapTable wheel2048At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27705 wheel2048At144Qs (by decide +kernel)
private def wheel2048At160Qs : List (ℕ×ℕ) := [(6,7426),(9,7428),(22,7430),(3,7434),(10,7435),(1,7438),(24,7439),(5,7440),(4,7442),(5,7443),(8,7444),(15,7446),(23,7450),(14,7455),(18,7458),(6,7464)]
private def wheel2048At160Caps := absTableU 2 27876 wheel2048At160Qs
private theorem wheel2048At160 : p109.wheel.CapTable wheel2048At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27876 wheel2048At160Qs (by decide +kernel)
private def wheel2048At176Qs : List (ℕ×ℕ) := [(5,7465),(2,7468),(2,7468),(15,7469),(14,7472),(4,7477),(5,7479),(24,7481),(14,7485),(4,7490),(56,7490),(3,7501),(5,7502),(13,7507),(1,7511),(12,7512)]
private def wheel2048At176Caps := absTableU 2 28065 wheel2048At176Qs
private theorem wheel2048At176 : p109.wheel.CapTable wheel2048At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28065 wheel2048At176Qs (by decide +kernel)
private def wheel2048At192Qs : List (ℕ×ℕ) := [(4,7517),(18,7518),(15,7521),(9,7524),(10,7528),(13,7531),(39,7535),(47,7545),(4,7555),(12,7556),(26,7559),(6,7567),(17,7569),(9,7573),(2,7575),(5,7577)]
private def wheel2048At192Caps := absTableU 2 28260 wheel2048At192Qs
private theorem wheel2048At192 : p109.wheel.CapTable wheel2048At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28260 wheel2048At192Qs (by decide +kernel)
private def wheel2048At208Qs : List (ℕ×ℕ) := [(25,7578),(62,7586),(0,7605),(2,7605),(22,7606),(21,7609),(39,7615),(1,7623),(12,7624),(5,7629),(68,7630),(7,7650),(2,7651),(78,7652),(32,7666),(11,7676)]
private def wheel2048At208Caps := absTableU 2 28512 wheel2048At208Qs
private theorem wheel2048At208 : p109.wheel.CapTable wheel2048At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28512 wheel2048At208Qs (by decide +kernel)
private def wheel2048At224Qs : List (ℕ×ℕ) := [(44,7678),(5,7692),(16,7695),(20,7697),(45,7701),(62,7715),(27,7727),(37,7736),(52,7742),(90,7761),(0,7783)]
private def wheel2048At224Caps := absTableU 2 28915 wheel2048At224Qs
private theorem wheel2048At224 : p109.wheel.CapTable wheel2048At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 28915 wheel2048At224Qs (by decide +kernel)
def C2048 : List (ℕ×ℕ) := [wheel2048At0Caps,wheel2048At16Caps,wheel2048At32Caps,wheel2048At48Caps,wheel2048At64Caps,wheel2048At80Caps,wheel2048At96Caps,wheel2048At112Caps,wheel2048At128Caps,wheel2048At144Caps,wheel2048At160Caps,wheel2048At176Caps,wheel2048At192Caps,wheel2048At208Caps,wheel2048At224Caps].flatten
private theorem caps2048 : p109.wheel.CapTable C2048 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2048 := priorityStep (253199166666666666666667/292500000000000000000000) (10378814133333333333333347/11980800000000000000000000) 1235591950773000000 238266000000 749525060000000
theorem paid2048 : PrimeHeightJob row job step2048 := by
  have caps : p109.wheel.CapTable C2048 := caps2048
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2048 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2050
def qs2050 : List (ℕ×ℕ) := [(67,6521),(21,6539),(62,6542),(41,6558),(37,6566),(13,6576),(10,6579),(41,6581),(2,6594),(12,6595),(20,6599),(11,6605),(6,6610),(3,6613),(48,6615),(8,6621),(14,6624),(5,6628),(2,6629),(11,6631),(52,6634),(11,6647),(3,6649),(6,6650),(9,6653),(6,6655),(26,6657),(23,6663),(1,6668),(2,6669),(4,6671),(2,6672),(22,6673),(58,6677),(0,6685),(1,6687),(3,6688),(5,6690),(6,6693),(1,6695),(23,6696),(16,6701),(23,6705),(3,6712),(17,6714),(7,6717),(5,6720),(0,6724),(18,6725),(17,6726),(4,6730),(6,6732),(1,6735),(16,6736),(14,6737),(3,6741),(8,6743),(7,6745),(4,6748),(7,6749),(14,6753),(10,6758),(3,6762),(2,6763),(16,6765),(1,6770),(1,6771),(10,6772),(11,6773),(0,6775),(10,6776),(19,6780),(10,6784),(1,6787),(12,6788),(1,6789),(4,6790),(6,6791),(5,6794),(9,6796),(2,6799),(1,6800),(2,6801),(3,6802),(3,6803),(1,6804),(1,6805),(4,6806),(6,6807),(0,6808),(4,6809),(10,6811),(13,6814),(17,6818),(7,6821),(0,6823),(1,6824),(2,6825),(13,6826),(9,6830),(0,6832),(1,6833),(6,6834),(9,6835),(10,6839),(1,6841),(1,6842),(4,6843),(2,6845),(9,6846),(2,6849),(4,6850),(1,6852),(2,6853),(1,6854),(30,6855),(2,6859),(8,6860),(23,6862),(1,6864),(21,6865),(9,6867),(3,6870),(7,6872),(14,6873),(7,6875),(3,6877),(21,6878),(10,6883),(17,6885),(31,6888),(2,6897),(0,6900),(1,6901),(0,6902),(16,6903),(3,6906),(1,6907),(8,6908),(5,6912),(27,6915),(16,6920),(11,6923),(6,6924),(11,6925),(4,6927),(14,6928),(11,6931),(0,6935),(4,6936),(5,6937),(12,6939),(1,6942),(12,6943),(5,6946),(20,6947),(18,6951),(0,6958),(11,6959),(6,6961),(5,6963),(30,6965),(1,6971),(11,6972),(17,6974),(1,6976),(15,6977),(2,6978),(22,6979),(4,6985),(1,6987),(1,6988),(10,6989),(10,6991),(29,6995),(14,6999),(9,7003),(12,7004),(10,7009),(12,7011),(14,7017),(15,7021),(8,7025),(3,7027),(4,7028),(14,7028),(35,7035),(1,7044),(23,7045),(8,7050),(14,7053),(3,7056),(24,7058),(4,7064),(7,7066),(12,7069),(2,7073),(11,7074),(22,7077),(46,7082),(4,7090),(10,7091),(41,7095),(23,7103),(21,7110),(14,7116),(44,7119),(1,7131),(7,7131),(2,7135),(69,7136),(9,7154),(2,7156),(44,7158),(14,7170),(9,7174),(12,7177),(8,7179),(60,7181),(46,7197),(24,7206),(11,7216),(28,7217),(14,7224),(39,7229),(83,7242),(14,7256),(68,7260),(0,7278)]
private def wheel2050At0Qs : List (ℕ×ℕ) := [(67,6521),(21,6539),(62,6542),(41,6558),(37,6566),(13,6576),(10,6579),(41,6581),(2,6594),(12,6595),(20,6599),(11,6605),(6,6610),(3,6613),(48,6615),(8,6621)]
private def wheel2050At0Caps := absTableU 2 24237 wheel2050At0Qs
private theorem wheel2050At0 : p109.wheel.CapTable wheel2050At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24237 wheel2050At0Qs (by decide +kernel)
private def wheel2050At16Qs : List (ℕ×ℕ) := [(14,6624),(5,6628),(2,6629),(11,6631),(52,6634),(11,6647),(3,6649),(6,6650),(9,6653),(6,6655),(26,6657),(23,6663),(1,6668),(2,6669),(4,6671),(2,6672)]
private def wheel2050At16Caps := absTableU 2 24655 wheel2050At16Qs
private theorem wheel2050At16 : p109.wheel.CapTable wheel2050At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24655 wheel2050At16Qs (by decide +kernel)
private def wheel2050At32Qs : List (ℕ×ℕ) := [(22,6673),(58,6677),(0,6685),(1,6687),(3,6688),(5,6690),(6,6693),(1,6695),(23,6696),(16,6701),(23,6705),(3,6712),(17,6714),(7,6717),(5,6720),(0,6724)]
private def wheel2050At32Caps := absTableU 2 24848 wheel2050At32Qs
private theorem wheel2050At32 : p109.wheel.CapTable wheel2050At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24848 wheel2050At32Qs (by decide +kernel)
private def wheel2050At48Qs : List (ℕ×ℕ) := [(18,6725),(17,6726),(4,6730),(6,6732),(1,6735),(16,6736),(14,6737),(3,6741),(8,6743),(7,6745),(4,6748),(7,6749),(14,6753),(10,6758),(3,6762),(2,6763)]
private def wheel2050At48Caps := absTableU 2 25054 wheel2050At48Qs
private theorem wheel2050At48 : p109.wheel.CapTable wheel2050At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25054 wheel2050At48Qs (by decide +kernel)
private def wheel2050At64Qs : List (ℕ×ℕ) := [(16,6765),(1,6770),(1,6771),(10,6772),(11,6773),(0,6775),(10,6776),(19,6780),(10,6784),(1,6787),(12,6788),(1,6789),(4,6790),(6,6791),(5,6794),(9,6796)]
private def wheel2050At64Caps := absTableU 2 25204 wheel2050At64Qs
private theorem wheel2050At64 : p109.wheel.CapTable wheel2050At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25204 wheel2050At64Qs (by decide +kernel)
private def wheel2050At80Qs : List (ℕ×ℕ) := [(2,6799),(1,6800),(2,6801),(3,6802),(3,6803),(1,6804),(1,6805),(4,6806),(6,6807),(0,6808),(4,6809),(10,6811),(13,6814),(17,6818),(7,6821),(0,6823)]
private def wheel2050At80Caps := absTableU 2 25336 wheel2050At80Qs
private theorem wheel2050At80 : p109.wheel.CapTable wheel2050At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25336 wheel2050At80Qs (by decide +kernel)
private def wheel2050At96Qs : List (ℕ×ℕ) := [(1,6824),(2,6825),(13,6826),(9,6830),(0,6832),(1,6833),(6,6834),(9,6835),(10,6839),(1,6841),(1,6842),(4,6843),(2,6845),(9,6846),(2,6849),(4,6850)]
private def wheel2050At96Caps := absTableU 2 25426 wheel2050At96Qs
private theorem wheel2050At96 : p109.wheel.CapTable wheel2050At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25426 wheel2050At96Qs (by decide +kernel)
private def wheel2050At112Qs : List (ℕ×ℕ) := [(1,6852),(2,6853),(1,6854),(30,6855),(2,6859),(8,6860),(23,6862),(1,6864),(21,6865),(9,6867),(3,6870),(7,6872),(14,6873),(7,6875),(3,6877),(21,6878)]
private def wheel2050At112Caps := absTableU 2 25516 wheel2050At112Qs
private theorem wheel2050At112 : p109.wheel.CapTable wheel2050At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25516 wheel2050At112Qs (by decide +kernel)
private def wheel2050At128Qs : List (ℕ×ℕ) := [(10,6883),(17,6885),(31,6888),(2,6897),(0,6900),(1,6901),(0,6902),(16,6903),(3,6906),(1,6907),(8,6908),(5,6912),(27,6915),(16,6920),(11,6923),(6,6924)]
private def wheel2050At128Caps := absTableU 2 25685 wheel2050At128Qs
private theorem wheel2050At128 : p109.wheel.CapTable wheel2050At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25685 wheel2050At128Qs (by decide +kernel)
private def wheel2050At144Qs : List (ℕ×ℕ) := [(11,6925),(4,6927),(14,6928),(11,6931),(0,6935),(4,6936),(5,6937),(12,6939),(1,6942),(12,6943),(5,6946),(20,6947),(18,6951),(0,6958),(11,6959),(6,6961)]
private def wheel2050At144Caps := absTableU 2 25855 wheel2050At144Qs
private theorem wheel2050At144 : p109.wheel.CapTable wheel2050At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 25855 wheel2050At144Qs (by decide +kernel)
private def wheel2050At160Qs : List (ℕ×ℕ) := [(5,6963),(30,6965),(1,6971),(11,6972),(17,6974),(1,6976),(15,6977),(2,6978),(22,6979),(4,6985),(1,6987),(1,6988),(10,6989),(10,6991),(29,6995),(14,6999)]
private def wheel2050At160Caps := absTableU 2 26005 wheel2050At160Qs
private theorem wheel2050At160 : p109.wheel.CapTable wheel2050At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26005 wheel2050At160Qs (by decide +kernel)
private def wheel2050At176Qs : List (ℕ×ℕ) := [(9,7003),(12,7004),(10,7009),(12,7011),(14,7017),(15,7021),(8,7025),(3,7027),(4,7028),(14,7028),(35,7035),(1,7044),(23,7045),(8,7050),(14,7053),(3,7056)]
private def wheel2050At176Caps := absTableU 2 26194 wheel2050At176Qs
private theorem wheel2050At176 : p109.wheel.CapTable wheel2050At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26194 wheel2050At176Qs (by decide +kernel)
private def wheel2050At192Qs : List (ℕ×ℕ) := [(24,7058),(4,7064),(7,7066),(12,7069),(2,7073),(11,7074),(22,7077),(46,7082),(4,7090),(10,7091),(41,7095),(23,7103),(21,7110),(14,7116),(44,7119),(1,7131)]
private def wheel2050At192Caps := absTableU 2 26395 wheel2050At192Qs
private theorem wheel2050At192 : p109.wheel.CapTable wheel2050At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26395 wheel2050At192Qs (by decide +kernel)
private def wheel2050At208Qs : List (ℕ×ℕ) := [(7,7131),(2,7135),(69,7136),(9,7154),(2,7156),(44,7158),(14,7170),(9,7174),(12,7177),(8,7179),(60,7181),(46,7197),(24,7206),(11,7216),(28,7217),(14,7224)]
private def wheel2050At208Caps := absTableU 2 26697 wheel2050At208Qs
private theorem wheel2050At208 : p109.wheel.CapTable wheel2050At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 26697 wheel2050At208Qs (by decide +kernel)
private def wheel2050At224Qs : List (ℕ×ℕ) := [(39,7229),(83,7242),(14,7256),(68,7260),(0,7278)]
private def wheel2050At224Caps := absTableU 2 27072 wheel2050At224Qs
private theorem wheel2050At224 : p109.wheel.CapTable wheel2050At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 27072 wheel2050At224Qs (by decide +kernel)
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
def step2050 := priorityStep (10378814133333333333333347/11980800000000000000000000) (14425820000000000000000019/16640000000000000000000000) 1232633223343000000 237731000000 748963693000000
theorem paid2050 : PrimeHeightJob row job step2050 := by
  have caps : p109.wheel.CapTable C2050 := caps2050
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2050 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2052
def qs2052 : List (ℕ×ℕ) := [(67,6094),(18,6104),(38,6110),(17,6121),(4,6126),(46,6127),(7,6138),(1,6140),(6,6141),(50,6144),(2,6155),(0,6156),(4,6158),(40,6161),(6,6170),(2,6171),(6,6172),(1,6175),(4,6176),(30,6178),(4,6182),(5,6185),(8,6186),(6,6188),(7,6191),(1,6194),(1,6195),(16,6196),(9,6198),(10,6200),(6,6203),(4,6206),(0,6207),(6,6209),(7,6210),(1,6212),(17,6213),(8,6214),(8,6216),(5,6219),(3,6221),(13,6223),(2,6226),(11,6227),(11,6230),(15,6233),(4,6235),(0,6237),(0,6238),(1,6239),(4,6240),(17,6242),(1,6247),(10,6248),(1,6250),(1,6252),(19,6253),(1,6254),(0,6256),(17,6257),(1,6260),(2,6261),(12,6262),(1,6264),(24,6265),(23,6267),(2,6272),(1,6273),(2,6274),(1,6275),(14,6276),(4,6280),(1,6281),(20,6282),(16,6285),(4,6288),(2,6291),(7,6292),(2,6295),(8,6296),(0,6299),(13,6300),(4,6303),(1,6305),(4,6306),(2,6308),(9,6309),(2,6310),(5,6311),(7,6312),(2,6315),(35,6316),(14,6320),(2,6322),(2,6323),(2,6325),(9,6326),(20,6329),(5,6334),(5,6335),(4,6336),(8,6339),(2,6340),(0,6342),(13,6343),(8,6345),(0,6348),(1,6349),(2,6350),(0,6351),(20,6352),(10,6353),(3,6356),(4,6357),(0,6359),(1,6360),(1,6361),(15,6362),(8,6369),(20,6371),(9,6374),(4,6376),(3,6378),(19,6379),(2,6381),(1,6383),(24,6384),(0,6389),(1,6391),(12,6392),(1,6396),(20,6397),(3,6399),(1,6401),(2,6402),(0,6403),(5,6404),(9,6407),(1,6409),(17,6410),(1,6415),(21,6416),(1,6417),(5,6418),(2,6420),(9,6421),(15,6423),(4,6426),(2,6428),(7,6429),(12,6433),(9,6434),(20,6439),(1,6440),(2,6441),(8,6442),(7,6445),(23,6446),(2,6451),(2,6452),(9,6454),(7,6456),(8,6459),(0,6460),(10,6461),(33,6465),(2,6477),(3,6478),(24,6479),(2,6480),(8,6481),(12,6482),(4,6487),(1,6488),(9,6489),(20,6493),(6,6498),(20,6501),(8,6506),(5,6509),(13,6511),(8,6515),(5,6517),(4,6519),(1,6520),(1,6521),(10,6521),(10,6522),(1,6526),(31,6527),(11,6536),(4,6539),(29,6540),(1,6547),(3,6548),(38,6549),(4,6557),(0,6558),(15,6559),(1,6562),(8,6563),(18,6564),(12,6568),(0,6570),(4,6571),(3,6572),(34,6573),(39,6581),(1,6594),(15,6594),(5,6599),(7,6601),(5,6603),(6,6604),(7,6608),(22,6611),(34,6616),(21,6621),(1,6627),(8,6628),(7,6631),(0,6632),(17,6632),(10,6639),(27,6642),(17,6648),(22,6652),(13,6658),(9,6661),(0,6662),(2,6663),(24,6664),(30,6670),(44,6676),(21,6683),(4,6690),(20,6692),(6,6699),(15,6700),(5,6703),(76,6705),(21,6726),(3,6730),(34,6731),(10,6740),(4,6743),(74,6744),(2,6770),(11,6772),(64,6773),(52,6789),(24,6805),(0,6814)]
private def wheel2052At0Qs : List (ℕ×ℕ) := [(67,6094),(18,6104),(38,6110),(17,6121),(4,6126),(46,6127),(7,6138),(1,6140),(6,6141),(50,6144),(2,6155),(0,6156),(4,6158),(40,6161),(6,6170),(2,6171)]
private def wheel2052At0Caps := absTableU 2 22522 wheel2052At0Qs
private theorem wheel2052At0 : p109.wheel.CapTable wheel2052At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22522 wheel2052At0Qs (by decide +kernel)
private def wheel2052At16Qs : List (ℕ×ℕ) := [(6,6172),(1,6175),(4,6176),(30,6178),(4,6182),(5,6185),(8,6186),(6,6188),(7,6191),(1,6194),(1,6195),(16,6196),(9,6198),(10,6200),(6,6203),(4,6206)]
private def wheel2052At16Caps := absTableU 2 22846 wheel2052At16Qs
private theorem wheel2052At16 : p109.wheel.CapTable wheel2052At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22846 wheel2052At16Qs (by decide +kernel)
private def wheel2052At32Qs : List (ℕ×ℕ) := [(0,6207),(6,6209),(7,6210),(1,6212),(17,6213),(8,6214),(8,6216),(5,6219),(3,6221),(13,6223),(2,6226),(11,6227),(11,6230),(15,6233),(4,6235),(0,6237)]
private def wheel2052At32Caps := absTableU 2 22980 wheel2052At32Qs
private theorem wheel2052At32 : p109.wheel.CapTable wheel2052At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22980 wheel2052At32Qs (by decide +kernel)
private def wheel2052At48Qs : List (ℕ×ℕ) := [(0,6238),(1,6239),(4,6240),(17,6242),(1,6247),(10,6248),(1,6250),(1,6252),(19,6253),(1,6254),(0,6256),(17,6257),(1,6260),(2,6261),(12,6262),(1,6264)]
private def wheel2052At48Caps := absTableU 2 23107 wheel2052At48Qs
private theorem wheel2052At48 : p109.wheel.CapTable wheel2052At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23107 wheel2052At48Qs (by decide +kernel)
private def wheel2052At64Qs : List (ℕ×ℕ) := [(24,6265),(23,6267),(2,6272),(1,6273),(2,6274),(1,6275),(14,6276),(4,6280),(1,6281),(20,6282),(16,6285),(4,6288),(2,6291),(7,6292),(2,6295),(8,6296)]
private def wheel2052At64Caps := absTableU 2 23211 wheel2052At64Qs
private theorem wheel2052At64 : p109.wheel.CapTable wheel2052At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23211 wheel2052At64Qs (by decide +kernel)
private def wheel2052At80Qs : List (ℕ×ℕ) := [(0,6299),(13,6300),(4,6303),(1,6305),(4,6306),(2,6308),(9,6309),(2,6310),(5,6311),(7,6312),(2,6315),(35,6316),(14,6320),(2,6322),(2,6323),(2,6325)]
private def wheel2052At80Caps := absTableU 2 23358 wheel2052At80Qs
private theorem wheel2052At80 : p109.wheel.CapTable wheel2052At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23358 wheel2052At80Qs (by decide +kernel)
private def wheel2052At96Qs : List (ℕ×ℕ) := [(9,6326),(20,6329),(5,6334),(5,6335),(4,6336),(8,6339),(2,6340),(0,6342),(13,6343),(8,6345),(0,6348),(1,6349),(2,6350),(0,6351),(20,6352),(10,6353)]
private def wheel2052At96Caps := absTableU 2 23478 wheel2052At96Qs
private theorem wheel2052At96 : p109.wheel.CapTable wheel2052At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23478 wheel2052At96Qs (by decide +kernel)
private def wheel2052At112Qs : List (ℕ×ℕ) := [(3,6356),(4,6357),(0,6359),(1,6360),(1,6361),(15,6362),(8,6369),(20,6371),(9,6374),(4,6376),(3,6378),(19,6379),(2,6381),(1,6383),(24,6384),(0,6389)]
private def wheel2052At112Caps := absTableU 2 23601 wheel2052At112Qs
private theorem wheel2052At112 : p109.wheel.CapTable wheel2052At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23601 wheel2052At112Qs (by decide +kernel)
private def wheel2052At128Qs : List (ℕ×ℕ) := [(1,6391),(12,6392),(1,6396),(20,6397),(3,6399),(1,6401),(2,6402),(0,6403),(5,6404),(9,6407),(1,6409),(17,6410),(1,6415),(21,6416),(1,6417),(5,6418)]
private def wheel2052At128Caps := absTableU 2 23731 wheel2052At128Qs
private theorem wheel2052At128 : p109.wheel.CapTable wheel2052At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23731 wheel2052At128Qs (by decide +kernel)
private def wheel2052At144Qs : List (ℕ×ℕ) := [(2,6420),(9,6421),(15,6423),(4,6426),(2,6428),(7,6429),(12,6433),(9,6434),(20,6439),(1,6440),(2,6441),(8,6442),(7,6445),(23,6446),(2,6451),(2,6452)]
private def wheel2052At144Caps := absTableU 2 23847 wheel2052At144Qs
private theorem wheel2052At144 : p109.wheel.CapTable wheel2052At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23847 wheel2052At144Qs (by decide +kernel)
private def wheel2052At160Qs : List (ℕ×ℕ) := [(9,6454),(7,6456),(8,6459),(0,6460),(10,6461),(33,6465),(2,6477),(3,6478),(24,6479),(2,6480),(8,6481),(12,6482),(4,6487),(1,6488),(9,6489),(20,6493)]
private def wheel2052At160Caps := absTableU 2 23988 wheel2052At160Qs
private theorem wheel2052At160 : p109.wheel.CapTable wheel2052At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23988 wheel2052At160Qs (by decide +kernel)
private def wheel2052At176Qs : List (ℕ×ℕ) := [(6,6498),(20,6501),(8,6506),(5,6509),(13,6511),(8,6515),(5,6517),(4,6519),(1,6520),(1,6521),(10,6521),(10,6522),(1,6526),(31,6527),(11,6536),(4,6539)]
private def wheel2052At176Caps := absTableU 2 24156 wheel2052At176Qs
private theorem wheel2052At176 : p109.wheel.CapTable wheel2052At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24156 wheel2052At176Qs (by decide +kernel)
private def wheel2052At192Qs : List (ℕ×ℕ) := [(29,6540),(1,6547),(3,6548),(38,6549),(4,6557),(0,6558),(15,6559),(1,6562),(8,6563),(18,6564),(12,6568),(0,6570),(4,6571),(3,6572),(34,6573),(39,6581)]
private def wheel2052At192Caps := absTableU 2 24310 wheel2052At192Qs
private theorem wheel2052At192 : p109.wheel.CapTable wheel2052At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24310 wheel2052At192Qs (by decide +kernel)
private def wheel2052At208Qs : List (ℕ×ℕ) := [(1,6594),(15,6594),(5,6599),(7,6601),(5,6603),(6,6604),(7,6608),(22,6611),(34,6616),(21,6621),(1,6627),(8,6628),(7,6631),(0,6632),(17,6632),(10,6639)]
private def wheel2052At208Caps := absTableU 2 24535 wheel2052At208Qs
private theorem wheel2052At208 : p109.wheel.CapTable wheel2052At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24535 wheel2052At208Qs (by decide +kernel)
private def wheel2052At224Qs : List (ℕ×ℕ) := [(27,6642),(17,6648),(22,6652),(13,6658),(9,6661),(0,6662),(2,6663),(24,6664),(30,6670),(44,6676),(21,6683),(4,6690),(20,6692),(6,6699),(15,6700),(5,6703)]
private def wheel2052At224Caps := absTableU 2 24717 wheel2052At224Qs
private theorem wheel2052At224 : p109.wheel.CapTable wheel2052At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24717 wheel2052At224Qs (by decide +kernel)
private def wheel2052At240Qs : List (ℕ×ℕ) := [(76,6705),(21,6726),(3,6730),(34,6731),(10,6740),(4,6743),(74,6744),(2,6770),(11,6772),(64,6773),(52,6789),(24,6805),(0,6814)]
private def wheel2052At240Caps := absTableU 2 24992 wheel2052At240Qs
private theorem wheel2052At240 : p109.wheel.CapTable wheel2052At240Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 24992 wheel2052At240Qs (by decide +kernel)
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
def step2052 := priorityStep (14425820000000000000000019/16640000000000000000000000) (19989166666666666666666693/23040000000000000000000000) 1227889430320000000 237197000000 748403166000000
theorem paid2052 : PrimeHeightJob row job step2052 := by
  have caps : p109.wheel.CapTable C2052 := caps2052
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2052 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2054
def qs2054 : List (ℕ×ℕ) := [(39,5700),(5,5712),(41,5716),(50,5723),(11,5732),(30,5735),(24,5747),(3,5752),(7,5754),(3,5757),(31,5759),(20,5763),(11,5767),(17,5770),(26,5775),(8,5779),(25,5783),(1,5786),(2,5788),(2,5789),(11,5791),(24,5795),(27,5801),(9,5807),(6,5808),(1,5810),(13,5811),(23,5815),(18,5820),(4,5825),(0,5826),(4,5827),(13,5829),(8,5834),(28,5836),(1,5841),(2,5842),(14,5843),(20,5848),(3,5856),(5,5857),(10,5859),(2,5860),(0,5861),(31,5862),(2,5866),(2,5867),(5,5869),(15,5871),(4,5874),(3,5877),(2,5879),(2,5881),(8,5882),(1,5885),(35,5886),(2,5889),(5,5891),(2,5892),(14,5893),(7,5896),(7,5898),(1,5900),(2,5902),(5,5904),(5,5905),(6,5906),(5,5907),(1,5909),(6,5910),(22,5913),(5,5917),(0,5919),(4,5920),(5,5923),(10,5926),(1,5928),(8,5929),(1,5931),(5,5932),(9,5933),(1,5934),(2,5935),(25,5936),(1,5939),(20,5940),(5,5942),(4,5943),(2,5944),(2,5945),(0,5947),(1,5948),(7,5949),(7,5950),(2,5954),(10,5956),(2,5958),(9,5959),(6,5960),(2,5962),(3,5963),(5,5965),(4,5967),(7,5969),(2,5970),(3,5972),(9,5973),(2,5974),(9,5976),(1,5979),(1,5980),(9,5981),(26,5983),(7,5986),(20,5987),(6,5990),(12,5991),(5,5996),(2,5998),(2,5999),(2,6000),(17,6001),(8,6005),(5,6007),(0,6010),(24,6011),(3,6015),(14,6018),(1,6024),(11,6025),(2,6026),(1,6027),(1,6028),(5,6029),(7,6030),(2,6031),(11,6033),(18,6035),(7,6039),(3,6042),(2,6044),(4,6045),(0,6046),(3,6047),(21,6049),(2,6052),(12,6053),(4,6055),(5,6057),(0,6060),(3,6061),(0,6062),(20,6063),(17,6067),(3,6070),(23,6072),(6,6076),(7,6079),(5,6081),(4,6084),(2,6086),(2,6087),(0,6088),(7,6089),(23,6093),(8,6097),(24,6100),(20,6103),(13,6108),(2,6112),(0,6113),(4,6114),(0,6115),(13,6115),(3,6117),(5,6119),(4,6121),(12,6124),(21,6126),(3,6133),(17,6134),(0,6135),(19,6136),(3,6143),(12,6144),(1,6149),(10,6150),(9,6151),(17,6152),(4,6156),(0,6160),(12,6161),(22,6165),(14,6169),(4,6172),(5,6174),(33,6177),(2,6182),(6,6184),(13,6186),(2,6189),(9,6191),(18,6195),(7,6198),(15,6199),(8,6205),(0,6207),(6,6209),(9,6210),(41,6213),(0,6221),(16,6222),(5,6226),(20,6228),(24,6233),(1,6240),(0,6241),(1,6241),(14,6242),(39,6246),(1,6254),(9,6256),(10,6260),(59,6261),(6,6271),(7,6272),(55,6275),(1,6287),(5,6287),(63,6290),(10,6310),(59,6312),(14,6322),(56,6328),(71,6343),(0,6360)]
private def wheel2054At0Qs : List (ℕ×ℕ) := [(39,5700),(5,5712),(41,5716),(50,5723),(11,5732),(30,5735),(24,5747),(3,5752),(7,5754),(3,5757),(31,5759),(20,5763),(11,5767),(17,5770),(26,5775),(8,5779)]
private def wheel2054At0Caps := absTableU 2 20970 wheel2054At0Qs
private theorem wheel2054At0 : p109.wheel.CapTable wheel2054At0Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 20970 wheel2054At0Qs (by decide +kernel)
private def wheel2054At16Qs : List (ℕ×ℕ) := [(25,5783),(1,5786),(2,5788),(2,5789),(11,5791),(24,5795),(27,5801),(9,5807),(6,5808),(1,5810),(13,5811),(23,5815),(18,5820),(4,5825),(0,5826),(4,5827)]
private def wheel2054At16Caps := absTableU 2 21312 wheel2054At16Qs
private theorem wheel2054At16 : p109.wheel.CapTable wheel2054At16Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21312 wheel2054At16Qs (by decide +kernel)
private def wheel2054At32Qs : List (ℕ×ℕ) := [(13,5829),(8,5834),(28,5836),(1,5841),(2,5842),(14,5843),(20,5848),(3,5856),(5,5857),(10,5859),(2,5860),(0,5861),(31,5862),(2,5866),(2,5867),(5,5869)]
private def wheel2054At32Caps := absTableU 2 21498 wheel2054At32Qs
private theorem wheel2054At32 : p109.wheel.CapTable wheel2054At32Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21498 wheel2054At32Qs (by decide +kernel)
private def wheel2054At48Qs : List (ℕ×ℕ) := [(15,5871),(4,5874),(3,5877),(2,5879),(2,5881),(8,5882),(1,5885),(35,5886),(2,5889),(5,5891),(2,5892),(14,5893),(7,5896),(7,5898),(1,5900),(2,5902)]
private def wheel2054At48Caps := absTableU 2 21660 wheel2054At48Qs
private theorem wheel2054At48 : p109.wheel.CapTable wheel2054At48Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21660 wheel2054At48Qs (by decide +kernel)
private def wheel2054At64Qs : List (ℕ×ℕ) := [(5,5904),(5,5905),(6,5906),(5,5907),(1,5909),(6,5910),(22,5913),(5,5917),(0,5919),(4,5920),(5,5923),(10,5926),(1,5928),(8,5929),(1,5931),(5,5932)]
private def wheel2054At64Caps := absTableU 2 21786 wheel2054At64Qs
private theorem wheel2054At64 : p109.wheel.CapTable wheel2054At64Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21786 wheel2054At64Qs (by decide +kernel)
private def wheel2054At80Qs : List (ℕ×ℕ) := [(9,5933),(1,5934),(2,5935),(25,5936),(1,5939),(20,5940),(5,5942),(4,5943),(2,5944),(2,5945),(0,5947),(1,5948),(7,5949),(7,5950),(2,5954),(10,5956)]
private def wheel2054At80Caps := absTableU 2 21891 wheel2054At80Qs
private theorem wheel2054At80 : p109.wheel.CapTable wheel2054At80Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 21891 wheel2054At80Qs (by decide +kernel)
private def wheel2054At96Qs : List (ℕ×ℕ) := [(2,5958),(9,5959),(6,5960),(2,5962),(3,5963),(5,5965),(4,5967),(7,5969),(2,5970),(3,5972),(9,5973),(2,5974),(9,5976),(1,5979),(1,5980),(9,5981)]
private def wheel2054At96Caps := absTableU 2 22005 wheel2054At96Qs
private theorem wheel2054At96 : p109.wheel.CapTable wheel2054At96Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22005 wheel2054At96Qs (by decide +kernel)
private def wheel2054At112Qs : List (ℕ×ℕ) := [(26,5983),(7,5986),(20,5987),(6,5990),(12,5991),(5,5996),(2,5998),(2,5999),(2,6000),(17,6001),(8,6005),(5,6007),(0,6010),(24,6011),(3,6015),(14,6018)]
private def wheel2054At112Caps := absTableU 2 22095 wheel2054At112Qs
private theorem wheel2054At112 : p109.wheel.CapTable wheel2054At112Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22095 wheel2054At112Qs (by decide +kernel)
private def wheel2054At128Qs : List (ℕ×ℕ) := [(1,6024),(11,6025),(2,6026),(1,6027),(1,6028),(5,6029),(7,6030),(2,6031),(11,6033),(18,6035),(7,6039),(3,6042),(2,6044),(4,6045),(0,6046),(3,6047)]
private def wheel2054At128Caps := absTableU 2 22264 wheel2054At128Qs
private theorem wheel2054At128 : p109.wheel.CapTable wheel2054At128Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22264 wheel2054At128Qs (by decide +kernel)
private def wheel2054At144Qs : List (ℕ×ℕ) := [(21,6049),(2,6052),(12,6053),(4,6055),(5,6057),(0,6060),(3,6061),(0,6062),(20,6063),(17,6067),(3,6070),(23,6072),(6,6076),(7,6079),(5,6081),(4,6084)]
private def wheel2054At144Caps := absTableU 2 22358 wheel2054At144Qs
private theorem wheel2054At144 : p109.wheel.CapTable wheel2054At144Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22358 wheel2054At144Qs (by decide +kernel)
private def wheel2054At160Qs : List (ℕ×ℕ) := [(2,6086),(2,6087),(0,6088),(7,6089),(23,6093),(8,6097),(24,6100),(20,6103),(13,6108),(2,6112),(0,6113),(4,6114),(0,6115),(13,6115),(3,6117),(5,6119)]
private def wheel2054At160Caps := absTableU 2 22506 wheel2054At160Qs
private theorem wheel2054At160 : p109.wheel.CapTable wheel2054At160Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22506 wheel2054At160Qs (by decide +kernel)
private def wheel2054At176Qs : List (ℕ×ℕ) := [(4,6121),(12,6124),(21,6126),(3,6133),(17,6134),(0,6135),(19,6136),(3,6143),(12,6144),(1,6149),(10,6150),(9,6151),(17,6152),(4,6156),(0,6160),(12,6161)]
private def wheel2054At176Caps := absTableU 2 22648 wheel2054At176Qs
private theorem wheel2054At176 : p109.wheel.CapTable wheel2054At176Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22648 wheel2054At176Qs (by decide +kernel)
private def wheel2054At192Qs : List (ℕ×ℕ) := [(22,6165),(14,6169),(4,6172),(5,6174),(33,6177),(2,6182),(6,6184),(13,6186),(2,6189),(9,6191),(18,6195),(7,6198),(15,6199),(8,6205),(0,6207),(6,6209)]
private def wheel2054At192Caps := absTableU 2 22808 wheel2054At192Qs
private theorem wheel2054At192 : p109.wheel.CapTable wheel2054At192Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22808 wheel2054At192Qs (by decide +kernel)
private def wheel2054At208Qs : List (ℕ×ℕ) := [(9,6210),(41,6213),(0,6221),(16,6222),(5,6226),(20,6228),(24,6233),(1,6240),(0,6241),(1,6241),(14,6242),(39,6246),(1,6254),(9,6256),(10,6260),(59,6261)]
private def wheel2054At208Caps := absTableU 2 22988 wheel2054At208Qs
private theorem wheel2054At208 : p109.wheel.CapTable wheel2054At208Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 22988 wheel2054At208Qs (by decide +kernel)
private def wheel2054At224Qs : List (ℕ×ℕ) := [(6,6271),(7,6272),(55,6275),(1,6287),(5,6287),(63,6290),(10,6310),(59,6312),(14,6322),(56,6328),(71,6343),(0,6360)]
private def wheel2054At224Caps := absTableU 2 23253 wheel2054At224Qs
private theorem wheel2054At224 : p109.wheel.CapTable wheel2054At224Caps :=
  QuotientTable.SharedBounds.priceTable p109 2 QuotientTable.SharedP109U2.sound 23253 wheel2054At224Qs (by decide +kernel)
def C2054 : List (ℕ×ℕ) := [wheel2054At0Caps,wheel2054At16Caps,wheel2054At32Caps,wheel2054At48Caps,wheel2054At64Caps,wheel2054At80Caps,wheel2054At96Caps,wheel2054At112Caps,wheel2054At128Caps,wheel2054At144Caps,wheel2054At160Caps,wheel2054At176Caps,wheel2054At192Caps,wheel2054At208Caps,wheel2054At224Caps].flatten
private theorem caps2054 : p109.wheel.CapTable C2054 := by
  intro item member
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def step2054 := priorityStep (19989166666666666666666693/23040000000000000000000000) (65013393333333333333333419/74880000000000000000000000) 1224450166145000000 236665000000 747843478000000
theorem paid2054 : PrimeHeightJob row job step2054 := by
  have caps : p109.wheel.CapTable C2054 := caps2054
  exact RowWheel.cap_paid (domain:=p109.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2054 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux213LightWAt1912t2302Part8
end
section
namespace ClosedCusp.Aux213LightWAt1912t2302Part9
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow27At7Over125Curve13Over10Window213To214Span6Stop780 Aux213WheelTails
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
-- Physical step 2056
def qs2056 : List (ℕ×ℕ) := [(56,5336),(2,5351),(46,5352),(14,5366),(33,5369),(14,5378),(22,5380),(17,5386),(2,5392),(1,5394),(7,5395),(21,5398),(3,5405),(2,5406),(5,5407),(23,5409),(4,5412),(9,5414),(12,5416),(1,5419),(7,5420),(4,5424),(1,5425),(6,5426),(17,5428),(2,5429),(17,5431),(3,5434),(6,5435),(3,5438),(14,5439),(22,5440),(0,5443),(10,5444),(1,5447),(11,5448),(8,5450),(0,5453),(5,5454),(19,5457),(9,5462),(3,5465),(1,5467),(0,5468),(16,5469),(0,5475),(35,5477),(7,5481),(2,5482),(0,5483),(2,5484),(10,5485),(23,5489),(2,5493),(2,5494),(11,5496),(5,5498),(23,5499),(3,5504),(4,5506),(2,5507),(5,5508),(2,5511),(11,5513),(1,5514),(2,5516),(3,5517),(23,5519),(6,5522),(1,5525),(2,5526),(0,5527),(13,5528),(5,5530),(0,5531),(14,5532),(1,5533),(0,5534),(1,5535),(6,5536),(4,5538),(12,5539),(1,5543),(3,5544),(3,5545),(10,5547),(6,5549),(9,5550),(4,5551),(7,5555),(3,5557),(15,5559),(1,5562),(2,5563),(1,5564),(2,5565),(1,5566),(0,5567),(1,5568),(16,5569),(3,5570),(10,5571),(6,5572),(5,5573),(14,5575),(1,5577),(1,5578),(4,5579),(14,5581),(7,5584),(1,5587),(1,5588),(1,5589),(0,5590),(0,5591),(8,5592),(7,5594),(8,5595),(12,5597),(5,5600),(2,5602),(1,5604),(1,5605),(7,5606),(1,5608),(0,5609),(16,5611),(1,5613),(6,5614),(17,5616),(6,5618),(1,5620),(5,5621),(14,5622),(1,5625),(4,5626),(1,5629),(10,5630),(3,5631),(10,5632),(7,5636),(14,5639),(4,5640),(0,5641),(7,5642),(5,5646),(17,5647),(3,5650),(18,5651),(1,5654),(16,5655),(9,5659),(4,5661),(6,5662),(11,5666),(4,5669),(4,5670),(6,5672),(18,5673),(10,5676),(10,5679),(10,5683),(1,5685),(24,5686),(5,5688),(7,5690),(1,5691),(1,5692),(5,5693),(4,5695),(2,5698),(4,5699),(1,5700),(1,5701),(2,5703),(4,5704),(13,5706),(23,5711),(1,5717),(20,5719),(8,5721),(3,5723),(3,5724),(0,5725),(0,5725),(4,5726),(7,5728),(9,5729),(30,5733),(0,5736),(6,5737),(3,5739),(4,5739),(3,5742),(11,5744),(1,5749),(7,5750),(28,5751),(11,5758),(20,5763),(19,5767),(2,5771),(7,5772),(0,5773),(15,5773),(4,5778),(38,5779),(3,5786),(12,5788),(1,5790),(12,5791),(7,5793),(11,5798),(4,5802),(10,5803),(8,5806),(9,5808),(14,5810),(15,5813),(6,5816),(7,5819),(4,5821),(33,5822),(8,5830),(15,5832),(0,5837),(13,5838),(36,5841),(3,5849),(10,5851),(45,5854),(18,5868),(24,5870),(15,5878),(1,5881),(2,5883),(19,5884),(63,5893),(1,5903),(37,5904),(5,5914),(6,5916),(14,5919),(65,5922),(55,5941),(10,5949),(0,5951)]
def C2056 := absTableU 2 19531 qs2056
def step2056 := priorityStep (65013393333333333333333419/74880000000000000000000000) (86749326666666666666666781/99840000000000000000000000) 1221905140962000000 236135000000 747284626000000
theorem paid2056 : PrimeHeightJob row job step2056 := by
  have caps : p97.wheel.CapTable C2056 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19531 qs2056 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2056 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2058
def qs2058 : List (ℕ×ℕ) := [(61,4989),(5,5004),(42,5005),(8,5017),(10,5020),(36,5023),(2,5031),(12,5032),(16,5036),(4,5040),(3,5044),(2,5046),(17,5047),(13,5054),(14,5058),(5,5060),(20,5062),(3,5065),(0,5067),(15,5068),(0,5071),(4,5072),(6,5073),(11,5076),(9,5080),(1,5083),(1,5084),(24,5085),(4,5087),(3,5088),(10,5090),(2,5092),(0,5093),(14,5094),(1,5097),(4,5098),(30,5099),(2,5105),(6,5106),(1,5108),(13,5109),(30,5113),(5,5116),(5,5119),(1,5121),(7,5122),(7,5125),(0,5126),(20,5127),(1,5133),(0,5134),(2,5135),(8,5137),(1,5139),(17,5140),(5,5142),(5,5144),(0,5145),(7,5146),(0,5147),(4,5148),(5,5149),(2,5152),(0,5154),(7,5155),(8,5156),(3,5157),(3,5159),(13,5160),(13,5161),(6,5163),(2,5165),(9,5166),(0,5167),(3,5168),(2,5169),(1,5170),(0,5171),(16,5172),(3,5178),(7,5180),(14,5182),(3,5184),(7,5186),(2,5187),(0,5188),(10,5189),(3,5191),(4,5193),(0,5194),(2,5195),(4,5196),(12,5198),(4,5199),(14,5201),(1,5203),(6,5205),(1,5207),(7,5208),(5,5210),(7,5211),(2,5213),(0,5214),(13,5215),(5,5217),(1,5219),(6,5220),(3,5222),(1,5223),(1,5224),(19,5225),(2,5229),(5,5230),(20,5231),(5,5234),(2,5235),(4,5236),(5,5237),(11,5238),(5,5242),(6,5244),(12,5246),(1,5250),(5,5251),(14,5252),(6,5253),(9,5256),(11,5257),(3,5262),(10,5263),(14,5265),(3,5269),(3,5270),(14,5271),(12,5273),(4,5276),(4,5277),(4,5278),(8,5279),(2,5282),(11,5283),(7,5287),(12,5291),(2,5294),(0,5295),(1,5296),(33,5297),(4,5305),(4,5306),(6,5308),(19,5310),(1,5313),(2,5314),(13,5316),(6,5318),(7,5321),(2,5323),(11,5324),(6,5325),(0,5326),(2,5328),(14,5329),(9,5335),(6,5337),(16,5338),(19,5343),(1,5347),(8,5348),(3,5351),(9,5353),(3,5356),(1,5358),(6,5359),(8,5362),(3,5363),(10,5364),(11,5367),(8,5368),(28,5371),(15,5379),(1,5381),(2,5382),(9,5384),(4,5384),(0,5386),(1,5387),(15,5388),(3,5393),(7,5395),(12,5398),(7,5400),(4,5404),(2,5406),(5,5407),(8,5409),(19,5411),(8,5414),(0,5416),(0,5416),(14,5417),(1,5421),(36,5423),(3,5429),(23,5432),(1,5436),(20,5437),(2,5440),(9,5441),(9,5442),(8,5443),(30,5446),(9,5456),(24,5460),(0,5466),(2,5467),(4,5469),(0,5472),(24,5473),(42,5480),(17,5487),(9,5491),(16,5492),(25,5497),(6,5501),(39,5504),(20,5518),(17,5521),(11,5528),(30,5529),(61,5537),(60,5552),(0,5570)]
def C2058 := absTableU 2 18175 qs2058
def step2058 := priorityStep (86749326666666666666666781/99840000000000000000000000) (26044238666666666666666701/29952000000000000000000000) 1217869569671000000 235606000000 746726609000000
theorem paid2058 : PrimeHeightJob row job step2058 := by
  have caps : p97.wheel.CapTable C2058 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18175 qs2058 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2058 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2060
def qs2060 : List (ℕ×ℕ) := [(40,4671),(21,4683),(16,4689),(3,4696),(52,4698),(8,4706),(11,4708),(45,4711),(16,4721),(1,4724),(0,4726),(13,4727),(19,4731),(13,4734),(33,4740),(4,4746),(5,4748),(8,4751),(8,4753),(1,4758),(25,4759),(18,4765),(16,4769),(11,4772),(1,4776),(5,4777),(3,4778),(19,4781),(5,4785),(2,4787),(20,4789),(4,4790),(9,4792),(12,4796),(1,4797),(0,4798),(10,4799),(2,4802),(2,4803),(15,4804),(13,4810),(6,4814),(6,4815),(9,4816),(4,4819),(2,4820),(3,4821),(3,4822),(13,4823),(24,4827),(2,4831),(2,4832),(7,4834),(8,4835),(2,4836),(6,4838),(11,4839),(5,4842),(1,4846),(2,4847),(0,4848),(1,4850),(9,4851),(13,4853),(0,4858),(10,4859),(0,4861),(4,4862),(10,4864),(2,4866),(1,4867),(4,4868),(2,4871),(11,4872),(0,4873),(1,4874),(17,4875),(2,4878),(2,4879),(0,4880),(2,4881),(4,4882),(0,4883),(14,4884),(1,4887),(3,4888),(5,4889),(4,4891),(5,4892),(14,4894),(2,4897),(3,4899),(13,4900),(0,4901),(5,4902),(5,4903),(1,4904),(6,4905),(13,4906),(10,4907),(2,4913),(8,4915),(7,4916),(2,4917),(1,4919),(3,4920),(1,4922),(12,4923),(5,4924),(1,4925),(7,4926),(6,4930),(5,4932),(14,4934),(2,4935),(12,4936),(3,4938),(1,4940),(7,4941),(2,4943),(17,4944),(3,4948),(1,4950),(6,4951),(19,4952),(0,4954),(16,4955),(26,4956),(2,4965),(0,4966),(8,4967),(20,4969),(1,4971),(0,4972),(7,4973),(2,4976),(11,4977),(17,4980),(10,4983),(3,4985),(5,4986),(3,4988),(1,4989),(17,4991),(9,4994),(7,4996),(2,5001),(5,5002),(9,5003),(4,5004),(5,5004),(14,5005),(0,5009),(3,5010),(7,5012),(1,5014),(12,5015),(2,5017),(47,5018),(2,5029),(0,5030),(1,5031),(2,5031),(23,5032),(5,5039),(1,5040),(2,5043),(6,5044),(7,5047),(8,5052),(12,5053),(22,5057),(9,5062),(14,5063),(0,5067),(13,5068),(1,5070),(0,5071),(8,5072),(2,5075),(8,5076),(0,5079),(53,5080),(1,5091),(13,5092),(9,5095),(16,5097),(8,5101),(4,5103),(14,5104),(40,5107),(26,5115),(2,5124),(7,5125),(17,5126),(2,5131),(2,5132),(49,5134),(44,5147),(10,5160),(2,5161),(20,5161),(32,5165),(55,5175),(54,5190),(1,5202),(0,5203)]
def C2060 := absTableU 2 16930 qs2060
def step2060 := priorityStep (26044238666666666666666701/29952000000000000000000000) (260636793333333333333333677/299520000000000000000000000) 1214979527477000000 235079000000 746169424000000
theorem paid2060 : PrimeHeightJob row job step2060 := by
  have caps : p97.wheel.CapTable C2060 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16930 qs2060 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2060 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2062
def qs2062 : List (ℕ×ℕ) := [(39,4367),(11,4379),(31,4381),(1,4390),(18,4391),(16,4396),(13,4402),(18,4404),(8,4410),(2,4411),(7,4412),(9,4414),(21,4418),(2,4423),(0,4424),(27,4425),(14,4431),(8,4433),(15,4435),(6,4437),(10,4439),(1,4445),(14,4446),(10,4449),(3,4450),(23,4451),(8,4456),(11,4457),(2,4459),(7,4461),(5,4463),(5,4465),(13,4468),(5,4473),(1,4475),(4,4476),(9,4477),(19,4482),(2,4483),(4,4484),(3,4485),(2,4486),(4,4488),(16,4490),(10,4494),(8,4496),(3,4500),(5,4502),(3,4506),(27,4507),(6,4508),(1,4509),(1,4510),(3,4511),(2,4513),(4,4514),(10,4515),(1,4518),(9,4519),(22,4520),(6,4523),(7,4525),(4,4527),(1,4528),(2,4529),(1,4530),(0,4531),(13,4532),(3,4536),(4,4538),(3,4539),(11,4540),(4,4542),(4,4543),(2,4544),(9,4545),(23,4549),(2,4552),(2,4553),(5,4554),(6,4555),(1,4558),(2,4559),(9,4560),(5,4563),(4,4564),(6,4567),(10,4568),(2,4569),(9,4570),(8,4573),(1,4576),(0,4577),(14,4578),(2,4582),(4,4583),(0,4585),(1,4586),(11,4587),(2,4589),(9,4590),(1,4592),(8,4593),(0,4595),(16,4596),(5,4598),(3,4601),(7,4602),(15,4603),(4,4607),(2,4609),(5,4610),(2,4611),(1,4613),(11,4614),(2,4619),(6,4620),(11,4621),(8,4622),(3,4625),(1,4626),(12,4627),(7,4628),(7,4632),(3,4633),(0,4634),(1,4635),(11,4636),(3,4637),(13,4640),(5,4643),(0,4645),(16,4646),(0,4650),(1,4651),(3,4652),(20,4653),(2,4659),(13,4662),(2,4664),(17,4665),(4,4666),(2,4669),(13,4670),(19,4671),(0,4675),(8,4676),(1,4680),(3,4681),(4,4682),(2,4683),(13,4684),(12,4688),(6,4693),(1,4695),(0,4696),(5,4697),(19,4700),(20,4702),(8,4705),(0,4706),(9,4707),(9,4709),(17,4711),(11,4714),(0,4716),(7,4717),(3,4718),(21,4720),(10,4726),(4,4729),(18,4732),(2,4734),(8,4735),(1,4739),(5,4740),(11,4743),(15,4745),(4,4746),(14,4748),(10,4753),(3,4759),(20,4761),(14,4764),(4,4767),(10,4769),(14,4771),(24,4775),(10,4782),(4,4786),(30,4787),(7,4793),(7,4796),(21,4797),(29,4803),(23,4814),(27,4817),(0,4826),(33,4826),(16,4833),(51,4836),(37,4856),(14,4866),(0,4873)]
def C2062 := absTableU 2 15746 qs2062
def step2062 := priorityStep (260636793333333333333333677/299520000000000000000000000) (10867966666666666666666681/12480000000000000000000000) 1210616876015000000 234553000000 745613070000000
theorem paid2062 : PrimeHeightJob row job step2062 := by
  have caps : p97.wheel.CapTable C2062 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15746 qs2062 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2062 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2064
def qs2064 : List (ℕ×ℕ) := [(49,4087),(18,4098),(7,4105),(29,4109),(8,4118),(20,4120),(19,4124),(14,4130),(21,4134),(6,4141),(4,4143),(17,4144),(2,4150),(6,4152),(17,4153),(1,4157),(5,4158),(20,4161),(0,4163),(7,4164),(17,4167),(2,4170),(15,4171),(1,4173),(2,4174),(14,4175),(2,4178),(9,4180),(1,4184),(6,4185),(14,4187),(16,4189),(7,4194),(1,4195),(4,4196),(0,4198),(9,4199),(1,4202),(1,4203),(0,4204),(16,4205),(0,4207),(4,4208),(1,4212),(12,4214),(8,4215),(0,4217),(1,4218),(1,4219),(13,4220),(5,4222),(2,4224),(11,4225),(1,4227),(7,4228),(2,4229),(1,4230),(5,4231),(1,4233),(4,4234),(16,4236),(2,4237),(1,4238),(0,4239),(5,4240),(11,4241),(7,4242),(0,4244),(1,4245),(0,4246),(8,4247),(4,4249),(2,4251),(1,4252),(2,4253),(12,4254),(9,4256),(4,4257),(0,4258),(1,4259),(21,4260),(1,4263),(6,4264),(4,4266),(0,4268),(19,4269),(6,4271),(7,4273),(6,4274),(10,4276),(0,4277),(2,4278),(3,4279),(0,4281),(12,4282),(1,4284),(17,4285),(2,4290),(8,4291),(8,4295),(0,4298),(13,4299),(4,4301),(0,4302),(2,4303),(3,4304),(5,4305),(8,4306),(5,4309),(1,4310),(17,4311),(1,4313),(16,4314),(2,4318),(10,4319),(17,4323),(5,4329),(6,4330),(1,4332),(2,4334),(17,4335),(12,4340),(19,4342),(2,4345),(11,4346),(2,4349),(8,4350),(6,4352),(11,4355),(10,4358),(1,4360),(6,4361),(9,4364),(7,4367),(0,4368),(4,4369),(1,4371),(3,4372),(2,4374),(23,4375),(8,4380),(17,4381),(13,4386),(1,4390),(2,4391),(1,4392),(3,4392),(6,4393),(2,4395),(4,4396),(25,4398),(27,4404),(2,4411),(7,4412),(1,4414),(1,4415),(1,4416),(1,4417),(1,4418),(10,4418),(3,4420),(9,4422),(0,4424),(18,4425),(21,4430),(7,4432),(16,4434),(8,4437),(3,4439),(1,4441),(4,4443),(16,4445),(10,4449),(14,4450),(21,4453),(9,4457),(2,4459),(27,4460),(2,4469),(4,4471),(8,4473),(11,4477),(33,4481),(0,4486),(19,4488),(26,4492),(0,4501),(1,4502),(45,4504),(14,4511),(32,4516),(15,4523),(32,4524),(47,4536),(0,4547)]
def C2064 := absTableU 2 14671 qs2064
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1207417938377000000 234029000000 745057546000000
theorem paid2064 : PrimeHeightJob row job step2064 := by
  have caps : p97.wheel.CapTable C2064 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14671 qs2064 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2066
def qs2066 : List (ℕ×ℕ) := [(21,3820),(25,3824),(22,3830),(8,3836),(9,3837),(10,3840),(7,3843),(12,3846),(8,3847),(12,3851),(5,3855),(1,3856),(12,3857),(10,3860),(3,3861),(2,3863),(23,3864),(10,3869),(3,3871),(6,3873),(28,3875),(1,3878),(3,3880),(2,3881),(4,3882),(16,3884),(6,3888),(3,3891),(26,3892),(4,3896),(1,3897),(2,3898),(3,3899),(2,3900),(5,3901),(1,3904),(27,3905),(2,3911),(5,3912),(2,3913),(3,3915),(11,3916),(2,3918),(17,3920),(1,3922),(10,3923),(3,3926),(2,3928),(7,3929),(7,3932),(1,3933),(1,3934),(7,3935),(6,3937),(0,3940),(0,3941),(8,3942),(11,3943),(1,3944),(2,3945),(0,3946),(10,3947),(4,3950),(2,3951),(1,3953),(1,3954),(23,3955),(0,3958),(4,3959),(6,3960),(4,3961),(0,3962),(16,3963),(2,3966),(0,3967),(5,3968),(1,3969),(7,3970),(1,3972),(1,3973),(6,3974),(7,3975),(6,3976),(2,3979),(14,3980),(3,3983),(12,3985),(0,3986),(1,3987),(8,3988),(0,3990),(1,3991),(2,3992),(9,3993),(5,3996),(11,3998),(13,3999),(2,4003),(9,4004),(1,4006),(11,4007),(0,4010),(1,4011),(2,4012),(8,4014),(2,4017),(0,4018),(10,4019),(1,4021),(5,4022),(1,4024),(2,4025),(22,4026),(3,4030),(2,4031),(4,4032),(14,4034),(1,4038),(5,4039),(3,4040),(5,4041),(6,4042),(4,4043),(4,4044),(6,4045),(0,4046),(17,4047),(1,4050),(5,4051),(0,4052),(5,4053),(5,4055),(2,4056),(4,4058),(3,4059),(8,4062),(10,4064),(3,4065),(16,4066),(4,4068),(7,4071),(10,4073),(8,4074),(1,4075),(12,4076),(3,4079),(8,4080),(5,4083),(1,4085),(10,4086),(6,4090),(7,4091),(19,4093),(1,4095),(11,4096),(8,4101),(3,4105),(4,4105),(2,4106),(21,4109),(2,4114),(1,4115),(0,4116),(1,4117),(0,4118),(7,4119),(8,4120),(20,4121),(5,4126),(0,4128),(5,4128),(7,4131),(4,4133),(6,4134),(3,4135),(7,4138),(3,4140),(10,4142),(0,4144),(2,4146),(28,4147),(7,4154),(6,4155),(0,4158),(4,4159),(14,4161),(6,4162),(1,4164),(5,4165),(35,4167),(2,4173),(20,4174),(3,4180),(4,4182),(5,4183),(4,4186),(15,4188),(27,4190),(30,4197),(5,4206),(1,4209),(4,4211),(20,4215),(16,4217),(6,4221),(32,4224),(3,4232),(6,4233),(44,4236),(3,4244),(40,4244),(0,4257)]
def C2066 := absTableU 2 13606 qs2066
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1202686408949000000 233507000000 744502848000000
theorem paid2066 : PrimeHeightJob row job step2066 := by
  have caps : p97.wheel.CapTable C2066 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13606 qs2066 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2068
def qs2068 : List (ℕ×ℕ) := [(30,3575),(5,3583),(29,3584),(1,3591),(5,3592),(31,3594),(2,3601),(1,3602),(23,3603),(1,3611),(11,3612),(14,3614),(1,3617),(9,3618),(1,3620),(1,3621),(8,3622),(16,3625),(4,3627),(9,3629),(0,3631),(16,3632),(11,3636),(0,3637),(5,3638),(0,3639),(1,3640),(4,3641),(5,3643),(17,3645),(0,3649),(2,3650),(6,3651),(22,3653),(1,3656),(3,3657),(4,3659),(15,3660),(5,3663),(10,3664),(2,3666),(0,3667),(10,3668),(0,3669),(7,3670),(8,3672),(11,3675),(0,3678),(2,3679),(4,3680),(18,3681),(5,3685),(1,3687),(2,3688),(0,3690),(13,3692),(8,3695),(0,3697),(5,3698),(7,3700),(3,3701),(7,3702),(2,3704),(2,3705),(0,3706),(13,3707),(2,3709),(9,3711),(1,3712),(4,3713),(3,3714),(5,3715),(0,3717),(8,3718),(1,3720),(4,3721),(2,3723),(1,3725),(2,3726),(10,3727),(2,3728),(0,3729),(2,3730),(1,3731),(0,3732),(15,3733),(6,3735),(2,3736),(0,3737),(14,3738),(4,3741),(2,3743),(3,3744),(1,3746),(0,3747),(8,3748),(7,3749),(2,3751),(12,3752),(1,3753),(2,3754),(5,3755),(3,3756),(5,3758),(1,3759),(12,3760),(2,3762),(2,3763),(8,3764),(1,3766),(2,3767),(14,3768),(0,3772),(1,3773),(16,3774),(6,3776),(2,3778),(3,3779),(1,3781),(9,3782),(10,3785),(6,3789),(1,3790),(1,3791),(1,3792),(9,3793),(10,3797),(1,3799),(4,3800),(14,3801),(1,3804),(4,3805),(2,3807),(12,3808),(7,3810),(0,3812),(5,3813),(4,3815),(5,3816),(3,3817),(1,3820),(6,3821),(12,3822),(5,3824),(8,3826),(10,3828),(1,3830),(9,3831),(4,3832),(1,3833),(1,3834),(0,3834),(0,3835),(8,3836),(8,3837),(0,3839),(10,3840),(5,3843),(16,3845),(2,3848),(1,3849),(1,3850),(12,3851),(2,3855),(4,3856),(2,3857),(3,3858),(16,3859),(2,3861),(0,3862),(6,3863),(4,3866),(14,3866),(14,3869),(4,3873),(1,3874),(28,3875),(1,3878),(6,3880),(4,3882),(6,3884),(16,3886),(3,3891),(7,3892),(28,3893),(6,3899),(3,3901),(11,3904),(1,3906),(26,3907),(0,3913),(5,3914),(33,3916),(8,3923),(17,3925),(7,3932),(4,3933),(9,3936),(30,3939),(17,3946),(22,3951),(26,3957),(14,3963),(40,3965),(0,3976)]
def C2068 := absTableU 2 12678 qs2068
def step2068 := priorityStep (130610006666666666666666839/149760000000000000000000000) (5809209333333333333333341/6656000000000000000000000) 1199147164652000000 232986000000 743948976000000
theorem paid2068 : PrimeHeightJob row job step2068 := by
  have caps : p97.wheel.CapTable C2068 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12678 qs2068 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2068 rfl (by decide +kernel) (by decide +kernel)
-- Physical step 2070
def qs2070 : List (ℕ×ℕ) := [(18,3345),(7,3351),(30,3353),(4,3357),(9,3358),(18,3362),(18,3368),(8,3370),(14,3371),(6,3377),(2,3378),(4,3379),(3,3381),(12,3382),(12,3388),(9,3389),(7,3392),(8,3394),(11,3397),(6,3399),(2,3402),(4,3403),(0,3404),(1,3405),(14,3406),(8,3410),(3,3411),(4,3412),(2,3413),(2,3414),(32,3415),(0,3418),(2,3419),(1,3420),(6,3421),(4,3423),(6,3425),(4,3427),(9,3429),(1,3432),(3,3433),(6,3434),(2,3435),(6,3436),(2,3439),(2,3440),(9,3441),(10,3443),(9,3444),(22,3447),(3,3448),(10,3450),(8,3453),(5,3454),(4,3456),(1,3457),(1,3458),(18,3459),(1,3463),(3,3464),(0,3467),(6,3468),(0,3469),(3,3470),(4,3471),(4,3472),(7,3473),(6,3476),(0,3478),(1,3479),(0,3480),(10,3481),(2,3484),(8,3485),(3,3489),(1,3490),(1,3491),(0,3492),(1,3493),(3,3494),(5,3496),(12,3498),(6,3499),(1,3500),(4,3501),(7,3502),(7,3504),(2,3507),(5,3508),(1,3509),(2,3510),(2,3511),(14,3513),(2,3514),(1,3516),(1,3517),(1,3518),(2,3519),(9,3520),(5,3522),(1,3523),(2,3524),(4,3525),(7,3527),(1,3529),(8,3530),(1,3532),(1,3533),(1,3534),(5,3535),(6,3536),(1,3537),(1,3538),(1,3539),(5,3540),(1,3541),(2,3542),(20,3543),(0,3545),(4,3546),(1,3547),(2,3548),(7,3549),(1,3550),(6,3551),(4,3553),(5,3554),(1,3557),(7,3558),(4,3560),(14,3562),(0,3566),(1,3567),(20,3568),(2,3571),(8,3572),(0,3573),(4,3574),(1,3575),(4,3577),(1,3578),(0,3579),(1,3580),(1,3580),(22,3581),(5,3584),(1,3585),(0,3586),(1,3587),(24,3587),(1,3593),(1,3594),(5,3595),(0,3596),(11,3596),(0,3597),(1,3598),(7,3599),(2,3601),(7,3602),(1,3606),(15,3607),(11,3611),(1,3613),(3,3614),(2,3615),(5,3616),(3,3616),(11,3618),(7,3621),(6,3624),(17,3626),(17,3629),(0,3633),(1,3634),(4,3634),(13,3635),(0,3637),(5,3638),(0,3639),(7,3640),(11,3644),(11,3646),(12,3650),(0,3654),(8,3655),(11,3655),(15,3657),(8,3662),(14,3663),(13,3665),(14,3669),(5,3673),(2,3675),(13,3676),(31,3681),(1,3689),(3,3690),(37,3693),(0,3702),(36,3702),(11,3712),(25,3714),(0,3723)]
def C2070 := absTableU 2 11796 qs2070
def step2070 := priorityStep (5809209333333333333333341/6656000000000000000000000) (65402206666666666666666753/74880000000000000000000000) 1195379879373000000 232466000000 743395927000000
theorem paid2070 : PrimeHeightJob row job step2070 := by
  have caps : p97.wheel.CapTable C2070 := QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11796 qs2070 (by decide +kernel)
  exact RowWheel.cap_paid (domain:=p97.wheel) caps row Aux213WheelTails.admiss Aux213WheelTails.degree 214 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2070 rfl (by decide +kernel) (by decide +kernel)
end ClosedCusp.Aux213LightWAt1912t2302Part9
end
end

-- SmoothPrices.MiddleAux.R213.Physical360
section
namespace ClosedCusp.Aux213Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block360 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 360 ≤ i) (hi : i < 378) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213Receipt1700.paid pe
  · exact Aux213Receipt1704.paid pe
  · exact Aux213Receipt1708.paid pe
  · exact Aux213Receipt1712.paid pe
  · exact Aux213Receipt1716.paid pe
  · exact Aux213Receipt1720.paid pe
  · exact Aux213Receipt1724.paid pe
  · exact Aux213Receipt1728.paid pe
  · exact Aux213Receipt1732.paid pe
  · exact Aux213Receipt1736.paid pe
  · exact Aux213Receipt1740.paid pe
  · exact Aux213Receipt1744.paid pe
  · exact Aux213Receipt1748.paid pe
  · exact Aux213Receipt1752.paid pe
  · exact Aux213Receipt1756.paid pe
  · exact Aux213Receipt1760.paid pe
  · exact Aux213Receipt1764.paid pe
  · exact Aux213Receipt1768.paid pe
theorem block378 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 378 ≤ i) (hi : i < 396) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213Receipt1772.paid pe
  · exact Aux213Receipt1776.paid pe
  · exact Aux213Receipt1780.paid pe
  · exact Aux213Receipt1784.paid pe
  · exact Aux213Receipt1788.paid pe
  · exact Aux213Receipt1792.paid pe
  · exact Aux213Receipt1796.paid pe
  · exact Aux213Receipt1800.paid pe
  · exact Aux213Receipt1804.paid pe
  · exact Aux213PureFixed1808.paid pe
  · exact Aux213PureFixed1812.paid pe
  · exact Aux213PureFixed1816.paid pe
  · exact Aux213PureFixed1820.paid pe
  · exact Aux213PureFixed1824.paid pe
  · exact Aux213PureFixed1828.paid pe
  · exact Aux213PureFixed1832.paid pe
  · exact Aux213PureFixed1836.paid pe
  · exact Aux213PureFixed1840.paid pe
theorem block396 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 396 ≤ i) (hi : i < 414) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213PureFixed1844.paid pe
  · exact Aux213PureFixed1848.paid pe
  · exact Aux213PureFixed1852.paid pe
  · exact Aux213PureFixed1856.paid pe
  · exact Aux213PureFixed1860.paid pe
  · exact Aux213PureFixed1864.paid pe
  · exact Aux213PureFixed1868.paid pe
  · exact Aux213PureFixed1872.paid pe
  · exact Aux213PureFixed1876.paid pe
  · exact Aux213PureFixed1880.paid pe
  · exact Aux213PureFixed1884.paid pe
  · exact Aux213PureFixed1888.paid pe
  · exact Aux213PureFixed1892.paid pe
  · exact Aux213PureFixed1896.paid pe
  · exact Aux213PureFixed1900.paid pe
  · exact Aux213PureFixed1904.paid pe
  · exact Aux213PureFixed1908.paid pe
  · exact Aux213LightWAt1912t2302Part0.paid1912
theorem block414 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 414 ≤ i) (hi : i < 432) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part0.paid1914
  · exact Aux213LightWAt1912t2302Part0.paid1916
  · exact Aux213LightWAt1912t2302Part0.paid1918
  · exact Aux213LightWAt1912t2302Part0.paid1920
  · exact Aux213LightWAt1912t2302Part0.paid1922
  · exact Aux213LightWAt1912t2302Part0.paid1924
  · exact Aux213LightWAt1912t2302Part0.paid1926
  · exact Aux213LightWAt1912t2302Part1.paid1928
  · exact Aux213LightWAt1912t2302Part1.paid1930
  · exact Aux213LightWAt1912t2302Part1.paid1932
  · exact Aux213LightWAt1912t2302Part1.paid1934
  · exact Aux213LightWAt1912t2302Part1.paid1936
  · exact Aux213LightWAt1912t2302Part1.paid1938
  · exact Aux213LightWAt1912t2302Part1.paid1940
  · exact Aux213LightWAt1912t2302Part1.paid1942
  · exact Aux213LightWAt1912t2302Part2.paid1944
  · exact Aux213LightWAt1912t2302Part2.paid1946
  · exact Aux213LightWAt1912t2302Part2.paid1948
theorem block432 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 432 ≤ i) (hi : i < 450) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part2.paid1950
  · exact Aux213LightWAt1912t2302Part2.paid1952
  · exact Aux213LightWAt1912t2302Part2.paid1954
  · exact Aux213LightWAt1912t2302Part2.paid1956
  · exact Aux213LightWAt1912t2302Part2.paid1958
  · exact Aux213LightWAt1912t2302Part3.paid1960
  · exact Aux213LightWAt1912t2302Part3.paid1962
  · exact Aux213LightWAt1912t2302Part3.paid1964
  · exact Aux213LightWAt1912t2302Part3.paid1966
  · exact Aux213LightWAt1912t2302Part3.paid1968
  · exact Aux213LightWAt1912t2302Part3.paid1970
  · exact Aux213LightWAt1912t2302Part3.paid1972
  · exact Aux213LightWAt1912t2302Part3.paid1974
  · exact Aux213LightWAt1912t2302Part4.paid1976
  · exact Aux213LightWAt1912t2302Part4.paid1978
  · exact Aux213LightWAt1912t2302Part4.paid1980
  · exact Aux213LightWAt1912t2302Part4.paid1982
  · exact Aux213LightWAt1912t2302Part4.paid1984
theorem block450 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 450 ≤ i) (hi : i < 468) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part4.paid1986
  · exact Aux213LightWAt1912t2302Part4.paid1988
  · exact Aux213LightWAt1912t2302Part4.paid1990
  · exact Aux213LightWAt1912t2302Part5.paid1992
  · exact Aux213LightWAt1912t2302Part5.paid1994
  · exact Aux213LightWAt1912t2302Part5.paid1996
  · exact Aux213LightWAt1912t2302Part5.paid1998
  · exact Aux213LightWAt1912t2302Part5.paid2000
  · exact Aux213LightWAt1912t2302Part5.paid2002
  · exact Aux213LightWAt1912t2302Part5.paid2004
  · exact Aux213LightWAt1912t2302Part5.paid2006
  · exact Aux213LightWAt1912t2302Part6.paid2008
  · exact Aux213LightWAt1912t2302Part6.paid2010
  · exact Aux213LightWAt1912t2302Part6.paid2012
  · exact Aux213LightWAt1912t2302Part6.paid2014
  · exact Aux213LightWAt1912t2302Part6.paid2016
  · exact Aux213LightWAt1912t2302Part6.paid2018
  · exact Aux213LightWAt1912t2302Part6.paid2020
theorem block468 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 468 ≤ i) (hi : i < 486) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part6.paid2022
  · exact Aux213LightWAt1912t2302Part7.paid2024
  · exact Aux213LightWAt1912t2302Part7.paid2026
  · exact Aux213LightWAt1912t2302Part7.paid2028
  · exact Aux213LightWAt1912t2302Part7.paid2030
  · exact Aux213LightWAt1912t2302Part7.paid2032
  · exact Aux213LightWAt1912t2302Part7.paid2034
  · exact Aux213LightWAt1912t2302Part7.paid2036
  · exact Aux213LightWAt1912t2302Part7.paid2038
  · exact Aux213LightWAt1912t2302Part8.paid2040
  · exact Aux213LightWAt1912t2302Part8.paid2042
  · exact Aux213LightWAt1912t2302Part8.paid2044
  · exact Aux213LightWAt1912t2302Part8.paid2046
  · exact Aux213LightWAt1912t2302Part8.paid2048
  · exact Aux213LightWAt1912t2302Part8.paid2050
  · exact Aux213LightWAt1912t2302Part8.paid2052
  · exact Aux213LightWAt1912t2302Part8.paid2054
  · exact Aux213LightWAt1912t2302Part9.paid2056
theorem block486 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 486 ≤ i) (hi : i < 504) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part9.paid2058
  · exact Aux213LightWAt1912t2302Part9.paid2060
  · exact Aux213LightWAt1912t2302Part9.paid2062
  · exact Aux213LightWAt1912t2302Part9.paid2064
  · exact Aux213LightWAt1912t2302Part9.paid2066
  · exact Aux213LightWAt1912t2302Part9.paid2068
  · exact Aux213LightWAt1912t2302Part9.paid2070
  · exact Aux213LightWAt1912t2302Part10.paid2072
  · exact Aux213LightWAt1912t2302Part10.paid2074
  · exact Aux213LightWAt1912t2302Part10.paid2076
  · exact Aux213LightWAt1912t2302Part10.paid2078
  · exact Aux213LightWAt1912t2302Part10.paid2080
  · exact Aux213LightWAt1912t2302Part10.paid2082
  · exact Aux213LightWAt1912t2302Part10.paid2084
  · exact Aux213LightWAt1912t2302Part10.paid2086
  · exact Aux213LightWAt1912t2302Part11.paid2088
  · exact Aux213LightWAt1912t2302Part11.paid2090
  · exact Aux213LightWAt1912t2302Part11.paid2092
theorem block504 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 504 ≤ i) (hi : i < 522) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part11.paid2094
  · exact Aux213LightWAt1912t2302Part11.paid2096
  · exact Aux213LightWAt1912t2302Part11.paid2098
  · exact Aux213LightWAt1912t2302Part11.paid2100
  · exact Aux213LightWAt1912t2302Part11.paid2102
  · exact Aux213LightWAt1912t2302Part12.paid2104
  · exact Aux213LightWAt1912t2302Part12.paid2106
  · exact Aux213LightWAt1912t2302Part12.paid2108
  · exact Aux213LightWAt1912t2302Part12.paid2110
  · exact Aux213LightWAt1912t2302Part12.paid2112
  · exact Aux213LightWAt1912t2302Part12.paid2114
  · exact Aux213LightWAt1912t2302Part12.paid2116
  · exact Aux213LightWAt1912t2302Part12.paid2118
  · exact Aux213LightWAt1912t2302Part13.paid2120
  · exact Aux213LightWAt1912t2302Part13.paid2122
  · exact Aux213LightWAt1912t2302Part13.paid2124
  · exact Aux213LightWAt1912t2302Part13.paid2126
  · exact Aux213LightWAt1912t2302Part13.paid2128
theorem block522 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 522 ≤ i) (hi : i < 540) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part13.paid2130
  · exact Aux213LightWAt1912t2302Part13.paid2132
  · exact Aux213LightWAt1912t2302Part13.paid2134
  · exact Aux213LightWAt1912t2302Part14.paid2136
  · exact Aux213LightWAt1912t2302Part14.paid2138
  · exact Aux213LightWAt1912t2302Part14.paid2140
  · exact Aux213LightWAt1912t2302Part14.paid2142
  · exact Aux213LightWAt1912t2302Part14.paid2144
  · exact Aux213LightWAt1912t2302Part14.paid2146
  · exact Aux213LightWAt1912t2302Part14.paid2148
  · exact Aux213LightWAt1912t2302Part14.paid2150
  · exact Aux213LightWAt1912t2302Part15.paid2152
  · exact Aux213LightWAt1912t2302Part15.paid2154
  · exact Aux213LightWAt1912t2302Part15.paid2156
  · exact Aux213LightWAt1912t2302Part15.paid2158
  · exact Aux213LightWAt1912t2302Part15.paid2160
  · exact Aux213LightWAt1912t2302Part15.paid2162
  · exact Aux213LightWAt1912t2302Part15.paid2164
end ClosedCusp.Aux213Funding
end

-- SmoothPrices.MiddleAux.R213.Physical540
section
namespace ClosedCusp.Aux213Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
theorem block540 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 540 ≤ i) (hi : i < 558) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part15.paid2166
  · exact Aux213LightWAt1912t2302Part16.paid2168
  · exact Aux213LightWAt1912t2302Part16.paid2170
  · exact Aux213LightWAt1912t2302Part16.paid2172
  · exact Aux213LightWAt1912t2302Part16.paid2174
  · exact Aux213LightWAt1912t2302Part16.paid2176
  · exact Aux213LightWAt1912t2302Part16.paid2178
  · exact Aux213LightWAt1912t2302Part16.paid2180
  · exact Aux213LightWAt1912t2302Part16.paid2182
  · exact Aux213LightWAt1912t2302Part17.paid2184
  · exact Aux213LightWAt1912t2302Part17.paid2186
  · exact Aux213LightWAt1912t2302Part17.paid2188
  · exact Aux213LightWAt1912t2302Part17.paid2190
  · exact Aux213LightWAt1912t2302Part17.paid2192
  · exact Aux213LightWAt1912t2302Part17.paid2194
  · exact Aux213LightWAt1912t2302Part17.paid2196
  · exact Aux213LightWAt1912t2302Part17.paid2198
  · exact Aux213LightWAt1912t2302Part18.paid2200
theorem block558 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 558 ≤ i) (hi : i < 576) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part18.paid2202
  · exact Aux213LightWAt1912t2302Part18.paid2204
  · exact Aux213LightWAt1912t2302Part18.paid2206
  · exact Aux213LightWAt1912t2302Part18.paid2208
  · exact Aux213LightWAt1912t2302Part18.paid2210
  · exact Aux213LightWAt1912t2302Part18.paid2212
  · exact Aux213LightWAt1912t2302Part18.paid2214
  · exact Aux213LightWAt1912t2302Part19.paid2216
  · exact Aux213LightWAt1912t2302Part19.paid2218
  · exact Aux213LightWAt1912t2302Part19.paid2220
  · exact Aux213LightWAt1912t2302Part19.paid2222
  · exact Aux213LightWAt1912t2302Part19.paid2224
  · exact Aux213LightWAt1912t2302Part19.paid2226
  · exact Aux213LightWAt1912t2302Part19.paid2228
  · exact Aux213LightWAt1912t2302Part19.paid2230
  · exact Aux213LightWAt1912t2302Part20.paid2232
  · exact Aux213LightWAt1912t2302Part20.paid2234
  · exact Aux213LightWAt1912t2302Part20.paid2236
theorem block576 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 576 ≤ i) (hi : i < 594) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part20.paid2238
  · exact Aux213LightWAt1912t2302Part20.paid2240
  · exact Aux213LightWAt1912t2302Part20.paid2242
  · exact Aux213LightWAt1912t2302Part20.paid2244
  · exact Aux213LightWAt1912t2302Part20.paid2246
  · exact Aux213LightWAt1912t2302Part21.paid2248
  · exact Aux213LightWAt1912t2302Part21.paid2250
  · exact Aux213LightWAt1912t2302Part21.paid2252
  · exact Aux213LightWAt1912t2302Part21.paid2254
  · exact Aux213LightWAt1912t2302Part21.paid2256
  · exact Aux213LightWAt1912t2302Part21.paid2258
  · exact Aux213LightWAt1912t2302Part21.paid2260
  · exact Aux213LightWAt1912t2302Part21.paid2262
  · exact Aux213LightWAt1912t2302Part22.paid2264
  · exact Aux213LightWAt1912t2302Part22.paid2266
  · exact Aux213LightWAt1912t2302Part22.paid2268
  · exact Aux213LightWAt1912t2302Part22.paid2270
  · exact Aux213LightWAt1912t2302Part22.paid2272
theorem block594 (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (lo : 594 ≤ i) (hi : i < 609) :
    PrimeHeightJob Aux213.row Aux213.job (Aux213.steps[i]?.getD ⟨0,0,0,0,0⟩) := by
  interval_cases i
  · exact Aux213LightWAt1912t2302Part22.paid2274
  · exact Aux213LightWAt1912t2302Part22.paid2276
  · exact Aux213LightWAt1912t2302Part22.paid2278
  · exact Aux213LightWAt1912t2302Part23.paid2280
  · exact Aux213LightWAt1912t2302Part23.paid2282
  · exact Aux213LightWAt1912t2302Part23.paid2284
  · exact Aux213LightWAt1912t2302Part23.paid2286
  · exact Aux213LightWAt1912t2302Part23.paid2288
  · exact Aux213LightWAt1912t2302Part23.paid2290
  · exact Aux213LightWAt1912t2302Part23.paid2292
  · exact Aux213LightWAt1912t2302Part23.paid2294
  · exact Aux213LightWAt1912t2302Part24.paid2296
  · exact Aux213LightWAt1912t2302Part24.paid2298
  · exact Aux213LightWAt1912t2302Part24.paid2300
  · exact Aux213LightWAt1912t2302Part24.paid2302
end ClosedCusp.Aux213Funding
end

-- SmoothPrices.MiddleAux.R213.Complete
section
namespace ClosedCusp.Aux213Funding
open LegendreP2.Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
open Aux213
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
  Aux213.debit (paid pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (CutRow27At7Over125Curve13Over10.credit pe) (by decide +kernel) CutRow27At7Over125Curve13Over10.degree (by decide +kernel) ?_ (debit pe) n hn on
  intro t ht; change t ∈ some (214:ℚ) at ht
  have e : 214=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux213Funding
namespace ClosedCusp.Aux213Funding
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 213 214 :=
  ConsecutiveSquares.WindowUnion.ofBand rfl rfl (good pe)
#print axioms interval
end ClosedCusp.Aux213Funding
end
