import S9High.Raised29Budget
namespace S9Reprice.Row29
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote0_000 : ResidualQuote :=
  ⟨⟨12578189, 232, 28922301/2000000, 653899/40000, 163474747/10000000, 8349, 524288/524287, 184016233533/500000000000000000000000000⟩, 69, 9106, 91166887/10000000, 9116689/1000000, 90298969/10000000⟩

private def vQuote0_001 : ResidualQuote :=
  ⟨⟨22780770, 283, 74765949/5000000, 6776571/400000, 1323549/78125, 12209, 524288/524287, 7012381959/62500000000000000000000000⟩, 79, 12425, 94274657/10000000, 4713733/500000, 18819857/2000000⟩

def vTree0 : ResidualTree :=
  (.split
    (.leaf vQuote0_000)
    (.leaf vQuote0_001))

private theorem raw0 (pe : LegendreInputs.PrimeEstimates) : raw 28 0 (13599591/5000000) :=
  richPrice pe 28 0 _ (94/1) vTree0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote1_000 : ResidualQuote :=
  ⟨⟨12341541, 231, 36229569/2500000, 10205301/625000, 163284813/10000000, 8349, 524288/524287, 95570430283/250000000000000000000000000⟩, 69, 9458, 91546161/10000000, 22886541/2500000, 90298969/10000000⟩

private def vQuote1_001 : ResidualQuote :=
  ⟨⟨22337702, 281, 149848581/10000000, 84608933/5000000, 169217863/10000000, 12209, 524288/524287, 58346574219/500000000000000000000000000⟩, 79, 12923, 47333819/5000000, 94667641/10000000, 18819857/2000000⟩

def vTree1 : ResidualTree :=
  (.split
    (.leaf vQuote1_000)
    (.leaf vQuote1_001))

private theorem raw1 (pe : LegendreInputs.PrimeEstimates) : raw 28 1 (27087707/10000000) :=
  richPrice pe 28 1 _ (94/1) vTree1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote2_000 : ResidualQuote :=
  ⟨⟨12109346, 229, 36305079/2500000, 163094883/10000000, 1019343/62500, 8349, 524288/524287, 397082669027/1000000000000000000000000000⟩, 69, 9824, 18385167/2000000, 45962919/5000000, 90298969/10000000⟩

private def vQuote2_001 : ResidualQuote :=
  ⟨⟨21903252, 279, 150160001/10000000, 84510729/5000000, 33804291/2000000, 12209, 524288/524287, 121368271973/1000000000000000000000000000⟩, 79, 13441, 95060649/10000000, 23765163/2500000, 18819857/2000000⟩

def vTree2 : ResidualTree :=
  (.split
    (.leaf vQuote2_000)
    (.leaf vQuote2_001))

private theorem raw2 (pe : LegendreInputs.PrimeEstimates) : raw 28 2 (26976899/10000000) :=
  richPrice pe 28 2 _ (94/1) vTree2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote3_000 : ResidualQuote :=
  ⟨⟨11881520, 228, 72759027/5000000, 3258099/200000, 162904947/10000000, 10097, 524288/524287, 206228335447/500000000000000000000000000⟩, 69, 10205, 92306329/10000000, 23076583/2500000, 18439987/2000000⟩

private def vQuote3_001 : ResidualQuote :=
  ⟨⟨21477251, 277, 75232831/5000000, 3376501/200000, 168825047/10000000, 12209, 524288/524287, 63115348411/500000000000000000000000000⟩, 79, 13979, 95453113/10000000, 23863279/2500000, 18819857/2000000⟩

def vTree3 : ResidualTree :=
  (.split
    (.leaf vQuote3_000)
    (.leaf vQuote3_001))

private theorem raw3 (pe : LegendreInputs.PrimeEstimates) : raw 28 3 (26879813/10000000) :=
  richPrice pe 28 3 _ (94/1) vTree3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote4_000 : ResidualQuote :=
  ⟨⟨11657980, 226, 145810061/10000000, 20339377/1250000, 162715013/10000000, 10557, 524288/524287, 428425913883/1000000000000000000000000000⟩, 69, 10600, 92686091/10000000, 46343047/5000000, 92645443/10000000⟩

private def vQuote4_001 : ResidualQuote :=
  ⟨⟨21059535, 276, 75383217/5000000, 168628641/10000000, 84314319/5000000, 12209, 524288/524287, 131287926911/1000000000000000000000000000⟩, 79, 14539, 47922949/5000000, 95845901/10000000, 18819857/2000000⟩

def vTree4 : ResidualTree :=
  (.split
    (.leaf vQuote4_000)
    (.leaf vQuote4_001))

private theorem raw4 (pe : LegendreInputs.PrimeEstimates) : raw 28 4 (669413/250000) :=
  richPrice pe 28 4 _ (94/1) vTree4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote5_000 : ResidualQuote :=
  ⟨⟨11438646, 225, 3652421/250000, 162525083/10000000, 4063127/250000, 10557, 524288/524287, 445013444173/1000000000000000000000000000⟩, 69, 11010, 93065591/10000000, 46532797/5000000, 92645443/10000000⟩

private def vQuote5_001 : ResidualQuote :=
  ⟨⟨20649944, 274, 151062403/10000000, 168432233/10000000, 16843223/1000000, 14764, 524288/524287, 341369417/2500000000000000000000000⟩, 79, 15122, 48119529/5000000, 96239061/10000000, 95999469/10000000⟩

def vTree5 : ResidualTree :=
  (.split
    (.leaf vQuote5_000)
    (.leaf vQuote5_001))

private theorem raw5 (pe : LegendreInputs.PrimeEstimates) : raw 28 5 (5333611/2000000) :=
  richPrice pe 28 5 _ (94/1) vTree5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote6_000 : ResidualQuote :=
  ⟨⟨11223438, 223, 36594897/2500000, 3246703/200000, 162335147/10000000, 10557, 524288/524287, 462243200229/1000000000000000000000000000⟩, 69, 11437, 11680761/1250000, 93446091/10000000, 92645443/10000000⟩

private def vQuote6_001 : ResidualQuote :=
  ⟨⟨20248319, 272, 151353041/10000000, 6729433/400000, 84117911/5000000, 14764, 524288/524287, 5680733349/40000000000000000000000000⟩, 79, 15728, 96631977/10000000, 4831599/500000, 95999469/10000000⟩

def vTree6 : ResidualTree :=
  (.split
    (.leaf vQuote6_000)
    (.leaf vQuote6_001))

private theorem raw6 (pe : LegendreInputs.PrimeEstimates) : raw 28 6 (13280187/5000000) :=
  richPrice pe 28 6 _ (94/1) vTree6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote7_000 : ResidualQuote :=
  ⟨⟨11117357, 223, 18336347/1250000, 162240183/10000000, 8112009/500000, 10557, 524288/524287, 9422132923/20000000000000000000000000⟩, 69, 11880, 46913057/5000000, 93826117/10000000, 92645443/10000000⟩

private def vQuote7_001 : ResidualQuote :=
  ⟨⟨20050445, 271, 75836759/5000000, 168137621/10000000, 84068809/5000000, 14764, 524288/524287, 18104408129/125000000000000000000000000⟩, 79, 16358, 48512361/5000000, 3880989/400000, 95999469/10000000⟩

def vTree7 : ResidualTree :=
  (.split
    (.leaf vQuote7_000)
    (.leaf vQuote7_001))

private theorem raw7 (pe : LegendreInputs.PrimeEstimates) : raw 28 7 (26470509/10000000) :=
  richPrice pe 28 7 _ (94/1) vTree7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote8_000 : ResidualQuote :=
  ⟨⟨11012279, 222, 146827241/10000000, 2533519/156250, 162145213/10000000, 10557, 524288/524287, 240070023677/500000000000000000000000000⟩, 69, 12107, 94015389/10000000, 2937981/312500, 92645443/10000000⟩

private def vQuote8_001 : ResidualQuote :=
  ⟨⟨19854505, 270, 75907463/5000000, 21004927/1250000, 168039413/10000000, 14764, 524288/524287, 1181664561/8000000000000000000000000⟩, 79, 16683, 48610727/5000000, 97221457/10000000, 95999469/10000000⟩

def vTree8 : ResidualTree :=
  (.split
    (.leaf vQuote8_000)
    (.leaf vQuote8_001))

private theorem raw8 (pe : LegendreInputs.PrimeEstimates) : raw 28 8 (26419981/10000000) :=
  richPrice pe 28 8 _ (94/1) vTree8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote9_000 : ResidualQuote :=
  ⟨⟨10805093, 221, 73464711/5000000, 161955283/10000000, 2024441/125000, 12209, 524288/524287, 498729813567/1000000000000000000000000000⟩, 69, 12340, 94206011/10000000, 47103007/5000000, 18819857/2000000⟩

private def vQuote9_001 : ResidualQuote :=
  ⟨⟨19468351, 269, 30383853/2000000, 2622547/156250, 33568601/2000000, 14764, 524288/524287, 76812878337/500000000000000000000000000⟩, 79, 17014, 97417917/10000000, 304431/31250, 95999469/10000000⟩

def vTree9 : ResidualTree :=
  (.split
    (.leaf vQuote9_000)
    (.leaf vQuote9_001))

private theorem raw9 (pe : LegendreInputs.PrimeEstimates) : raw 28 9 (6593461/2500000) :=
  richPrice pe 28 9 _ (94/1) vTree9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote10_000 : ResidualQuote :=
  ⟨⟨10601805, 219, 147196469/10000000, 3235307/200000, 161765347/10000000, 12209, 524288/524287, 518039326883/1000000000000000000000000000⟩, 69, 12817, 3783411/400000, 47292639/5000000, 18819857/2000000⟩

private def vQuote10_001 : ResidualQuote :=
  ⟨⟨19089707, 267, 38048609/2500000, 838233/50000, 167646597/10000000, 14764, 524288/524287, 159780525829/1000000000000000000000000000⟩, 79, 17695, 24452593/2500000, 782483/80000, 95999469/10000000⟩

def vTree10 : ResidualTree :=
  (.split
    (.leaf vQuote10_000)
    (.leaf vQuote10_001))

private theorem raw10 (pe : LegendreInputs.PrimeEstimates) : raw 28 10 (1051299/400000) :=
  richPrice pe 28 10 _ (94/1) vTree10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote11_000 : ResidualQuote :=
  ⟨⟨10402341, 218, 14745977/1000000, 20196927/1250000, 161575413/10000000, 12209, 524288/524287, 21523858161/40000000000000000000000000⟩, 69, 13314, 5935357/625000, 18993143/2000000, 18819857/2000000⟩

private def vQuote11_001 : ResidualQuote :=
  ⟨⟨18718427, 265, 19058129/1250000, 167450191/10000000, 41862547/2500000, 17854, 524288/524287, 83090937961/500000000000000000000000000⟩, 79, 18404, 3068851/312500, 19640647/2000000, 97899827/10000000⟩

def vTree11 : ResidualTree :=
  (.split
    (.leaf vQuote11_000)
    (.leaf vQuote11_001))

private theorem raw11 (pe : LegendreInputs.PrimeEstimates) : raw 28 11 (13095119/5000000) :=
  richPrice pe 28 11 _ (94/1) vTree11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part0 (pe : LegendreInputs.PrimeEstimates) : List (Entry 28 prices pe) := [
  ⟨0,window (raw0 pe) (by decide +kernel)⟩,
  ⟨1,window (raw1 pe) (by decide +kernel)⟩,
  ⟨2,window (raw2 pe) (by decide +kernel)⟩,
  ⟨3,window (raw3 pe) (by decide +kernel)⟩,
  ⟨4,window (raw4 pe) (by decide +kernel)⟩,
  ⟨5,window (raw5 pe) (by decide +kernel)⟩,
  ⟨6,window (raw6 pe) (by decide +kernel)⟩,
  ⟨7,window (raw7 pe) (by decide +kernel)⟩,
  ⟨8,window (raw8 pe) (by decide +kernel)⟩,
  ⟨9,window (raw9 pe) (by decide +kernel)⟩,
  ⟨10,window (raw10 pe) (by decide +kernel)⟩,
  ⟨11,window (raw11 pe) (by decide +kernel)⟩]
#print axioms part0
end S9Reprice.Row29
