import S9High.Raised30Budget
import S9High.AbelGroup30_000
namespace S9Reprice.Row30
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote12_000 : ResidualQuote :=
  ⟨⟨33006272, 320, 157743509/10000000, 173122083/10000000, 1082013/62500, 26108, 524288/524287, 13361936861/250000000000000000000000000⟩, 69, 26494, 50923367/5000000, 101846737/10000000, 101699969/10000000⟩

private def vQuote12_001 : ResidualQuote :=
  ⟨⟨59354481, 390, 81378077/5000000, 178990383/10000000, 8949519/500000, 31571, 524288/524287, 4131952817/250000000000000000000000000⟩, 79, 36671, 52548707/5000000, 105097417/10000000, 103599941/10000000⟩

def vTree12 : ResidualTree :=
  (.split
    (.leaf vQuote12_000)
    (.leaf vQuote12_001))

private theorem raw12 (pe : LegendreInputs.PrimeEstimates) : raw 29 12 (26195739/10000000) :=
  richPrice pe 29 12 _ (100/1) vTree12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote13_000 : ResidualQuote :=
  ⟨⟨32343377, 318, 39503019/2500000, 216149/12500, 172919197/10000000, 26108, 524288/524287, 1739408751/31250000000000000000000000⟩, 69, 27592, 10225281/1000000, 102252813/10000000, 101699969/10000000⟩

private def vQuote13_001 : ResidualQuote :=
  ⟨⟨58124763, 387, 32606393/2000000, 7151241/400000, 89390511/5000000, 38177, 524288/524287, 17234551207/1000000000000000000000000000⟩, 79, 38239, 105516111/10000000, 52758057/5000000, 26374971/2500000⟩

def vTree13 : ResidualTree :=
  (.split
    (.leaf vQuote13_000)
    (.leaf vQuote13_001))

private theorem raw13 (pe : LegendreInputs.PrimeEstimates) : raw 29 13 (26107597/10000000) :=
  richPrice pe 29 13 _ (100/1) vTree13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote14_000 : ResidualQuote :=
  ⟨⟨31693796, 316, 31655047/2000000, 172716317/10000000, 86358157/5000000, 26108, 524288/524287, 3622879329/62500000000000000000000000⟩, 69, 28734, 51329181/5000000, 20531673/2000000, 101699969/10000000⟩

private def vQuote14_001 : ResidualQuote :=
  ⟨⟨56920523, 384, 81651431/5000000, 178571667/10000000, 11160729/625000, 38177, 524288/524287, 8985755903/500000000000000000000000000⟩, 79, 39875, 105935047/10000000, 2118701/200000, 26374971/2500000⟩

def vTree14 : ResidualTree :=
  (.split
    (.leaf vQuote14_000)
    (.leaf vQuote14_001))

private theorem raw14 (pe : LegendreInputs.PrimeEstimates) : raw 29 14 (13002189/5000000) :=
  richPrice pe 29 14 _ (100/1) vTree14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote15_000 : ResidualQuote :=
  ⟨⟨31057261, 314, 79266839/5000000, 172513433/10000000, 17251343/1000000, 26108, 524288/524287, 60366510747/1000000000000000000000000000⟩, 69, 29924, 644151/62500, 103064163/10000000, 101699969/10000000⟩

private def vQuote15_001 : ResidualQuote :=
  ⟨⟨55741232, 381, 40892121/2500000, 44590577/2500000, 35672461/2000000, 38177, 524288/524287, 9369992659/500000000000000000000000000⟩, 79, 41580, 6647109/625000, 106353747/10000000, 26374971/2500000⟩

def vTree15 : ResidualTree :=
  (.split
    (.leaf vQuote15_000)
    (.leaf vQuote15_001))

private theorem raw15 (pe : LegendreInputs.PrimeEstimates) : raw 29 15 (25901889/10000000) :=
  richPrice pe 29 15 _ (100/1) vTree15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote16_000 : ResidualQuote :=
  ⟨⟨30433509, 312, 158787161/10000000, 3446211/200000, 172310547/10000000, 26108, 524288/524287, 15716589317/250000000000000000000000000⟩, 69, 31163, 51734933/5000000, 103469869/10000000, 101699969/10000000⟩

private def vQuote16_001 : ResidualQuote :=
  ⟨⟨54586374, 379, 40957273/2500000, 3563059/200000, 178152947/10000000, 38177, 524288/524287, 19541319257/1000000000000000000000000000⟩, 79, 43358, 6673279/625000, 106772467/10000000, 26374971/2500000⟩

def vTree16 : ResidualTree :=
  (.split
    (.leaf vQuote16_000)
    (.leaf vQuote16_001))

private theorem raw16 (pe : LegendreInputs.PrimeEstimates) : raw 29 16 (25805713/10000000) :=
  richPrice pe 29 16 _ (100/1) vTree16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote17_000 : ResidualQuote :=
  ⟨⟨29822285, 310, 159035973/10000000, 86053833/5000000, 172107663/10000000, 31571, 524288/524287, 65469725303/1000000000000000000000000000⟩, 69, 32454, 25968947/2500000, 103875791/10000000, 103599941/10000000⟩

private def vQuote17_001 : ResidualQuote :=
  ⟨⟨53455442, 376, 164084701/10000000, 22242949/1250000, 177943589/10000000, 38177, 524288/524287, 10188459377/500000000000000000000000000⟩, 79, 45212, 107191177/10000000, 5359559/500000, 26374971/2500000⟩

def vTree17 : ResidualTree :=
  (.split
    (.leaf vQuote17_000)
    (.leaf vQuote17_001))

private theorem raw17 (pe : LegendreInputs.PrimeEstimates) : raw 29 17 (25716403/10000000) :=
  richPrice pe 29 17 _ (100/1) vTree17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote18_000 : ResidualQuote :=
  ⟨⟨29223337, 308, 7963993/500000, 171904783/10000000, 8595239/500000, 31571, 524288/524287, 34090450899/500000000000000000000000000⟩, 69, 33798, 3258799/312500, 104281571/10000000, 103599941/10000000⟩

private def vQuote18_001 : ResidualQuote :=
  ⟨⟨52347942, 374, 164335307/10000000, 177734233/10000000, 17773423/1000000, 46166, 524288/524287, 21248249029/1000000000000000000000000000⟩, 79, 47145, 107609831/10000000, 53804917/5000000, 107399987/10000000⟩

def vTree18 : ResidualTree :=
  (.split
    (.leaf vQuote18_000)
    (.leaf vQuote18_001))

private theorem raw18 (pe : LegendreInputs.PrimeEstimates) : raw 29 18 (12808089/5000000) :=
  richPrice pe 29 18 _ (100/1) vTree18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote19_000 : ResidualQuote :=
  ⟨⟨28636418, 305, 159519053/10000000, 1717019/100000, 171701897/10000000, 31571, 524288/524287, 8875543903/125000000000000000000000000⟩, 69, 35198, 26171861/2500000, 104687447/10000000, 103599941/10000000⟩

private def vQuote19_001 : ResidualQuote :=
  ⟨⟨51263387, 371, 164581057/10000000, 1420199/80000, 22190609/1250000, 48509, 524288/524287, 346200593/15625000000000000000000000⟩, 79, 49161, 54014279/5000000, 108028561/10000000, 21579009/2000000⟩

def vTree19 : ResidualTree :=
  (.split
    (.leaf vQuote19_000)
    (.leaf vQuote19_001))

private theorem raw19 (pe : LegendreInputs.PrimeEstimates) : raw 29 19 (25516733/10000000) :=
  richPrice pe 29 19 _ (100/1) vTree19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote20_000 : ResidualQuote :=
  ⟨⟨28061287, 303, 79876649/5000000, 21437377/1250000, 171499013/10000000, 31571, 524288/524287, 73944722933/1000000000000000000000000000⟩, 69, 36655, 2101861/200000, 105093053/10000000, 103599941/10000000⟩

private def vQuote20_001 : ResidualQuote :=
  ⟨⟨50201302, 368, 20602737/1250000, 177315517/10000000, 88657757/5000000, 48509, 524288/524287, 2888034841/125000000000000000000000000⟩, 79, 51263, 27111811/2500000, 108447247/10000000, 21579009/2000000⟩

def vTree20 : ResidualTree :=
  (.split
    (.leaf vQuote20_000)
    (.leaf vQuote20_001))

private theorem raw20 (pe : LegendreInputs.PrimeEstimates) : raw 29 20 (5084731/2000000) :=
  richPrice pe 29 20 _ (100/1) vTree20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote21_000 : ResidualQuote :=
  ⟨⟨27497707, 301, 79991493/5000000, 171296133/10000000, 17129613/1000000, 31571, 524288/524287, 7700685881/100000000000000000000000000⟩, 69, 38173, 26374709/2500000, 105498839/10000000, 103599941/10000000⟩

private def vQuote21_001 : ResidualQuote :=
  ⟨⟨49161221, 366, 33011611/2000000, 88553079/5000000, 35421231/2000000, 48509, 524288/524287, 12046116343/500000000000000000000000000⟩, 79, 53456, 5443307/500000, 108866143/10000000, 21579009/2000000⟩

def vTree21 : ResidualTree :=
  (.split
    (.leaf vQuote21_000)
    (.leaf vQuote21_001))

private theorem raw21 (pe : LegendreInputs.PrimeEstimates) : raw 29 21 (395913/156250) :=
  richPrice pe 29 21 _ (100/1) vTree21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part1 (pe : LegendreInputs.PrimeEstimates) : List (Entry 29 prices pe) := [
  ⟨12,window (raw12 pe) (by decide +kernel)⟩,
  ⟨13,window (raw13 pe) (by decide +kernel)⟩,
  ⟨14,window (raw14 pe) (by decide +kernel)⟩,
  ⟨15,window (raw15 pe) (by decide +kernel)⟩,
  ⟨16,window (raw16 pe) (by decide +kernel)⟩,
  ⟨17,window (raw17 pe) (by decide +kernel)⟩,
  ⟨18,window (raw18 pe) (by decide +kernel)⟩,
  ⟨19,window (raw19 pe) (by decide +kernel)⟩,
  ⟨20,window (raw20 pe) (by decide +kernel)⟩,
  ⟨21,window (raw21 pe) (by decide +kernel)⟩,
  ⟨22,lift 29 floors 22 (by decide +kernel) (S9AbelCert.Row30Cell22.paid)⟩,
  ⟨23,lift 29 floors 23 (by decide +kernel) (S9AbelCert.Row30Cell23.paid)⟩]
#print axioms part1
end S9Reprice.Row30
