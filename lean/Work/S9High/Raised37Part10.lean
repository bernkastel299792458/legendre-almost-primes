import S9High.Raised37Budget
namespace S9Reprice.Row37
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote120_000 : ResidualQuote :=
  ⟨⟨3114584300, 1460, 222904879/10000000, 218593617/10000000, 109296807/5000000, 24397714, 524288/524287, 55585773/1000000000000000000000000000⟩, 84, 33182019, 34635037/2000000, 43293797/2500000, 85049999/5000000⟩

def vTree120 : ResidualTree :=
  (.leaf vQuote120_000)

private theorem raw120 (pe : LegendreInputs.PrimeEstimates) : raw 36 120 (5206447/2500000) :=
  richPrice pe 36 120 _ (125/1) vTree120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote121_000 : ResidualQuote :=
  ⟨⟨3054027824, 1450, 13931461/625000, 218397273/10000000, 21839727/1000000, 24397714, 524288/524287, 57811981/1000000000000000000000000000⟩, 84, 34510958, 173567873/10000000, 43391969/2500000, 85049999/5000000⟩

def vTree121 : ResidualTree :=
  (.leaf vQuote121_000)

private theorem raw121 (pe : LegendreInputs.PrimeEstimates) : raw 36 121 (20798497/10000000) :=
  richPrice pe 36 121 _ (125/1) vTree121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote122_000 : ResidualQuote :=
  ⟨⟨2994648739, 1441, 11144981/500000, 218200929/10000000, 109100463/5000000, 24397714, 524288/524287, 15031837/250000000000000000000000000⟩, 84, 35893121, 173960561/10000000, 43490141/2500000, 85049999/5000000⟩

def vTree122 : ResidualTree :=
  (.leaf vQuote122_000)

private theorem raw122 (pe : LegendreInputs.PrimeEstimates) : raw 36 122 (20771527/10000000) :=
  richPrice pe 36 122 _ (125/1) vTree122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote123_000 : ResidualQuote :=
  ⟨⟨2936424155, 1431, 111446811/5000000, 109002293/5000000, 218004583/10000000, 24397714, 524288/524287, 31267723/500000000000000000000000000⟩, 84, 37330639, 5448539/312500, 174353251/10000000, 85049999/5000000⟩

def vTree123 : ResidualTree :=
  (.leaf vQuote123_000)

private theorem raw123 (pe : LegendreInputs.PrimeEstimates) : raw 36 123 (5186219/2500000) :=
  richPrice pe 36 123 _ (125/1) vTree123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote124_000 : ResidualQuote :=
  ⟨⟨2879331624, 1422, 55721347/2500000, 108904121/5000000, 217808239/10000000, 24397714, 524288/524287, 16259997/250000000000000000000000000⟩, 84, 38825729, 10921621/625000, 174745939/10000000, 85049999/5000000⟩

def vTree124 : ResidualTree :=
  (.leaf vQuote124_000)

private theorem raw124 (pe : LegendreInputs.PrimeEstimates) : raw 36 124 (1035927/500000) :=
  richPrice pe 36 124 _ (125/1) vTree124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote125_000 : ResidualQuote :=
  ⟨⟨2841887968, 1416, 111460839/5000000, 108838673/5000000, 217677343/10000000, 24397714, 524288/524287, 16691291/250000000000000000000000000⟩, 84, 40380698, 175138623/10000000, 87569313/5000000, 85049999/5000000⟩

def vTree125 : ResidualTree :=
  (.leaf vQuote125_000)

private theorem raw125 (pe : LegendreInputs.PrimeEstimates) : raw 36 125 (2586291/1250000) :=
  richPrice pe 36 125 _ (125/1) vTree125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote126_000 : ResidualQuote :=
  ⟨⟨2823349136, 1413, 222960473/10000000, 108805949/5000000, 43522379/2000000, 24397714, 524288/524287, 67644837/1000000000000000000000000000⟩, 84, 41451790, 35080083/2000000, 87700209/5000000, 85049999/5000000⟩

def vTree126 : ResidualTree :=
  (.leaf vQuote126_000)

private theorem raw126 (pe : LegendreInputs.PrimeEstimates) : raw 36 126 (20670877/10000000) :=
  richPrice pe 36 126 _ (125/1) vTree126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote127_000 : ResidualQuote :=
  ⟨⟨2768455109, 1404, 222862247/10000000, 108707777/5000000, 217415551/10000000, 24397714, 524288/524287, 7035401/100000000000000000000000000⟩, 84, 41997944, 175531311/10000000, 87765657/5000000, 85049999/5000000⟩

def vTree127 : ResidualTree :=
  (.leaf vQuote127_000)

private theorem raw127 (pe : LegendreInputs.PrimeEstimates) : raw 36 127 (20666049/10000000) :=
  richPrice pe 36 127 _ (125/1) vTree127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote128_000 : ResidualQuote :=
  ⟨⟨2896940173, 1425, 13957179/625000, 217869211/10000000, 27233651/1250000, 20175912, 524288/524287, 14634337/200000000000000000000000000⟩, 84, 43679960, 87961999/5000000, 175924001/10000000, 84099999/5000000⟩

def vTree128 : ResidualTree :=
  (.leaf vQuote128_000)

private theorem raw128 (pe : LegendreInputs.PrimeEstimates) : raw 36 128 (10320083/5000000) :=
  richPrice pe 36 128 _ (125/1) vTree128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote129_000 : ResidualQuote :=
  ⟨⟨2840615325, 1416, 223299769/10000000, 217672867/10000000, 6802277/312500, 20175912, 524288/524287, 1189097/15625000000000000000000000⟩, 84, 45429340, 88158343/5000000, 176316689/10000000, 84099999/5000000⟩

def vTree129 : ResidualTree :=
  (.leaf vQuote129_000)

private theorem raw129 (pe : LegendreInputs.PrimeEstimates) : raw 36 129 (20614593/10000000) :=
  richPrice pe 36 129 _ (125/1) vTree129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote130_000 : ResidualQuote :=
  ⟨⟨2785385593, 1407, 55820619/2500000, 217476523/10000000, 5436913/250000, 20175912, 524288/524287, 39575049/500000000000000000000000000⟩, 84, 47248784, 176709373/10000000, 1380542/78125, 84099999/5000000⟩

def vTree130 : ResidualTree :=
  (.leaf vQuote130_000)

private theorem raw130 (pe : LegendreInputs.PrimeEstimates) : raw 36 130 (823573/400000) :=
  richPrice pe 36 130 _ (125/1) vTree130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote131_000 : ResidualQuote :=
  ⟨⟨2731229686, 1397, 44652599/2000000, 217280179/10000000, 13580011/625000, 20175912, 524288/524287, 82320057/1000000000000000000000000000⟩, 84, 49141096, 177102061/10000000, 11068879/625000, 84099999/5000000⟩

def vTree131 : ResidualTree :=
  (.leaf vQuote131_000)

private theorem raw131 (pe : LegendreInputs.PrimeEstimates) : raw 36 131 (5141091/2500000) :=
  richPrice pe 36 131 _ (125/1) vTree131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part10 (pe : LegendreInputs.PrimeEstimates) : List (Entry 36 prices pe) := [
  ⟨120,window (raw120 pe) (by decide +kernel)⟩,
  ⟨121,window (raw121 pe) (by decide +kernel)⟩,
  ⟨122,window (raw122 pe) (by decide +kernel)⟩,
  ⟨123,window (raw123 pe) (by decide +kernel)⟩,
  ⟨124,window (raw124 pe) (by decide +kernel)⟩,
  ⟨125,window (raw125 pe) (by decide +kernel)⟩,
  ⟨126,window (raw126 pe) (by decide +kernel)⟩,
  ⟨127,window (raw127 pe) (by decide +kernel)⟩,
  ⟨128,window (raw128 pe) (by decide +kernel)⟩,
  ⟨129,window (raw129 pe) (by decide +kernel)⟩,
  ⟨130,window (raw130 pe) (by decide +kernel)⟩,
  ⟨131,window (raw131 pe) (by decide +kernel)⟩]
#print axioms part10
end S9Reprice.Row37
