import S9High.Raised38Budget
namespace S9Reprice.Row38
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote216_000 : ResidualQuote :=
  ⟨⟨1300000000, 1091, 13932853/625000, 209856303/10000000, 2098563/100000, 11409991, 524288/524287, 247292221/500000000000000000000000000⟩, 84, 1000000000, 207232657/10000000, 10361633/500000, 81249999/5000000⟩

private def vQuote216_001 : ResidualQuote :=
  ⟨⟨1920863066, 1243, 226470859/10000000, 106880203/5000000, 213760403/10000000, 16684655, 524288/524287, 107923461/500000000000000000000000000⟩, 84, 1000000000, 207232657/10000000, 10361633/500000, 83149999/5000000⟩

def vTree216 : ResidualTree :=
  (.split
    (.leaf vQuote216_000)
    (.leaf vQuote216_001))

private theorem raw216 (pe : LegendreInputs.PrimeEstimates) : raw 37 216 (2412033/1250000) :=
  richPrice pe 37 216 _ (130/1) vTree216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote217_000 : ResidualQuote :=
  ⟨⟨1243690528, 1075, 111259651/5000000, 52353373/2500000, 209413489/10000000, 11409991, 524288/524287, 514889479/1000000000000000000000000000⟩, 84, 1000000000, 207232657/10000000, 10361633/500000, 81249999/5000000⟩

private def vQuote217_001 : ResidualQuote :=
  ⟨⟨1881849495, 1234, 226286189/10000000, 213555211/10000000, 26694401/1250000, 16684655, 524288/524287, 44977871/200000000000000000000000000⟩, 84, 1000000000, 207232657/10000000, 10361633/500000, 83149999/5000000⟩

def vTree217 : ResidualTree :=
  (.split
    (.leaf vQuote217_000)
    (.leaf vQuote217_001))

private theorem raw217 (pe : LegendreInputs.PrimeEstimates) : raw 37 217 (19290453/10000000) :=
  richPrice pe 37 217 _ (130/1) vTree217 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote218_000 : ResidualQuote :=
  ⟨⟨1218920955, 1068, 222334409/10000000, 1307577/62500, 209212317/10000000, 11409991, 524288/524287, 268014067/500000000000000000000000000⟩, 84, 1000000000, 207232657/10000000, 10361633/500000, 81249999/5000000⟩

private def vQuote218_001 : ResidualQuote :=
  ⟨⟨1843628307, 1226, 45220267/2000000, 42670003/2000000, 53337503/2500000, 16684655, 524288/524287, 1171553/5000000000000000000000000⟩, 84, 1000000000, 207232657/10000000, 10361633/500000, 83149999/5000000⟩

def vTree218 : ResidualTree :=
  (.split
    (.leaf vQuote218_000)
    (.leaf vQuote218_001))

private theorem raw218 (pe : LegendreInputs.PrimeEstimates) : raw 37 218 (9642273/5000000) :=
  richPrice pe 37 218 _ (130/1) vTree218 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part18 (pe : LegendreInputs.PrimeEstimates) : List (Entry 37 prices pe) := [
  ⟨216,window (raw216 pe) (by decide +kernel)⟩,
  ⟨217,window (raw217 pe) (by decide +kernel)⟩,
  ⟨218,window (raw218 pe) (by decide +kernel)⟩]
#print axioms part18
end S9Reprice.Row38
