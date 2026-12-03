import S9High.Raised30Budget
import S9High.AbelGroup30_000
import S9High.AbelGroup30_001
namespace S9Reprice.Row30
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote24_000 : ResidualQuote :=
  ⟨⟨26404275, 297, 10036333/625000, 85445183/5000000, 170890363/10000000, 38177, 524288/524287, 83516801457/1000000000000000000000000000⟩, 69, 42249, 53256679/5000000, 106513361/10000000, 26374971/2500000⟩

private def vQuote24_001 : ResidualQuote :=
  ⟨⟨47145259, 361, 165673081/10000000, 88343721/5000000, 176687439/10000000, 55826, 524288/524287, 26196683707/1000000000000000000000000000⟩, 79, 59355, 21982583/2000000, 54956459/5000000, 27324987/2500000⟩

def vTree24 : ResidualTree :=
  (.split
    (.leaf vQuote24_000)
    (.leaf vQuote24_001))

private theorem raw24 (pe : LegendreInputs.PrimeEstimates) : raw 29 24 (25113639/10000000) :=
  richPrice pe 29 24 _ (100/1) vTree24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote25_000 : ResidualQuote :=
  ⟨⟨25873974, 295, 160644261/10000000, 170687483/10000000, 4267187/250000, 38177, 524288/524287, 2717979003/31250000000000000000000000⟩, 69, 43115, 106716261/10000000, 13339533/1250000, 26374971/2500000⟩

private def vQuote25_001 : ResidualQuote :=
  ⟨⟨46168494, 358, 82914301/5000000, 176478083/10000000, 275747/15625, 55826, 524288/524287, 27316870909/1000000000000000000000000000⟩, 79, 60611, 22024463/2000000, 55061159/5000000, 27324987/2500000⟩

def vTree25 : ResidualTree :=
  (.split
    (.leaf vQuote25_000)
    (.leaf vQuote25_001))

private theorem raw25 (pe : LegendreInputs.PrimeEstimates) : raw 29 25 (25059249/10000000) :=
  richPrice pe 29 25 _ (100/1) vTree25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote26_000 : ResidualQuote :=
  ⟨⟨25354324, 293, 8042779/500000, 852423/50000, 170484597/10000000, 38177, 524288/524287, 18115415259/200000000000000000000000000⟩, 69, 44901, 13390269/1250000, 21424431/2000000, 26374971/2500000⟩

private def vQuote26_001 : ResidualQuote :=
  ⟨⟨45211966, 356, 41510949/2500000, 7050749/400000, 88134361/5000000, 55826, 524288/524287, 7121239511/250000000000000000000000000⟩, 79, 63202, 110540911/10000000, 55270457/5000000, 27324987/2500000⟩

def vTree26 : ResidualTree :=
  (.split
    (.leaf vQuote26_000)
    (.leaf vQuote26_001))

private theorem raw26 (pe : LegendreInputs.PrimeEstimates) : raw 29 26 (24963917/10000000) :=
  richPrice pe 29 26 _ (100/1) vTree26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote27_000 : ResidualQuote :=
  ⟨⟨24845110, 291, 161062217/10000000, 170281717/10000000, 85140857/5000000, 46166, 524288/524287, 94327977021/1000000000000000000000000000⟩, 69, 46760, 107527833/10000000, 26881959/2500000, 107399987/10000000⟩

private def vQuote27_001 : ResidualQuote :=
  ⟨⟨44275255, 353, 83127247/5000000, 176059367/10000000, 44014841/2500000, 55826, 524288/524287, 29702993343/1000000000000000000000000000⟩, 79, 65905, 55479847/5000000, 110959697/10000000, 27324987/2500000⟩

def vTree27 : ResidualTree :=
  (.split
    (.leaf vQuote27_000)
    (.leaf vQuote27_001))

private theorem raw27 (pe : LegendreInputs.PrimeEstimates) : raw 29 27 (24875177/10000000) :=
  richPrice pe 29 27 _ (100/1) vTree27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote32_000 : ResidualQuote :=
  ⟨⟨22448399, 282, 162028981/10000000, 1692673/100000, 169267297/10000000, 55826, 524288/524287, 115545126583/1000000000000000000000000000⟩, 69, 57278, 109556717/10000000, 1369459/125000, 27324987/2500000⟩

private def vQuote32_001 : ResidualQuote :=
  ⟨⟨39874889, 341, 83619711/5000000, 7000503/400000, 43753143/2500000, 67507, 524288/524287, 7324085111/200000000000000000000000000⟩, 79, 81254, 14131669/1250000, 22610671/2000000, 13899983/1250000⟩

def vTree32 : ResidualTree :=
  (.split
    (.leaf vQuote32_000)
    (.leaf vQuote32_001))

private theorem raw32 (pe : LegendreInputs.PrimeEstimates) : raw 29 32 (24440923/10000000) :=
  richPrice pe 29 32 _ (100/1) vTree32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote33_000 : ResidualQuote :=
  ⟨⟨21997547, 280, 81104599/5000000, 169064417/10000000, 84532207/5000000, 55826, 524288/524287, 6016499147/50000000000000000000000000⟩, 69, 59650, 109962493/10000000, 859082/78125, 27324987/2500000⟩

private def vQuote33_001 : ResidualQuote :=
  ⟨⟨39048753, 339, 41855727/2500000, 174803217/10000000, 87401607/5000000, 81633, 524288/524287, 19093169363/500000000000000000000000000⟩, 79, 84728, 113472013/10000000, 7092001/625000, 113099887/10000000⟩

def vTree33 : ResidualTree :=
  (.split
    (.leaf vQuote33_000)
    (.leaf vQuote33_001))

private theorem raw33 (pe : LegendreInputs.PrimeEstimates) : raw 29 33 (4870817/2000000) :=
  richPrice pe 29 33 _ (100/1) vTree33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote34_000 : ResidualQuote :=
  ⟨⟨23003413, 284, 20347681/1250000, 169511533/10000000, 16951153/1000000, 55826, 524288/524287, 31328246423/250000000000000000000000000⟩, 69, 62120, 110368231/10000000, 55184117/5000000, 27324987/2500000⟩

private def vQuote34_001 : ResidualQuote :=
  ⟨⟨40807877, 344, 41979317/2500000, 87621929/5000000, 35048771/2000000, 81633, 524288/524287, 39819211361/1000000000000000000000000000⟩, 79, 88351, 56945363/5000000, 113890729/10000000, 113099887/10000000⟩

def vTree34 : ResidualTree :=
  (.split
    (.leaf vQuote34_000)
    (.leaf vQuote34_001))

private theorem raw34 (pe : LegendreInputs.PrimeEstimates) : raw 29 34 (4855129/2000000) :=
  richPrice pe 29 34 _ (100/1) vTree34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part2 (pe : LegendreInputs.PrimeEstimates) : List (Entry 29 prices pe) := [
  ⟨24,window (raw24 pe) (by decide +kernel)⟩,
  ⟨25,window (raw25 pe) (by decide +kernel)⟩,
  ⟨26,window (raw26 pe) (by decide +kernel)⟩,
  ⟨27,window (raw27 pe) (by decide +kernel)⟩,
  ⟨28,lift 29 floors 28 (by decide +kernel) (S9AbelCert.Row30Cell28.paid)⟩,
  ⟨29,lift 29 floors 29 (by decide +kernel) (S9AbelCert.Row30Cell29.paid)⟩,
  ⟨30,lift 29 floors 30 (by decide +kernel) (S9AbelCert.Row30Cell30.paid)⟩,
  ⟨31,lift 29 floors 31 (by decide +kernel) (S9AbelCert.Row30Cell31.paid)⟩,
  ⟨32,window (raw32 pe) (by decide +kernel)⟩,
  ⟨33,window (raw33 pe) (by decide +kernel)⟩,
  ⟨34,window (raw34 pe) (by decide +kernel)⟩,
  ⟨35,lift 29 floors 35 (by decide +kernel) (S9AbelCert.Row30Cell35.paid)⟩]
#print axioms part2
end S9Reprice.Row30
