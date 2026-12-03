import S9High.Raised30Budget
import S9High.AbelGroup30_001
import S9High.AbelGroup30_002
namespace S9Reprice.Row30
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote40_000 : ResidualQuote :=
  ⟨⟨26955866, 299, 165035967/10000000, 42774279/2500000, 171097113/10000000, 67507, 524288/524287, 38374894839/250000000000000000000000000⟩, 69, 77653, 112600053/10000000, 14075007/1250000, 13899983/1250000⟩

private def vQuote40_001 : ResidualQuote :=
  ⟨⟨47664932, 362, 34030573/2000000, 176797067/10000000, 22099633/1250000, 103983, 524288/524287, 24546288121/500000000000000000000000000⟩, 79, 111232, 29048433/2500000, 23238747/2000000, 57759913/5000000⟩

def vTree40 : ResidualTree :=
  (.split
    (.leaf vQuote40_000)
    (.leaf vQuote40_001))

private theorem raw40 (pe : LegendreInputs.PrimeEstimates) : raw 29 40 (476813/200000) :=
  richPrice pe 29 40 _ (100/1) vTree40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote41_000 : ResidualQuote :=
  ⟨⟨26414487, 297, 165067673/10000000, 170894233/10000000, 17089423/1000000, 67507, 524288/524287, 159856173179/1000000000000000000000000000⟩, 69, 79245, 56401497/5000000, 112802997/10000000, 13899983/1250000⟩

private def vQuote41_001 : ResidualQuote :=
  ⟨⟨46677401, 360, 170185281/10000000, 44146927/2500000, 35317541/2000000, 103983, 524288/524287, 25595903337/500000000000000000000000000⟩, 79, 113585, 58201533/5000000, 116403069/10000000, 57759913/5000000⟩

def vTree41 : ResidualTree :=
  (.split
    (.leaf vQuote41_000)
    (.leaf vQuote41_001))

private theorem raw41 (pe : LegendreInputs.PrimeEstimates) : raw 29 41 (23811829/10000000) :=
  richPrice pe 29 41 _ (100/1) vTree41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote42_000 : ResidualQuote :=
  ⟨⟨27622324, 302, 165552953/10000000, 3426827/200000, 171341347/10000000, 81633, 524288/524287, 41619000213/250000000000000000000000000⟩, 69, 82526, 22641737/2000000, 7075543/625000, 113099887/10000000⟩

private def vQuote42_001 : ResidualQuote :=
  ⟨⟨48780190, 365, 21334501/1250000, 3540567/200000, 177028347/10000000, 103983, 524288/524287, 26690400781/500000000000000000000000000⟩, 79, 118442, 23364357/2000000, 29205447/2500000, 57759913/5000000⟩

def vTree42 : ResidualTree :=
  (.split
    (.leaf vQuote42_000)
    (.leaf vQuote42_001))

private theorem raw42 (pe : LegendreInputs.PrimeEstimates) : raw 29 42 (23740447/10000000) :=
  richPrice pe 29 42 _ (100/1) vTree42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part3 (pe : LegendreInputs.PrimeEstimates) : List (Entry 29 prices pe) := [
  ⟨36,lift 29 floors 36 (by decide +kernel) (S9AbelCert.Row30Cell36.paid)⟩,
  ⟨37,lift 29 floors 37 (by decide +kernel) (S9AbelCert.Row30Cell37.paid)⟩,
  ⟨38,lift 29 floors 38 (by decide +kernel) (S9AbelCert.Row30Cell38.paid)⟩,
  ⟨39,lift 29 floors 39 (by decide +kernel) (S9AbelCert.Row30Cell39.paid)⟩,
  ⟨40,window (raw40 pe) (by decide +kernel)⟩,
  ⟨41,window (raw41 pe) (by decide +kernel)⟩,
  ⟨42,window (raw42 pe) (by decide +kernel)⟩,
  ⟨43,lift 29 floors 43 (by decide +kernel) (S9AbelCert.Row30Cell43.paid)⟩,
  ⟨44,lift 29 floors 44 (by decide +kernel) (S9AbelCert.Row30Cell44.paid)⟩,
  ⟨45,lift 29 floors 45 (by decide +kernel) (S9AbelCert.Row30Cell45.paid)⟩,
  ⟨46,lift 29 floors 46 (by decide +kernel) (S9AbelCert.Row30Cell46.paid)⟩,
  ⟨47,lift 29 floors 47 (by decide +kernel) (S9AbelCert.Row30Cell47.paid)⟩]
#print axioms part3
end S9Reprice.Row30
