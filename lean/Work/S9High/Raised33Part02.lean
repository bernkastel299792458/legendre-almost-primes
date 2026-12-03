import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote24_000 : ResidualQuote :=
  ⟨⟨414521967, 745, 194826447/10000000, 198426367/10000000, 49606591/2500000, 965112, 524288/524287, 466418319/250000000000000000000000000⟩, 84, 1020164, 69177369/5000000, 138354741/10000000, 137799993/10000000⟩

def vTree24 : ResidualTree :=
  (.leaf vQuote24_000)

private theorem raw24 (pe : LegendreInputs.PrimeEstimates) : raw 32 24 (22629053/10000000) :=
  richPrice pe 32 24 _ (112/1) vTree24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote25_000 : ResidualQuote :=
  ⟨⟨407379311, 741, 19491617/1000000, 99126277/5000000, 198252551/10000000, 965112, 524288/524287, 482917297/250000000000000000000000000⟩, 84, 1056251, 138702363/10000000, 69351183/5000000, 137799993/10000000⟩

def vTree25 : ResidualTree :=
  (.leaf vQuote25_000)

private theorem raw25 (pe : LegendreInputs.PrimeEstimates) : raw 32 25 (11292989/5000000) :=
  richPrice pe 32 25 _ (112/1) vTree25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote26_000 : ResidualQuote :=
  ⟨⟨400359731, 737, 97501761/5000000, 99039371/5000000, 198078739/10000000, 965112, 524288/524287, 999999813/500000000000000000000000000⟩, 84, 1093614, 69524991/5000000, 27809997/2000000, 137799993/10000000⟩

def vTree26 : ResidualTree :=
  (.leaf vQuote26_000)

private theorem raw26 (pe : LegendreInputs.PrimeEstimates) : raw 32 26 (22540433/10000000) :=
  richPrice pe 32 26 _ (112/1) vTree26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote27_000 : ResidualQuote :=
  ⟨⟨393461105, 732, 195088523/10000000, 197904929/10000000, 98952463/5000000, 965112, 524288/524287, 2070747169/1000000000000000000000000000⟩, 84, 1132300, 69698807/5000000, 139397617/10000000, 137799993/10000000⟩

def vTree27 : ResidualTree :=
  (.leaf vQuote27_000)

private theorem raw27 (pe : LegendreInputs.PrimeEstimates) : raw 32 27 (11246759/5000000) :=
  richPrice pe 32 27 _ (112/1) vTree27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote28_000 : ResidualQuote :=
  ⟨⟨412650493, 744, 195545329/10000000, 198381117/10000000, 99190557/5000000, 1167061, 524288/524287, 2143997321/1000000000000000000000000000⟩, 84, 1172353, 8734077/625000, 27949047/2000000, 13969999/1000000⟩

def vTree28 : ResidualTree :=
  (.leaf vQuote28_000)

private theorem raw28 (pe : LegendreInputs.PrimeEstimates) : raw 32 28 (11223511/5000000) :=
  richPrice pe 32 28 _ (112/1) vTree28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote29_000 : ResidualQuote :=
  ⟨⟨405540084, 740, 39125559/2000000, 24775913/1250000, 198207301/10000000, 1167061, 524288/524287, 2219838607/1000000000000000000000000000⟩, 84, 1213824, 140092861/10000000, 2188951/156250, 13969999/1000000⟩

def vTree29 : ResidualTree :=
  (.leaf vQuote29_000)

private theorem raw29 (pe : LegendreInputs.PrimeEstimates) : raw 32 29 (17923/8000) :=
  richPrice pe 32 29 _ (112/1) vTree29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote30_000 : ResidualQuote :=
  ⟨⟨398552196, 735, 19570793/1000000, 49508373/2500000, 198033489/10000000, 1167061, 524288/524287, 459672537/200000000000000000000000000⟩, 84, 1256762, 14044049/1000000, 140440493/10000000, 13969999/1000000⟩

def vTree30 : ResidualTree :=
  (.leaf vQuote30_000)

private theorem raw30 (pe : LegendreInputs.PrimeEstimates) : raw 32 30 (22362659/10000000) :=
  richPrice pe 32 30 _ (112/1) vTree30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote31_000 : ResidualQuote :=
  ⟨⟨391684716, 731, 9789287/500000, 197859679/10000000, 49464919/2500000, 1167061, 524288/524287, 1189832229/500000000000000000000000000⟩, 84, 1301218, 8799257/625000, 28157623/2000000, 13969999/1000000⟩

def vTree31 : ResidualTree :=
  (.leaf vQuote31_000)

private theorem raw31 (pe : LegendreInputs.PrimeEstimates) : raw 32 31 (5580497/2500000) :=
  richPrice pe 32 31 _ (112/1) vTree31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote32_000 : ResidualQuote :=
  ⟨⟨387172264, 728, 9794763/500000, 49435951/2500000, 197743801/10000000, 1167061, 524288/524287, 2435457183/1000000000000000000000000000⟩, 84, 1347247, 141135737/10000000, 7056787/500000, 13969999/1000000⟩

def vTree32 : ResidualTree :=
  (.leaf vQuote32_000)

private theorem raw32 (pe : LegendreInputs.PrimeEstimates) : raw 32 32 (22277563/10000000) :=
  richPrice pe 32 32 _ (112/1) vTree32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote33_000 : ResidualQuote :=
  ⟨⟨384935570, 727, 48994643/2500000, 197685867/10000000, 24710733/1250000, 1167061, 524288/524287, 2463842181/1000000000000000000000000000⟩, 84, 1378834, 70683743/5000000, 141367489/10000000, 13969999/1000000⟩

def vTree33 : ResidualTree :=
  (.leaf vQuote33_000)

private theorem raw33 (pe : LegendreInputs.PrimeEstimates) : raw 32 33 (5561409/2500000) :=
  richPrice pe 32 33 _ (112/1) vTree33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote34_000 : ResidualQuote :=
  ⟨⟨378302719, 723, 195934437/10000000, 98756027/5000000, 197512051/10000000, 1167061, 524288/524287, 637749397/250000000000000000000000000⟩, 84, 1394904, 884271/62500, 141483363/10000000, 13969999/1000000⟩

def vTree34 : ResidualTree :=
  (.leaf vQuote34_000)

private theorem raw34 (pe : LegendreInputs.PrimeEstimates) : raw 32 34 (1111699/500000) :=
  richPrice pe 32 34 _ (112/1) vTree34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote35_000 : ResidualQuote :=
  ⟨⟨396752821, 734, 196390379/10000000, 98994121/5000000, 197988239/10000000, 1411269, 524288/524287, 2641236011/1000000000000000000000000000⟩, 84, 1444247, 28366197/2000000, 35457747/2500000, 141599997/10000000⟩

def vTree35 : ResidualTree :=
  (.leaf vQuote35_000)

private theorem raw35 (pe : LegendreInputs.PrimeEstimates) : raw 32 35 (22190109/10000000) :=
  richPrice pe 32 35 _ (112/1) vTree35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part2 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
  ⟨24,window (raw24 pe) (by decide +kernel)⟩,
  ⟨25,window (raw25 pe) (by decide +kernel)⟩,
  ⟨26,window (raw26 pe) (by decide +kernel)⟩,
  ⟨27,window (raw27 pe) (by decide +kernel)⟩,
  ⟨28,window (raw28 pe) (by decide +kernel)⟩,
  ⟨29,window (raw29 pe) (by decide +kernel)⟩,
  ⟨30,window (raw30 pe) (by decide +kernel)⟩,
  ⟨31,window (raw31 pe) (by decide +kernel)⟩,
  ⟨32,window (raw32 pe) (by decide +kernel)⟩,
  ⟨33,window (raw33 pe) (by decide +kernel)⟩,
  ⟨34,window (raw34 pe) (by decide +kernel)⟩,
  ⟨35,window (raw35 pe) (by decide +kernel)⟩]
#print axioms part2
end S9Reprice.Row33
