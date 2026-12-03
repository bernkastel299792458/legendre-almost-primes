import S9High.Raised34Budget
namespace S9Reprice.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote24_000 : ResidualQuote :=
  ⟨⟨849454791, 947, 24876523/1250000, 102800527/5000000, 205601051/10000000, 965112, 524288/524287, 264129569/1000000000000000000000000000⟩, 84, 1065813, 138792483/10000000, 69396243/5000000, 137799993/10000000⟩

def vTree24 : ResidualTree :=
  (.leaf vQuote24_000)

private theorem raw24 (pe : LegendreInputs.PrimeEstimates) : raw 33 24 (11835091/5000000) :=
  richPrice pe 33 24 _ (114/1) vTree24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote25_000 : ResidualQuote :=
  ⟨⟨895675385, 963, 49876997/2500000, 25766361/1250000, 41226177/2000000, 965112, 524288/524287, 135277189/500000000000000000000000000⟩, 84, 1104937, 139152987/10000000, 13915299/1000000, 137799993/10000000⟩

def vTree25 : ResidualTree :=
  (.leaf vQuote25_000)

private theorem raw25 (pe : LegendreInputs.PrimeEstimates) : raw 33 25 (23618933/10000000) :=
  richPrice pe 33 25 _ (114/1) vTree25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote26_000 : ResidualQuote :=
  ⟨⟨890310004, 962, 39923461/2000000, 51517701/2500000, 206070801/10000000, 965112, 524288/524287, 273825153/1000000000000000000000000000⟩, 84, 1131814, 139393321/10000000, 34848331/2500000, 137799993/10000000⟩

def vTree26 : ResidualTree :=
  (.leaf vQuote26_000)

private theorem raw26 (pe : LegendreInputs.PrimeEstimates) : raw 33 26 (11790693/5000000) :=
  richPrice pe 33 26 _ (114/1) vTree26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote27_000 : ResidualQuote :=
  ⟨⟨874405932, 956, 24948861/1250000, 102945277/5000000, 205890551/10000000, 965112, 524288/524287, 283876639/1000000000000000000000000000⟩, 84, 1145496, 139513481/10000000, 34878371/2500000, 137799993/10000000⟩

def vTree27 : ResidualTree :=
  (.leaf vQuote27_000)

private theorem raw27 (pe : LegendreInputs.PrimeEstimates) : raw 33 27 (11782941/5000000) :=
  richPrice pe 33 27 _ (114/1) vTree27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote28_000 : ResidualQuote :=
  ⟨⟨916461190, 971, 200054189/10000000, 12897519/625000, 206360301/10000000, 1167061, 524288/524287, 73574273/250000000000000000000000000⟩, 84, 1187545, 69936993/5000000, 139873989/10000000, 13969999/1000000⟩

def vTree28 : ResidualTree :=
  (.leaf vQuote28_000)

private theorem raw28 (pe : LegendreInputs.PrimeEstimates) : raw 33 28 (940427/400000) :=
  richPrice pe 33 28 _ (114/1) vTree28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote29_000 : ResidualQuote :=
  ⟨⟨900089966, 965, 200166271/10000000, 103090027/5000000, 206180051/10000000, 1167061, 524288/524287, 38137507/125000000000000000000000000⟩, 84, 1231137, 28046897/2000000, 17529311/1250000, 13969999/1000000⟩

def vTree29 : ResidualTree :=
  (.leaf vQuote29_000)

private theorem raw29 (pe : LegendreInputs.PrimeEstimates) : raw 33 29 (183308/78125) :=
  richPrice pe 33 29 _ (114/1) vTree29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote30_000 : ResidualQuote :=
  ⟨⟨884011190, 959, 200275797/10000000, 51499951/2500000, 205999801/10000000, 1167061, 524288/524287, 316299571/1000000000000000000000000000⟩, 84, 1276329, 17574373/1250000, 140594987/10000000, 13969999/1000000⟩

def vTree30 : ResidualTree :=
  (.leaf vQuote30_000)

private theorem raw30 (pe : LegendreInputs.PrimeEstimates) : raw 33 30 (23414789/10000000) :=
  richPrice pe 33 30 _ (114/1) vTree30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote31_000 : ResidualQuote :=
  ⟨⟨868219637, 953, 200382783/10000000, 102909777/5000000, 205819551/10000000, 1167061, 524288/524287, 65582039/200000000000000000000000000⟩, 84, 1323181, 140955491/10000000, 70477747/5000000, 13969999/1000000⟩

def vTree31 : ResidualTree :=
  (.leaf vQuote31_000)

private theorem raw31 (pe : LegendreInputs.PrimeEstimates) : raw 33 31 (5842079/2500000) :=
  richPrice pe 33 31 _ (114/1) vTree31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote32_000 : ResidualQuote :=
  ⟨⟨852710177, 948, 50121807/2500000, 25704913/1250000, 205639301/10000000, 1167061, 524288/524287, 339947017/1000000000000000000000000000⟩, 84, 1371751, 8832249/625000, 141315987/10000000, 13969999/1000000⟩

def vTree32 : ResidualTree :=
  (.leaf vQuote32_000)

private theorem raw32 (pe : LegendreInputs.PrimeEstimates) : raw 33 32 (1165753/500000) :=
  richPrice pe 33 32 _ (114/1) vTree32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote33_000 : ResidualQuote :=
  ⟨⟨904526306, 967, 40203097/2000000, 206229221/10000000, 103114609/5000000, 1411269, 524288/524287, 34405669/100000000000000000000000000⟩, 84, 1422105, 70838243/5000000, 141676489/10000000, 141599997/10000000⟩

def vTree33 : ResidualTree :=
  (.leaf vQuote33_000)

private theorem raw33 (pe : LegendreInputs.PrimeEstimates) : raw 33 33 (11630881/5000000) :=
  richPrice pe 33 33 _ (114/1) vTree33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote34_000 : ResidualQuote :=
  ⟨⟨893721961, 963, 100508269/5000000, 103054527/5000000, 206109051/10000000, 1411269, 524288/524287, 88106421/250000000000000000000000000⟩, 84, 1439297, 35449163/2500000, 28359331/2000000, 141599997/10000000⟩

def vTree34 : ResidualTree :=
  (.leaf vQuote34_000)

private theorem raw34 (pe : LegendreInputs.PrimeEstimates) : raw 33 34 (23247017/10000000) :=
  richPrice pe 33 34 _ (114/1) vTree34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote35_000 : ResidualQuote :=
  ⟨⟨877756939, 957, 50262689/2500000, 51482201/2500000, 205928801/10000000, 1411269, 524288/524287, 365362413/1000000000000000000000000000⟩, 84, 1474308, 142036991/10000000, 71018497/5000000, 141599997/10000000⟩

def vTree35 : ResidualTree :=
  (.leaf vQuote35_000)

private theorem raw35 (pe : LegendreInputs.PrimeEstimates) : raw 33 35 (580433/250000) :=
  richPrice pe 33 35 _ (114/1) vTree35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part2 (pe : LegendreInputs.PrimeEstimates) : List (Entry 33 prices pe) := [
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
end S9Reprice.Row34
