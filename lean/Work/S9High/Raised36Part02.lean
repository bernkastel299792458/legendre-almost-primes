import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote24_000 : ResidualQuote :=
  ⟨⟨2109097805, 1282, 203825963/10000000, 214695263/10000000, 10734763/500000, 965112, 524288/524287, 6648897/500000000000000000000000000⟩, 84, 1089398, 139011357/10000000, 868821/62500, 137799993/10000000⟩

def vTree24 : ResidualTree :=
  (.leaf vQuote24_000)

private theorem raw24 (pe : LegendreInputs.PrimeEstimates) : raw 35 24 (25161841/10000000) :=
  richPrice pe 35 24 _ (122/1) vTree24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote25_000 : ResidualQuote :=
  ⟨⟨2095788945, 1279, 101979869/5000000, 214631961/10000000, 107315979/5000000, 965112, 524288/524287, 673361/50000000000000000000000000⟩, 84, 1117335, 17408071/1250000, 139264571/10000000, 137799993/10000000⟩

def vTree25 : ResidualTree :=
  (.leaf vQuote25_000)

private theorem raw25 (pe : LegendreInputs.PrimeEstimates) : raw 35 25 (3143813/1250000) :=
  richPrice pe 35 25 _ (122/1) vTree25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote26_000 : ResidualQuote :=
  ⟨⟨2056364139, 1271, 203947349/10000000, 107221027/5000000, 214442051/10000000, 965112, 524288/524287, 13988559/1000000000000000000000000000⟩, 84, 1131571, 139391173/10000000, 17423897/1250000, 137799993/10000000⟩

private def vQuote26_001 : ResidualQuote :=
  ⟨⟨2725317930, 1396, 20688007/1000000, 217258511/10000000, 54314627/2500000, 1411269, 524288/524287, 6521731/1000000000000000000000000000⟩, 84, 1433134, 141753741/10000000, 8859609/625000, 141599997/10000000⟩

def vTree26 : ResidualTree :=
  (.split
    (.leaf vQuote26_000)
    (.leaf vQuote26_001))

private theorem raw26 (pe : LegendreInputs.PrimeEstimates) : raw 35 26 (12035627/5000000) :=
  richPrice pe 35 26 _ (122/1) vTree26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote27_000 : ResidualQuote :=
  ⟨⟨2017680970, 1263, 40819429/2000000, 53563037/2500000, 42850429/2000000, 1167061, 524288/524287, 14530081/1000000000000000000000000000⟩, 84, 1175376, 27954197/2000000, 34942747/2500000, 13969999/1000000⟩

private def vQuote27_001 : ResidualQuote :=
  ⟨⟨2725317930, 1396, 207126381/10000000, 217258511/10000000, 54314627/2500000, 1411269, 524288/524287, 6778561/1000000000000000000000000000⟩, 84, 1489571, 71069993/5000000, 142139989/10000000, 141599997/10000000⟩

def vTree27 : ResidualTree :=
  (.split
    (.leaf vQuote27_000)
    (.leaf vQuote27_001))

private theorem raw27 (pe : LegendreInputs.PrimeEstimates) : raw 35 27 (24015017/10000000) :=
  richPrice pe 35 27 _ (122/1) vTree27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote28_000 : ResidualQuote :=
  ⟨⟨1979725487, 1255, 102122013/5000000, 107031121/5000000, 214062239/10000000, 1167061, 524288/524287, 7546283/500000000000000000000000000⟩, 84, 1220877, 140150799/10000000, 70075401/5000000, 13969999/1000000⟩

private def vQuote28_001 : ResidualQuote :=
  ⟨⟨2725317930, 1396, 207370961/10000000, 217258511/10000000, 54314627/2500000, 1411269, 524288/524287, 1409101/200000000000000000000000000⟩, 84, 1548232, 890789/62500, 142526243/10000000, 141599997/10000000⟩

def vTree28 : ResidualTree :=
  (.split
    (.leaf vQuote28_000)
    (.leaf vQuote28_001))

private theorem raw28 (pe : LegendreInputs.PrimeEstimates) : raw 35 28 (23955643/10000000) :=
  richPrice pe 35 28 _ (122/1) vTree28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote29_000 : ResidualQuote :=
  ⟨⟨2072939332, 1275, 204718307/10000000, 6703823/312500, 214522333/10000000, 1167061, 524288/524287, 7838413/500000000000000000000000000⟩, 84, 1268139, 140530609/10000000, 35132653/2500000, 13969999/1000000⟩

private def vQuote29_001 : ResidualQuote :=
  ⟨⟨2725317930, 1396, 207613811/10000000, 217258511/10000000, 54314627/2500000, 1411269, 524288/524287, 3661481/500000000000000000000000000⟩, 84, 1609202, 17864061/1250000, 142912491/10000000, 141599997/10000000⟩

def vTree29 : ResidualTree :=
  (.split
    (.leaf vQuote29_000)
    (.leaf vQuote29_001))

private theorem raw29 (pe : LegendreInputs.PrimeEstimates) : raw 35 29 (23890399/10000000) :=
  richPrice pe 35 29 _ (122/1) vTree29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote30_000 : ResidualQuote :=
  ⟨⟨2170542079, 1294, 102596239/5000000, 214982429/10000000, 107491213/5000000, 1167061, 524288/524287, 16283703/1000000000000000000000000000⟩, 84, 1317231, 70455211/5000000, 5636417/400000, 13969999/1000000⟩

private def vQuote30_001 : ResidualQuote :=
  ⟨⟨2725317930, 1396, 51963737/2500000, 217258511/10000000, 54314627/2500000, 1411269, 524288/524287, 1522269/200000000000000000000000000⟩, 84, 1672574, 71649371/5000000, 28659749/2000000, 141599997/10000000⟩

def vTree30 : ResidualTree :=
  (.split
    (.leaf vQuote30_000)
    (.leaf vQuote30_001))

private theorem raw30 (pe : LegendreInputs.PrimeEstimates) : raw 35 30 (186219/78125) :=
  richPrice pe 35 30 _ (122/1) vTree30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote31_000 : ResidualQuote :=
  ⟨⟨2129711058, 1286, 102667657/5000000, 214792523/10000000, 5369813/250000, 1167061, 524288/524287, 8457037/500000000000000000000000000⟩, 84, 1368224, 220766/15625, 141290243/10000000, 13969999/1000000⟩

private def vQuote31_001 : ResidualQuote :=
  ⟨⟨2725317930, 1396, 332951/16000, 217258511/10000000, 54314627/2500000, 1706576, 524288/524287, 1977771/250000000000000000000000000⟩, 84, 1738441, 143684991/10000000, 71842497/5000000, 71749997/5000000⟩

def vTree31 : ResidualTree :=
  (.split
    (.leaf vQuote31_000)
    (.leaf vQuote31_001))

private theorem raw31 (pe : LegendreInputs.PrimeEstimates) : raw 35 31 (1189029/500000) :=
  richPrice pe 35 31 _ (122/1) vTree31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote32_000 : ResidualQuote :=
  ⟨⟨2258398895, 1311, 12867097/625000, 215379221/10000000, 107689609/5000000, 1411269, 524288/524287, 8564787/500000000000000000000000000⟩, 84, 1421190, 2833401/200000, 141670053/10000000, 141599997/10000000⟩

def vTree32 : ResidualTree :=
  (.leaf vQuote32_000)

private theorem raw32 (pe : LegendreInputs.PrimeEstimates) : raw 35 32 (1482949/625000) :=
  richPrice pe 35 32 _ (122/1) vTree32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote33_000 : ResidualQuote :=
  ⟨⟨2229986858, 1306, 41177609/2000000, 215252617/10000000, 107626307/5000000, 1411269, 524288/524287, 17568847/1000000000000000000000000000⟩, 84, 1439297, 35449163/2500000, 28359331/2000000, 141599997/10000000⟩

def vTree33 : ResidualTree :=
  (.leaf vQuote33_000)

private theorem raw33 (pe : LegendreInputs.PrimeEstimates) : raw 35 33 (23703691/10000000) :=
  richPrice pe 35 33 _ (122/1) vTree33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote34_000 : ResidualQuote :=
  ⟨⟨2334984066, 1326, 51570547/2500000, 215712711/10000000, 53928177/2500000, 1411269, 524288/524287, 2281121/125000000000000000000000000⟩, 84, 1476207, 17756233/1250000, 142049867/10000000, 141599997/10000000⟩

def vTree34 : ResidualTree :=
  (.leaf vQuote34_000)

private theorem raw34 (pe : LegendreInputs.PrimeEstimates) : raw 35 34 (5917097/2500000) :=
  richPrice pe 35 34 _ (122/1) vTree34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote35_000 : ResidualQuote :=
  ⟨⟨2291059656, 1318, 206421037/10000000, 53880701/2500000, 215522801/10000000, 1411269, 524288/524287, 9477709/500000000000000000000000000⟩, 84, 1533354, 142429679/10000000, 71214841/5000000, 141599997/10000000⟩

def vTree35 : ResidualTree :=
  (.leaf vQuote35_000)

private theorem raw35 (pe : LegendreInputs.PrimeEstimates) : raw 35 35 (5901971/2500000) :=
  richPrice pe 35 35 _ (122/1) vTree35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part2 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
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
end S9Reprice.Row36
