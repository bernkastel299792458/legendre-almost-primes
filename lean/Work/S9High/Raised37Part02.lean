import S9High.Raised37Budget
namespace S9Reprice.Row37
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote24_000 : ResidualQuote :=
  ⟨⟨2553806759, 1366, 204589723/10000000, 216608511/10000000, 54152127/2500000, 965112, 524288/524287, 219333/125000000000000000000000000⟩, 84, 1061249, 138749569/10000000, 34687393/2500000, 137799993/10000000⟩

def vTree24 : ResidualTree :=
  (.leaf vQuote24_000)

private theorem raw24 (pe : LegendreInputs.PrimeEstimates) : raw 36 24 (778727/312500) :=
  richPrice pe 36 24 _ (125/1) vTree24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote25_000 : ResidualQuote :=
  ⟨⟨2553806759, 1366, 40953003/2000000, 216608511/10000000, 54152127/2500000, 965112, 524288/524287, 1824939/1000000000000000000000000000⟩, 84, 1089398, 139011357/10000000, 868821/62500, 137799993/10000000⟩

def vTree25 : ResidualTree :=
  (.leaf vQuote25_000)

private theorem raw25 (pe : LegendreInputs.PrimeEstimates) : raw 36 25 (24878793/10000000) :=
  richPrice pe 36 25 _ (125/1) vTree25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote26_000 : ResidualQuote :=
  ⟨⟨2553806759, 1366, 205026399/10000000, 216608511/10000000, 54152127/2500000, 965112, 524288/524287, 1898027/1000000000000000000000000000⟩, 84, 1133029, 2788081/200000, 139404053/10000000, 137799993/10000000⟩

def vTree26 : ResidualTree :=
  (.leaf vQuote26_000)

private theorem raw26 (pe : LegendreInputs.PrimeEstimates) : raw 36 26 (24811547/10000000) :=
  richPrice pe 36 26 _ (125/1) vTree26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote27_000 : ResidualQuote :=
  ⟨⟨2725317930, 1396, 6425157/312500, 217258511/10000000, 54314627/2500000, 1167061, 524288/524287, 1974043/1000000000000000000000000000⟩, 84, 1178407, 139796739/10000000, 69898371/5000000, 13969999/1000000⟩

def vTree27 : ResidualTree :=
  (.leaf vQuote27_000)

private theorem raw27 (pe : LegendreInputs.PrimeEstimates) : raw 36 27 (12373143/5000000) :=
  richPrice pe 36 27 _ (125/1) vTree27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote28_000 : ResidualQuote :=
  ⟨⟨2908347623, 1427, 103091827/5000000, 217908511/10000000, 54477127/2500000, 1167061, 524288/524287, 2053103/1000000000000000000000000000⟩, 84, 1225602, 70094713/5000000, 140189429/10000000, 13969999/1000000⟩

def vTree28 : ResidualTree :=
  (.leaf vQuote28_000)

private theorem raw28 (pe : LegendreInputs.PrimeEstimates) : raw 36 28 (12341651/5000000) :=
  richPrice pe 36 28 _ (125/1) vTree28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote29_000 : ResidualQuote :=
  ⟨⟨2908347623, 1427, 4128863/200000, 217908511/10000000, 54477127/2500000, 1167061, 524288/524287, 213533/100000000000000000000000000⟩, 84, 1274687, 140582111/10000000, 70291057/5000000, 13969999/1000000⟩

def vTree29 : ResidualTree :=
  (.leaf vQuote29_000)

private theorem raw29 (pe : LegendreInputs.PrimeEstimates) : raw 36 29 (6155849/2500000) :=
  richPrice pe 36 29 _ (125/1) vTree29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote30_000 : ResidualQuote :=
  ⟨⟨3103669412, 1458, 12938861/625000, 218558511/10000000, 54639627/2500000, 1167061, 524288/524287, 44417/20000000000000000000000000⟩, 84, 1325738, 140974797/10000000, 352437/25000, 13969999/1000000⟩

def vTree30 : ResidualTree :=
  (.leaf vQuote30_000)

private theorem raw30 (pe : LegendreInputs.PrimeEstimates) : raw 36 30 (2455979/1000000) :=
  richPrice pe 36 30 _ (125/1) vTree30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote31_000 : ResidualQuote :=
  ⟨⟨3103669412, 1458, 207279429/10000000, 218558511/10000000, 54639627/2500000, 1167061, 524288/524287, 461959/200000000000000000000000000⟩, 84, 1378834, 70683743/5000000, 141367489/10000000, 13969999/1000000⟩

def vTree31 : ResidualTree :=
  (.leaf vQuote31_000)

private theorem raw31 (pe : LegendreInputs.PrimeEstimates) : raw 36 31 (24497813/10000000) :=
  richPrice pe 36 31 _ (125/1) vTree31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote32_000 : ResidualQuote :=
  ⟨⟨3103669412, 1458, 207535257/10000000, 218558511/10000000, 54639627/2500000, 1411269, 524288/524287, 1201151/500000000000000000000000000⟩, 84, 1434057, 141760179/10000000, 70880091/5000000, 141599997/10000000⟩

def vTree32 : ResidualTree :=
  (.leaf vQuote32_000)

private theorem raw32 (pe : LegendreInputs.PrimeEstimates) : raw 36 32 (12217949/5000000) :=
  richPrice pe 36 32 _ (125/1) vTree32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote33_000 : ResidualQuote :=
  ⟨⟨3103669412, 1458, 103894631/5000000, 218558511/10000000, 54639627/2500000, 1411269, 524288/524287, 1249257/500000000000000000000000000⟩, 84, 1491490, 7107643/500000, 142152863/10000000, 141599997/10000000⟩

def vTree33 : ResidualTree :=
  (.leaf vQuote33_000)

private theorem raw33 (pe : LegendreInputs.PrimeEstimates) : raw 36 33 (2437461/1000000) :=
  richPrice pe 36 33 _ (125/1) vTree33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote34_000 : ResidualQuote :=
  ⟨⟨3103669412, 1458, 208041469/10000000, 218558511/10000000, 54639627/2500000, 1411269, 524288/524287, 129929/50000000000000000000000000⟩, 84, 1551225, 142545553/10000000, 35636389/2500000, 141599997/10000000⟩

def vTree34 : ResidualTree :=
  (.leaf vQuote34_000)

private theorem raw34 (pe : LegendreInputs.PrimeEstimates) : raw 36 34 (759929/312500) :=
  richPrice pe 36 34 _ (125/1) vTree34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote35_000 : ResidualQuote :=
  ⟨⟨3312108822, 1490, 52155029/2500000, 219208511/10000000, 54802127/2500000, 1411269, 524288/524287, 2702653/1000000000000000000000000000⟩, 84, 1613351, 71469119/5000000, 142938241/10000000, 141599997/10000000⟩

def vTree35 : ResidualTree :=
  (.leaf vQuote35_000)

private theorem raw35 (pe : LegendreInputs.PrimeEstimates) : raw 36 35 (24254779/10000000) :=
  richPrice pe 36 35 _ (125/1) vTree35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part2 (pe : LegendreInputs.PrimeEstimates) : List (Entry 36 prices pe) := [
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
end S9Reprice.Row37
