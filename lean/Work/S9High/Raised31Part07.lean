import S9High.Raised31Budget
namespace S9Reprice.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote84_000 : ResidualQuote :=
  ⟨⟨74268801, 420, 18414561/1000000, 181232017/10000000, 90616007/5000000, 798108, 524288/524287, 96227754721/1000000000000000000000000000⟩, 73, 955667, 137701647/10000000, 2754033/200000, 135899991/10000000⟩

def vTree84 : ResidualTree :=
  (.leaf vQuote84_000)

private theorem raw84 (pe : LegendreInputs.PrimeEstimates) : raw 30 84 (2667437/1250000) :=
  richPrice pe 30 84 _ (105/1) vTree84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote85_000 : ResidualQuote :=
  ⟨⟨72683008, 417, 46047183/2500000, 181016183/10000000, 9050809/500000, 965112, 524288/524287, 50236271859/500000000000000000000000000⟩, 73, 997824, 3453333/250000, 138133323/10000000, 137799993/10000000⟩

def vTree85 : ResidualTree :=
  (.leaf vQuote85_000)

private theorem raw85 (pe : LegendreInputs.PrimeEstimates) : raw 30 85 (4259331/2000000) :=
  richPrice pe 30 85 _ (105/1) vTree85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote86_000 : ResidualQuote :=
  ⟨⟨71131074, 414, 92114169/5000000, 3616007/200000, 180800347/10000000, 965112, 524288/524287, 104904578419/1000000000000000000000000000⟩, 73, 1041840, 34641247/2500000, 138564991/10000000, 137799993/10000000⟩

def vTree86 : ResidualTree :=
  (.leaf vQuote86_000)

private theorem raw86 (pe : LegendreInputs.PrimeEstimates) : raw 30 86 (21254421/10000000) :=
  richPrice pe 30 86 _ (105/1) vTree86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote87_000 : ResidualQuote :=
  ⟨⟨70367579, 412, 36867031/2000000, 180692433/10000000, 18069243/1000000, 965112, 524288/524287, 26798345009/250000000000000000000000000⟩, 73, 1087797, 2779933/200000, 138996653/10000000, 137799993/10000000⟩

def vTree87 : ResidualTree :=
  (.leaf vQuote87_000)

private theorem raw87 (pe : LegendreInputs.PrimeEstimates) : raw 30 87 (5301373/2500000) :=
  richPrice pe 30 87 _ (105/1) vTree87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote88_000 : ResidualQuote :=
  ⟨⟨69612278, 411, 92176067/5000000, 180584517/10000000, 90292257/5000000, 965112, 524288/524287, 54766059293/500000000000000000000000000⟩, 73, 1111531, 17401561/1250000, 139212491/10000000, 137799993/10000000⟩

def vTree88 : ResidualTree :=
  (.leaf vQuote88_000)

private theorem raw88 (pe : LegendreInputs.PrimeEstimates) : raw 30 88 (2118489/1000000) :=
  richPrice pe 30 88 _ (105/1) vTree88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote89_000 : ResidualQuote :=
  ⟨⟨68125911, 408, 7371883/400000, 180368683/10000000, 4509217/250000, 965112, 524288/524287, 114363788339/1000000000000000000000000000⟩, 73, 1135782, 69714159/5000000, 139428321/10000000, 137799993/10000000⟩

def vTree89 : ResidualTree :=
  (.leaf vQuote89_000)

private theorem raw89 (pe : LegendreInputs.PrimeEstimates) : raw 30 89 (21165859/10000000) :=
  richPrice pe 30 89 _ (105/1) vTree89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote90_000 : ResidualQuote :=
  ⟨⟨66671281, 405, 184326247/10000000, 3603057/200000, 180152847/10000000, 1167061, 524288/524287, 119408592219/1000000000000000000000000000⟩, 73, 1185884, 139859989/10000000, 17482499/1250000, 13969999/1000000⟩

def vTree90 : ResidualTree :=
  (.leaf vQuote90_000)

private theorem raw90 (pe : LegendreInputs.PrimeEstimates) : raw 30 90 (10562819/5000000) :=
  richPrice pe 30 90 _ (105/1) vTree90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote91_000 : ResidualQuote :=
  ⟨⟨65247711, 402, 184351973/10000000, 179937017/10000000, 89968507/5000000, 1167061, 524288/524287, 124675931979/1000000000000000000000000000⟩, 73, 1238195, 140291651/10000000, 70145827/5000000, 13969999/1000000⟩

def vTree91 : ResidualTree :=
  (.leaf vQuote91_000)

private theorem raw91 (pe : LegendreInputs.PrimeEstimates) : raw 30 91 (10543003/5000000) :=
  richPrice pe 30 91 _ (105/1) vTree91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote92_000 : ResidualQuote :=
  ⟨⟨63854536, 399, 7374971/400000, 179721183/10000000, 8986059/500000, 1167061, 524288/524287, 65087812049/500000000000000000000000000⟩, 73, 1292814, 35180829/2500000, 140723319/10000000, 13969999/1000000⟩

def vTree92 : ResidualTree :=
  (.leaf vQuote92_000)

private theorem raw92 (pe : LegendreInputs.PrimeEstimates) : raw 30 92 (10522763/5000000) :=
  richPrice pe 30 92 _ (105/1) vTree92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote93_000 : ResidualQuote :=
  ⟨⟨62491109, 396, 184393173/10000000, 3590107/200000, 179505347/10000000, 1167061, 524288/524287, 212371747/1562500000000000000000000⟩, 73, 1349843, 141154987/10000000, 14115499/1000000, 13969999/1000000⟩

def vTree93 : ResidualTree :=
  (.leaf vQuote93_000)

private theorem raw93 (pe : LegendreInputs.PrimeEstimates) : raw 30 93 (21007341/10000000) :=
  richPrice pe 30 93 _ (105/1) vTree93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote94_000 : ResidualQuote :=
  ⟨⟨61156794, 393, 184408679/10000000, 179289517/10000000, 89644757/5000000, 1167061, 524288/524287, 28382703111/200000000000000000000000000⟩, 73, 1409387, 141586653/10000000, 4424583/312500, 13969999/1000000⟩

def vTree94 : ResidualTree :=
  (.leaf vQuote94_000)

private theorem raw94 (pe : LegendreInputs.PrimeEstimates) : raw 30 94 (20969727/10000000) :=
  richPrice pe 30 94 _ (105/1) vTree94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote95_000 : ResidualQuote :=
  ⟨⟨59850969, 391, 184420813/10000000, 179073683/10000000, 2238421/125000, 1167061, 524288/524287, 7408679511/50000000000000000000000000⟩, 73, 1471558, 142018321/10000000, 35504581/2500000, 13969999/1000000⟩

def vTree95 : ResidualTree :=
  (.leaf vQuote95_000)

private theorem raw95 (pe : LegendreInputs.PrimeEstimates) : raw 30 95 (10466341/5000000) :=
  richPrice pe 30 95 _ (105/1) vTree95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part7 (pe : LegendreInputs.PrimeEstimates) : List (Entry 30 prices pe) := [
  ⟨84,window (raw84 pe) (by decide +kernel)⟩,
  ⟨85,window (raw85 pe) (by decide +kernel)⟩,
  ⟨86,window (raw86 pe) (by decide +kernel)⟩,
  ⟨87,window (raw87 pe) (by decide +kernel)⟩,
  ⟨88,window (raw88 pe) (by decide +kernel)⟩,
  ⟨89,window (raw89 pe) (by decide +kernel)⟩,
  ⟨90,window (raw90 pe) (by decide +kernel)⟩,
  ⟨91,window (raw91 pe) (by decide +kernel)⟩,
  ⟨92,window (raw92 pe) (by decide +kernel)⟩,
  ⟨93,window (raw93 pe) (by decide +kernel)⟩,
  ⟨94,window (raw94 pe) (by decide +kernel)⟩,
  ⟨95,window (raw95 pe) (by decide +kernel)⟩]
#print axioms part7
end S9Reprice.Row31
