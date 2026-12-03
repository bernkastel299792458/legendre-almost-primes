import S9High.Raised31Budget
namespace S9Reprice.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote144_000 : ResidualQuote :=
  ⟨⟨26951105, 299, 36656481/2000000, 3421907/200000, 171095347/10000000, 660003, 524288/524287, 67455116621/62500000000000000000000000⟩, 73, 10718694, 161874997/10000000, 259/16, 26799999/2000000⟩

def vTree144 : ResidualTree :=
  (.leaf vQuote144_000)

private theorem raw144 (pe : LegendreInputs.PrimeEstimates) : raw 30 144 (19712347/10000000) :=
  richPrice pe 30 144 _ (105/1) vTree144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote145_000 : ResidualQuote :=
  ⟨⟨26375642, 297, 91580143/5000000, 42719879/2500000, 170879513/10000000, 660003, 524288/524287, 563445519299/500000000000000000000000000⟩, 73, 11191516, 20288333/1250000, 162306667/10000000, 26799999/2000000⟩

def vTree145 : ResidualTree :=
  (.leaf vQuote145_000)

private theorem raw145 (pe : LegendreInputs.PrimeEstimates) : raw 30 145 (19695369/10000000) :=
  richPrice pe 30 145 _ (105/1) vTree145 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote146_000 : ResidualQuote :=
  ⟨⟨25812468, 295, 183035451/10000000, 170663683/10000000, 266662/15625, 660003, 524288/524287, 1176600342277/1000000000000000000000000000⟩, 73, 11685195, 162738331/10000000, 81369167/5000000, 26799999/2000000⟩

def vTree146 : ResidualTree :=
  (.leaf vQuote146_000)

private theorem raw146 (pe : LegendreInputs.PrimeEstimates) : raw 30 146 (19678787/10000000) :=
  richPrice pe 30 146 _ (105/1) vTree146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote147_000 : ResidualQuote :=
  ⟨⟨25261318, 293, 22863489/1250000, 3408957/200000, 170447847/10000000, 660003, 524288/524287, 614251208869/500000000000000000000000000⟩, 73, 12200651, 163169997/10000000, 16317/1000, 26799999/2000000⟩

def vTree147 : ResidualTree :=
  (.leaf vQuote147_000)

private theorem raw147 (pe : LegendreInputs.PrimeEstimates) : raw 30 147 (2457827/1250000) :=
  richPrice pe 30 147 _ (105/1) vTree147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote148_000 : ResidualQuote :=
  ⟨⟨24721936, 291, 182777679/10000000, 170232017/10000000, 85116007/5000000, 545795, 524288/524287, 128269399231/100000000000000000000000000⟩, 73, 12738845, 1278138/78125, 163601667/10000000, 66049993/5000000⟩

def vTree148 : ResidualTree :=
  (.leaf vQuote148_000)

private theorem raw148 (pe : LegendreInputs.PrimeEstimates) : raw 30 148 (19646843/10000000) :=
  richPrice pe 30 148 _ (105/1) vTree148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote149_000 : ResidualQuote :=
  ⟨⟨24194071, 289, 91322381/5000000, 170016183/10000000, 8500809/500000, 545795, 524288/524287, 669638030073/500000000000000000000000000⟩, 73, 13300780, 164033331/10000000, 82016667/5000000, 66049993/5000000⟩

def vTree149 : ResidualTree :=
  (.leaf vQuote149_000)

private theorem raw149 (pe : LegendreInputs.PrimeEstimates) : raw 30 149 (19631463/10000000) :=
  richPrice pe 30 149 _ (105/1) vTree149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote150_000 : ResidualQuote :=
  ⟨⟨23677477, 287, 7300367/400000, 3396007/200000, 169800347/10000000, 545795, 524288/524287, 349588517611/250000000000000000000000000⟩, 73, 13887502, 164464997/10000000, 32893/2000, 66049993/5000000⟩

def vTree150 : ResidualTree :=
  (.leaf vQuote150_000)

private theorem raw150 (pe : LegendreInputs.PrimeEstimates) : raw 30 150 (122603/62500) :=
  richPrice pe 30 150 _ (105/1) vTree150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote151_000 : ResidualQuote :=
  ⟨⟨23423332, 286, 182466321/10000000, 169692433/10000000, 16969243/1000000, 545795, 524288/524287, 1428863273253/1000000000000000000000000000⟩, 73, 14500107, 20612083/1250000, 164896667/10000000, 66049993/5000000⟩

def vTree151 : ResidualTree :=
  (.leaf vQuote151_000)

private theorem raw151 (pe : LegendreInputs.PrimeEstimates) : raw 30 151 (3919/2000) :=
  richPrice pe 30 151 _ (105/1) vTree151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote152_000 : ResidualQuote :=
  ⟨⟨23171914, 285, 182396407/10000000, 42396129/2500000, 169584513/10000000, 545795, 524288/524287, 730019061983/500000000000000000000000000⟩, 73, 14816469, 165112497/10000000, 13209/800, 66049993/5000000⟩

def vTree152 : ResidualTree :=
  (.leaf vQuote152_000)

private theorem raw152 (pe : LegendreInputs.PrimeEstimates) : raw 30 152 (19587667/10000000) :=
  richPrice pe 30 152 _ (105/1) vTree152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote153_000 : ResidualQuote :=
  ⟨⟨22677145, 283, 18223003/1000000, 169368683/10000000, 4234217/250000, 545795, 524288/524287, 762221589113/500000000000000000000000000⟩, 73, 15139734, 165328331/10000000, 82664167/5000000, 66049993/5000000⟩

def vTree153 : ResidualTree :=
  (.leaf vQuote153_000)

private theorem raw153 (pe : LegendreInputs.PrimeEstimates) : raw 30 153 (19587571/10000000) :=
  richPrice pe 30 153 _ (105/1) vTree153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote154_000 : ResidualQuote :=
  ⟨⟨22192941, 281, 91043247/5000000, 3383057/200000, 169152847/10000000, 545795, 524288/524287, 795844630867/500000000000000000000000000⟩, 73, 15807576, 165759997/10000000, 2072/125, 66049993/5000000⟩

def vTree154 : ResidualTree :=
  (.leaf vQuote154_000)

private theorem raw154 (pe : LegendreInputs.PrimeEstimates) : raw 30 154 (19573521/10000000) :=
  richPrice pe 30 154 _ (105/1) vTree154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote155_000 : ResidualQuote :=
  ⟨⟨21719076, 279, 18194033/1000000, 168937017/10000000, 84468507/5000000, 545795, 524288/524287, 1661901697687/1000000000000000000000000000⟩, 73, 16504879, 10386979/625000, 166191667/10000000, 66049993/5000000⟩

def vTree155 : ResidualTree :=
  (.leaf vQuote155_000)

private theorem raw155 (pe : LegendreInputs.PrimeEstimates) : raw 30 155 (2444983/1250000) :=
  richPrice pe 30 155 _ (105/1) vTree155 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part12 (pe : LegendreInputs.PrimeEstimates) : List (Entry 30 prices pe) := [
  ⟨144,window (raw144 pe) (by decide +kernel)⟩,
  ⟨145,window (raw145 pe) (by decide +kernel)⟩,
  ⟨146,window (raw146 pe) (by decide +kernel)⟩,
  ⟨147,window (raw147 pe) (by decide +kernel)⟩,
  ⟨148,window (raw148 pe) (by decide +kernel)⟩,
  ⟨149,window (raw149 pe) (by decide +kernel)⟩,
  ⟨150,window (raw150 pe) (by decide +kernel)⟩,
  ⟨151,window (raw151 pe) (by decide +kernel)⟩,
  ⟨152,window (raw152 pe) (by decide +kernel)⟩,
  ⟨153,window (raw153 pe) (by decide +kernel)⟩,
  ⟨154,window (raw154 pe) (by decide +kernel)⟩,
  ⟨155,window (raw155 pe) (by decide +kernel)⟩]
#print axioms part12
end S9Reprice.Row31
