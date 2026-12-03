import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote120_000 : ResidualQuote :=
  ⟨⟨133402346, 510, 1583203/80000, 46772201/2500000, 187088801/10000000, 2063677, 524288/524287, 9824115539/250000000000000000000000000⟩, 84, 21738054, 42236437/2500000, 168945751/10000000, 72699999/5000000⟩

def vTree120 : ResidualTree :=
  (.leaf vQuote120_000)

private theorem raw120 (pe : LegendreInputs.PrimeEstimates) : raw 32 120 (4014683/2000000) :=
  richPrice pe 32 120 _ (112/1) vTree120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote121_000 : ResidualQuote :=
  ⟨⟨132631681, 509, 197898019/10000000, 187030867/10000000, 11689429/625000, 2063677, 524288/524287, 19877229151/500000000000000000000000000⟩, 84, 22247717, 84588749/5000000, 169177501/10000000, 72699999/5000000⟩

def vTree121 : ResidualTree :=
  (.leaf vQuote121_000)

private theorem raw121 (pe : LegendreInputs.PrimeEstimates) : raw 32 121 (250749/125000) :=
  richPrice pe 32 121 _ (112/1) vTree121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote122_000 : ResidualQuote :=
  ⟨⟨130346295, 507, 197777669/10000000, 93428527/5000000, 186857051/10000000, 2063677, 524288/524287, 41160723697/1000000000000000000000000000⟩, 84, 22507011, 169293373/10000000, 2645209/156250, 72699999/5000000⟩

def vTree122 : ResidualTree :=
  (.leaf vQuote122_000)

private theorem raw122 (pe : LegendreInputs.PrimeEstimates) : raw 32 122 (2006043/1000000) :=
  richPrice pe 32 122 _ (112/1) vTree122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote123_000 : ResidualQuote :=
  ⟨⟨128100289, 504, 49425169/2500000, 93341621/5000000, 186683239/10000000, 2063677, 524288/524287, 42616734013/1000000000000000000000000000⟩, 84, 23303169, 84820499/5000000, 169641001/10000000, 72699999/5000000⟩

def vTree123 : ResidualTree :=
  (.leaf vQuote123_000)

private theorem raw123 (pe : LegendreInputs.PrimeEstimates) : raw 32 123 (2004479/1000000) :=
  richPrice pe 32 123 _ (112/1) vTree123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote124_000 : ResidualQuote :=
  ⟨⟨125892985, 501, 49405493/2500000, 186509429/10000000, 93254713/5000000, 2063677, 524288/524287, 8824849783/200000000000000000000000000⟩, 84, 24127491, 169988623/10000000, 84994313/5000000, 72699999/5000000⟩

def vTree124 : ResidualTree :=
  (.leaf vQuote124_000)

private theorem raw124 (pe : LegendreInputs.PrimeEstimates) : raw 32 124 (10014613/5000000) :=
  richPrice pe 32 124 _ (112/1) vTree124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote125_000 : ResidualQuote :=
  ⟨⟨123723714, 498, 197541563/10000000, 186335617/10000000, 93167807/5000000, 2063677, 524288/524287, 22842545157/500000000000000000000000000⟩, 84, 24980971, 21292031/1250000, 170336251/10000000, 72699999/5000000⟩

def vTree125 : ResidualTree :=
  (.leaf vQuote125_000)

private theorem raw125 (pe : LegendreInputs.PrimeEstimates) : raw 32 125 (4002781/2000000) :=
  richPrice pe 32 125 _ (112/1) vTree125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote126_000 : ResidualQuote :=
  ⟨⟨121591822, 495, 98729727/5000000, 46540451/2500000, 186161801/10000000, 2063677, 524288/524287, 11825286143/250000000000000000000000000⟩, 84, 25864643, 170683873/10000000, 42670969/2500000, 72699999/5000000⟩

def vTree126 : ResidualTree :=
  (.leaf vQuote126_000)

private theorem raw126 (pe : LegendreInputs.PrimeEstimates) : raw 32 126 (9999353/5000000) :=
  richPrice pe 32 126 _ (112/1) vTree126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote127_000 : ResidualQuote :=
  ⟨⟨119496666, 492, 197375651/10000000, 23248499/1250000, 185987989/10000000, 2063677, 524288/524287, 24487182387/500000000000000000000000000⟩, 84, 26779573, 85515749/5000000, 171031501/10000000, 72699999/5000000⟩

def vTree127 : ResidualTree :=
  (.leaf vQuote127_000)

private theorem raw127 (pe : LegendreInputs.PrimeEstimates) : raw 32 127 (9991799/5000000) :=
  richPrice pe 32 127 _ (112/1) vTree127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote128_000 : ResidualQuote :=
  ⟨⟨126785251, 502, 98965671/5000000, 93290027/5000000, 186580051/10000000, 2063677, 524288/524287, 49545155861/1000000000000000000000000000⟩, 84, 27726867, 171379123/10000000, 85689563/5000000, 72699999/5000000⟩

def vTree128 : ResidualTree :=
  (.leaf vQuote128_000)

private theorem raw128 (pe : LegendreInputs.PrimeEstimates) : raw 32 128 (19962829/10000000) :=
  richPrice pe 32 128 _ (112/1) vTree128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote129_000 : ResidualQuote :=
  ⟨⟨125324606, 500, 197854749/10000000, 186464179/10000000, 11654011/625000, 2063677, 524288/524287, 25353386549/500000000000000000000000000⟩, 84, 28050021, 85747499/5000000, 171495001/10000000, 72699999/5000000⟩

def vTree129 : ResidualTree :=
  (.leaf vQuote129_000)

private theorem raw129 (pe : LegendreInputs.PrimeEstimates) : raw 32 129 (4990219/2500000) :=
  richPrice pe 32 129 _ (112/1) vTree129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote130_000 : ResidualQuote :=
  ⟨⟨123165129, 497, 98874611/5000000, 186290367/10000000, 46572591/2500000, 1706576, 524288/524287, 52500463249/1000000000000000000000000000⟩, 84, 28707672, 42931687/2500000, 171726751/10000000, 71749997/5000000⟩

def vTree130 : ResidualTree :=
  (.leaf vQuote130_000)

private theorem raw130 (pe : LegendreInputs.PrimeEstimates) : raw 32 130 (9977059/5000000) :=
  richPrice pe 32 130 _ (112/1) vTree130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote131_000 : ResidualQuote :=
  ⟨⟨121042862, 494, 49415561/2500000, 93058277/5000000, 186116551/10000000, 1706576, 524288/524287, 27178801499/500000000000000000000000000⟩, 84, 29723170, 172074373/10000000, 21509297/1250000, 71749997/5000000⟩

def vTree131 : ResidualTree :=
  (.leaf vQuote131_000)

private theorem raw131 (pe : LegendreInputs.PrimeEstimates) : raw 32 131 (9969867/5000000) :=
  richPrice pe 32 131 _ (112/1) vTree131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part10 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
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
end S9Reprice.Row33
