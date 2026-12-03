import S9High.Raised31Budget
namespace S9Reprice.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote120_000 : ResidualQuote :=
  ⟨⟨41489524, 346, 9243401/500000, 175409517/10000000, 87704757/5000000, 965112, 524288/524287, 399901323997/1000000000000000000000000000⟩, 73, 4058198, 76081247/5000000, 152162497/10000000, 137799993/10000000⟩

def vTree120 : ResidualTree :=
  (.leaf vQuote120_000)

private theorem raw120 (pe : LegendreInputs.PrimeEstimates) : raw 30 120 (2523769/1250000) :=
  richPrice pe 30 120 _ (105/1) vTree120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote121_000 : ResidualQuote :=
  ⟨⟨40603636, 343, 11547173/625000, 175193683/10000000, 2189921/125000, 798108, 524288/524287, 417541730811/1000000000000000000000000000⟩, 73, 4146740, 152378329/10000000, 38094583/2500000, 135899991/10000000⟩

def vTree121 : ResidualTree :=
  (.leaf vQuote121_000)

private theorem raw121 (pe : LegendreInputs.PrimeEstimates) : raw 30 121 (20182271/10000000) :=
  richPrice pe 30 121 _ (105/1) vTree121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote122_000 : ResidualQuote :=
  ⟨⟨39736664, 341, 184692891/10000000, 3499557/200000, 174977847/10000000, 798108, 524288/524287, 435960289469/1000000000000000000000000000⟩, 73, 4329660, 76404997/5000000, 152809997/10000000, 135899991/10000000⟩

def vTree122 : ResidualTree :=
  (.leaf vQuote122_000)

private theorem raw122 (pe : LegendreInputs.PrimeEstimates) : raw 30 122 (10078339/5000000) :=
  richPrice pe 30 122 _ (105/1) vTree122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote123_000 : ResidualQuote :=
  ⟨⟨38888203, 338, 46157007/2500000, 5461313/312500, 174762013/10000000, 798108, 524288/524287, 227595662863/500000000000000000000000000⟩, 73, 4520650, 76620831/5000000, 30648333/2000000, 135899991/10000000⟩

def vTree123 : ResidualTree :=
  (.leaf vQuote123_000)

private theorem raw123 (pe : LegendreInputs.PrimeEstimates) : raw 30 123 (20131549/10000000) :=
  richPrice pe 30 123 _ (105/1) vTree123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote124_000 : ResidualQuote :=
  ⟨⟨38057859, 336, 184560193/10000000, 174546183/10000000, 8727309/500000, 798108, 524288/524287, 59408834939/125000000000000000000000000⟩, 73, 4720064, 9604583/625000, 153673331/10000000, 135899991/10000000⟩

def vTree124 : ResidualTree :=
  (.leaf vQuote124_000)

private theorem raw124 (pe : LegendreInputs.PrimeEstimates) : raw 30 124 (20106879/10000000) :=
  richPrice pe 30 124 _ (105/1) vTree124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote125_000 : ResidualQuote :=
  ⟨⟨37245245, 333, 922447/50000, 3486607/200000, 174330347/10000000, 798108, 524288/524287, 124058942931/250000000000000000000000000⟩, 73, 4928276, 38526249/2500000, 154104999/10000000, 135899991/10000000⟩

def vTree125 : ResidualTree :=
  (.leaf vQuote125_000)

private theorem raw125 (pe : LegendreInputs.PrimeEstimates) : raw 30 125 (2510333/1250000) :=
  richPrice pe 30 125 _ (105/1) vTree125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote126_000 : ResidualQuote :=
  ⟨⟨36449982, 331, 184415661/10000000, 174114517/10000000, 87057257/5000000, 798108, 524288/524287, 259062836983/500000000000000000000000000⟩, 73, 5145671, 77268331/5000000, 30907333/2000000, 135899991/10000000⟩

def vTree126 : ResidualTree :=
  (.leaf vQuote126_000)

private theorem raw126 (pe : LegendreInputs.PrimeEstimates) : raw 30 126 (4011781/2000000) :=
  richPrice pe 30 126 _ (105/1) vTree126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote127_000 : ResidualQuote :=
  ⟨⟨35671699, 329, 18433899/1000000, 173898683/10000000, 4347467/250000, 798108, 524288/524287, 108196236273/200000000000000000000000000⟩, 73, 5372657, 15496833/1000000, 154968333/10000000, 135899991/10000000⟩

def vTree127 : ResidualTree :=
  (.leaf vQuote127_000)

private theorem raw127 (pe : LegendreInputs.PrimeEstimates) : raw 30 127 (1252217/625000) :=
  richPrice pe 30 127 _ (105/1) vTree127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote128_000 : ResidualQuote :=
  ⟨⟨34910034, 326, 184259399/10000000, 3473657/200000, 173682847/10000000, 798108, 524288/524287, 282422444299/500000000000000000000000000⟩, 73, 5609655, 38849999/2500000, 155399999/10000000, 135899991/10000000⟩

def vTree128 : ResidualTree :=
  (.leaf vQuote128_000)

private theorem raw128 (pe : LegendreInputs.PrimeEstimates) : raw 30 128 (2501543/1250000) :=
  richPrice pe 30 128 _ (105/1) vTree128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote129_000 : ResidualQuote :=
  ⟨⟨34164632, 324, 184176903/10000000, 173467017/10000000, 86733507/5000000, 798108, 524288/524287, 294880634637/500000000000000000000000000⟩, 73, 5857107, 77915831/5000000, 31166333/2000000, 135899991/10000000⟩

def vTree129 : ResidualTree :=
  (.leaf vQuote129_000)

private theorem raw129 (pe : LegendreInputs.PrimeEstimates) : raw 30 129 (3997931/2000000) :=
  richPrice pe 30 129 _ (105/1) vTree129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote130_000 : ResidualQuote :=
  ⟨⟨33435146, 322, 184091513/10000000, 173251183/10000000, 8662559/500000, 798108, 524288/524287, 615776758819/1000000000000000000000000000⟩, 73, 6115476, 15626333/1000000, 156263333/10000000, 135899991/10000000⟩

def vTree130 : ResidualTree :=
  (.leaf vQuote130_000)

private theorem raw130 (pe : LegendreInputs.PrimeEstimates) : raw 30 130 (4991853/2500000) :=
  richPrice pe 30 130 _ (105/1) vTree130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote131_000 : ResidualQuote :=
  ⟨⟨32721236, 319, 92001621/5000000, 3460707/200000, 173035347/10000000, 798108, 524288/524287, 64293984101/100000000000000000000000000⟩, 73, 6385241, 39173749/2500000, 156694999/10000000, 135899991/10000000⟩

def vTree131 : ResidualTree :=
  (.leaf vQuote131_000)

private theorem raw131 (pe : LegendreInputs.PrimeEstimates) : raw 30 131 (19945613/10000000) :=
  richPrice pe 30 131 _ (105/1) vTree131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part10 (pe : LegendreInputs.PrimeEstimates) : List (Entry 30 prices pe) := [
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
end S9Reprice.Row31
