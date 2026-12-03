import S9High.Raised34Budget
namespace S9Reprice.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote120_000 : ResidualQuote :=
  ⟨⟨339142279, 697, 6425761/312500, 24552413/1250000, 196419301/10000000, 4412711, 524288/524287, 6080181171/1000000000000000000000000000⟩, 84, 24534723, 85077999/5000000, 170156001/10000000, 38249999/2500000⟩

def vTree120 : ResidualTree :=
  (.leaf vQuote120_000)

private theorem raw120 (pe : LegendreInputs.PrimeEstimates) : raw 33 120 (20721501/10000000) :=
  richPrice pe 33 120 _ (114/1) vTree120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote121_000 : ResidualQuote :=
  ⟨⟨337110708, 695, 102832043/5000000, 196359221/10000000, 98179609/5000000, 4412711, 524288/524287, 1230737087/200000000000000000000000000⟩, 84, 25435336, 85258249/5000000, 170516501/10000000, 38249999/2500000⟩

def vTree121 : ResidualTree :=
  (.leaf vQuote121_000)

private theorem raw121 (pe : LegendreInputs.PrimeEstimates) : raw 33 121 (10348567/5000000) :=
  richPrice pe 33 121 _ (114/1) vTree121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote122_000 : ResidualQuote :=
  ⟨⟨333084003, 693, 25699817/1250000, 98119527/5000000, 196239051/10000000, 4412711, 524288/524287, 6303370519/1000000000000000000000000000⟩, 84, 25742828, 34127333/2000000, 42659167/2500000, 38249999/2500000⟩

def vTree122 : ResidualTree :=
  (.leaf vQuote122_000)

private theorem raw122 (pe : LegendreInputs.PrimeEstimates) : raw 33 122 (10346639/5000000) :=
  richPrice pe 33 122 _ (114/1) vTree122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote123_000 : ResidualQuote :=
  ⟨⟨327133950, 689, 205513681/10000000, 49014701/2500000, 196058801/10000000, 4412711, 524288/524287, 6534752631/1000000000000000000000000000⟩, 84, 26369008, 85438499/5000000, 170877001/10000000, 38249999/2500000⟩

def vTree123 : ResidualTree :=
  (.leaf vQuote123_000)

private theorem raw123 (pe : LegendreInputs.PrimeEstimates) : raw 33 123 (1292697/625000) :=
  richPrice pe 33 123 _ (114/1) vTree123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote124_000 : ResidualQuote :=
  ⟨⟨321290186, 684, 102727779/5000000, 97939277/5000000, 195878551/10000000, 4412711, 524288/524287, 6774628243/1000000000000000000000000000⟩, 84, 27336953, 85618749/5000000, 171237501/10000000, 38249999/2500000⟩

def vTree124 : ResidualTree :=
  (.leaf vQuote124_000)

private theorem raw124 (pe : LegendreInputs.PrimeEstimates) : raw 33 124 (20664373/10000000) :=
  richPrice pe 33 124 _ (114/1) vTree124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote125_000 : ResidualQuote :=
  ⟨⟨315550812, 680, 102697793/5000000, 1528893/78125, 195698301/10000000, 4412711, 524288/524287, 7023309133/1000000000000000000000000000⟩, 84, 28340429, 85798999/5000000, 171598001/10000000, 38249999/2500000⟩

def vTree125 : ResidualTree :=
  (.leaf vQuote125_000)

private theorem raw125 (pe : LegendreInputs.PrimeEstimates) : raw 33 125 (1032293/500000) :=
  richPrice pe 33 125 _ (114/1) vTree125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote126_000 : ResidualQuote :=
  ⟨⟨309913963, 676, 20533377/1000000, 97759027/5000000, 195518051/10000000, 4412711, 524288/524287, 7281118521/1000000000000000000000000000⟩, 84, 29380741, 85979249/5000000, 171958501/10000000, 38249999/2500000⟩

def vTree126 : ResidualTree :=
  (.leaf vQuote126_000)

private theorem raw126 (pe : LegendreInputs.PrimeEstimates) : raw 33 126 (20627603/10000000) :=
  richPrice pe 33 126 _ (114/1) vTree126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote127_000 : ResidualQuote :=
  ⟨⟨304377808, 672, 205270117/10000000, 48834451/2500000, 195337801/10000000, 3649132, 524288/524287, 3774195747/500000000000000000000000000⟩, 84, 30459240, 86159499/5000000, 172319001/10000000, 151099997/10000000⟩

def vTree127 : ResidualTree :=
  (.leaf vQuote127_000)

private theorem raw127 (pe : LegendreInputs.PrimeEstimates) : raw 33 127 (12881/6250) :=
  richPrice pe 33 127 _ (114/1) vTree127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote128_000 : ResidualQuote :=
  ⟨⟨298940549, 668, 205204633/10000000, 97578777/5000000, 195157551/10000000, 3649132, 524288/524287, 3912737719/500000000000000000000000000⟩, 84, 31577328, 86339749/5000000, 172679501/10000000, 151099997/10000000⟩

def vTree128 : ResidualTree :=
  (.leaf vQuote128_000)

private theorem raw128 (pe : LegendreInputs.PrimeEstimates) : raw 33 128 (20591863/10000000) :=
  richPrice pe 33 128 _ (114/1) vTree128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote129_000 : ResidualQuote :=
  ⟨⟨293600418, 664, 51284331/2500000, 24372163/1250000, 194977301/10000000, 3649132, 524288/524287, 811273049/100000000000000000000000000⟩, 84, 32736459, 86519999/5000000, 173040001/10000000, 151099997/10000000⟩

def vTree129 : ResidualTree :=
  (.leaf vQuote129_000)

private theorem raw129 (pe : LegendreInputs.PrimeEstimates) : raw 33 129 (1028719/500000) :=
  richPrice pe 33 129 _ (114/1) vTree129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote130_000 : ResidualQuote :=
  ⟨⟨288355680, 660, 41013639/2000000, 97398527/5000000, 194797051/10000000, 3649132, 524288/524287, 841053001/100000000000000000000000000⟩, 84, 33938138, 86700249/5000000, 173400501/10000000, 151099997/10000000⟩

def vTree130 : ResidualTree :=
  (.leaf vQuote130_000)

private theorem raw130 (pe : LegendreInputs.PrimeEstimates) : raw 33 130 (10278573/5000000) :=
  richPrice pe 33 130 _ (114/1) vTree130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote131_000 : ResidualQuote :=
  ⟨⟨283204633, 656, 40999451/2000000, 48654201/2500000, 194616801/10000000, 3649132, 524288/524287, 8719261059/1000000000000000000000000000⟩, 84, 35183928, 86880499/5000000, 173761001/10000000, 151099997/10000000⟩

def vTree131 : ResidualTree :=
  (.leaf vQuote131_000)

private theorem raw131 (pe : LegendreInputs.PrimeEstimates) : raw 33 131 (20540167/10000000) :=
  richPrice pe 33 131 _ (114/1) vTree131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part10 (pe : LegendreInputs.PrimeEstimates) : List (Entry 33 prices pe) := [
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
end S9Reprice.Row34
