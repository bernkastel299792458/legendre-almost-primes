import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote12_000 : ResidualQuote :=
  ⟨⟨412947192, 744, 192644177/10000000, 12399269/625000, 198388301/10000000, 660003, 524288/524287, 318204867/250000000000000000000000000⟩, 84, 695986, 134530847/10000000, 2690617/200000, 26799999/2000000⟩

def vTree12 : ResidualTree :=
  (.leaf vQuote12_000)

private theorem raw12 (pe : LegendreInputs.PrimeEstimates) : raw 32 12 (2316133/1000000) :=
  richPrice pe 32 12 _ (112/1) vTree12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote13_000 : ResidualQuote :=
  ⟨⟨433086930, 756, 96551757/5000000, 49716123/2500000, 198864489/10000000, 660003, 524288/524287, 658921951/500000000000000000000000000⟩, 84, 720606, 134878477/10000000, 1685981/125000, 26799999/2000000⟩

def vTree13 : ResidualTree :=
  (.leaf vQuote13_000)

private theorem raw13 (pe : LegendreInputs.PrimeEstimates) : raw 32 13 (2889231/1250000) :=
  richPrice pe 32 13 _ (112/1) vTree13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote14_000 : ResidualQuote :=
  ⟨⟨425624380, 752, 193213089/10000000, 198690679/10000000, 49672669/2500000, 660003, 524288/524287, 68223051/50000000000000000000000000⟩, 84, 746097, 135226107/10000000, 13522611/1000000, 26799999/2000000⟩

def vTree14 : ResidualTree :=
  (.leaf vQuote14_000)

private theorem raw14 (pe : LegendreInputs.PrimeEstimates) : raw 32 14 (5766627/2500000) :=
  richPrice pe 32 14 _ (112/1) vTree14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote15_000 : ResidualQuote :=
  ⟨⟨418290418, 747, 1510314/78125, 198516867/10000000, 1550913/78125, 660003, 524288/524287, 706363581/500000000000000000000000000⟩, 84, 772489, 135573729/10000000, 33893433/2500000, 26799999/2000000⟩

def vTree15 : ResidualTree :=
  (.leaf vQuote15_000)

private theorem raw15 (pe : LegendreInputs.PrimeEstimates) : raw 32 15 (23017621/10000000) :=
  richPrice pe 32 15 _ (112/1) vTree15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote16_000 : ResidualQuote :=
  ⟨⟨411082827, 743, 193424839/10000000, 99171527/5000000, 198343051/10000000, 798108, 524288/524287, 1462700659/1000000000000000000000000000⟩, 84, 799815, 33980339/2500000, 135921359/10000000, 135899991/10000000⟩

def vTree16 : ResidualTree :=
  (.leaf vQuote16_000)

private theorem raw16 (pe : LegendreInputs.PrimeEstimates) : raw 32 16 (11481681/5000000) :=
  richPrice pe 32 16 _ (112/1) vTree16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote17_000 : ResidualQuote :=
  ⟨⟨431131639, 755, 19388339/1000000, 99409621/5000000, 198819239/10000000, 798108, 524288/524287, 378610477/250000000000000000000000000⟩, 84, 828107, 5450759/400000, 68134489/5000000, 135899991/10000000⟩

def vTree17 : ResidualTree :=
  (.leaf vQuote17_000)

private theorem raw17 (pe : LegendreInputs.PrimeEstimates) : raw 32 17 (1145563/500000) :=
  richPrice pe 32 17 _ (112/1) vTree17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote18_000 : ResidualQuote :=
  ⟨⟨428640992, 753, 194049067/10000000, 24845163/1250000, 198761301/10000000, 798108, 524288/524287, 153209257/100000000000000000000000000⟩, 84, 857401, 4269269/312500, 136616611/10000000, 135899991/10000000⟩

def vTree18 : ResidualTree :=
  (.leaf vQuote18_000)

private theorem raw18 (pe : LegendreInputs.PrimeEstimates) : raw 32 18 (22864807/10000000) :=
  richPrice pe 32 18 _ (112/1) vTree18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote19_000 : ResidualQuote :=
  ⟨⟨423702781, 751, 194050733/10000000, 198645429/10000000, 99322713/5000000, 798108, 524288/524287, 1568013441/1000000000000000000000000000⟩, 84, 867394, 34183121/2500000, 136732487/10000000, 135899991/10000000⟩

def vTree19 : ResidualTree :=
  (.leaf vQuote19_000)

private theorem raw19 (pe : LegendreInputs.PrimeEstimates) : raw 32 19 (22850107/10000000) :=
  richPrice pe 32 19 _ (112/1) vTree19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote20_000 : ResidualQuote :=
  ⟨⟨416401929, 746, 24260611/1250000, 198471617/10000000, 99235807/5000000, 798108, 524288/524287, 40587/25000000000000000000000⟩, 84, 887730, 34241057/2500000, 136964231/10000000, 135899991/10000000⟩

def vTree20 : ResidualTree :=
  (.leaf vQuote20_000)

private theorem raw20 (pe : LegendreInputs.PrimeEstimates) : raw 32 20 (22820479/10000000) :=
  richPrice pe 32 20 _ (112/1) vTree20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote21_000 : ResidualQuote :=
  ⟨⟨409226880, 742, 24272751/1250000, 49574451/2500000, 198297801/10000000, 798108, 524288/524287, 840454311/500000000000000000000000000⟩, 84, 919133, 6865593/500000, 137311863/10000000, 135899991/10000000⟩

def vTree21 : ResidualTree :=
  (.leaf vQuote21_000)

private theorem raw21 (pe : LegendreInputs.PrimeEstimates) : raw 32 21 (455469/200000) :=
  richPrice pe 32 21 _ (112/1) vTree21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote22_000 : ResidualQuote :=
  ⟨⟨402175464, 738, 48569179/2500000, 24765499/1250000, 198123989/10000000, 798108, 524288/524287, 1740368711/1000000000000000000000000000⟩, 84, 951646, 68829741/5000000, 27531897/2000000, 135899991/10000000⟩

def vTree22 : ResidualTree :=
  (.leaf vQuote22_000)

private theorem raw22 (pe : LegendreInputs.PrimeEstimates) : raw 32 22 (11362157/5000000) :=
  richPrice pe 32 22 _ (112/1) vTree22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote23_000 : ResidualQuote :=
  ⟨⟨421789857, 749, 194734339/10000000, 198600179/10000000, 12412511/625000, 965112, 524288/524287, 56310379/31250000000000000000000000⟩, 84, 985309, 2156361/156250, 138007107/10000000, 137799993/10000000⟩

def vTree23 : ResidualTree :=
  (.leaf vQuote23_000)

private theorem raw23 (pe : LegendreInputs.PrimeEstimates) : raw 32 23 (22675509/10000000) :=
  richPrice pe 32 23 _ (112/1) vTree23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part1 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
  ⟨12,window (raw12 pe) (by decide +kernel)⟩,
  ⟨13,window (raw13 pe) (by decide +kernel)⟩,
  ⟨14,window (raw14 pe) (by decide +kernel)⟩,
  ⟨15,window (raw15 pe) (by decide +kernel)⟩,
  ⟨16,window (raw16 pe) (by decide +kernel)⟩,
  ⟨17,window (raw17 pe) (by decide +kernel)⟩,
  ⟨18,window (raw18 pe) (by decide +kernel)⟩,
  ⟨19,window (raw19 pe) (by decide +kernel)⟩,
  ⟨20,window (raw20 pe) (by decide +kernel)⟩,
  ⟨21,window (raw21 pe) (by decide +kernel)⟩,
  ⟨22,window (raw22 pe) (by decide +kernel)⟩,
  ⟨23,window (raw23 pe) (by decide +kernel)⟩]
#print axioms part1
end S9Reprice.Row33
