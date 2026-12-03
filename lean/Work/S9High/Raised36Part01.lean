import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote12_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 8537631/1000000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree12 : ResidualTree :=
  (.leaf vQuote12_000)

private theorem raw12 (pe : LegendreInputs.PrimeEstimates) : raw 35 12 (2551469/1000000) :=
  richPrice pe 35 12 _ (122/1) vTree12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote13_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 4434069/500000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree13 : ResidualTree :=
  (.leaf vQuote13_000)

private theorem raw13 (pe : LegendreInputs.PrimeEstimates) : raw 35 13 (25497521/10000000) :=
  richPrice pe 35 13 _ (122/1) vTree13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote14_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 9211439/1000000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree14 : ResidualTree :=
  (.leaf vQuote14_000)

private theorem raw14 (pe : LegendreInputs.PrimeEstimates) : raw 35 14 (12740177/5000000) :=
  richPrice pe 35 14 _ (122/1) vTree14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote15_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 956803/100000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree15 : ResidualTree :=
  (.leaf vQuote15_000)

private theorem raw15 (pe : LegendreInputs.PrimeEstimates) : raw 35 15 (25426069/10000000) :=
  richPrice pe 35 15 _ (122/1) vTree15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote16_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 397537/40000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree16 : ResidualTree :=
  (.leaf vQuote16_000)

private theorem raw16 (pe : LegendreInputs.PrimeEstimates) : raw 35 16 (1588059/625000) :=
  richPrice pe 35 16 _ (122/1) vTree16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote17_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 10323159/1000000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree17 : ResidualTree :=
  (.leaf vQuote17_000)

private theorem raw17 (pe : LegendreInputs.PrimeEstimates) : raw 35 17 (25354793/10000000) :=
  richPrice pe 35 17 _ (122/1) vTree17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote18_000 : ResidualQuote :=
  ⟨⟨2348727794, 1329, 49794679/2500000, 107885699/5000000, 43154279/2000000, 451350, 524288/524287, 10722787/1000000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree18 : ResidualTree :=
  (.leaf vQuote18_000)

private theorem raw18 (pe : LegendreInputs.PrimeEstimates) : raw 35 18 (25337711/10000000) :=
  richPrice pe 35 18 _ (122/1) vTree18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote19_000 : ResidualQuote :=
  ⟨⟨2304544844, 1320, 199095947/10000000, 53895373/2500000, 215581489/10000000, 451350, 524288/524287, 2227577/200000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree19 : ResidualTree :=
  (.leaf vQuote19_000)

private theorem raw19 (pe : LegendreInputs.PrimeEstimates) : raw 35 19 (25320631/10000000) :=
  richPrice pe 35 19 _ (122/1) vTree19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote20_000 : ResidualQuote :=
  ⟨⟨2261193039, 1312, 9950651/500000, 107695793/5000000, 215391583/10000000, 451350, 524288/524287, 2892263/250000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree20 : ResidualTree :=
  (.leaf vQuote20_000)

private theorem raw20 (pe : LegendreInputs.PrimeEstimates) : raw 35 20 (6316667/2500000) :=
  richPrice pe 35 20 _ (122/1) vTree20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote21_000 : ResidualQuote :=
  ⟨⟨2218656743, 1304, 99464967/5000000, 215201679/10000000, 53800419/2500000, 451350, 524288/524287, 1201691/100000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree21 : ResidualTree :=
  (.leaf vQuote21_000)

private theorem raw21 (pe : LegendreInputs.PrimeEstimates) : raw 35 21 (25249637/10000000) :=
  richPrice pe 35 21 _ (122/1) vTree21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote22_000 : ResidualQuote :=
  ⟨⟨2176920617, 1296, 19884669/1000000, 215011773/10000000, 21501177/1000000, 451350, 524288/524287, 6241053/500000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree22 : ResidualTree :=
  (.leaf vQuote22_000)

private theorem raw22 (pe : LegendreInputs.PrimeEstimates) : raw 35 22 (788519/312500) :=
  richPrice pe 35 22 _ (122/1) vTree22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote23_000 : ResidualQuote :=
  ⟨⟨2135969607, 1287, 203638947/10000000, 214821867/10000000, 26852733/1250000, 965112, 524288/524287, 1296531/100000000000000000000000000⟩, 84, 1048797, 69315771/5000000, 27726309/2000000, 137799993/10000000⟩

def vTree23 : ResidualTree :=
  (.leaf vQuote23_000)

private theorem raw23 (pe : LegendreInputs.PrimeEstimates) : raw 35 23 (12589419/5000000) :=
  richPrice pe 35 23 _ (122/1) vTree23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part1 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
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
end S9Reprice.Row36
