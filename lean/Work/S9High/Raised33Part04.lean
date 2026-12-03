import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote48_000 : ResidualQuote :=
  ⟨⟨343689444, 700, 24687449/1250000, 49138123/2500000, 196552489/10000000, 2063677, 524288/524287, 2004209689/500000000000000000000000000⟩, 84, 2191834, 14600249/1000000, 146002493/10000000, 72699999/5000000⟩

def vTree48 : ResidualTree :=
  (.leaf vQuote48_000)

private theorem raw48 (pe : LegendreInputs.PrimeEstimates) : raw 32 48 (10861291/5000000) :=
  richPrice pe 32 48 _ (112/1) vTree48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote49_000 : ResidualQuote :=
  ⟨⟨337767308, 696, 19754573/1000000, 196378679/10000000, 49094669/2500000, 2063677, 524288/524287, 1037553079/250000000000000000000000000⟩, 84, 2269368, 73175059/5000000, 146350121/10000000, 72699999/5000000⟩

def vTree49 : ResidualTree :=
  (.leaf vQuote49_000)

private theorem raw49 (pe : LegendreInputs.PrimeEstimates) : raw 32 49 (5421991/2500000) :=
  richPrice pe 32 49 _ (112/1) vTree49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote50_000 : ResidualQuote :=
  ⟨⟨331947217, 692, 197589697/10000000, 196204867/10000000, 3065701/156250, 2063677, 524288/524287, 4297021007/1000000000000000000000000000⟩, 84, 2349644, 73348871/5000000, 29339549/2000000, 72699999/5000000⟩

def vTree50 : ResidualTree :=
  (.leaf vQuote50_000)

private theorem raw50 (pe : LegendreInputs.PrimeEstimates) : raw 32 50 (21649001/10000000) :=
  richPrice pe 32 50 _ (112/1) vTree50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote51_000 : ResidualQuote :=
  ⟨⟨326227412, 688, 12351969/625000, 98015527/5000000, 196031051/10000000, 2063677, 524288/524287, 35592183/8000000000000000000000000⟩, 84, 2432760, 18380671/1250000, 147045371/10000000, 72699999/5000000⟩

def vTree51 : ResidualTree :=
  (.leaf vQuote51_000)

private theorem raw51 (pe : LegendreInputs.PrimeEstimates) : raw 32 51 (13507/6250) :=
  richPrice pe 32 51 _ (112/1) vTree51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote52_000 : ResidualQuote :=
  ⟨⟨320606165, 684, 98835579/5000000, 97928621/5000000, 195857239/10000000, 2495500, 524288/524287, 575800203/125000000000000000000000000⟩, 84, 2518816, 73696497/5000000, 147392997/10000000, 29459999/2000000⟩

def vTree52 : ResidualTree :=
  (.leaf vQuote52_000)

private theorem raw52 (pe : LegendreInputs.PrimeEstimates) : raw 32 52 (21576909/10000000) :=
  richPrice pe 32 52 _ (112/1) vTree52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote53_000 : ResidualQuote :=
  ⟨⟨315081779, 680, 197708667/10000000, 195683429/10000000, 97841713/5000000, 2495500, 524288/524287, 2384673727/500000000000000000000000000⟩, 84, 2607916, 73870309/5000000, 147740621/10000000, 29459999/2000000⟩

def vTree53 : ResidualTree :=
  (.leaf vQuote53_000)

private theorem raw53 (pe : LegendreInputs.PrimeEstimates) : raw 32 53 (2154387/1000000) :=
  richPrice pe 32 53 _ (112/1) vTree53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote54_000 : ResidualQuote :=
  ⟨⟨311451840, 677, 197781453/10000000, 97783777/5000000, 195567551/10000000, 2495500, 524288/524287, 976233559/200000000000000000000000000⟩, 84, 2700168, 37022061/2500000, 148088247/10000000, 29459999/2000000⟩

def vTree54 : ResidualTree :=
  (.leaf vQuote54_000)

private theorem raw54 (pe : LegendreInputs.PrimeEstimates) : raw 32 54 (2150981/1000000) :=
  richPrice pe 32 54 _ (112/1) vTree54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote55_000 : ResidualQuote :=
  ⟨⟨309652583, 676, 98920747/5000000, 195509617/10000000, 97754807/5000000, 2495500, 524288/524287, 2469028647/500000000000000000000000000⟩, 84, 2763475, 74159997/5000000, 148319997/10000000, 29459999/2000000⟩

def vTree55 : ResidualTree :=
  (.leaf vQuote55_000)

private theorem raw55 (pe : LegendreInputs.PrimeEstimates) : raw 32 55 (1074163/500000) :=
  richPrice pe 32 55 _ (112/1) vTree55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote56_000 : ResidualQuote :=
  ⟨⟨304316939, 672, 19777729/1000000, 48833951/2500000, 195335801/10000000, 2495500, 524288/524287, 2556367519/500000000000000000000000000⟩, 84, 2795683, 37108967/2500000, 148435871/10000000, 29459999/2000000⟩

def vTree56 : ResidualTree :=
  (.leaf vQuote56_000)

private theorem raw56 (pe : LegendreInputs.PrimeEstimates) : raw 32 56 (167776/78125) :=
  richPrice pe 32 56 _ (112/1) vTree56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote57_000 : ResidualQuote :=
  ⟨⟨319158700, 683, 198231337/10000000, 24476499/1250000, 195811989/10000000, 2495500, 524288/524287, 5293591793/1000000000000000000000000000⟩, 84, 2894577, 74391747/5000000, 148783497/10000000, 29459999/2000000⟩

def vTree57 : ResidualTree :=
  (.leaf vQuote57_000)

private theorem raw57 (pe : LegendreInputs.PrimeEstimates) : raw 32 57 (535991/250000) :=
  richPrice pe 32 57 _ (112/1) vTree57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote58_000 : ResidualQuote :=
  ⟨⟨313659254, 679, 198262411/10000000, 195638179/10000000, 6113693/312500, 2495500, 524288/524287, 685105767/125000000000000000000000000⟩, 84, 2996969, 149131119/10000000, 74565561/5000000, 29459999/2000000⟩

def vTree58 : ResidualTree :=
  (.leaf vQuote58_000)

private theorem raw58 (pe : LegendreInputs.PrimeEstimates) : raw 32 58 (21407071/10000000) :=
  richPrice pe 32 58 _ (112/1) vTree58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote59_000 : ResidualQuote :=
  ⟨⟨308254571, 675, 198291381/10000000, 195464367/10000000, 48866091/2500000, 3017683, 524288/524287, 1418681093/250000000000000000000000000⟩, 84, 3102983, 149478743/10000000, 74739373/5000000, 149199997/10000000⟩

def vTree59 : ResidualTree :=
  (.leaf vQuote59_000)

private theorem raw59 (pe : LegendreInputs.PrimeEstimates) : raw 32 59 (10687803/5000000) :=
  richPrice pe 32 59 _ (112/1) vTree59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part4 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
  ⟨48,window (raw48 pe) (by decide +kernel)⟩,
  ⟨49,window (raw49 pe) (by decide +kernel)⟩,
  ⟨50,window (raw50 pe) (by decide +kernel)⟩,
  ⟨51,window (raw51 pe) (by decide +kernel)⟩,
  ⟨52,window (raw52 pe) (by decide +kernel)⟩,
  ⟨53,window (raw53 pe) (by decide +kernel)⟩,
  ⟨54,window (raw54 pe) (by decide +kernel)⟩,
  ⟨55,window (raw55 pe) (by decide +kernel)⟩,
  ⟨56,window (raw56 pe) (by decide +kernel)⟩,
  ⟨57,window (raw57 pe) (by decide +kernel)⟩,
  ⟨58,window (raw58 pe) (by decide +kernel)⟩,
  ⟨59,window (raw59 pe) (by decide +kernel)⟩]
#print axioms part4
end S9Reprice.Row33
