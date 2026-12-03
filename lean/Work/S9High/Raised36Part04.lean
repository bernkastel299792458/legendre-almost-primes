import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote48_000 : ResidualQuote :=
  ⟨⟨2524711862, 1361, 20965889/1000000, 216493929/10000000, 108246963/5000000, 2063677, 524288/524287, 29900189/1000000000000000000000000000⟩, 84, 2418706, 146987431/10000000, 73493717/5000000, 72699999/5000000⟩

def vTree48 : ResidualTree :=
  (.leaf vQuote48_000)

private theorem raw48 (pe : LegendreInputs.PrimeEstimates) : raw 35 48 (2870937/1250000) :=
  richPrice pe 35 48 _ (122/1) vTree48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote49_000 : ResidualQuote :=
  ⟨⟨2477218399, 1353, 13110813/625000, 216304023/10000000, 10815201/500000, 2495500, 524288/524287, 31057677/1000000000000000000000000000⟩, 84, 2512338, 73683621/5000000, 29473449/2000000, 29459999/2000000⟩

def vTree49 : ResidualTree :=
  (.leaf vQuote49_000)

private theorem raw49 (pe : LegendreInputs.PrimeEstimates) : raw 35 49 (4582971/2000000) :=
  richPrice pe 35 49 _ (122/1) vTree49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote50_000 : ResidualQuote :=
  ⟨⟨2593856313, 1373, 210241211/10000000, 216764117/10000000, 108382057/5000000, 2495500, 524288/524287, 1290399/40000000000000000000000000⟩, 84, 2609595, 73873527/5000000, 147747057/10000000, 29459999/2000000⟩

def vTree50 : ResidualTree :=
  (.leaf vQuote50_000)

private theorem raw50 (pe : LegendreInputs.PrimeEstimates) : raw 35 50 (2857639/1250000) :=
  richPrice pe 35 50 _ (122/1) vTree50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote51_000 : ResidualQuote :=
  ⟨⟨2545062143, 1365, 210352173/10000000, 216574211/10000000, 1691986/78125, 2495500, 524288/524287, 6701763/200000000000000000000000000⟩, 84, 2710617, 148126867/10000000, 14812687/1000000, 29459999/2000000⟩

def vTree51 : ResidualTree :=
  (.leaf vQuote51_000)

private theorem raw51 (pe : LegendreInputs.PrimeEstimates) : raw 35 51 (712941/312500) :=
  richPrice pe 35 51 _ (122/1) vTree51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote52_000 : ResidualQuote :=
  ⟨⟨2664894427, 1386, 105409917/5000000, 3391161/156250, 217034301/10000000, 2495500, 524288/524287, 17403/500000000000000000000000⟩, 84, 2815550, 3712667/250000, 148506683/10000000, 29459999/2000000⟩

def vTree52 : ResidualTree :=
  (.leaf vQuote52_000)

private theorem raw52 (pe : LegendreInputs.PrimeEstimates) : raw 35 52 (11383729/5000000) :=
  richPrice pe 35 52 _ (122/1) vTree52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote53_000 : ResidualQuote :=
  ⟨⟨2614763928, 1377, 210927669/10000000, 108422199/5000000, 43368879/2000000, 2495500, 524288/524287, 36153401/1000000000000000000000000000⟩, 84, 2924545, 148886493/10000000, 4652703/312500, 29459999/2000000⟩

def vTree53 : ResidualTree :=
  (.leaf vQuote53_000)

private theorem raw53 (pe : LegendreInputs.PrimeEstimates) : raw 35 53 (4543043/2000000) :=
  richPrice pe 35 53 _ (122/1) vTree53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote54_000 : ResidualQuote :=
  ⟨⟨2598264206, 1374, 105551747/5000000, 27097637/1250000, 216781093/10000000, 3017683, 524288/524287, 9153507/250000000000000000000000000⟩, 84, 3037759, 29853261/2000000, 37316577/2500000, 149199997/10000000⟩

def vTree54 : ResidualTree :=
  (.leaf vQuote54_000)

private theorem raw54 (pe : LegendreInputs.PrimeEstimates) : raw 35 54 (22663953/10000000) :=
  richPrice pe 35 54 _ (122/1) vTree54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote55_000 : ResidualQuote :=
  ⟨⟨2565576455, 1368, 211102727/10000000, 54163623/2500000, 216654489/10000000, 3017683, 524288/524287, 37552963/1000000000000000000000000000⟩, 84, 3076463, 14939291/1000000, 149392913/10000000, 149199997/10000000⟩

def vTree55 : ResidualTree :=
  (.leaf vQuote55_000)

private theorem raw55 (pe : LegendreInputs.PrimeEstimates) : raw 35 55 (22649657/10000000) :=
  richPrice pe 35 55 _ (122/1) vTree55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote56_000 : ResidualQuote :=
  ⟨⟨2686374640, 1390, 211499539/10000000, 108557293/5000000, 217114583/10000000, 3017683, 524288/524287, 2437919/62500000000000000000000000⟩, 84, 3155356, 149646117/10000000, 3741153/250000, 149199997/10000000⟩

def vTree56 : ResidualTree :=
  (.leaf vQuote56_000)

private theorem raw56 (pe : LegendreInputs.PrimeEstimates) : raw 35 56 (11306359/5000000) :=
  richPrice pe 35 56 _ (122/1) vTree56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote57_000 : ResidualQuote :=
  ⟨⟨2635840067, 1381, 42320329/2000000, 216924679/10000000, 54231169/2500000, 3017683, 524288/524287, 20258361/500000000000000000000000000⟩, 84, 3277506, 37506483/2500000, 30005187/2000000, 149199997/10000000⟩

def vTree57 : ResidualTree :=
  (.leaf vQuote57_000)

private theorem raw57 (pe : LegendreInputs.PrimeEstimates) : raw 35 57 (1128427/500000) :=
  richPrice pe 35 57 _ (122/1) vTree57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote58_000 : ResidualQuote :=
  ⟨⟨2586256122, 1372, 211701129/10000000, 216734773/10000000, 21673477/1000000, 3017683, 524288/524287, 10521299/250000000000000000000000000⟩, 84, 3404384, 9400359/625000, 150405747/10000000, 149199997/10000000⟩

def vTree58 : ResidualTree :=
  (.leaf vQuote58_000)

private theorem raw58 (pe : LegendreInputs.PrimeEstimates) : raw 35 58 (22520423/10000000) :=
  richPrice pe 35 58 _ (122/1) vTree58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote59_000 : ResidualQuote :=
  ⟨⟨2537604922, 1363, 42359601/2000000, 216544867/10000000, 6767027/312500, 3017683, 524288/524287, 10928597/250000000000000000000000000⟩, 84, 3536174, 75392779/5000000, 150785561/10000000, 149199997/10000000⟩

def vTree59 : ResidualTree :=
  (.leaf vQuote59_000)

private theorem raw59 (pe : LegendreInputs.PrimeEstimates) : raw 35 59 (22471991/10000000) :=
  richPrice pe 35 59 _ (122/1) vTree59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part4 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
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
end S9Reprice.Row36
