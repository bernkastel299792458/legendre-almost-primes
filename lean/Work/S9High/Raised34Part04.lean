import S9High.Raised34Budget
namespace S9Reprice.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote48_000 : ResidualQuote :=
  ⟨⟨805183113, 930, 40593869/2000000, 51266451/2500000, 205065801/10000000, 2063677, 524288/524287, 140779581/250000000000000000000000000⟩, 84, 2327564, 73301663/5000000, 146603329/10000000, 72699999/5000000⟩

def vTree48 : ResidualTree :=
  (.leaf vQuote48_000)

private theorem raw48 (pe : LegendreInputs.PrimeEstimates) : raw 33 48 (22648143/10000000) :=
  richPrice pe 33 48 _ (114/1) vTree48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote49_000 : ResidualQuote :=
  ⟨⟨790799707, 924, 40584541/2000000, 102442777/5000000, 204885551/10000000, 2063677, 524288/524287, 145947273/250000000000000000000000000⟩, 84, 2355702, 36680873/2500000, 29344699/2000000, 72699999/5000000⟩

def vTree49 : ResidualTree :=
  (.leaf vQuote49_000)

private theorem raw49 (pe : LegendreInputs.PrimeEstimates) : raw 33 49 (22634301/10000000) :=
  richPrice pe 33 49 _ (114/1) vTree49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote50_000 : ResidualQuote :=
  ⟨⟨776673240, 919, 202994519/10000000, 25588163/1250000, 204705301/10000000, 2063677, 524288/524287, 121043727/200000000000000000000000000⟩, 84, 2442174, 14708399/1000000, 147083993/10000000, 72699999/5000000⟩

def vTree50 : ResidualTree :=
  (.leaf vQuote50_000)

private theorem raw50 (pe : LegendreInputs.PrimeEstimates) : raw 33 50 (22590523/10000000) :=
  richPrice pe 33 50 _ (114/1) vTree50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote51_000 : ResidualQuote :=
  ⟨⟨814027965, 933, 40690557/2000000, 102587527/5000000, 205175051/10000000, 2495500, 524288/524287, 627434807/1000000000000000000000000000⟩, 84, 2531821, 36861123/2500000, 29488899/2000000, 29459999/2000000⟩

def vTree51 : ResidualTree :=
  (.leaf vQuote51_000)

private theorem raw51 (pe : LegendreInputs.PrimeEstimates) : raw 33 51 (11273379/5000000) :=
  richPrice pe 33 51 _ (114/1) vTree51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote52_000 : ResidualQuote :=
  ⟨⟨799486559, 928, 25440251/1250000, 51248701/2500000, 204994801/10000000, 2495500, 524288/524287, 162616621/250000000000000000000000000⟩, 84, 2624758, 147804991/10000000, 73902497/5000000, 29459999/2000000⟩

def vTree52 : ResidualTree :=
  (.leaf vQuote52_000)

private theorem raw52 (pe : LegendreInputs.PrimeEstimates) : raw 33 52 (5626973/2500000) :=
  richPrice pe 33 52 _ (114/1) vTree52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote53_000 : ResidualQuote :=
  ⟨⟨785204914, 922, 101794443/5000000, 102407277/5000000, 204814551/10000000, 2495500, 524288/524287, 1685859/2500000000000000000000000⟩, 84, 2721107, 37041373/2500000, 29633099/2000000, 29459999/2000000⟩

def vTree53 : ResidualTree :=
  (.leaf vQuote53_000)

private theorem raw53 (pe : LegendreInputs.PrimeEstimates) : raw 33 53 (22467757/10000000) :=
  richPrice pe 33 53 _ (114/1) vTree53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote54_000 : ResidualQuote :=
  ⟨⟨771178389, 917, 203653427/10000000, 3197411/156250, 204634301/10000000, 2495500, 524288/524287, 699097189/1000000000000000000000000000⟩, 84, 2820993, 74262997/5000000, 148525997/10000000, 29459999/2000000⟩

def vTree54 : ResidualTree :=
  (.leaf vQuote54_000)

private theorem raw54 (pe : LegendreInputs.PrimeEstimates) : raw 33 54 (4485937/2000000) :=
  richPrice pe 33 54 _ (114/1) vTree54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote55_000 : ResidualQuote :=
  ⟨⟨766558784, 915, 101894439/5000000, 204574221/10000000, 102287109/5000000, 2495500, 524288/524287, 141509737/200000000000000000000000000⟩, 84, 2924545, 148886493/10000000, 4652703/312500, 29459999/2000000⟩

def vTree55 : ResidualTree :=
  (.leaf vQuote55_000)

private theorem raw55 (pe : LegendreInputs.PrimeEstimates) : raw 33 55 (22383893/10000000) :=
  richPrice pe 33 55 _ (114/1) vTree55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote56_000 : ResidualQuote :=
  ⟨⟨757402428, 911, 203772553/10000000, 102227027/5000000, 204454051/10000000, 2495500, 524288/524287, 362379713/500000000000000000000000000⟩, 84, 2959900, 149006659/10000000, 74503331/5000000, 29459999/2000000⟩

def vTree56 : ResidualTree :=
  (.leaf vQuote56_000)

private theorem raw56 (pe : LegendreInputs.PrimeEstimates) : raw 33 56 (22372383/10000000) :=
  richPrice pe 33 56 _ (114/1) vTree56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote57_000 : ResidualQuote :=
  ⟨⟨743872553, 906, 101887767/5000000, 51068451/2500000, 204273801/10000000, 3017683, 524288/524287, 751363663/1000000000000000000000000000⟩, 84, 3031898, 9327937/625000, 29849399/2000000, 149199997/10000000⟩

def vTree57 : ResidualTree :=
  (.leaf vQuote57_000)

private theorem raw57 (pe : LegendreInputs.PrimeEstimates) : raw 33 57 (11172379/5000000) :=
  richPrice pe 33 57 _ (114/1) vTree57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote58_000 : ResidualQuote :=
  ⟨⟨730584370, 900, 203833121/10000000, 102046777/5000000, 204093551/10000000, 3017683, 524288/524287, 4868403/6250000000000000000000000⟩, 84, 3143192, 149607493/10000000, 18700937/1250000, 149199997/10000000⟩

def vTree58 : ResidualTree :=
  (.leaf vQuote58_000)

private theorem raw58 (pe : LegendreInputs.PrimeEstimates) : raw 33 58 (2788501/1250000) :=
  richPrice pe 33 58 _ (114/1) vTree58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote59_000 : ResidualQuote :=
  ⟨⟨717533560, 895, 203888409/10000000, 25489163/1250000, 203913301/10000000, 3017683, 524288/524287, 403768863/500000000000000000000000000⟩, 84, 3258572, 29993599/2000000, 74983999/5000000, 149199997/10000000⟩

def vTree59 : ResidualTree :=
  (.leaf vQuote59_000)

private theorem raw59 (pe : LegendreInputs.PrimeEstimates) : raw 33 59 (22270001/10000000) :=
  richPrice pe 33 59 _ (114/1) vTree59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part4 (pe : LegendreInputs.PrimeEstimates) : List (Entry 33 prices pe) := [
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
end S9Reprice.Row34
