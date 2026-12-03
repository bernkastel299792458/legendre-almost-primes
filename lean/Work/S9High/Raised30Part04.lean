import S9High.Raised30Budget
import S9High.AbelGroup30_002
namespace S9Reprice.Row30
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote48_000 : ResidualQuote :=
  ⟨⟨29722201, 309, 167418343/10000000, 3441481/200000, 172074047/10000000, 103983, 524288/524287, 106182995623/500000000000000000000000000⟩, 69, 105275, 115643311/10000000, 57821657/5000000, 57759913/5000000⟩

private def vQuote48_001 : ResidualQuote :=
  ⟨⟨52284988, 373, 5394239/312500, 888611/50000, 177722197/10000000, 144350, 524288/524287, 549013319/8000000000000000000000000⟩, 79, 152271, 11933417/1000000, 119334173/10000000, 2969999/250000⟩

def vTree48 : ResidualTree :=
  (.split
    (.leaf vQuote48_000)
    (.leaf vQuote48_001))

private theorem raw48 (pe : LegendreInputs.PrimeEstimates) : raw 29 48 (23288599/10000000) :=
  richPrice pe 29 48 _ (100/1) vTree48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote49_000 : ResidualQuote :=
  ⟨⟨31081287, 314, 1343201/80000, 86260583/5000000, 172521163/10000000, 103983, 524288/524287, 110580155387/500000000000000000000000000⟩, 69, 109635, 58024559/5000000, 116049121/10000000, 57759913/5000000⟩

private def vQuote49_001 : ResidualQuote :=
  ⟨⟨54640396, 379, 86550841/5000000, 89081421/5000000, 178162839/10000000, 144350, 524288/524287, 35780592809/500000000000000000000000000⟩, 79, 158782, 119752873/10000000, 29938219/2500000, 2969999/250000⟩

def vTree49 : ResidualTree :=
  (.split
    (.leaf vQuote49_000)
    (.leaf vQuote49_001))

private theorem raw49 (pe : LegendreInputs.PrimeEstimates) : raw 29 49 (5804703/2500000) :=
  richPrice pe 29 49 _ (100/1) vTree49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote52_000 : ResidualQuote :=
  ⟨⟨31210075, 314, 84332113/5000000, 172562517/10000000, 86281257/5000000, 119372, 524288/524287, 249789316027/1000000000000000000000000000⟩, 69, 123827, 58633203/5000000, 117266409/10000000, 58449999/5000000⟩

private def vQuote52_001 : ResidualQuote :=
  ⟨⟨54760326, 379, 34775073/2000000, 178184767/10000000, 44546191/2500000, 174555, 524288/524287, 81139332131/1000000000000000000000000000⟩, 79, 180034, 121009009/10000000, 30252253/2500000, 2413999/200000⟩

def vTree52 : ResidualTree :=
  (.split
    (.leaf vQuote52_000)
    (.leaf vQuote52_001))

private theorem raw52 (pe : LegendreInputs.PrimeEstimates) : raw 29 52 (11511079/5000000) :=
  richPrice pe 29 52 _ (100/1) vTree52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote53_000 : ResidualQuote :=
  ⟨⟨30583254, 312, 84399823/5000000, 172359633/10000000, 17235963/1000000, 119372, 524288/524287, 130066689201/500000000000000000000000000⟩, 69, 128955, 58836093/5000000, 117672189/10000000, 58449999/5000000⟩

private def vQuote53_001 : ResidualQuote :=
  ⟨⟨53625791, 377, 87006647/5000000, 11123463/625000, 35595081/2000000, 174555, 524288/524287, 84608902649/1000000000000000000000000000⟩, 79, 187733, 121427759/10000000, 60713881/5000000, 2413999/200000⟩

def vTree53 : ResidualTree :=
  (.split
    (.leaf vQuote53_000)
    (.leaf vQuote53_001))

private theorem raw53 (pe : LegendreInputs.PrimeEstimates) : raw 29 53 (1147477/500000) :=
  richPrice pe 29 53 _ (100/1) vTree53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote54_000 : ResidualQuote :=
  ⟨⟨29969023, 310, 42232801/2500000, 688627/40000, 172156747/10000000, 119372, 524288/524287, 135452900139/500000000000000000000000000⟩, 69, 134296, 59039007/5000000, 118078017/10000000, 58449999/5000000⟩

private def vQuote54_001 : ResidualQuote :=
  ⟨⟨52514761, 374, 174147209/10000000, 3555321/200000, 177766047/10000000, 174555, 524288/524287, 5514177141/62500000000000000000000000⟩, 79, 195761, 121846497/10000000, 243693/20000, 2413999/200000⟩

def vTree54 : ResidualTree :=
  (.split
    (.leaf vQuote54_000)
    (.leaf vQuote54_001))

private theorem raw54 (pe : LegendreInputs.PrimeEstimates) : raw 29 54 (11439333/5000000) :=
  richPrice pe 29 54 _ (100/1) vTree54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote55_000 : ResidualQuote :=
  ⟨⟨29666549, 309, 169113599/10000000, 43013827/2500000, 34411061/2000000, 119372, 524288/524287, 276458161077/1000000000000000000000000000⟩, 69, 139857, 29620939/2500000, 118483759/10000000, 58449999/5000000⟩

private def vQuote55_001 : ResidualQuote :=
  ⟨⟨55458022, 381, 87342401/5000000, 178311371/10000000, 22288921/1250000, 174555, 524288/524287, 90093407509/1000000000000000000000000000⟩, 79, 204131, 122265171/10000000, 61132587/5000000, 2413999/200000⟩

def vTree55 : ResidualTree :=
  (.split
    (.leaf vQuote55_000)
    (.leaf vQuote55_001))

private theorem raw55 (pe : LegendreInputs.PrimeEstimates) : raw 29 55 (712933/312500) :=
  richPrice pe 29 55 _ (100/1) vTree55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote56_000 : ResidualQuote :=
  ⟨⟨31339396, 315, 42381809/2500000, 172603867/10000000, 21575483/1250000, 119372, 524288/524287, 282124320511/1000000000000000000000000000⟩, 69, 142724, 59343339/5000000, 118686681/10000000, 58449999/5000000⟩

private def vQuote56_001 : ResidualQuote :=
  ⟨⟨54880520, 380, 34949999/2000000, 44551673/2500000, 178206689/10000000, 174555, 524288/524287, 91999470967/1000000000000000000000000000⟩, 79, 208450, 122474543/10000000, 61237273/5000000, 2413999/200000⟩

def vTree56 : ResidualTree :=
  (.split
    (.leaf vQuote56_000)
    (.leaf vQuote56_001))

private theorem raw56 (pe : LegendreInputs.PrimeEstimates) : raw 29 56 (11391451/5000000) :=
  richPrice pe 29 56 _ (100/1) vTree56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote57_000 : ResidualQuote :=
  ⟨⟨30709978, 313, 169535497/10000000, 172400983/10000000, 8620049/500000, 144350, 524288/524287, 73451853137/250000000000000000000000000⟩, 69, 145649, 118889547/10000000, 2377791/200000, 2969999/250000⟩

private def vQuote57_001 : ResidualQuote :=
  ⟨⟨53743494, 377, 8737867/500000, 177997333/10000000, 17799733/1000000, 211081, 524288/524287, 95933428073/1000000000000000000000000000⟩, 79, 212860, 61341949/5000000, 122683901/10000000, 122599971/10000000⟩

def vTree57 : ResidualTree :=
  (.split
    (.leaf vQuote57_000)
    (.leaf vQuote57_001))

private theorem raw57 (pe : LegendreInputs.PrimeEstimates) : raw 29 57 (11376471/5000000) :=
  richPrice pe 29 57 _ (100/1) vTree57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote58_000 : ResidualQuote :=
  ⟨⟨30093201, 311, 42414603/2500000, 1721981/100000, 172198097/10000000, 144350, 524288/524287, 305974314841/1000000000000000000000000000⟩, 69, 151680, 59647641/5000000, 23859057/2000000, 2969999/250000⟩

private def vQuote58_001 : ResidualQuote :=
  ⟨⟨52630026, 374, 34976461/2000000, 7111519/400000, 44446993/2500000, 211081, 524288/524287, 50017801869/500000000000000000000000000⟩, 79, 221962, 123102613/10000000, 15387827/1250000, 122599971/10000000⟩

def vTree58 : ResidualTree :=
  (.split
    (.leaf vQuote58_000)
    (.leaf vQuote58_001))

private theorem raw58 (pe : LegendreInputs.PrimeEstimates) : raw 29 58 (5670917/2500000) :=
  richPrice pe 29 58 _ (100/1) vTree58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote59_000 : ResidualQuote :=
  ⟨⟨29488812, 308, 169777569/10000000, 10749701/625000, 171995213/10000000, 144350, 524288/524287, 318645062527/1000000000000000000000000000⟩, 69, 157962, 14962637/1250000, 119701099/10000000, 2969999/250000⟩

private def vQuote59_001 : ResidualQuote :=
  ⟨⟨55000977, 380, 87680657/5000000, 178228617/10000000, 89114307/5000000, 211081, 524288/524287, 104313191099/1000000000000000000000000000⟩, 79, 231454, 123521363/10000000, 61760683/5000000, 122599971/10000000⟩

def vTree59 : ResidualTree :=
  (.split
    (.leaf vQuote59_000)
    (.leaf vQuote59_001))

private theorem raw59 (pe : LegendreInputs.PrimeEstimates) : raw 29 59 (22623721/10000000) :=
  richPrice pe 29 59 _ (100/1) vTree59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part4 (pe : LegendreInputs.PrimeEstimates) : List (Entry 29 prices pe) := [
  ⟨48,window (raw48 pe) (by decide +kernel)⟩,
  ⟨49,window (raw49 pe) (by decide +kernel)⟩,
  ⟨50,lift 29 floors 50 (by decide +kernel) (S9AbelCert.Row30Cell50.paid)⟩,
  ⟨51,lift 29 floors 51 (by decide +kernel) (S9AbelCert.Row30Cell51.paid)⟩,
  ⟨52,window (raw52 pe) (by decide +kernel)⟩,
  ⟨53,window (raw53 pe) (by decide +kernel)⟩,
  ⟨54,window (raw54 pe) (by decide +kernel)⟩,
  ⟨55,window (raw55 pe) (by decide +kernel)⟩,
  ⟨56,window (raw56 pe) (by decide +kernel)⟩,
  ⟨57,window (raw57 pe) (by decide +kernel)⟩,
  ⟨58,window (raw58 pe) (by decide +kernel)⟩,
  ⟨59,window (raw59 pe) (by decide +kernel)⟩]
#print axioms part4
end S9Reprice.Row30
