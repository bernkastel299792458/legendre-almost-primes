import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote60_000 : ResidualQuote :=
  ⟨⟨1133802403, 1042, 12942833/625000, 208488429/10000000, 104244213/5000000, 3017683, 524288/524287, 1617121/5000000000000000000000000⟩, 84, 3545291, 150811307/10000000, 15081131/1000000, 149199997/10000000⟩

def vTree60 : ResidualTree :=
  (.leaf vQuote60_000)

private theorem raw60 (pe : LegendreInputs.PrimeEstimates) : raw 34 60 (176821/80000) :=
  richPrice pe 34 60 _ (118/1) vTree60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote61_000 : ResidualQuote :=
  ⟨⟨1113190333, 1036, 207150163/10000000, 208304961/10000000, 104152479/5000000, 3649132, 524288/524287, 335512269/1000000000000000000000000000⟩, 84, 3677797, 151178243/10000000, 75589123/5000000, 151099997/10000000⟩

def vTree61 : ResidualTree :=
  (.leaf vQuote61_000)

private theorem raw61 (pe : LegendreInputs.PrimeEstimates) : raw 34 61 (22060629/10000000) :=
  richPrice pe 34 61 _ (118/1) vTree61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote62_000 : ResidualQuote :=
  ⟨⟨1106403254, 1034, 6477729/312500, 52060951/2500000, 208243801/10000000, 3649132, 524288/524287, 339641203/1000000000000000000000000000⟩, 84, 3815256, 75772591/5000000, 30309037/2000000, 151099997/10000000⟩

def vTree62 : ResidualTree :=
  (.leaf vQuote62_000)

private theorem raw62 (pe : LegendreInputs.PrimeEstimates) : raw 34 62 (22021151/10000000) :=
  richPrice pe 34 62 _ (118/1) vTree62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote63_000 : ResidualQuote :=
  ⟨⟨1092952983, 1030, 207270353/10000000, 52030373/2500000, 208121489/10000000, 3649132, 524288/524287, 87013033/250000000000000000000000000⟩, 84, 3862208, 75833747/5000000, 151667497/10000000, 151099997/10000000⟩

def vTree63 : ResidualTree :=
  (.leaf vQuote63_000)

private theorem raw63 (pe : LegendreInputs.PrimeEstimates) : raw 34 63 (2200971/1000000) :=
  richPrice pe 34 63 _ (118/1) vTree63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote64_000 : ResidualQuote :=
  ⟨⟨1073083540, 1023, 207272743/10000000, 207938023/10000000, 10396901/500000, 3649132, 524288/524287, 361060677/1000000000000000000000000000⟩, 84, 3957852, 151912119/10000000, 75956061/5000000, 151099997/10000000⟩

def vTree64 : ResidualTree :=
  (.leaf vQuote64_000)

private theorem raw64 (pe : LegendreInputs.PrimeEstimates) : raw 34 64 (5496503/2500000) :=
  richPrice pe 34 64 _ (118/1) vTree64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote65_000 : ResidualQuote :=
  ⟨⟨1053575315, 1017, 103665253/5000000, 103877277/5000000, 207754551/10000000, 3649132, 524288/524287, 374555419/1000000000000000000000000000⟩, 84, 4105778, 152279057/10000000, 7613953/500000, 151099997/10000000⟩

def vTree65 : ResidualTree :=
  (.leaf vQuote65_000)

private theorem raw65 (pe : LegendreInputs.PrimeEstimates) : raw 34 65 (21945539/10000000) :=
  richPrice pe 34 65 _ (118/1) vTree65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote66_000 : ResidualQuote :=
  ⟨⟨1034421742, 1011, 51846483/2500000, 103785543/5000000, 207571083/10000000, 3649132, 524288/524287, 388554531/1000000000000000000000000000⟩, 84, 4259233, 30529199/2000000, 76322999/5000000, 151099997/10000000⟩

def vTree66 : ResidualTree :=
  (.leaf vQuote66_000)

private theorem raw66 (pe : LegendreInputs.PrimeEstimates) : raw 34 66 (4381103/2000000) :=
  richPrice pe 34 66 _ (118/1) vTree66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote67_000 : ResidualQuote :=
  ⟨⟨1083824177, 1027, 207843637/10000000, 208037617/10000000, 104018807/5000000, 4412711, 524288/524287, 1574519/3906250000000000000000000⟩, 84, 4418423, 153012933/10000000, 19126617/1250000, 38249999/2500000⟩

def vTree67 : ResidualTree :=
  (.leaf vQuote67_000)

private theorem raw67 (pe : LegendreInputs.PrimeEstimates) : raw 34 67 (21866197/10000000) :=
  richPrice pe 34 67 _ (118/1) vTree67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote68_000 : ResidualQuote :=
  ⟨⟨1064120692, 1020, 207896511/10000000, 51963537/2500000, 41570829/2000000, 4412711, 524288/524287, 418141973/1000000000000000000000000000⟩, 84, 4583563, 153379871/10000000, 76689937/5000000, 38249999/2500000⟩

def vTree68 : ResidualTree :=
  (.leaf vQuote68_000)

private theorem raw68 (pe : LegendreInputs.PrimeEstimates) : raw 34 68 (5457611/2500000) :=
  richPrice pe 34 68 _ (118/1) vTree68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote69_000 : ResidualQuote :=
  ⟨⟨1044775408, 1014, 207947071/10000000, 207670679/10000000, 51917669/2500000, 4412711, 524288/524287, 86754029/200000000000000000000000000⟩, 84, 4754875, 19218351/1250000, 153746811/10000000, 38249999/2500000⟩

def vTree69 : ResidualTree :=
  (.leaf vQuote69_000)

private theorem raw69 (pe : LegendreInputs.PrimeEstimates) : raw 34 69 (2724383/1250000) :=
  richPrice pe 34 69 _ (118/1) vTree69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote70_000 : ResidualQuote :=
  ⟨⟨1025781814, 1008, 207995329/10000000, 207487211/10000000, 25935901/1250000, 4412711, 524288/524287, 56247803/125000000000000000000000000⟩, 84, 4932590, 77056873/5000000, 154113749/10000000, 38249999/2500000⟩

def vTree70 : ResidualTree :=
  (.leaf vQuote70_000)

private theorem raw70 (pe : LegendreInputs.PrimeEstimates) : raw 34 70 (21756471/10000000) :=
  richPrice pe 34 70 _ (118/1) vTree70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote71_000 : ResidualQuote :=
  ⟨⟨1007133515, 1002, 52010323/2500000, 103651871/5000000, 207303739/10000000, 4412711, 524288/524287, 466800641/1000000000000000000000000000⟩, 84, 5116947, 38620171/2500000, 154480687/10000000, 38249999/2500000⟩

def vTree71 : ResidualTree :=
  (.leaf vQuote71_000)

private theorem raw71 (pe : LegendreInputs.PrimeEstimates) : raw 34 71 (678697/312500) :=
  richPrice pe 34 71 _ (118/1) vTree71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part5 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
  ⟨60,window (raw60 pe) (by decide +kernel)⟩,
  ⟨61,window (raw61 pe) (by decide +kernel)⟩,
  ⟨62,window (raw62 pe) (by decide +kernel)⟩,
  ⟨63,window (raw63 pe) (by decide +kernel)⟩,
  ⟨64,window (raw64 pe) (by decide +kernel)⟩,
  ⟨65,window (raw65 pe) (by decide +kernel)⟩,
  ⟨66,window (raw66 pe) (by decide +kernel)⟩,
  ⟨67,window (raw67 pe) (by decide +kernel)⟩,
  ⟨68,window (raw68 pe) (by decide +kernel)⟩,
  ⟨69,window (raw69 pe) (by decide +kernel)⟩,
  ⟨70,window (raw70 pe) (by decide +kernel)⟩,
  ⟨71,window (raw71 pe) (by decide +kernel)⟩]
#print axioms part5
end S9Reprice.Row35
