import S9High.Raised34Budget
namespace S9Reprice.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote60_000 : ResidualQuote :=
  ⟨⟨752043916, 909, 510863/25000, 102191527/5000000, 204383051/10000000, 3017683, 524288/524287, 418590281/500000000000000000000000000⟩, 84, 3378186, 150328493/10000000, 9395531/625000, 149199997/10000000⟩

def vTree60 : ResidualTree :=
  (.leaf vQuote60_000)

private theorem raw60 (pe : LegendreInputs.PrimeEstimates) : raw 33 60 (11116979/5000000) :=
  richPrice pe 33 60 _ (114/1) vTree60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote61_000 : ResidualQuote :=
  ⟨⟨738609763, 903, 40879603/2000000, 51050701/2500000, 204202801/10000000, 3017683, 524288/524287, 867911519/1000000000000000000000000000⟩, 84, 3502192, 30137799/2000000, 75344499/5000000, 149199997/10000000⟩

def vTree61 : ResidualTree :=
  (.leaf vQuote61_000)

private theorem raw61 (pe : LegendreInputs.PrimeEstimates) : raw 33 61 (22194059/10000000) :=
  richPrice pe 33 61 _ (114/1) vTree61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote62_000 : ResidualQuote :=
  ⟨⟨725415592, 898, 40889711/2000000, 102011277/5000000, 204022551/10000000, 3017683, 524288/524287, 449885269/500000000000000000000000000⟩, 84, 3630749, 75524747/5000000, 151049497/10000000, 149199997/10000000⟩

def vTree62 : ResidualTree :=
  (.leaf vQuote62_000)

private theorem raw62 (pe : LegendreInputs.PrimeEstimates) : raw 33 62 (11077293/5000000) :=
  richPrice pe 33 62 _ (114/1) vTree62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote63_000 : ResidualQuote :=
  ⟨⟨712457115, 893, 20449683/1000000, 1592518/78125, 203842301/10000000, 3649132, 524288/524287, 932799027/1000000000000000000000000000⟩, 84, 3764026, 30281999/2000000, 75704999/5000000, 151099997/10000000⟩

def vTree63 : ResidualTree :=
  (.leaf vQuote63_000)

private theorem raw63 (pe : LegendreInputs.PrimeEstimates) : raw 33 63 (1382397/625000) :=
  richPrice pe 33 63 _ (114/1) vTree63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote64_000 : ResidualQuote :=
  ⟨⟨699730122, 887, 204542849/10000000, 101831027/5000000, 203662051/10000000, 3649132, 524288/524287, 241759979/250000000000000000000000000⟩, 84, 3902194, 75885247/5000000, 151770497/10000000, 151099997/10000000⟩

def vTree64 : ResidualTree :=
  (.leaf vQuote64_000)

private theorem raw64 (pe : LegendreInputs.PrimeEstimates) : raw 33 64 (2208209/1000000) :=
  richPrice pe 33 64 _ (114/1) vTree64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote65_000 : ResidualQuote :=
  ⟨⟨687230478, 882, 204586623/10000000, 50870451/2500000, 203481801/10000000, 3649132, 524288/524287, 250634427/250000000000000000000000000⟩, 84, 4045435, 30426199/2000000, 76065499/5000000, 151099997/10000000⟩

def vTree65 : ResidualTree :=
  (.leaf vQuote65_000)

private theorem raw65 (pe : LegendreInputs.PrimeEstimates) : raw 33 65 (11023887/5000000) :=
  richPrice pe 33 65 _ (114/1) vTree65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote66_000 : ResidualQuote :=
  ⟨⟨674954122, 877, 102314079/5000000, 101650777/5000000, 203301551/10000000, 3649132, 524288/524287, 519669271/500000000000000000000000000⟩, 84, 4193934, 19061437/1250000, 152491499/10000000, 151099997/10000000⟩

def vTree66 : ResidualTree :=
  (.leaf vQuote66_000)

private theorem raw66 (pe : LegendreInputs.PrimeEstimates) : raw 33 66 (11005559/5000000) :=
  richPrice pe 33 66 _ (114/1) vTree66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote67_000 : ResidualQuote :=
  ⟨⟨662897064, 871, 25583433/1250000, 25390163/1250000, 203121301/10000000, 3649132, 524288/524287, 4309961/4000000000000000000000000⟩, 84, 4347883, 30570399/2000000, 76425999/5000000, 151099997/10000000⟩

def vTree67 : ResidualTree :=
  (.leaf vQuote67_000)

private theorem raw67 (pe : LegendreInputs.PrimeEstimates) : raw 33 67 (2197401/1000000) :=
  richPrice pe 33 67 _ (114/1) vTree67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote68_000 : ResidualQuote :=
  ⟨⟨651055388, 866, 204704551/10000000, 101470527/5000000, 202941051/10000000, 4412711, 524288/524287, 1117042417/1000000000000000000000000000⟩, 84, 4507484, 30642499/2000000, 76606249/5000000, 38249999/2500000⟩

def vTree68 : ResidualTree :=
  (.leaf vQuote68_000)

private theorem raw68 (pe : LegendreInputs.PrimeEstimates) : raw 33 68 (4387863/2000000) :=
  richPrice pe 33 68 _ (114/1) vTree68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote69_000 : ResidualQuote :=
  ⟨⟨643278691, 863, 102389193/5000000, 25352611/1250000, 40564177/2000000, 4412711, 524288/524287, 1144213873/1000000000000000000000000000⟩, 84, 4672943, 30714599/2000000, 76786499/5000000, 38249999/2500000⟩

def vTree69 : ResidualTree :=
  (.leaf vQuote69_000)

private theorem raw69 (pe : LegendreInputs.PrimeEstimates) : raw 33 69 (4380761/2000000) :=
  richPrice pe 33 69 _ (114/1) vTree69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote70_000 : ResidualQuote :=
  ⟨⟨639425247, 861, 204839609/10000000, 50690201/2500000, 202760801/10000000, 4412711, 524288/524287, 579023227/500000000000000000000000000⟩, 84, 4786610, 9613333/625000, 153813331/10000000, 38249999/2500000⟩

def vTree70 : ResidualTree :=
  (.leaf vQuote70_000)

private theorem raw70 (pe : LegendreInputs.PrimeEstimates) : raw 33 70 (10940383/5000000) :=
  richPrice pe 33 70 _ (114/1) vTree70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote71_000 : ResidualQuote :=
  ⟨⟨628002860, 856, 2047721/100000, 101290277/5000000, 202580551/10000000, 4412711, 524288/524287, 1200555653/1000000000000000000000000000⟩, 84, 4844476, 30786699/2000000, 76966749/5000000, 38249999/2500000⟩

def vTree71 : ResidualTree :=
  (.leaf vQuote71_000)

private theorem raw71 (pe : LegendreInputs.PrimeEstimates) : raw 33 71 (21872773/10000000) :=
  richPrice pe 33 71 _ (114/1) vTree71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part5 (pe : LegendreInputs.PrimeEstimates) : List (Entry 33 prices pe) := [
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
end S9Reprice.Row34
