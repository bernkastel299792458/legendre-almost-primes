import S9High.Raised37Budget
namespace S9Reprice.Row37
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote60_000 : ResidualQuote :=
  ⟨⟨4025242240, 1590, 8598741/400000, 221158511/10000000, 55289627/2500000, 3649132, 524288/524287, 6411839/1000000000000000000000000000⟩, 84, 3929082, 75919581/5000000, 30367833/2000000, 151099997/10000000⟩

def vTree60 : ResidualTree :=
  (.leaf vQuote60_000)

private theorem raw60 (pe : LegendreInputs.PrimeEstimates) : raw 36 60 (2875537/1250000) :=
  richPrice pe 36 60 _ (125/1) vTree60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote61_000 : ResidualQuote :=
  ⟨⟨4025242240, 1590, 215041203/10000000, 221158511/10000000, 55289627/2500000, 3649132, 524288/524287, 6668633/1000000000000000000000000000⟩, 84, 3980850, 75985029/5000000, 151970061/10000000, 151099997/10000000⟩

def vTree61 : ResidualTree :=
  (.leaf vQuote61_000)

private theorem raw61 (pe : LegendreInputs.PrimeEstimates) : raw 36 61 (919299/400000) :=
  richPrice pe 36 61 _ (125/1) vTree61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote62_000 : ResidualQuote :=
  ⟨⟨4025242240, 1590, 10762909/500000, 221158511/10000000, 55289627/2500000, 3649132, 524288/524287, 6935711/1000000000000000000000000000⟩, 84, 4140283, 76181373/5000000, 152362749/10000000, 151099997/10000000⟩

def vTree62 : ResidualTree :=
  (.leaf vQuote62_000)

private theorem raw62 (pe : LegendreInputs.PrimeEstimates) : raw 36 62 (11464483/5000000) :=
  richPrice pe 36 62 _ (125/1) vTree62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote63_000 : ResidualQuote :=
  ⟨⟨4025242240, 1590, 26934197/1250000, 221158511/10000000, 55289627/2500000, 3649132, 524288/524287, 3606743/500000000000000000000000000⟩, 84, 4306101, 152755433/10000000, 38188859/2500000, 151099997/10000000⟩

def vTree63 : ResidualTree :=
  (.leaf vQuote63_000)

private theorem raw63 (pe : LegendreInputs.PrimeEstimates) : raw 36 63 (22881533/10000000) :=
  richPrice pe 36 63 _ (125/1) vTree63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote64_000 : ResidualQuote :=
  ⟨⟨4025242240, 1590, 215687399/10000000, 221158511/10000000, 55289627/2500000, 4412711, 524288/524287, 3751193/500000000000000000000000000⟩, 84, 4478560, 3828703/250000, 153148123/10000000, 38249999/2500000⟩

def vTree64 : ResidualTree :=
  (.leaf vQuote64_000)

private theorem raw64 (pe : LegendreInputs.PrimeEstimates) : raw 36 64 (11414307/5000000) :=
  richPrice pe 36 64 _ (125/1) vTree64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote65_000 : ResidualQuote :=
  ⟨⟨4025242240, 1590, 107949829/5000000, 221158511/10000000, 55289627/2500000, 4412711, 524288/524287, 975357/125000000000000000000000000⟩, 84, 4657926, 153540807/10000000, 15354081/1000000, 38249999/2500000⟩

def vTree65 : ResidualTree :=
  (.leaf vQuote65_000)

private theorem raw65 (pe : LegendreInputs.PrimeEstimates) : raw 36 65 (22782243/10000000) :=
  richPrice pe 36 65 _ (125/1) vTree65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote66_000 : ResidualQuote :=
  ⟨⟨4025242240, 1590, 108055181/5000000, 221158511/10000000, 55289627/2500000, 4412711, 524288/524287, 50721/6250000000000000000000000⟩, 84, 4844476, 30786699/2000000, 76966749/5000000, 38249999/2500000⟩

def vTree66 : ResidualTree :=
  (.leaf vQuote66_000)

private theorem raw66 (pe : LegendreInputs.PrimeEstimates) : raw 36 66 (22736223/10000000) :=
  richPrice pe 36 66 _ (125/1) vTree66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote67_000 : ResidualQuote :=
  ⟨⟨4295573582, 1625, 108345377/5000000, 221808511/10000000, 55452127/2500000, 4412711, 524288/524287, 1644457/200000000000000000000000000⟩, 84, 5038497, 77163091/5000000, 30865237/2000000, 38249999/2500000⟩

def vTree67 : ResidualTree :=
  (.leaf vQuote67_000)

private theorem raw67 (pe : LegendreInputs.PrimeEstimates) : raw 36 67 (11338911/5000000) :=
  richPrice pe 36 67 _ (125/1) vTree67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote68_000 : ResidualQuote :=
  ⟨⟨4295573582, 1625, 54190171/2500000, 221808511/10000000, 55452127/2500000, 4412711, 524288/524287, 422019/50000000000000000000000000⟩, 84, 5104883, 154457079/10000000, 77228541/5000000, 38249999/2500000⟩

def vTree68 : ResidualTree :=
  (.leaf vQuote68_000)

private theorem raw68 (pe : LegendreInputs.PrimeEstimates) : raw 36 68 (5665681/2500000) :=
  richPrice pe 36 68 _ (125/1) vTree68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote69_000 : ResidualQuote :=
  ⟨⟨4295573582, 1625, 216900031/10000000, 221808511/10000000, 55452127/2500000, 4412711, 524288/524287, 8778417/1000000000000000000000000000⟩, 84, 5240289, 154718871/10000000, 77359437/5000000, 38249999/2500000⟩

def vTree69 : ResidualTree :=
  (.leaf vQuote69_000)

private theorem raw69 (pe : LegendreInputs.PrimeEstimates) : raw 36 69 (22632593/10000000) :=
  richPrice pe 36 69 _ (125/1) vTree69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote70_000 : ResidualQuote :=
  ⟨⟨4295573582, 1625, 217107771/10000000, 221808511/10000000, 55452127/2500000, 5336070, 524288/524287, 1141249/125000000000000000000000000⟩, 84, 5450162, 155111557/10000000, 3877789/250000, 77449999/5000000⟩

def vTree70 : ResidualTree :=
  (.leaf vQuote70_000)

private theorem raw70 (pe : LegendreInputs.PrimeEstimates) : raw 36 70 (5646891/2500000) :=
  richPrice pe 36 70 _ (125/1) vTree70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote71_000 : ResidualQuote :=
  ⟨⟨4295573582, 1625, 3395531/156250, 221808511/10000000, 55452127/2500000, 5336070, 524288/524287, 296739/31250000000000000000000000⟩, 84, 5668441, 31100849/2000000, 19438031/1250000, 77449999/5000000⟩

def vTree71 : ResidualTree :=
  (.leaf vQuote71_000)

private theorem raw71 (pe : LegendreInputs.PrimeEstimates) : raw 36 71 (5635713/2500000) :=
  richPrice pe 36 71 _ (125/1) vTree71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part5 (pe : LegendreInputs.PrimeEstimates) : List (Entry 36 prices pe) := [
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
end S9Reprice.Row37
