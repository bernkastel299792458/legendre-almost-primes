import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote60_000 : ResidualQuote :=
  ⟨⟨302943015, 671, 99159127/5000000, 97645277/5000000, 195290551/10000000, 3017683, 524288/524287, 2937730407/500000000000000000000000000⟩, 84, 3212747, 149826367/10000000, 14982637/1000000, 149199997/10000000⟩

def vTree60 : ResidualTree :=
  (.leaf vQuote60_000)

private theorem raw60 (pe : LegendreInputs.PrimeEstimates) : raw 32 60 (21344479/10000000) :=
  richPrice pe 32 60 _ (112/1) vTree60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote61_000 : ResidualQuote :=
  ⟨⟨297722984, 667, 198343039/10000000, 97558371/5000000, 195116739/10000000, 3017683, 524288/524287, 6083298063/1000000000000000000000000000⟩, 84, 3326395, 30034799/2000000, 75086999/5000000, 149199997/10000000⟩

def vTree61 : ResidualTree :=
  (.leaf vQuote61_000)

private theorem raw61 (pe : LegendreInputs.PrimeEstimates) : raw 32 61 (1331913/625000) :=
  richPrice pe 32 61 _ (112/1) vTree61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote62_000 : ResidualQuote :=
  ⟨⟨296003039, 666, 1550334/78125, 48764701/2500000, 195058801/10000000, 3017683, 524288/524287, 769274783/125000000000000000000000000⟩, 84, 3444062, 7526081/500000, 150521623/10000000, 149199997/10000000⟩

def vTree62 : ResidualTree :=
  (.leaf vQuote62_000)

private theorem raw62 (pe : LegendreInputs.PrimeEstimates) : raw 32 62 (332427/156250) :=
  richPrice pe 32 62 _ (112/1) vTree62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote63_000 : ResidualQuote :=
  ⟨⟨292592899, 663, 198411423/10000000, 194942929/10000000, 97471463/5000000, 3017683, 524288/524287, 62984873/10000000000000000000000000⟩, 84, 3484202, 75318747/5000000, 150637497/10000000, 149199997/10000000⟩

def vTree63 : ResidualTree :=
  (.leaf vQuote63_000)

private theorem raw63 (pe : LegendreInputs.PrimeEstimates) : raw 32 63 (5316731/2500000) :=
  richPrice pe 32 63 _ (112/1) vTree63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote64_000 : ResidualQuote :=
  ⟨⟨287551211, 660, 99193187/5000000, 194769117/10000000, 97384557/5000000, 3017683, 524288/524287, 6521288593/1000000000000000000000000000⟩, 84, 3565891, 37717311/2500000, 150869247/10000000, 149199997/10000000⟩

def vTree64 : ResidualTree :=
  (.leaf vQuote64_000)

private theorem raw64 (pe : LegendreInputs.PrimeEstimates) : raw 32 64 (2124863/1000000) :=
  richPrice pe 32 64 _ (112/1) vTree64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote65_000 : ResidualQuote :=
  ⟨⟨282596397, 656, 9920247/500000, 24324413/1250000, 194595301/10000000, 3649132, 524288/524287, 675197121/100000000000000000000000000⟩, 84, 3692030, 151216869/10000000, 18902109/1250000, 151099997/10000000⟩

def vTree65 : ResidualTree :=
  (.leaf vQuote65_000)

private theorem raw65 (pe : LegendreInputs.PrimeEstimates) : raw 32 65 (21219017/10000000) :=
  richPrice pe 32 65 _ (112/1) vTree65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote66_000 : ResidualQuote :=
  ⟨⟨277726959, 652, 3968429/200000, 48605373/2500000, 194421489/10000000, 3649132, 524288/524287, 6990813943/1000000000000000000000000000⟩, 84, 3822631, 151564493/10000000, 9472781/625000, 151099997/10000000⟩

def vTree66 : ResidualTree :=
  (.leaf vQuote66_000)

private theorem raw66 (pe : LegendreInputs.PrimeEstimates) : raw 32 66 (5297433/2500000) :=
  richPrice pe 32 66 _ (112/1) vTree66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote67_000 : ResidualQuote :=
  ⟨⟨272941427, 648, 198435911/10000000, 194247679/10000000, 48561919/2500000, 3649132, 524288/524287, 3619052723/500000000000000000000000000⟩, 84, 3957852, 151912119/10000000, 75956061/5000000, 151099997/10000000⟩

def vTree67 : ResidualTree :=
  (.leaf vQuote67_000)

private theorem raw67 (pe : LegendreInputs.PrimeEstimates) : raw 32 67 (10580387/5000000) :=
  richPrice pe 32 67 _ (112/1) vTree67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote68_000 : ResidualQuote :=
  ⟨⟨268238355, 644, 49612083/2500000, 194073867/10000000, 24259233/1250000, 3649132, 524288/524287, 7494144583/1000000000000000000000000000⟩, 84, 4097857, 76129873/5000000, 152259749/10000000, 151099997/10000000⟩

def vTree68 : ResidualTree :=
  (.leaf vQuote68_000)

private theorem raw68 (pe : LegendreInputs.PrimeEstimates) : raw 32 68 (1056607/500000) :=
  richPrice pe 32 68 _ (112/1) vTree68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote69_000 : ResidualQuote :=
  ⟨⟨263616322, 641, 198458717/10000000, 96950027/5000000, 193900051/10000000, 3649132, 524288/524287, 7759240793/1000000000000000000000000000⟩, 84, 4242813, 152607369/10000000, 38151843/2500000, 151099997/10000000⟩

def vTree69 : ResidualTree :=
  (.leaf vQuote69_000)

private theorem raw69 (pe : LegendreInputs.PrimeEstimates) : raw 32 69 (21103827/10000000) :=
  richPrice pe 32 69 _ (112/1) vTree69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote70_000 : ResidualQuote :=
  ⟨⟨259073931, 637, 198467079/10000000, 96863121/5000000, 193726239/10000000, 3649132, 524288/524287, 1004214307/125000000000000000000000000⟩, 84, 4392898, 38238749/2500000, 152954999/10000000, 151099997/10000000⟩

def vTree70 : ResidualTree :=
  (.leaf vQuote70_000)

private theorem raw70 (pe : LegendreInputs.PrimeEstimates) : raw 32 70 (21075833/10000000) :=
  richPrice pe 32 70 _ (112/1) vTree70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote71_000 : ResidualQuote :=
  ⟨⟨254609811, 633, 198473421/10000000, 193552429/10000000, 96776213/5000000, 3649132, 524288/524287, 8317897291/1000000000000000000000000000⟩, 84, 4548291, 7665131/500000, 153302623/10000000, 151099997/10000000⟩

def vTree71 : ResidualTree :=
  (.leaf vQuote71_000)

private theorem raw71 (pe : LegendreInputs.PrimeEstimates) : raw 32 71 (5262039/2500000) :=
  richPrice pe 32 71 _ (112/1) vTree71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part5 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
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
end S9Reprice.Row33
