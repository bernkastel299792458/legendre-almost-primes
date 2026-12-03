import S9High.Raised34Budget
namespace S9Reprice.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote96_000 : ResidualQuote :=
  ⟨⟨472467859, 778, 205871471/10000000, 49933701/2500000, 199734801/10000000, 5336070, 524288/524287, 2750917503/1000000000000000000000000000⟩, 84, 11100491, 162224997/10000000, 6489/400, 77449999/5000000⟩

def vTree96 : ResidualTree :=
  (.leaf vQuote96_000)

private theorem raw96 (pe : LegendreInputs.PrimeEstimates) : raw 33 96 (10604193/5000000) :=
  richPrice pe 33 96 _ (114/1) vTree96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote97_000 : ResidualQuote :=
  ⟨⟨464027919, 774, 205857729/10000000, 99777277/5000000, 199554551/10000000, 5336070, 524288/524287, 356487163/125000000000000000000000000⟩, 84, 11507964, 162585497/10000000, 325171/20000, 77449999/5000000⟩

def vTree97 : ResidualTree :=
  (.leaf vQuote97_000)

private theorem raw97 (pe : LegendreInputs.PrimeEstimates) : raw 33 97 (169467/80000) :=
  richPrice pe 33 97 _ (114/1) vTree97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote98_000 : ResidualQuote :=
  ⟨⟨455738746, 769, 102920989/5000000, 6230447/312500, 199374301/10000000, 5336070, 524288/524287, 2956583839/1000000000000000000000000000⟩, 84, 11930395, 81472999/5000000, 162946001/10000000, 77449999/5000000⟩

def vTree98 : ResidualTree :=
  (.leaf vQuote98_000)

private theorem raw98 (pe : LegendreInputs.PrimeEstimates) : raw 33 98 (10579331/5000000) :=
  richPrice pe 33 98 _ (114/1) vTree98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote99_000 : ResidualQuote :=
  ⟨⟨453008726, 768, 205911503/10000000, 199314221/10000000, 99657109/5000000, 5336070, 524288/524287, 598465289/200000000000000000000000000⟩, 84, 12368332, 163306497/10000000, 326613/20000, 77449999/5000000⟩

def vTree99 : ResidualTree :=
  (.leaf vQuote99_000)

private theorem raw99 (pe : LegendreInputs.PrimeEstimates) : raw 33 99 (21130083/10000000) :=
  richPrice pe 33 99 _ (114/1) vTree99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote100_000 : ResidualQuote :=
  ⟨⟨447597647, 764, 51465393/2500000, 99597027/5000000, 199194051/10000000, 5336070, 524288/524287, 1532556587/500000000000000000000000000⟩, 84, 12517855, 20428333/1250000, 163426667/10000000, 77449999/5000000⟩

def vTree100 : ResidualTree :=
  (.leaf vQuote100_000)

private theorem raw100 (pe : LegendreInputs.PrimeEstimates) : raw 33 100 (10562037/5000000) :=
  richPrice pe 33 100 _ (114/1) vTree100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote101_000 : ResidualQuote :=
  ⟨⟨439601977, 760, 102902239/5000000, 49753451/2500000, 199013801/10000000, 5336070, 524288/524287, 317762637/100000000000000000000000000⟩, 84, 12822345, 81833499/5000000, 163667001/10000000, 77449999/5000000⟩

def vTree101 : ResidualTree :=
  (.leaf vQuote101_000)

private theorem raw101 (pe : LegendreInputs.PrimeEstimates) : raw 33 101 (21110121/10000000) :=
  richPrice pe 33 101 _ (114/1) vTree101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote102_000 : ResidualQuote :=
  ⟨⟨431749138, 755, 102891371/5000000, 99416777/5000000, 198833551/10000000, 5336070, 524288/524287, 102945927/31250000000000000000000000⟩, 84, 13293023, 164027497/10000000, 65611/4000, 77449999/5000000⟩

def vTree102 : ResidualTree :=
  (.leaf vQuote102_000)

private theorem raw102 (pe : LegendreInputs.PrimeEstimates) : raw 33 102 (4217259/2000000) :=
  richPrice pe 33 102 _ (114/1) vTree102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote103_000 : ResidualQuote :=
  ⟨⟨424036578, 751, 205759027/10000000, 24831663/1250000, 198653301/10000000, 5336070, 524288/524287, 1707597331/500000000000000000000000000⟩, 84, 13780979, 164387997/10000000, 41097/2500, 77449999/5000000⟩

def vTree103 : ResidualTree :=
  (.leaf vQuote103_000)

private theorem raw103 (pe : LegendreInputs.PrimeEstimates) : raw 33 103 (10531379/5000000) :=
  richPrice pe 33 103 _ (114/1) vTree103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote104_000 : ResidualQuote :=
  ⟨⟨416461791, 746, 205733339/10000000, 99236527/5000000, 198473051/10000000, 5336070, 524288/524287, 3540558537/1000000000000000000000000000⟩, 84, 14286847, 164748497/10000000, 329497/20000, 77449999/5000000⟩

def vTree104 : ResidualTree :=
  (.leaf vQuote104_000)

private theorem raw104 (pe : LegendreInputs.PrimeEstimates) : raw 33 104 (5259877/2500000) :=
  richPrice pe 33 104 _ (114/1) vTree104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote105_000 : ResidualQuote :=
  ⟨⟨409022317, 742, 51426421/2500000, 49573201/2500000, 198292801/10000000, 5336070, 524288/524287, 3670524229/1000000000000000000000000000⟩, 84, 14811284, 165108997/10000000, 165109/10000, 77449999/5000000⟩

def vTree105 : ResidualTree :=
  (.leaf vQuote105_000)

private theorem raw105 (pe : LegendreInputs.PrimeEstimates) : raw 33 105 (4203309/2000000) :=
  richPrice pe 33 105 _ (114/1) vTree105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote106_000 : ResidualQuote :=
  ⟨⟨401715738, 737, 20567607/1000000, 99056277/5000000, 198112551/10000000, 5336070, 524288/524287, 190263033/50000000000000000000000000⟩, 84, 15354972, 165469497/10000000, 330939/20000, 77449999/5000000⟩

def vTree106 : ResidualTree :=
  (.leaf vQuote106_000)

private theorem raw106 (pe : LegendreInputs.PrimeEstimates) : raw 33 106 (20993867/10000000) :=
  richPrice pe 33 106 _ (114/1) vTree106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote107_000 : ResidualQuote :=
  ⟨⟨394539681, 733, 25705563/1250000, 12370769/625000, 197932301/10000000, 5336070, 524288/524287, 493117869/125000000000000000000000000⟩, 84, 15918618, 82914999/5000000, 165830001/10000000, 77449999/5000000⟩

def vTree107 : ResidualTree :=
  (.leaf vQuote107_000)

private theorem raw107 (pe : LegendreInputs.PrimeEstimates) : raw 33 107 (838859/400000) :=
  richPrice pe 33 107 _ (114/1) vTree107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part8 (pe : LegendreInputs.PrimeEstimates) : List (Entry 33 prices pe) := [
  ⟨96,window (raw96 pe) (by decide +kernel)⟩,
  ⟨97,window (raw97 pe) (by decide +kernel)⟩,
  ⟨98,window (raw98 pe) (by decide +kernel)⟩,
  ⟨99,window (raw99 pe) (by decide +kernel)⟩,
  ⟨100,window (raw100 pe) (by decide +kernel)⟩,
  ⟨101,window (raw101 pe) (by decide +kernel)⟩,
  ⟨102,window (raw102 pe) (by decide +kernel)⟩,
  ⟨103,window (raw103 pe) (by decide +kernel)⟩,
  ⟨104,window (raw104 pe) (by decide +kernel)⟩,
  ⟨105,window (raw105 pe) (by decide +kernel)⟩,
  ⟨106,window (raw106 pe) (by decide +kernel)⟩,
  ⟨107,window (raw107 pe) (by decide +kernel)⟩]
#print axioms part8
end S9Reprice.Row34
