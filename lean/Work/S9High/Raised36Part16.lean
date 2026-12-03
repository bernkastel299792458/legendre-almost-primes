import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote192_000 : ResidualQuote :=
  ⟨⟨428851346, 754, 26484499/1250000, 198766211/10000000, 1552861/78125, 5336070, 524288/524287, 4330371103/1000000000000000000000000000⟩, 84, 350295449, 196742873/10000000, 49185719/2500000, 77449999/5000000⟩

def vTree192 : ResidualTree :=
  (.leaf vQuote192_000)

private theorem raw192 (pe : LegendreInputs.PrimeEstimates) : raw 35 192 (4863053/2500000) :=
  richPrice pe 35 192 _ (122/1) vTree192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote193_000 : ResidualQuote :=
  ⟨⟨420784035, 749, 211733973/10000000, 12411019/625000, 198576301/10000000, 5336070, 524288/524287, 281125461/62500000000000000000000000⟩, 84, 363856001, 98561343/5000000, 197122689/10000000, 77449999/5000000⟩

def vTree193 : ResidualTree :=
  (.leaf vQuote193_000)

private theorem raw193 (pe : LegendreInputs.PrimeEstimates) : raw 35 193 (19443301/10000000) :=
  richPrice pe 35 193 _ (122/1) vTree193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote194_000 : ResidualQuote :=
  ⟨⟨415735656, 746, 52913491/2500000, 198455603/10000000, 496139/25000, 5336070, 524288/524287, 584016643/125000000000000000000000000⟩, 84, 377941506, 98751249/5000000, 197502501/10000000, 77449999/5000000⟩

def vTree194 : ResidualTree :=
  (.leaf vQuote194_000)

private theorem raw194 (pe : LegendreInputs.PrimeEstimates) : raw 35 194 (9717017/5000000) :=
  richPrice pe 35 194 _ (122/1) vTree194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote195_000 : ResidualQuote :=
  ⟨⟨405101831, 739, 105722429/5000000, 49549123/2500000, 198196489/10000000, 5336070, 524288/524287, 2426499813/500000000000000000000000000⟩, 84, 392572286, 197882311/10000000, 98941157/5000000, 77449999/5000000⟩

def vTree195 : ResidualTree :=
  (.leaf vQuote195_000)

private theorem raw195 (pe : LegendreInputs.PrimeEstimates) : raw 35 195 (3885193/2000000) :=
  richPrice pe 35 195 _ (122/1) vTree195 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote196_000 : ResidualQuote :=
  ⟨⟨407769449, 741, 52883581/2500000, 99131063/5000000, 198262123/10000000, 5336070, 524288/524287, 630108471/125000000000000000000000000⟩, 84, 407769449, 198262123/10000000, 99131063/5000000, 77449999/5000000⟩

def vTree196 : ResidualTree :=
  (.leaf vQuote196_000)

private theorem raw196 (pe : LegendreInputs.PrimeEstimates) : raw 35 196 (19416769/10000000) :=
  richPrice pe 35 196 _ (122/1) vTree196 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote197_000 : ResidualQuote :=
  ⟨⟨423554921, 750, 211914159/10000000, 198641939/10000000, 12415121/625000, 4412711, 524288/524287, 1047201723/200000000000000000000000000⟩, 84, 423554921, 12415121/625000, 198641939/10000000, 38249999/2500000⟩

def vTree197 : ResidualTree :=
  (.leaf vQuote197_000)

private theorem raw197 (pe : LegendreInputs.PrimeEstimates) : raw 35 197 (1213337/625000) :=
  richPrice pe 35 197 _ (122/1) vTree197 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote198_000 : ResidualQuote :=
  ⟨⟨439951476, 760, 26536749/1250000, 199021751/10000000, 49755437/2500000, 4412711, 524288/524287, 1359675927/250000000000000000000000000⟩, 84, 439951476, 49755437/2500000, 199021751/10000000, 38249999/2500000⟩

def vTree198 : ResidualTree :=
  (.leaf vQuote198_000)

private theorem raw198 (pe : LegendreInputs.PrimeEstimates) : raw 35 198 (9709939/5000000) :=
  richPrice pe 35 198 _ (122/1) vTree198 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part16 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
  ⟨192,window (raw192 pe) (by decide +kernel)⟩,
  ⟨193,window (raw193 pe) (by decide +kernel)⟩,
  ⟨194,window (raw194 pe) (by decide +kernel)⟩,
  ⟨195,window (raw195 pe) (by decide +kernel)⟩,
  ⟨196,window (raw196 pe) (by decide +kernel)⟩,
  ⟨197,window (raw197 pe) (by decide +kernel)⟩,
  ⟨198,window (raw198 pe) (by decide +kernel)⟩]
#print axioms part16
end S9Reprice.Row36
