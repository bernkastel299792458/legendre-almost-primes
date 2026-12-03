import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote36_000 : ResidualQuote :=
  ⟨⟨2247961526, 1309, 206557043/10000000, 107666449/5000000, 43066579/2000000, 1411269, 524288/524287, 3937843/200000000000000000000000000⟩, 84, 1592712, 71404743/5000000, 142809489/10000000, 141599997/10000000⟩

def vTree36 : ResidualTree :=
  (.leaf vQuote36_000)

private theorem raw36 (pe : LegendreInputs.PrimeEstimates) : raw 35 36 (4710621/2000000) :=
  richPrice pe 35 36 _ (122/1) vTree36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote37_000 : ResidualQuote :=
  ⟨⟨2353805058, 1330, 207029223/10000000, 6743531/312500, 215792989/10000000, 1411269, 524288/524287, 1022571/50000000000000000000000000⟩, 84, 1654369, 143189301/10000000, 17898663/1250000, 141599997/10000000⟩

def vTree37 : ResidualTree :=
  (.leaf vQuote37_000)

private theorem raw37 (pe : LegendreInputs.PrimeEstimates) : raw 35 37 (5874801/2500000) :=
  richPrice pe 35 37 _ (122/1) vTree37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote38_000 : ResidualQuote :=
  ⟨⟨2309526597, 1321, 331459/16000, 107801543/5000000, 215603083/10000000, 1706576, 524288/524287, 2124313/100000000000000000000000000⟩, 84, 1718413, 35892279/2500000, 143569119/10000000, 71749997/5000000⟩

def vTree38 : ResidualTree :=
  (.leaf vQuote38_000)

private theorem raw38 (pe : LegendreInputs.PrimeEstimates) : raw 35 38 (23447709/10000000) :=
  richPrice pe 35 38 _ (122/1) vTree38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote39_000 : ResidualQuote :=
  ⟨⟨2418268872, 1342, 207633421/10000000, 216063179/10000000, 27007897/1250000, 1706576, 524288/524287, 22065489/1000000000000000000000000000⟩, 84, 1784936, 14394893/1000000, 143948933/10000000, 71749997/5000000⟩

def vTree39 : ResidualTree :=
  (.leaf vQuote39_000)

private theorem raw39 (pe : LegendreInputs.PrimeEstimates) : raw 35 39 (5846673/2500000) :=
  richPrice pe 35 39 _ (122/1) vTree39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote40_000 : ResidualQuote :=
  ⟨⟨2372777755, 1333, 41552549/2000000, 215873273/10000000, 21587327/1000000, 1706576, 524288/524287, 22919683/1000000000000000000000000000⟩, 84, 1854034, 72164371/5000000, 28865749/2000000, 71749997/5000000⟩

def vTree40 : ResidualTree :=
  (.leaf vQuote40_000)

private theorem raw40 (pe : LegendreInputs.PrimeEstimates) : raw 35 40 (5833233/2500000) :=
  richPrice pe 35 40 _ (122/1) vTree40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote41_000 : ResidualQuote :=
  ⟨⟨2484498162, 1354, 26029209/1250000, 216333367/10000000, 54083341/2500000, 1706576, 524288/524287, 743967/31250000000000000000000000⟩, 84, 1925807, 28941711/2000000, 72354279/5000000, 71749997/5000000⟩

def vTree41 : ResidualTree :=
  (.leaf vQuote41_000)

private theorem raw41 (pe : LegendreInputs.PrimeEstimates) : raw 35 41 (23282689/10000000) :=
  richPrice pe 35 41 _ (122/1) vTree41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote42_000 : ResidualQuote :=
  ⟨⟨2437761176, 1345, 208359701/10000000, 216143461/10000000, 108071729/5000000, 1706576, 524288/524287, 3091069/125000000000000000000000000⟩, 84, 2000358, 72544183/5000000, 145088369/10000000, 71749997/5000000⟩

def vTree42 : ResidualTree :=
  (.leaf vQuote42_000)

private theorem raw42 (pe : LegendreInputs.PrimeEstimates) : raw 35 42 (23230239/10000000) :=
  richPrice pe 35 42 _ (122/1) vTree42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote43_000 : ResidualQuote :=
  ⟨⟨2391903380, 1337, 208482971/10000000, 107976777/5000000, 215953551/10000000, 2063677, 524288/524287, 12842919/500000000000000000000000000⟩, 84, 2077795, 9091761/625000, 145468179/10000000, 72699999/5000000⟩

def vTree43 : ResidualTree :=
  (.leaf vQuote43_000)

private theorem raw43 (pe : LegendreInputs.PrimeEstimates) : raw 35 43 (5794331/2500000) :=
  richPrice pe 35 43 _ (122/1) vTree43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote44_000 : ResidualQuote :=
  ⟨⟨2504524302, 1358, 104476397/5000000, 13525853/625000, 43282729/2000000, 2063677, 524288/524287, 13340091/500000000000000000000000000⟩, 84, 2158231, 145847993/10000000, 36461999/2500000, 72699999/5000000⟩

def vTree44 : ResidualTree :=
  (.leaf vQuote44_000)

private theorem raw44 (pe : LegendreInputs.PrimeEstimates) : raw 35 44 (2889793/1250000) :=
  richPrice pe 35 44 _ (122/1) vTree44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote45_000 : ResidualQuote :=
  ⟨⟨2457410596, 1349, 104536413/5000000, 108111871/5000000, 216223739/10000000, 2063677, 524288/524287, 27713019/1000000000000000000000000000⟩, 84, 2241780, 73113903/5000000, 146227809/10000000, 72699999/5000000⟩

def vTree45 : ResidualTree :=
  (.leaf vQuote45_000)

private theorem raw45 (pe : LegendreInputs.PrimeEstimates) : raw 35 45 (1153343/500000) :=
  richPrice pe 35 45 _ (122/1) vTree45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote46_000 : ResidualQuote :=
  ⟨⟨2426494870, 1343, 209224487/10000000, 108048569/5000000, 43219427/2000000, 2063677, 524288/524287, 5684739/200000000000000000000000000⟩, 84, 2328563, 146607617/10000000, 7330381/500000, 72699999/5000000⟩

def vTree46 : ResidualTree :=
  (.leaf vQuote46_000)

private theorem raw46 (pe : LegendreInputs.PrimeEstimates) : raw 35 46 (23018311/10000000) :=
  richPrice pe 35 46 _ (122/1) vTree46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote47_000 : ResidualQuote :=
  ⟨⟨2573115875, 1370, 1677511/80000, 54170959/2500000, 216683833/10000000, 2063677, 524288/524287, 14392919/500000000000000000000000000⟩, 84, 2388277, 73430413/5000000, 146860829/10000000, 72699999/5000000⟩

def vTree47 : ResidualTree :=
  (.leaf vQuote47_000)

private theorem raw47 (pe : LegendreInputs.PrimeEstimates) : raw 35 47 (2872919/1250000) :=
  richPrice pe 35 47 _ (122/1) vTree47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part3 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
  ⟨36,window (raw36 pe) (by decide +kernel)⟩,
  ⟨37,window (raw37 pe) (by decide +kernel)⟩,
  ⟨38,window (raw38 pe) (by decide +kernel)⟩,
  ⟨39,window (raw39 pe) (by decide +kernel)⟩,
  ⟨40,window (raw40 pe) (by decide +kernel)⟩,
  ⟨41,window (raw41 pe) (by decide +kernel)⟩,
  ⟨42,window (raw42 pe) (by decide +kernel)⟩,
  ⟨43,window (raw43 pe) (by decide +kernel)⟩,
  ⟨44,window (raw44 pe) (by decide +kernel)⟩,
  ⟨45,window (raw45 pe) (by decide +kernel)⟩,
  ⟨46,window (raw46 pe) (by decide +kernel)⟩,
  ⟨47,window (raw47 pe) (by decide +kernel)⟩]
#print axioms part3
end S9Reprice.Row36
