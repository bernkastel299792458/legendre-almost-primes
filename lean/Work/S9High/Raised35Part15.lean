import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote180_000 : ResidualQuote :=
  ⟨⟨212841895, 597, 25619493/1250000, 191760603/10000000, 958803/50000, 3017683, 524288/524287, 8825815997/500000000000000000000000000⟩, 84, 193492632, 95403749/5000000, 190807501/10000000, 149199997/10000000⟩

def vTree180 : ResidualTree :=
  (.leaf vQuote180_000)

private theorem raw180 (pe : LegendreInputs.PrimeEstimates) : raw 34 180 (98489/50000) :=
  richPrice pe 34 180 _ (118/1) vTree180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote181_000 : ResidualQuote :=
  ⟨⟨208549405, 593, 204798559/10000000, 191556867/10000000, 1496538/78125, 3017683, 524288/524287, 4577841653/250000000000000000000000000⟩, 84, 200724473, 47793609/2500000, 191174439/10000000, 149199997/10000000⟩

def vTree181 : ResidualTree :=
  (.leaf vQuote181_000)

private theorem raw181 (pe : LegendreInputs.PrimeEstimates) : raw 34 181 (19689441/10000000) :=
  richPrice pe 34 181 _ (118/1) vTree181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote182_000 : ResidualQuote :=
  ⟨⟨208226605, 592, 5120329/250000, 1496417/78125, 191541373/10000000, 3017683, 524288/524287, 18995758993/1000000000000000000000000000⟩, 84, 208226605, 191541373/10000000, 1496417/78125, 149199997/10000000⟩

def vTree182 : ResidualTree :=
  (.leaf vQuote182_000)

private theorem raw182 (pe : LegendreInputs.PrimeEstimates) : raw 34 182 (9840027/5000000) :=
  richPrice pe 34 182 _ (118/1) vTree182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote183_000 : ResidualQuote :=
  ⟨⟨216009132, 600, 102590061/5000000, 95954157/5000000, 191908311/10000000, 3017683, 524288/524287, 2463216341/125000000000000000000000000⟩, 84, 216009132, 191908311/10000000, 95954157/5000000, 149199997/10000000⟩

def vTree183 : ResidualTree :=
  (.leaf vQuote183_000)

private theorem raw183 (pe : LegendreInputs.PrimeEstimates) : raw 34 183 (2459371/1250000) :=
  richPrice pe 34 183 _ (118/1) vTree183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote184_000 : ResidualQuote :=
  ⟨⟨224082533, 607, 205547083/10000000, 192275251/10000000, 12017203/625000, 2495500, 524288/524287, 20442237853/1000000000000000000000000000⟩, 84, 224082533, 12017203/625000, 192275251/10000000, 29459999/2000000⟩

def vTree184 : ResidualTree :=
  (.leaf vQuote184_000)

private theorem raw184 (pe : LegendreInputs.PrimeEstimates) : raw 34 184 (9839477/5000000) :=
  richPrice pe 34 184 _ (118/1) vTree184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part15 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
  ⟨180,window (raw180 pe) (by decide +kernel)⟩,
  ⟨181,window (raw181 pe) (by decide +kernel)⟩,
  ⟨182,window (raw182 pe) (by decide +kernel)⟩,
  ⟨183,window (raw183 pe) (by decide +kernel)⟩,
  ⟨184,window (raw184 pe) (by decide +kernel)⟩]
#print axioms part15
end S9Reprice.Row35
