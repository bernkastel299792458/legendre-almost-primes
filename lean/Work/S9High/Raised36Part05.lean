import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote60_000 : ResidualQuote :=
  ⟨⟨2657086089, 1385, 212263337/10000000, 217004961/10000000, 108502479/5000000, 3649132, 524288/524287, 5675831/125000000000000000000000000⟩, 84, 3673065, 151165369/10000000, 37791343/2500000, 151099997/10000000⟩

def vTree60 : ResidualTree :=
  (.leaf vQuote60_000)

private theorem raw60 (pe : LegendreInputs.PrimeEstimates) : raw 35 60 (5606251/2500000) :=
  richPrice pe 35 60 _ (122/1) vTree60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote61_000 : ResidualQuote :=
  ⟨⟨2607102476, 1376, 212357201/10000000, 108407527/5000000, 216815051/10000000, 3649132, 524288/524287, 47164419/1000000000000000000000000000⟩, 84, 3815256, 75772591/5000000, 30309037/2000000, 151099997/10000000⟩

def vTree61 : ResidualTree :=
  (.leaf vQuote61_000)

private theorem raw61 (pe : LegendreInputs.PrimeEstimates) : raw 35 61 (1398429/625000) :=
  richPrice pe 35 61 _ (122/1) vTree61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote62_000 : ResidualQuote :=
  ⟨⟨2558059127, 1367, 106224243/5000000, 54156287/2500000, 43325029/2000000, 3649132, 524288/524287, 48990237/1000000000000000000000000000⟩, 84, 3962951, 75962497/5000000, 151924997/10000000, 151099997/10000000⟩

def vTree62 : ResidualTree :=
  (.leaf vQuote62_000)

private theorem raw62 (pe : LegendreInputs.PrimeEstimates) : raw 35 62 (11166267/5000000) :=
  richPrice pe 35 62 _ (122/1) vTree62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote63_000 : ResidualQuote :=
  ⟨⟨2509938353, 1359, 53134301/2500000, 108217621/5000000, 216435239/10000000, 3649132, 524288/524287, 10177347/200000000000000000000000000⟩, 84, 4116364, 152304807/10000000, 15230481/1000000, 151099997/10000000⟩

def vTree63 : ResidualTree :=
  (.leaf vQuote63_000)

private theorem raw63 (pe : LegendreInputs.PrimeEstimates) : raw 35 63 (11142663/5000000) :=
  richPrice pe 35 63 _ (122/1) vTree63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote64_000 : ResidualQuote :=
  ⟨⟨2462722800, 1350, 42524673/2000000, 27030667/1250000, 216245333/10000000, 3649132, 524288/524287, 1057133/20000000000000000000000000⟩, 84, 4275716, 7634231/500000, 152684623/10000000, 151099997/10000000⟩

def vTree64 : ResidualTree :=
  (.leaf vQuote64_000)

private theorem raw64 (pe : LegendreInputs.PrimeEstimates) : raw 35 64 (1112023/500000) :=
  richPrice pe 35 64 _ (122/1) vTree64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote65_000 : ResidualQuote :=
  ⟨⟨2578678200, 1371, 26635879/1250000, 216705429/10000000, 108352713/5000000, 4412711, 524288/524287, 6862853/125000000000000000000000000⟩, 84, 4441237, 153064433/10000000, 38266109/2500000, 38249999/2500000⟩

def vTree65 : ResidualTree :=
  (.leaf vQuote65_000)

private theorem raw65 (pe : LegendreInputs.PrimeEstimates) : raw 35 65 (887811/400000) :=
  richPrice pe 35 65 _ (122/1) vTree65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote66_000 : ResidualQuote :=
  ⟨⟨2530169552, 1362, 42634053/2000000, 216515523/10000000, 676611/31250, 4412711, 524288/524287, 3564263/62500000000000000000000000⟩, 84, 4613165, 76722123/5000000, 153444249/10000000, 38249999/2500000⟩

def vTree66 : ResidualTree :=
  (.leaf vQuote66_000)

private theorem raw66 (pe : LegendreInputs.PrimeEstimates) : raw 35 66 (22148089/10000000) :=
  richPrice pe 35 66 _ (122/1) vTree66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote67_000 : ResidualQuote :=
  ⟨⟨2482573422, 1354, 213250971/10000000, 216325617/10000000, 108162807/5000000, 4412711, 524288/524287, 59235871/1000000000000000000000000000⟩, 84, 4791749, 153824059/10000000, 76912031/5000000, 38249999/2500000⟩

def vTree67 : ResidualTree :=
  (.leaf vQuote67_000)

private theorem raw67 (pe : LegendreInputs.PrimeEstimates) : raw 35 67 (2210673/1000000) :=
  richPrice pe 35 67 _ (122/1) vTree67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote68_000 : ResidualQuote :=
  ⟨⟨2451341132, 1348, 106683351/5000000, 216199013/10000000, 21619901/1000000, 4412711, 524288/524287, 60754923/1000000000000000000000000000⟩, 84, 4977246, 154203871/10000000, 77101937/5000000, 38249999/2500000⟩

def vTree68 : ResidualTree :=
  (.leaf vQuote68_000)

private theorem raw68 (pe : LegendreInputs.PrimeEstimates) : raw 35 68 (1378843/625000) :=
  richPrice pe 35 68 _ (122/1) vTree68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote69_000 : ResidualQuote :=
  ⟨⟨2435872643, 1345, 106727619/5000000, 216135711/10000000, 54033927/2500000, 4412711, 524288/524287, 12305799/200000000000000000000000000⟩, 84, 5104883, 154457079/10000000, 77228541/5000000, 38249999/2500000⟩

def vTree69 : ResidualTree :=
  (.leaf vQuote69_000)

private theorem raw69 (pe : LegendreInputs.PrimeEstimates) : raw 35 69 (22034049/10000000) :=
  richPrice pe 35 69 _ (122/1) vTree69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote70_000 : ResidualQuote :=
  ⟨⟨2390050373, 1337, 213404843/10000000, 53986451/2500000, 215945801/10000000, 4412711, 524288/524287, 63910891/1000000000000000000000000000⟩, 84, 5169924, 38645921/2500000, 154583687/10000000, 38249999/2500000⟩

def vTree70 : ResidualTree :=
  (.leaf vQuote70_000)

private theorem raw70 (pe : LegendreInputs.PrimeEstimates) : raw 35 70 (22020829/10000000) :=
  richPrice pe 35 70 _ (122/1) vTree70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote71_000 : ResidualQuote :=
  ⟨⟨2345090086, 1328, 21347803/1000000, 107877949/5000000, 43151179/2000000, 5336070, 524288/524287, 33192497/500000000000000000000000000⟩, 84, 5370060, 30992699/2000000, 77481749/5000000, 77449999/5000000⟩

def vTree71 : ResidualTree :=
  (.leaf vQuote71_000)

private theorem raw71 (pe : LegendreInputs.PrimeEstimates) : raw 35 71 (21977359/10000000) :=
  richPrice pe 35 71 _ (122/1) vTree71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part5 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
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
end S9Reprice.Row36
