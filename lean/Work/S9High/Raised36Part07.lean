import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote84_000 : ResidualQuote :=
  ⟨⟨2126412563, 1285, 42998423/2000000, 214777023/10000000, 10738851/500000, 7802853, 524288/524287, 104715383/1000000000000000000000000000⟩, 84, 8470709, 79760623/5000000, 159521249/10000000, 79349999/5000000⟩

def vTree84 : ResidualTree :=
  (.leaf vQuote84_000)

private theorem raw84 (pe : LegendreInputs.PrimeEstimates) : raw 35 84 (1343869/625000) :=
  richPrice pe 35 84 _ (122/1) vTree84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote85_000 : ResidualQuote :=
  ⟨⟨2086411683, 1277, 13439873/625000, 214587117/10000000, 107293557/5000000, 7802853, 524288/524287, 108769099/1000000000000000000000000000⟩, 84, 8798626, 7995053/500000, 159901063/10000000, 79349999/5000000⟩

def vTree85 : ResidualTree :=
  (.leaf vQuote85_000)

private theorem raw85 (pe : LegendreInputs.PrimeEstimates) : raw 35 85 (335403/156250) :=
  richPrice pe 35 85 _ (122/1) vTree85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote86_000 : ResidualQuote :=
  ⟨⟨2047163276, 1269, 107540729/5000000, 214397211/10000000, 26799651/1250000, 7802853, 524288/524287, 56489871/500000000000000000000000000⟩, 84, 9139236, 20035109/1250000, 1282247/80000, 79349999/5000000⟩

def vTree86 : ResidualTree :=
  (.leaf vQuote86_000)

private theorem raw86 (pe : LegendreInputs.PrimeEstimates) : raw 35 86 (5357827/2500000) :=
  richPrice pe 35 86 _ (122/1) vTree86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote87_000 : ResidualQuote :=
  ⟨⟨2008653189, 1261, 53780649/2500000, 26775913/1250000, 214207301/10000000, 9435596, 524288/524287, 58676693/500000000000000000000000000⟩, 84, 9493032, 32132137/2000000, 10041293/625000, 80299999/5000000⟩

def vTree87 : ResidualTree :=
  (.leaf vQuote87_000)

private theorem raw87 (pe : LegendreInputs.PrimeEstimates) : raw 35 87 (1336917/625000) :=
  richPrice pe 35 87 _ (122/1) vTree87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote88_000 : ResidualQuote :=
  ⟨⟨1970867532, 1253, 21516139/1000000, 107008699/5000000, 42803479/2000000, 9435596, 524288/524287, 60948171/500000000000000000000000000⟩, 84, 9860524, 161040497/10000000, 322081/20000, 80299999/5000000⟩

def vTree88 : ResidualTree :=
  (.leaf vQuote88_000)

private theorem raw88 (pe : LegendreInputs.PrimeEstimates) : raw 35 88 (10677833/5000000) :=
  richPrice pe 35 88 _ (122/1) vTree88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote89_000 : ResidualQuote :=
  ⟨⟨1933792677, 1245, 4303957/200000, 53456873/2500000, 213827489/10000000, 9435596, 524288/524287, 126615163/1000000000000000000000000000⟩, 84, 10242242, 161420309/10000000, 20177539/1250000, 80299999/5000000⟩

def vTree89 : ResidualTree :=
  (.leaf vQuote89_000)

private theorem raw89 (pe : LegendreInputs.PrimeEstimates) : raw 35 89 (10661201/5000000) :=
  richPrice pe 35 89 _ (122/1) vTree89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote90_000 : ResidualQuote :=
  ⟨⟨1909464384, 1240, 53818317/2500000, 26712611/1250000, 42740177/2000000, 9435596, 524288/524287, 129862099/1000000000000000000000000000⟩, 84, 10638737, 80900061/5000000, 1294401/80000, 80299999/5000000⟩

def vTree90 : ResidualTree :=
  (.leaf vQuote90_000)

private theorem raw90 (pe : LegendreInputs.PrimeEstimates) : raw 35 90 (10643507/5000000) :=
  richPrice pe 35 90 _ (122/1) vTree90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote91_000 : ResidualQuote :=
  ⟨⟨1897415254, 1238, 215336271/10000000, 106818793/5000000, 213637583/10000000, 9435596, 524288/524287, 131516659/1000000000000000000000000000⟩, 84, 10911558, 16205333/1000000, 162053333/10000000, 80299999/5000000⟩

def vTree91 : ResidualTree :=
  (.leaf vQuote91_000)

private theorem raw91 (pe : LegendreInputs.PrimeEstimates) : raw 35 91 (5315971/2500000) :=
  richPrice pe 35 91 _ (122/1) vTree91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote92_000 : ResidualQuote :=
  ⟨⟨1861722142, 1230, 107631903/5000000, 213447679/10000000, 53361919/2500000, 9435596, 524288/524287, 1366079/10000000000000000000000000⟩, 84, 11050582, 32435987/2000000, 81089969/5000000, 80299999/5000000⟩

def vTree92 : ResidualTree :=
  (.leaf vQuote92_000)

private theorem raw92 (pe : LegendreInputs.PrimeEstimates) : raw 35 92 (10626391/5000000) :=
  richPrice pe 35 92 _ (122/1) vTree92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote93_000 : ResidualQuote :=
  ⟨⟨1826700469, 1222, 215293319/10000000, 213257773/10000000, 21325777/1000000, 11409991, 524288/524287, 141896231/1000000000000000000000000000⟩, 84, 11478369, 162559747/10000000, 650239/40000, 81249999/5000000⟩

def vTree93 : ResidualTree :=
  (.leaf vQuote93_000)

private theorem raw93 (pe : LegendreInputs.PrimeEstimates) : raw 35 93 (10608809/5000000) :=
  richPrice pe 35 93 _ (122/1) vTree93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote94_000 : ResidualQuote :=
  ⟨⟨1912709249, 1241, 53937447/2500000, 213717867/10000000, 26714733/1250000, 11409991, 524288/524287, 36847321/250000000000000000000000000⟩, 84, 11922717, 4073489/250000, 162939563/10000000, 81249999/5000000⟩

def vTree94 : ResidualTree :=
  (.leaf vQuote94_000)

private theorem raw94 (pe : LegendreInputs.PrimeEstimates) : raw 35 94 (4236987/2000000) :=
  richPrice pe 35 94 _ (122/1) vTree94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote95_000 : ResidualQuote :=
  ⟨⟨1876728436, 1233, 215776771/10000000, 213527961/10000000, 106763979/5000000, 11409991, 524288/524287, 76547491/500000000000000000000000000⟩, 84, 12384266, 40829843/2500000, 261311/16000, 81249999/5000000⟩

def vTree95 : ResidualTree :=
  (.leaf vQuote95_000)

private theorem raw95 (pe : LegendreInputs.PrimeEstimates) : raw 35 95 (21153273/10000000) :=
  richPrice pe 35 95 _ (122/1) vTree95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part7 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
  ⟨84,window (raw84 pe) (by decide +kernel)⟩,
  ⟨85,window (raw85 pe) (by decide +kernel)⟩,
  ⟨86,window (raw86 pe) (by decide +kernel)⟩,
  ⟨87,window (raw87 pe) (by decide +kernel)⟩,
  ⟨88,window (raw88 pe) (by decide +kernel)⟩,
  ⟨89,window (raw89 pe) (by decide +kernel)⟩,
  ⟨90,window (raw90 pe) (by decide +kernel)⟩,
  ⟨91,window (raw91 pe) (by decide +kernel)⟩,
  ⟨92,window (raw92 pe) (by decide +kernel)⟩,
  ⟨93,window (raw93 pe) (by decide +kernel)⟩,
  ⟨94,window (raw94 pe) (by decide +kernel)⟩,
  ⟨95,window (raw95 pe) (by decide +kernel)⟩]
#print axioms part7
end S9Reprice.Row36
