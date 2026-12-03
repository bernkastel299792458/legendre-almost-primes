import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote144_000 : ResidualQuote :=
  ⟨⟨364661571, 714, 208034329/10000000, 49286201/2500000, 197144801/10000000, 4412711, 524288/524287, 82171349/15625000000000000000000000⟩, 84, 57647430, 178698561/10000000, 44674641/2500000, 38249999/2500000⟩

def vTree144 : ResidualTree :=
  (.leaf vQuote144_000)

private theorem raw144 (pe : LegendreInputs.PrimeEstimates) : raw 34 144 (2010083/1000000) :=
  richPrice pe 34 144 _ (118/1) vTree144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote145_000 : ResidualQuote :=
  ⟨⟨358032171, 710, 207950287/10000000, 24620167/1250000, 196961333/10000000, 4412711, 524288/524287, 1091104331/200000000000000000000000000⟩, 84, 59802019, 89532749/5000000, 179065501/10000000, 38249999/2500000⟩

def vTree145 : ResidualTree :=
  (.leaf vQuote145_000)

private theorem raw145 (pe : LegendreInputs.PrimeEstimates) : raw 34 145 (2510667/1250000) :=
  richPrice pe 34 145 _ (118/1) vTree145 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote146_000 : ResidualQuote :=
  ⟨⟨351523291, 705, 103932221/5000000, 196777867/10000000, 24597233/1250000, 4412711, 524288/524287, 2829711641/500000000000000000000000000⟩, 84, 62037136, 44858109/2500000, 179432439/10000000, 38249999/2500000⟩

def vTree146 : ResidualTree :=
  (.leaf vQuote146_000)

private theorem raw146 (pe : LegendreInputs.PrimeEstimates) : raw 34 146 (10035043/5000000) :=
  richPrice pe 34 146 _ (118/1) vTree146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote147_000 : ResidualQuote :=
  ⟨⟨345132739, 701, 259721/12500, 98297199/5000000, 39318879/2000000, 4412711, 524288/524287, 5870945789/1000000000000000000000000000⟩, 84, 64355791, 179799373/10000000, 11237461/625000, 38249999/2500000⟩

def vTree147 : ResidualTree :=
  (.leaf vQuote147_000)

private theorem raw147 (pe : LegendreInputs.PrimeEstimates) : raw 34 147 (5013769/2500000) :=
  richPrice pe 34 147 _ (118/1) vTree147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote148_000 : ResidualQuote :=
  ⟨⟨338858366, 697, 207687369/10000000, 196410929/10000000, 98205463/5000000, 4412711, 524288/524287, 6090374009/1000000000000000000000000000⟩, 84, 66761106, 180166311/10000000, 90083157/5000000, 38249999/2500000⟩

def vTree148 : ResidualTree :=
  (.leaf vQuote148_000)

private theorem raw148 (pe : LegendreInputs.PrimeEstimates) : raw 34 148 (5010041/2500000) :=
  richPrice pe 34 148 _ (118/1) vTree148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote149_000 : ResidualQuote :=
  ⟨⟨355041735, 708, 208141729/10000000, 196877461/10000000, 98438729/5000000, 4412711, 524288/524287, 3159001709/500000000000000000000000000⟩, 84, 69256321, 1410416/78125, 180533251/10000000, 38249999/2500000⟩

def vTree149 : ResidualTree :=
  (.leaf vQuote149_000)

private theorem raw149 (pe : LegendreInputs.PrimeEstimates) : raw 34 149 (20025217/10000000) :=
  richPrice pe 34 149 _ (118/1) vTree149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote150_000 : ResidualQuote :=
  ⟨⟨352877058, 706, 20815341/1000000, 12301019/625000, 196816301/10000000, 4412711, 524288/524287, 1598938757/250000000000000000000000000⟩, 84, 71844795, 90450093/5000000, 180900189/10000000, 38249999/2500000⟩

def vTree150 : ResidualTree :=
  (.leaf vQuote150_000)

private theorem raw150 (pe : LegendreInputs.PrimeEstimates) : raw 34 150 (20004547/10000000) :=
  richPrice pe 34 150 _ (118/1) vTree150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote151_000 : ResidualQuote :=
  ⟨⟨348587219, 703, 41614263/2000000, 24586749/1250000, 196693989/10000000, 4412711, 524288/524287, 327707027/50000000000000000000000000⟩, 84, 72728943, 90511249/5000000, 181022501/10000000, 38249999/2500000⟩

def vTree151 : ResidualTree :=
  (.leaf vQuote151_000)

private theorem raw151 (pe : LegendreInputs.PrimeEstimates) : raw 34 151 (20002663/10000000) :=
  richPrice pe 34 151 _ (118/1) vTree151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote152_000 : ResidualQuote :=
  ⟨⟨342250045, 699, 207957727/10000000, 196510523/10000000, 4912763/250000, 4412711, 524288/524287, 6799103351/1000000000000000000000000000⟩, 84, 74530014, 181267123/10000000, 90633563/5000000, 38249999/2500000⟩

def vTree152 : ResidualTree :=
  (.leaf vQuote152_000)

private theorem raw152 (pe : LegendreInputs.PrimeEstimates) : raw 34 152 (2499503/1250000) :=
  richPrice pe 34 152 _ (118/1) vTree152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote153_000 : ResidualQuote :=
  ⟨⟨336028077, 695, 207863069/10000000, 98163527/5000000, 196327051/10000000, 4412711, 524288/524287, 1763305429/250000000000000000000000000⟩, 84, 77315594, 181634061/10000000, 11352129/625000, 38249999/2500000⟩

def vTree153 : ResidualTree :=
  (.leaf vQuote153_000)

private theorem raw153 (pe : LegendreInputs.PrimeEstimates) : raw 34 153 (19981797/10000000) :=
  richPrice pe 34 153 _ (118/1) vTree153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote154_000 : ResidualQuote :=
  ⟨⟨329919223, 690, 207766647/10000000, 98071793/5000000, 196143583/10000000, 4412711, 524288/524287, 114325591/15625000000000000000000000⟩, 84, 80205286, 91000499/5000000, 182001001/10000000, 38249999/2500000⟩

def vTree154 : ResidualTree :=
  (.leaf vQuote154_000)

private theorem raw154 (pe : LegendreInputs.PrimeEstimates) : raw 34 154 (99839/50000) :=
  richPrice pe 34 154 _ (118/1) vTree154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote155_000 : ResidualQuote :=
  ⟨⟨323921425, 686, 103834233/5000000, 195960117/10000000, 97980057/5000000, 4412711, 524288/524287, 7590306657/1000000000000000000000000000⟩, 84, 83202981, 2849499/156250, 182367939/10000000, 38249999/2500000⟩

def vTree155 : ResidualTree :=
  (.leaf vQuote155_000)

private theorem raw155 (pe : LegendreInputs.PrimeEstimates) : raw 34 155 (4988509/2500000) :=
  richPrice pe 34 155 _ (118/1) vTree155 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part12 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
  ⟨144,window (raw144 pe) (by decide +kernel)⟩,
  ⟨145,window (raw145 pe) (by decide +kernel)⟩,
  ⟨146,window (raw146 pe) (by decide +kernel)⟩,
  ⟨147,window (raw147 pe) (by decide +kernel)⟩,
  ⟨148,window (raw148 pe) (by decide +kernel)⟩,
  ⟨149,window (raw149 pe) (by decide +kernel)⟩,
  ⟨150,window (raw150 pe) (by decide +kernel)⟩,
  ⟨151,window (raw151 pe) (by decide +kernel)⟩,
  ⟨152,window (raw152 pe) (by decide +kernel)⟩,
  ⟨153,window (raw153 pe) (by decide +kernel)⟩,
  ⟨154,window (raw154 pe) (by decide +kernel)⟩,
  ⟨155,window (raw155 pe) (by decide +kernel)⟩]
#print axioms part12
end S9Reprice.Row35
