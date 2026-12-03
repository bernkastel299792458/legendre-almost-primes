import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote0_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12403957/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 5839651/1000000000000000000000000000⟩, 84, 472384, 130655473/10000000, 32663869/2500000, 65099991/5000000⟩

def vTree0 : ResidualTree :=
  (.leaf vQuote0_000)

private theorem raw0 (pe : LegendreInputs.PrimeEstimates) : raw 35 0 (25874437/10000000) :=
  richPrice pe 35 0 _ (122/1) vTree0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote1_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 39751071/2000000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 1213143/200000000000000000000000000⟩, 84, 490671, 13103529/1000000, 131035293/10000000, 65099991/5000000⟩

def vTree1 : ResidualTree :=
  (.leaf vQuote1_000)

private theorem raw1 (pe : LegendreInputs.PrimeEstimates) : raw 35 1 (12909757/5000000) :=
  richPrice pe 35 1 _ (122/1) vTree1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote2_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 99522699/5000000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 1244253/200000000000000000000000000⟩, 84, 509665, 8213443/625000, 131415091/10000000, 65099991/5000000⟩

def vTree2 : ResidualTree :=
  (.leaf vQuote2_000)

private theorem raw2 (pe : LegendreInputs.PrimeEstimates) : raw 35 2 (25802191/10000000) :=
  richPrice pe 35 2 _ (122/1) vTree2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote3_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 24904709/1250000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 6300529/1000000000000000000000000000⟩, 84, 522735, 65834149/5000000, 131668301/10000000, 65099991/5000000⟩

def vTree3 : ResidualTree :=
  (.leaf vQuote3_000)

private theorem raw3 (pe : LegendreInputs.PrimeEstimates) : raw 35 3 (25790643/10000000) :=
  richPrice pe 35 3 _ (122/1) vTree3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote4_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 3272217/500000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree4 : ResidualTree :=
  (.leaf vQuote4_000)

private theorem raw4 (pe : LegendreInputs.PrimeEstimates) : raw 35 4 (1287369/500000) :=
  richPrice pe 35 4 _ (122/1) vTree4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote5_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 339889/50000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree5 : ResidualTree :=
  (.leaf vQuote5_000)

private theorem raw5 (pe : LegendreInputs.PrimeEstimates) : raw 35 5 (1608131/625000) :=
  richPrice pe 35 5 _ (122/1) vTree5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote6_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 3530467/500000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree6 : ResidualTree :=
  (.leaf vQuote6_000)

private theorem raw6 (pe : LegendreInputs.PrimeEstimates) : raw 35 6 (6428203/2500000) :=
  richPrice pe 35 6 _ (122/1) vTree6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote7_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 293371/40000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree7 : ResidualTree :=
  (.leaf vQuote7_000)

private theorem raw7 (pe : LegendreInputs.PrimeEstimates) : raw 35 7 (5131627/2000000) :=
  richPrice pe 35 7 _ (122/1) vTree7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote8_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 3809099/500000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree8 : ResidualTree :=
  (.leaf vQuote8_000)

private theorem raw8 (pe : LegendreInputs.PrimeEstimates) : raw 35 8 (25640889/10000000) :=
  richPrice pe 35 8 _ (122/1) vTree8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote9_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 989139/125000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree9 : ResidualTree :=
  (.leaf vQuote9_000)

private theorem raw9 (pe : LegendreInputs.PrimeEstimates) : raw 35 9 (6396583/2500000) :=
  richPrice pe 35 9 _ (122/1) vTree9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote10_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 2003483/250000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree10 : ResidualTree :=
  (.leaf vQuote10_000)

private theorem raw10 (pe : LegendreInputs.PrimeEstimates) : raw 35 10 (12784559/5000000) :=
  richPrice pe 35 10 _ (122/1) vTree10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote11_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12453757/625000, 215958511/10000000, 53989627/2500000, 451350, 524288/524287, 4109721/500000000000000000000000000⟩, 84, 524286, 5267917/400000, 16462241/1250000, 65099991/5000000⟩

def vTree11 : ResidualTree :=
  (.leaf vQuote11_000)

private theorem raw11 (pe : LegendreInputs.PrimeEstimates) : raw 35 11 (5112677/2000000) :=
  richPrice pe 35 11 _ (122/1) vTree11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part0 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
  ⟨0,window (raw0 pe) (by decide +kernel)⟩,
  ⟨1,window (raw1 pe) (by decide +kernel)⟩,
  ⟨2,window (raw2 pe) (by decide +kernel)⟩,
  ⟨3,window (raw3 pe) (by decide +kernel)⟩,
  ⟨4,window (raw4 pe) (by decide +kernel)⟩,
  ⟨5,window (raw5 pe) (by decide +kernel)⟩,
  ⟨6,window (raw6 pe) (by decide +kernel)⟩,
  ⟨7,window (raw7 pe) (by decide +kernel)⟩,
  ⟨8,window (raw8 pe) (by decide +kernel)⟩,
  ⟨9,window (raw9 pe) (by decide +kernel)⟩,
  ⟨10,window (raw10 pe) (by decide +kernel)⟩,
  ⟨11,window (raw11 pe) (by decide +kernel)⟩]
#print axioms part0
end S9Reprice.Row36
