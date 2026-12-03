import S9High.Raised37Budget
namespace S9Reprice.Row37
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote12_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 201467073/10000000, 215958511/10000000, 53989627/2500000, 660003, 524288/524287, 1184819/1000000000000000000000000000⟩, 84, 707278, 134691789/10000000, 8418237/625000, 26799999/2000000⟩

def vTree12 : ResidualTree :=
  (.leaf vQuote12_000)

private theorem raw12 (pe : LegendreInputs.PrimeEstimates) : raw 36 12 (25606493/10000000) :=
  richPrice pe 36 12 _ (125/1) vTree12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote13_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 201747807/10000000, 215958511/10000000, 53989627/2500000, 660003, 524288/524287, 1232271/1000000000000000000000000000⟩, 84, 735605, 33771121/2500000, 135084487/10000000, 26799999/2000000⟩

def vTree13 : ResidualTree :=
  (.leaf vQuote13_000)

private theorem raw13 (pe : LegendreInputs.PrimeEstimates) : raw 36 13 (25541157/10000000) :=
  richPrice pe 36 13 _ (125/1) vTree13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote14_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 202026549/10000000, 215958511/10000000, 53989627/2500000, 660003, 524288/524287, 160203/125000000000000000000000000⟩, 84, 765066, 33869293/2500000, 5419087/400000, 26799999/2000000⟩

def vTree14 : ResidualTree :=
  (.leaf vQuote14_000)

private theorem raw14 (pe : LegendreInputs.PrimeEstimates) : raw 36 14 (12736791/5000000) :=
  richPrice pe 36 14 _ (125/1) vTree14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote15_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 202303307/10000000, 215958511/10000000, 53989627/2500000, 660003, 524288/524287, 657809/500000000000000000000000000⟩, 84, 795706, 135869849/10000000, 33967463/2500000, 26799999/2000000⟩

def vTree15 : ResidualTree :=
  (.leaf vQuote15_000)

private theorem raw15 (pe : LegendreInputs.PrimeEstimates) : raw 36 15 (3175471/1250000) :=
  richPrice pe 36 15 _ (125/1) vTree15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote16_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 202486727/10000000, 215958511/10000000, 53989627/2500000, 798108, 524288/524287, 166619/125000000000000000000000000⟩, 84, 816812, 136131641/10000000, 34032911/2500000, 135899991/10000000⟩

def vTree16 : ResidualTree :=
  (.leaf vQuote16_000)

private theorem raw16 (pe : LegendreInputs.PrimeEstimates) : raw 36 16 (25355109/10000000) :=
  richPrice pe 36 16 _ (125/1) vTree16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote17_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 202578119/10000000, 215958511/10000000, 53989627/2500000, 798108, 524288/524287, 1386337/1000000000000000000000000000⟩, 84, 827575, 136262549/10000000, 17032819/1250000, 135899991/10000000⟩

def vTree17 : ResidualTree :=
  (.leaf vQuote17_000)

private theorem raw17 (pe : LegendreInputs.PrimeEstimates) : raw 36 17 (25334079/10000000) :=
  richPrice pe 36 17 _ (125/1) vTree17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote18_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 25356371/1250000, 215958511/10000000, 53989627/2500000, 798108, 524288/524287, 72093/50000000000000000000000000⟩, 84, 860719, 1067619/78125, 27331047/2000000, 135899991/10000000⟩

def vTree18 : ResidualTree :=
  (.leaf vQuote18_000)

private theorem raw18 (pe : LegendreInputs.PrimeEstimates) : raw 36 18 (12633133/5000000) :=
  richPrice pe 36 18 _ (125/1) vTree18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote19_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 203121883/10000000, 215958511/10000000, 53989627/2500000, 798108, 524288/524287, 749803/500000000000000000000000000⟩, 84, 895191, 68523961/5000000, 5481917/400000, 135899991/10000000⟩

def vTree19 : ResidualTree :=
  (.leaf vQuote19_000)

private theorem raw19 (pe : LegendreInputs.PrimeEstimates) : raw 36 19 (12601779/5000000) :=
  richPrice pe 36 19 _ (125/1) vTree19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote20_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 203390867/10000000, 215958511/10000000, 53989627/2500000, 798108, 524288/524287, 311933/200000000000000000000000000⟩, 84, 931043, 68720303/5000000, 137440609/10000000, 135899991/10000000⟩

def vTree20 : ResidualTree :=
  (.leaf vQuote20_000)

private theorem raw20 (pe : LegendreInputs.PrimeEstimates) : raw 36 20 (12567309/5000000) :=
  richPrice pe 36 20 _ (125/1) vTree20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote21_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 12728621/625000, 215958511/10000000, 53989627/2500000, 965112, 524288/524287, 162213/100000000000000000000000000⟩, 84, 968331, 137833291/10000000, 68916647/5000000, 137799993/10000000⟩

def vTree21 : ResidualTree :=
  (.leaf vQuote21_000)

private theorem raw21 (pe : LegendreInputs.PrimeEstimates) : raw 36 21 (1253357/500000) :=
  richPrice pe 36 21 _ (125/1) vTree21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote22_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 101961553/5000000, 215958511/10000000, 53989627/2500000, 965112, 524288/524287, 210887/125000000000000000000000000⟩, 84, 1007113, 69112991/5000000, 27645197/2000000, 137799993/10000000⟩

def vTree22 : ResidualTree :=
  (.leaf vQuote22_000)

private theorem raw22 (pe : LegendreInputs.PrimeEstimates) : raw 36 22 (25002297/10000000) :=
  richPrice pe 36 22 _ (125/1) vTree22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote23_000 : ResidualQuote :=
  ⟨⟨2393089222, 1337, 102093191/5000000, 215958511/10000000, 53989627/2500000, 965112, 524288/524287, 68373/40000000000000000000000000⟩, 84, 1047448, 138618671/10000000, 69309337/5000000, 137799993/10000000⟩

def vTree23 : ResidualTree :=
  (.leaf vQuote23_000)

private theorem raw23 (pe : LegendreInputs.PrimeEstimates) : raw 36 23 (24939499/10000000) :=
  richPrice pe 36 23 _ (125/1) vTree23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part1 (pe : LegendreInputs.PrimeEstimates) : List (Entry 36 prices pe) := [
  ⟨12,window (raw12 pe) (by decide +kernel)⟩,
  ⟨13,window (raw13 pe) (by decide +kernel)⟩,
  ⟨14,window (raw14 pe) (by decide +kernel)⟩,
  ⟨15,window (raw15 pe) (by decide +kernel)⟩,
  ⟨16,window (raw16 pe) (by decide +kernel)⟩,
  ⟨17,window (raw17 pe) (by decide +kernel)⟩,
  ⟨18,window (raw18 pe) (by decide +kernel)⟩,
  ⟨19,window (raw19 pe) (by decide +kernel)⟩,
  ⟨20,window (raw20 pe) (by decide +kernel)⟩,
  ⟨21,window (raw21 pe) (by decide +kernel)⟩,
  ⟨22,window (raw22 pe) (by decide +kernel)⟩,
  ⟨23,window (raw23 pe) (by decide +kernel)⟩]
#print axioms part1
end S9Reprice.Row37
