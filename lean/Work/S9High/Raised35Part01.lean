import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote12_000 : ResidualQuote :=
  ⟨⟨958715839, 986, 24635063/1250000, 103405527/5000000, 206811051/10000000, 660003, 524288/524287, 32178309/500000000000000000000000000⟩, 84, 705459, 67333019/5000000, 134666041/10000000, 26799999/2000000⟩

def vTree12 : ResidualTree :=
  (.leaf vQuote12_000)

private theorem raw12 (pe : LegendreInputs.PrimeEstimates) : raw 34 12 (12153259/5000000) :=
  richPrice pe 34 12 _ (118/1) vTree12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote13_000 : ResidualQuote :=
  ⟨⟨941286772, 980, 49306461/2500000, 103313793/5000000, 206627583/10000000, 660003, 524288/524287, 13352393/200000000000000000000000000⟩, 84, 731826, 135032979/10000000, 67516491/5000000, 26799999/2000000⟩

def vTree13 : ResidualTree :=
  (.leaf vQuote13_000)

private theorem raw13 (pe : LegendreInputs.PrimeEstimates) : raw 34 13 (6062169/2500000) :=
  richPrice pe 34 13 _ (118/1) vTree13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote14_000 : ResidualQuote :=
  ⟨⟨986241221, 995, 197695753/10000000, 207094117/10000000, 103547057/5000000, 660003, 524288/524287, 17314303/250000000000000000000000000⟩, 84, 759178, 67699957/5000000, 135399917/10000000, 26799999/2000000⟩

def vTree14 : ResidualTree :=
  (.leaf vQuote14_000)

private theorem raw14 (pe : LegendreInputs.PrimeEstimates) : raw 34 14 (756049/312500) :=
  richPrice pe 34 14 _ (118/1) vTree14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote15_000 : ResidualQuote :=
  ⟨⟨1033342627, 1010, 12385349/625000, 25945081/1250000, 41512129/2000000, 660003, 524288/524287, 71845719/1000000000000000000000000000⟩, 84, 787553, 67883429/5000000, 135766861/10000000, 26799999/2000000⟩

def vTree15 : ResidualTree :=
  (.leaf vQuote15_000)

private theorem raw15 (pe : LegendreInputs.PrimeEstimates) : raw 34 15 (24133807/10000000) :=
  richPrice pe 34 15 _ (118/1) vTree15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote16_000 : ResidualQuote :=
  ⟨⟨1082693526, 1026, 19863533/1000000, 208027179/10000000, 26003397/1250000, 798108, 524288/524287, 74530973/1000000000000000000000000000⟩, 84, 816988, 27226759/2000000, 68066899/5000000, 135899991/10000000⟩

def vTree16 : ResidualTree :=
  (.leaf vQuote16_000)

private theorem raw16 (pe : LegendreInputs.PrimeEstimates) : raw 34 16 (24073489/10000000) :=
  richPrice pe 34 16 _ (118/1) vTree16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote17_000 : ResidualQuote :=
  ⟨⟨1063010596, 1020, 99388197/5000000, 207843711/10000000, 51960927/2500000, 798108, 524288/524287, 19329147/250000000000000000000000000⟩, 84, 847523, 136500731/10000000, 68250367/5000000, 135899991/10000000⟩

def vTree17 : ResidualTree :=
  (.leaf vQuote17_000)

private theorem raw17 (pe : LegendreInputs.PrimeEstimates) : raw 34 17 (24014299/10000000) :=
  richPrice pe 34 17 _ (118/1) vTree17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote18_000 : ResidualQuote :=
  ⟨⟨1127484948, 1040, 19930763/1000000, 104216277/5000000, 208432551/10000000, 798108, 524288/524287, 39134037/500000000000000000000000000⟩, 84, 879199, 8554229/625000, 136867667/10000000, 135899991/10000000⟩

def vTree18 : ResidualTree :=
  (.leaf vQuote18_000)

private theorem raw18 (pe : LegendreInputs.PrimeEstimates) : raw 34 18 (5989649/2500000) :=
  richPrice pe 34 18 _ (118/1) vTree18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote19_000 : ResidualQuote :=
  ⟨⟨1113778392, 1036, 19932293/1000000, 104155121/5000000, 208310239/10000000, 798108, 524288/524287, 80206317/1000000000000000000000000000⟩, 84, 890019, 136989979/10000000, 68494991/5000000, 135899991/10000000⟩

def vTree19 : ResidualTree :=
  (.leaf vQuote19_000)

private theorem raw19 (pe : LegendreInputs.PrimeEstimates) : raw 34 19 (23940787/10000000) :=
  richPrice pe 34 19 _ (118/1) vTree19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote20_000 : ResidualQuote :=
  ⟨⟨1093530351, 1030, 39876679/2000000, 208126773/10000000, 20812677/1000000, 798108, 524288/524287, 1664081/20000000000000000000000000⟩, 84, 912060, 137234609/10000000, 34308653/2500000, 135899991/10000000⟩

def vTree20 : ResidualTree :=
  (.leaf vQuote20_000)

private theorem raw20 (pe : LegendreInputs.PrimeEstimates) : raw 34 20 (11952671/5000000) :=
  richPrice pe 34 20 _ (118/1) vTree20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote21_000 : ResidualQuote :=
  ⟨⟨1145755726, 1046, 19985203/1000000, 26074163/1250000, 208593301/10000000, 798108, 524288/524287, 3452553/40000000000000000000000000⟩, 84, 946148, 137601541/10000000, 17200193/1250000, 135899991/10000000⟩

def vTree21 : ResidualTree :=
  (.leaf vQuote21_000)

private theorem raw21 (pe : LegendreInputs.PrimeEstimates) : raw 34 21 (23847421/10000000) :=
  richPrice pe 34 21 _ (118/1) vTree21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote22_000 : ResidualQuote :=
  ⟨⟨1200475306, 1062, 100160299/5000000, 52264959/2500000, 209059833/10000000, 965112, 524288/524287, 22384957/250000000000000000000000000⟩, 84, 981511, 137968483/10000000, 68984243/5000000, 137799993/10000000⟩

def vTree22 : ResidualTree :=
  (.leaf vQuote22_000)

private theorem raw22 (pe : LegendreInputs.PrimeEstimates) : raw 34 22 (23789873/10000000) :=
  richPrice pe 34 22 _ (118/1) vTree22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote23_000 : ResidualQuote :=
  ⟨⟨1178651151, 1056, 12528421/625000, 208876367/10000000, 52219091/2500000, 965112, 524288/524287, 92886403/1000000000000000000000000000⟩, 84, 1018195, 138335419/10000000, 69167711/5000000, 137799993/10000000⟩

def vTree23 : ResidualTree :=
  (.leaf vQuote23_000)

private theorem raw23 (pe : LegendreInputs.PrimeEstimates) : raw 34 23 (23731631/10000000) :=
  richPrice pe 34 23 _ (118/1) vTree23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part1 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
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
end S9Reprice.Row35
