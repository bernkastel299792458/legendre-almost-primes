import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote96_000 : ResidualQuote :=
  ⟨⟨1841424473, 1225, 215801471/10000000, 106669027/5000000, 213338051/10000000, 11409991, 524288/524287, 79510779/500000000000000000000000000⟩, 84, 12863683, 32739837/2000000, 40924797/2500000, 81249999/5000000⟩

def vTree96 : ResidualTree :=
  (.leaf vQuote96_000)

private theorem raw96 (pe : LegendreInputs.PrimeEstimates) : raw 35 96 (2112127/1000000) :=
  richPrice pe 35 96 _ (122/1) vTree96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote97_000 : ResidualQuote :=
  ⟨⟨1806784628, 1217, 107911949/5000000, 53287037/2500000, 42629629/2000000, 11409991, 524288/524287, 165177561/1000000000000000000000000000⟩, 84, 13361659, 164078997/10000000, 164079/10000, 81249999/5000000⟩

def vTree97 : ResidualTree :=
  (.leaf vQuote97_000)

private theorem raw97 (pe : LegendreInputs.PrimeEstimates) : raw 35 97 (21087669/10000000) :=
  richPrice pe 35 97 _ (122/1) vTree97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote98_000 : ResidualQuote :=
  ⟨⟨1795383429, 1215, 4318581/200000, 106542423/5000000, 213084843/10000000, 13797527, 524288/524287, 20910259/125000000000000000000000000⟩, 84, 13878912, 16445881/1000000, 164458813/10000000, 82199999/5000000⟩

def vTree98 : ResidualTree :=
  (.leaf vQuote98_000)

private theorem raw98 (pe : LegendreInputs.PrimeEstimates) : raw 35 98 (21051901/10000000) :=
  richPrice pe 35 98 _ (122/1) vTree98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote99_000 : ResidualQuote :=
  ⟨⟨1772796409, 1210, 13493303/625000, 106479121/5000000, 212958239/10000000, 13797527, 524288/524287, 54903/320000000000000000000000⟩, 84, 14055742, 82292707/5000000, 164585417/10000000, 82199999/5000000⟩

def vTree99 : ResidualTree :=
  (.leaf vQuote99_000)

private theorem raw99 (pe : LegendreInputs.PrimeEstimates) : raw 35 99 (10521707/5000000) :=
  richPrice pe 35 99 _ (122/1) vTree99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote100_000 : ResidualQuote :=
  ⟨⟨1739447558, 1202, 53965491/2500000, 13298021/625000, 212768333/10000000, 13797527, 524288/524287, 44553431/250000000000000000000000000⟩, 84, 14416189, 82419311/5000000, 1318709/80000, 82199999/5000000⟩

def vTree100 : ResidualTree :=
  (.leaf vQuote100_000)

private theorem raw100 (pe : LegendreInputs.PrimeEstimates) : raw 35 100 (21024987/10000000) :=
  richPrice pe 35 100 _ (122/1) vTree100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote101_000 : ResidualQuote :=
  ⟨⟨1706726046, 1195, 215877621/10000000, 212578429/10000000, 106289213/5000000, 13797527, 524288/524287, 18511269/100000000000000000000000000⟩, 84, 14974265, 33043687/2000000, 82609219/5000000, 82199999/5000000⟩

def vTree101 : ResidualTree :=
  (.leaf vQuote101_000)

private theorem raw101 (pe : LegendreInputs.PrimeEstimates) : raw 35 101 (10497599/5000000) :=
  richPrice pe 35 101 _ (122/1) vTree101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote102_000 : ResidualQuote :=
  ⟨⟨1674620072, 1187, 1349319/62500, 212388523/10000000, 5309713/250000, 13797527, 524288/524287, 192278727/1000000000000000000000000000⟩, 84, 15553946, 20699781/1250000, 165598251/10000000, 82199999/5000000⟩

def vTree102 : ResidualTree :=
  (.leaf vQuote102_000)

private theorem raw102 (pe : LegendreInputs.PrimeEstimates) : raw 35 102 (20965741/10000000) :=
  richPrice pe 35 102 _ (122/1) vTree102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote103_000 : ResidualQuote :=
  ⟨⟨1643118059, 1180, 215902227/10000000, 212198617/10000000, 106099307/5000000, 13797527, 524288/524287, 7988887/40000000000000000000000000⟩, 84, 16156066, 8298903/500000, 165978063/10000000, 82199999/5000000⟩

def vTree103 : ResidualTree :=
  (.leaf vQuote103_000)

private theorem raw103 (pe : LegendreInputs.PrimeEstimates) : raw 35 103 (4187323/2000000) :=
  richPrice pe 35 103 _ (122/1) vTree103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote104_000 : ResidualQuote :=
  ⟨⟨1612208643, 1172, 215911193/10000000, 212008711/10000000, 53002177/2500000, 13797527, 524288/524287, 207453771/1000000000000000000000000000⟩, 84, 16781496, 166357873/10000000, 41589469/2500000, 82199999/5000000⟩

def vTree104 : ResidualTree :=
  (.leaf vQuote104_000)

private theorem raw104 (pe : LegendreInputs.PrimeEstimates) : raw 35 104 (10453909/5000000) :=
  richPrice pe 35 104 _ (122/1) vTree104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote105_000 : ResidualQuote :=
  ⟨⟨1581880679, 1165, 215917943/10000000, 52954701/2500000, 211818801/10000000, 13797527, 524288/524287, 215484671/1000000000000000000000000000⟩, 84, 17431137, 33347537/2000000, 20842211/1250000, 82199999/5000000⟩

def vTree105 : ResidualTree :=
  (.leaf vQuote105_000)

private theorem raw105 (pe : LegendreInputs.PrimeEstimates) : raw 35 105 (5219837/2500000) :=
  richPrice pe 35 105 _ (122/1) vTree105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote106_000 : ResidualQuote :=
  ⟨⟨1552123226, 1157, 21592249/1000000, 105814449/5000000, 42325779/2000000, 13797527, 524288/524287, 223826461/1000000000000000000000000000⟩, 84, 18105927, 83558749/5000000, 167117501/10000000, 82199999/5000000⟩

def vTree106 : ResidualTree :=
  (.leaf vQuote106_000)

private theorem raw106 (pe : LegendreInputs.PrimeEstimates) : raw 35 106 (10425601/5000000) :=
  richPrice pe 35 106 _ (122/1) vTree106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote107_000 : ResidualQuote :=
  ⟨⟨1522925555, 1150, 215924839/10000000, 13214937/625000, 211438989/10000000, 13797527, 524288/524287, 232491177/1000000000000000000000000000⟩, 84, 18806840, 16749731/1000000, 167497313/10000000, 82199999/5000000⟩

def vTree107 : ResidualTree :=
  (.leaf vQuote107_000)

private theorem raw107 (pe : LegendreInputs.PrimeEstimates) : raw 35 107 (1041169/500000) :=
  richPrice pe 35 107 _ (122/1) vTree107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part8 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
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
end S9Reprice.Row36
