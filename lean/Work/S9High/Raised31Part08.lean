import S9High.Raised31Budget
namespace S9Reprice.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote96_000 : ResidualQuote :=
  ⟨⟨58573026, 388, 184429591/10000000, 3577157/200000, 178857847/10000000, 1167061, 524288/524287, 77354904333/500000000000000000000000000⟩, 73, 1536471, 71224993/5000000, 142449989/10000000, 13969999/1000000⟩

def vTree96 : ResidualTree :=
  (.leaf vQuote96_000)

private theorem raw96 (pe : LegendreInputs.PrimeEstimates) : raw 30 96 (20896203/10000000) :=
  richPrice pe 30 96 _ (105/1) vTree96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote97_000 : ResidualQuote :=
  ⟨⟨57322370, 385, 23054379/1250000, 178642017/10000000, 89321007/5000000, 1167061, 524288/524287, 4038358803/25000000000000000000000000⟩, 73, 1604248, 28576331/2000000, 71440829/5000000, 13969999/1000000⟩

def vTree97 : ResidualTree :=
  (.leaf vQuote97_000)

private theorem raw97 (pe : LegendreInputs.PrimeEstimates) : raw 30 97 (5215037/2500000) :=
  richPrice pe 30 97 _ (105/1) vTree97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote98_000 : ResidualQuote :=
  ⟨⟨56098419, 382, 184437151/10000000, 178426183/10000000, 8921309/500000, 1167061, 524288/524287, 84329969573/500000000000000000000000000⟩, 73, 1675015, 5732533/400000, 8957083/625000, 13969999/1000000⟩

def vTree98 : ResidualTree :=
  (.leaf vQuote98_000)

private theorem raw98 (pe : LegendreInputs.PrimeEstimates) : raw 30 98 (20824093/10000000) :=
  richPrice pe 30 98 _ (105/1) vTree98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote99_000 : ResidualQuote :=
  ⟨⟨58587671, 388, 1444459/78125, 3577207/200000, 178860347/10000000, 1167061, 524288/524287, 176099849347/1000000000000000000000000000⟩, 73, 1748903, 143744991/10000000, 71872497/5000000, 13969999/1000000⟩

def vTree99 : ResidualTree :=
  (.leaf vQuote99_000)

private theorem raw99 (pe : LegendreInputs.PrimeEstimates) : raw 30 99 (10394293/5000000) :=
  richPrice pe 30 99 _ (105/1) vTree99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote100_000 : ResidualQuote :=
  ⟨⟨57336703, 385, 3697779/200000, 178644517/10000000, 89322257/5000000, 1167061, 524288/524287, 36773589623/200000000000000000000000000⟩, 73, 1826050, 9011041/625000, 144176659/10000000, 13969999/1000000⟩

def vTree100 : ResidualTree :=
  (.leaf vQuote100_000)

private theorem raw100 (pe : LegendreInputs.PrimeEstimates) : raw 30 100 (20753617/10000000) :=
  richPrice pe 30 100 _ (105/1) vTree100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote101_000 : ResidualQuote :=
  ⟨⟨56112445, 382, 184883871/10000000, 178428683/10000000, 4460717/250000, 1167061, 524288/524287, 191978712471/1000000000000000000000000000⟩, 73, 1906601, 5784333/400000, 18076041/1250000, 13969999/1000000⟩

def vTree101 : ResidualTree :=
  (.leaf vQuote101_000)

private theorem raw101 (pe : LegendreInputs.PrimeEstimates) : raw 30 101 (1294949/625000) :=
  richPrice pe 30 101 _ (105/1) vTree101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote102_000 : ResidualQuote :=
  ⟨⟨54914328, 380, 18487553/1000000, 3564257/200000, 178212847/10000000, 1167061, 524288/524287, 100223629023/500000000000000000000000000⟩, 73, 1990705, 145039993/10000000, 36259999/2500000, 13969999/1000000⟩

def vTree102 : ResidualTree :=
  (.leaf vQuote102_000)

private theorem raw102 (pe : LegendreInputs.PrimeEstimates) : raw 30 102 (20685289/10000000) :=
  richPrice pe 30 102 _ (105/1) vTree102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote103_000 : ResidualQuote :=
  ⟨⟨54324897, 378, 18494101/1000000, 178104933/10000000, 17810493/1000000, 1167061, 524288/524287, 204820603951/1000000000000000000000000000⟩, 73, 2078519, 7273583/500000, 145471663/10000000, 13969999/1000000⟩

def vTree103 : ResidualTree :=
  (.leaf vQuote103_000)

private theorem raw103 (pe : LegendreInputs.PrimeEstimates) : raw 30 103 (5161937/2500000) :=
  richPrice pe 30 103 _ (105/1) vTree103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote104_000 : ResidualQuote :=
  ⟨⟨53741792, 377, 92467113/5000000, 177997017/10000000, 88998507/5000000, 1167061, 524288/524287, 13080585453/62500000000000000000000000⟩, 73, 2123868, 72843747/5000000, 145687497/10000000, 13969999/1000000⟩

def vTree104 : ResidualTree :=
  (.leaf vQuote104_000)

private theorem raw104 (pe : LegendreInputs.PrimeEstimates) : raw 30 104 (2578903/1250000) :=
  richPrice pe 30 104 _ (105/1) vTree104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote105_000 : ResidualQuote :=
  ⟨⟨52594293, 374, 92424563/5000000, 177781183/10000000, 8889059/500000, 1167061, 524288/524287, 218521518677/1000000000000000000000000000⟩, 73, 2170206, 5836133/400000, 4559479/312500, 13969999/1000000⟩

def vTree105 : ResidualTree :=
  (.leaf vQuote105_000)

private theorem raw105 (pe : LegendreInputs.PrimeEstimates) : raw 30 105 (5154773/2500000) :=
  richPrice pe 30 105 _ (105/1) vTree105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote106_000 : ResidualQuote :=
  ⟨⟨51471296, 371, 23103887/1250000, 3551307/200000, 177565347/10000000, 965112, 524288/524287, 114080458919/500000000000000000000000000⟩, 73, 2265938, 9145937/625000, 29266999/2000000, 137799993/10000000⟩

def vTree106 : ResidualTree :=
  (.leaf vQuote106_000)

private theorem raw106 (pe : LegendreInputs.PrimeEstimates) : raw 30 106 (20586787/10000000) :=
  richPrice pe 30 106 _ (105/1) vTree106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote107_000 : ResidualQuote :=
  ⟨⟨50372277, 369, 184809867/10000000, 177349517/10000000, 88674757/5000000, 965112, 524288/524287, 119112764601/500000000000000000000000000⟩, 73, 2365893, 146766659/10000000, 73383331/5000000, 137799993/10000000⟩

def vTree107 : ResidualTree :=
  (.leaf vQuote107_000)

private theorem raw107 (pe : LegendreInputs.PrimeEstimates) : raw 30 107 (20554999/10000000) :=
  richPrice pe 30 107 _ (105/1) vTree107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part8 (pe : LegendreInputs.PrimeEstimates) : List (Entry 30 prices pe) := [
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
end S9Reprice.Row31
