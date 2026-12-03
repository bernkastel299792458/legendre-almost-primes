import S9High.Raised31Budget
namespace S9Reprice.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote48_000 : ResidualQuote :=
  ⟨⟨91975689, 451, 88906483/5000000, 3667407/200000, 183370347/10000000, 211081, 524288/524287, 22176898967/1000000000000000000000000000⟩, 73, 220244, 7689057/625000, 24604983/2000000, 122599971/10000000⟩

private def vQuote48_001 : ResidualQuote :=
  ⟨⟨147260549, 528, 182144161/10000000, 94038571/5000000, 188077139/10000000, 255250, 524288/524287, 4325577451/500000000000000000000000000⟩, 84, 299556, 25220113/2000000, 15762571/1250000, 62249993/5000000⟩

def vTree48 : ResidualTree :=
  (.split
    (.leaf vQuote48_000)
    (.leaf vQuote48_001))

private theorem raw48 (pe : LegendreInputs.PrimeEstimates) : raw 30 48 (11657271/5000000) :=
  richPrice pe 30 48 _ (105/1) vTree48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote49_000 : ResidualQuote :=
  ⟨⟨90011817, 448, 3559283/200000, 183154517/10000000, 91577257/5000000, 211081, 524288/524287, 11577582047/500000000000000000000000000⟩, 73, 229960, 24691321/2000000, 3858019/312500, 122599971/10000000⟩

private def vQuote49_001 : ResidualQuote :=
  ⟨⟨153711973, 535, 4565947/250000, 188505913/10000000, 18850591/1000000, 308661, 524288/524287, 9042526903/1000000000000000000000000000⟩, 84, 313108, 126543033/10000000, 31635759/2500000, 126399987/10000000⟩

def vTree49 : ResidualTree :=
  (.split
    (.leaf vQuote49_000)
    (.leaf vQuote49_001))

private theorem raw49 (pe : LegendreInputs.PrimeEstimates) : raw 30 49 (5810243/2500000) :=
  richPrice pe 30 49 _ (105/1) vTree49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote50_000 : ResidualQuote :=
  ⟨⟨94005908, 454, 17845319/1000000, 183588683/10000000, 4589717/250000, 211081, 524288/524287, 12088291177/500000000000000000000000000⟩, 73, 240104, 123888273/10000000, 30972069/2500000, 122599971/10000000⟩

private def vQuote50_001 : ResidualQuote :=
  ⟨⟨150348755, 531, 22848779/1250000, 188284683/10000000, 4707117/250000, 308661, 524288/524287, 9451604291/1000000000000000000000000000⟩, 84, 327273, 63492749/5000000, 126985501/10000000, 126399987/10000000⟩

def vTree50 : ResidualTree :=
  (.split
    (.leaf vQuote50_000)
    (.leaf vQuote50_001))

private theorem raw50 (pe : LegendreInputs.PrimeEstimates) : raw 30 50 (2896053/1250000) :=
  richPrice pe 30 50 _ (105/1) vTree50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote51_000 : ResidualQuote :=
  ⟨⟨91998686, 451, 178598937/10000000, 3667457/200000, 183372847/10000000, 211081, 524288/524287, 25243057313/1000000000000000000000000000⟩, 73, 250695, 62159961/5000000, 4972797/400000, 122599971/10000000⟩

private def vQuote51_001 : ResidualQuote :=
  ⟨⟨147059124, 527, 182938293/10000000, 94031727/5000000, 188063451/10000000, 308661, 524288/524287, 1975837609/200000000000000000000000000⟩, 84, 342079, 995531/78125, 127427971/10000000, 126399987/10000000⟩

def vTree51 : ResidualTree :=
  (.split
    (.leaf vQuote51_000)
    (.leaf vQuote51_001))

private theorem raw51 (pe : LegendreInputs.PrimeEstimates) : raw 30 51 (721983/312500) :=
  richPrice pe 30 51 _ (105/1) vTree51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote52_000 : ResidualQuote :=
  ⟨⟨96080940, 458, 35817291/2000000, 183807017/10000000, 91903507/5000000, 255250, 524288/524287, 6589144127/250000000000000000000000000⟩, 73, 261754, 124751603/10000000, 62375803/5000000, 62249993/5000000⟩

def vTree52 : ResidualTree :=
  (.leaf vQuote52_000)

private theorem raw52 (pe : LegendreInputs.PrimeEstimates) : raw 30 52 (23034169/10000000) :=
  richPrice pe 30 52 _ (105/1) vTree52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote53_000 : ResidualQuote :=
  ⟨⟨94029412, 454, 35845377/2000000, 183591183/10000000, 9179559/500000, 255250, 524288/524287, 27519215149/1000000000000000000000000000⟩, 73, 273301, 125183289/10000000, 31295823/2500000, 62249993/5000000⟩

def vTree53 : ResidualTree :=
  (.leaf vQuote53_000)

private theorem raw53 (pe : LegendreInputs.PrimeEstimates) : raw 30 53 (22970321/10000000) :=
  richPrice pe 30 53 _ (105/1) vTree53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote54_000 : ResidualQuote :=
  ⟨⟨92021688, 451, 89681591/5000000, 3667507/200000, 183375347/10000000, 255250, 524288/524287, 7183284997/250000000000000000000000000⟩, 73, 285357, 62807481/5000000, 25122993/2000000, 62249993/5000000⟩

private def vQuote54_001 : ResidualQuote :=
  ⟨⟨146857975, 527, 183709819/10000000, 188049767/10000000, 47012441/2500000, 373248, 524288/524287, 2256308147/200000000000000000000000000⟩, 84, 390637, 128755339/10000000, 64377671/5000000, 64149991/5000000⟩

def vTree54 : ResidualTree :=
  (.split
    (.leaf vQuote54_000)
    (.leaf vQuote54_001))

private theorem raw54 (pe : LegendreInputs.PrimeEstimates) : raw 30 54 (4579177/2000000) :=
  richPrice pe 30 54 _ (105/1) vTree54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote55_000 : ResidualQuote :=
  ⟨⟨97147712, 459, 44976597/2500000, 183917433/10000000, 18391743/1000000, 255250, 524288/524287, 29360037863/1000000000000000000000000000⟩, 73, 297944, 126046607/10000000, 12604661/1000000, 62249993/5000000⟩

private def vQuote55_001 : ResidualQuote :=
  ⟨⟨154996805, 537, 36851529/2000000, 5893411/312500, 188589149/10000000, 373248, 524288/524287, 11533902517/1000000000000000000000000000⟩, 84, 408309, 64598897/5000000, 129197797/10000000, 64149991/5000000⟩

def vTree55 : ResidualTree :=
  (.split
    (.leaf vQuote55_000)
    (.leaf vQuote55_001))

private theorem raw55 (pe : LegendreInputs.PrimeEstimates) : raw 30 55 (22833031/10000000) :=
  richPrice pe 30 55 _ (105/1) vTree55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote56_000 : ResidualQuote :=
  ⟨⟨96104963, 458, 179972683/10000000, 183809517/10000000, 91904757/5000000, 255250, 524288/524287, 30000613357/1000000000000000000000000000⟩, 73, 304445, 15782807/1250000, 126262459/10000000, 62249993/5000000⟩

private def vQuote56_001 : ResidualQuote :=
  ⟨⟨153291762, 535, 23040607/1250000, 94239269/5000000, 37695707/2000000, 373248, 524288/524287, 2947977373/250000000000000000000000000⟩, 84, 417443, 129419031/10000000, 64709517/5000000, 64149991/5000000⟩

def vTree56 : ResidualTree :=
  (.split
    (.leaf vQuote56_000)
    (.leaf vQuote56_001))

private theorem raw56 (pe : LegendreInputs.PrimeEstimates) : raw 30 56 (1424759/625000) :=
  richPrice pe 30 56 _ (105/1) vTree56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote57_000 : ResidualQuote :=
  ⟨⟨94052922, 454, 179979107/10000000, 183593683/10000000, 2294921/125000, 308661, 524288/524287, 31323997383/1000000000000000000000000000⟩, 73, 311087, 126478277/10000000, 3161957/250000, 126399987/10000000⟩

def vTree57 : ResidualTree :=
  (.leaf vQuote57_000)

private theorem raw57 (pe : LegendreInputs.PrimeEstimates) : raw 30 57 (22766299/10000000) :=
  richPrice pe 30 57 _ (105/1) vTree57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote58_000 : ResidualQuote :=
  ⟨⟨92044697, 451, 180106121/10000000, 3667557/200000, 183377847/10000000, 308661, 524288/524287, 4088219799/125000000000000000000000000⟩, 73, 324810, 25381991/2000000, 63454979/5000000, 126399987/10000000⟩

def vTree58 : ResidualTree :=
  (.leaf vQuote58_000)

private theorem raw58 (pe : LegendreInputs.PrimeEstimates) : raw 30 58 (22705601/10000000) :=
  richPrice pe 30 58 _ (105/1) vTree58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote59_000 : ResidualQuote :=
  ⟨⟨96128992, 458, 22573557/1250000, 183812017/10000000, 91906007/5000000, 308661, 524288/524287, 34148471503/1000000000000000000000000000⟩, 73, 339138, 63670811/5000000, 1018733/80000, 126399987/10000000⟩

def vTree59 : ResidualTree :=
  (.leaf vQuote59_000)

private theorem raw59 (pe : LegendreInputs.PrimeEstimates) : raw 30 59 (11319641/5000000) :=
  richPrice pe 30 59 _ (105/1) vTree59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part4 (pe : LegendreInputs.PrimeEstimates) : List (Entry 30 prices pe) := [
  ⟨48,window (raw48 pe) (by decide +kernel)⟩,
  ⟨49,window (raw49 pe) (by decide +kernel)⟩,
  ⟨50,window (raw50 pe) (by decide +kernel)⟩,
  ⟨51,window (raw51 pe) (by decide +kernel)⟩,
  ⟨52,window (raw52 pe) (by decide +kernel)⟩,
  ⟨53,window (raw53 pe) (by decide +kernel)⟩,
  ⟨54,window (raw54 pe) (by decide +kernel)⟩,
  ⟨55,window (raw55 pe) (by decide +kernel)⟩,
  ⟨56,window (raw56 pe) (by decide +kernel)⟩,
  ⟨57,window (raw57 pe) (by decide +kernel)⟩,
  ⟨58,window (raw58 pe) (by decide +kernel)⟩,
  ⟨59,window (raw59 pe) (by decide +kernel)⟩]
#print axioms part4
end S9Reprice.Row31
