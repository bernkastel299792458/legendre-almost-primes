import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote96_000 : ResidualQuote :=
  ⟨⟨704779752, 889, 104471839/5000000, 203733961/10000000, 101866979/5000000, 7802853, 524288/524287, 542783941/500000000000000000000000000⟩, 84, 11899713, 162920247/10000000, 651681/40000, 79349999/5000000⟩

def vTree96 : ResidualTree :=
  (.leaf vQuote96_000)

private theorem raw96 (pe : LegendreInputs.PrimeEstimates) : raw 34 96 (10501599/5000000) :=
  richPrice pe 34 96 _ (118/1) vTree96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote97_000 : ResidualQuote :=
  ⟨⟨691967141, 884, 208939199/10000000, 50887623/2500000, 203550489/10000000, 7802853, 524288/524287, 1126141281/1000000000000000000000000000⟩, 84, 12344469, 32657437/2000000, 40821797/2500000, 79349999/5000000⟩

def vTree97 : ResidualTree :=
  (.leaf vQuote97_000)

private theorem raw97 (pe : LegendreInputs.PrimeEstimates) : raw 34 97 (10488269/5000000) :=
  richPrice pe 34 97 _ (118/1) vTree97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote98_000 : ResidualQuote :=
  ⟨⟨683555068, 880, 13061001/625000, 203428179/10000000, 12714261/625000, 7802853, 524288/524287, 577014613/500000000000000000000000000⟩, 84, 12805847, 163654123/10000000, 81827063/5000000, 79349999/5000000⟩

def vTree98 : ResidualTree :=
  (.leaf vQuote98_000)

private theorem raw98 (pe : LegendreInputs.PrimeEstimates) : raw 34 98 (20948207/10000000) :=
  richPrice pe 34 98 _ (118/1) vTree98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote99_000 : ResidualQuote :=
  ⟨⟨679387458, 879, 2090141/100000, 203367023/10000000, 10168351/500000, 7802853, 524288/524287, 1168231123/1000000000000000000000000000⟩, 84, 13122973, 40974687/2500000, 163898751/10000000, 79349999/5000000⟩

def vTree99 : ResidualTree :=
  (.leaf vQuote99_000)

private theorem raw99 (pe : LegendreInputs.PrimeEstimates) : raw 34 99 (4185763/2000000) :=
  richPrice pe 34 99 _ (118/1) vTree99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote100_000 : ResidualQuote :=
  ⟨⟨667036469, 873, 20892399/1000000, 101591777/5000000, 203183551/10000000, 7802853, 524288/524287, 1211894083/1000000000000000000000000000⟩, 84, 13284469, 8201053/500000, 164021063/10000000, 79349999/5000000⟩

def vTree100 : ResidualTree :=
  (.leaf vQuote100_000)

private theorem raw100 (pe : LegendreInputs.PrimeEstimates) : raw 34 100 (20924057/10000000) :=
  richPrice pe 34 100 _ (118/1) vTree100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote101_000 : ResidualQuote :=
  ⟨⟨698893133, 887, 20937749/1000000, 101825043/5000000, 203650083/10000000, 7802853, 524288/524287, 1257188959/1000000000000000000000000000⟩, 84, 13780979, 164387997/10000000, 41097/2500, 79349999/5000000⟩

def vTree101 : ResidualTree :=
  (.leaf vQuote101_000)

private theorem raw101 (pe : LegendreInputs.PrimeEstimates) : raw 34 101 (5224569/2500000) :=
  richPrice pe 34 101 _ (118/1) vTree101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote102_000 : ResidualQuote :=
  ⟨⟨686187539, 882, 52341677/2500000, 203466617/10000000, 101733307/5000000, 7802853, 524288/524287, 1304176743/1000000000000000000000000000⟩, 84, 14296047, 32950987/2000000, 82377469/5000000, 79349999/5000000⟩

def vTree102 : ResidualTree :=
  (.leaf vQuote102_000)

private theorem raw102 (pe : LegendreInputs.PrimeEstimates) : raw 34 102 (20872799/10000000) :=
  richPrice pe 34 102 _ (118/1) vTree102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote103_000 : ResidualQuote :=
  ⟨⟨673712927, 876, 209353867/10000000, 50820787/2500000, 40656629/2000000, 6452640, 524288/524287, 1352920709/1000000000000000000000000000⟩, 84, 14830366, 10320117/625000, 52839/3200, 78399999/5000000⟩

def vTree103 : ResidualTree :=
  (.leaf vQuote103_000)

private theorem raw103 (pe : LegendreInputs.PrimeEstimates) : raw 34 103 (166781/80000) :=
  richPrice pe 34 103 _ (118/1) vTree103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote104_000 : ResidualQuote :=
  ⟨⟨661465098, 871, 6541843/312500, 203099679/10000000, 50774919/2500000, 6452640, 524288/524287, 701743247/500000000000000000000000000⟩, 84, 15384655, 16548881/1000000, 165488813/10000000, 78399999/5000000⟩

def vTree104 : ResidualTree :=
  (.leaf vQuote104_000)

private theorem raw104 (pe : LegendreInputs.PrimeEstimates) : raw 34 104 (10411377/5000000) :=
  richPrice pe 34 104 _ (118/1) vTree104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote105_000 : ResidualQuote :=
  ⟨⟨649439930, 865, 104661021/5000000, 202916211/10000000, 12682263/625000, 6452640, 524288/524287, 1455942189/1000000000000000000000000000⟩, 84, 15959661, 41463937/2500000, 165855751/10000000, 78399999/5000000⟩

def vTree105 : ResidualTree :=
  (.leaf vQuote105_000)

private theorem raw105 (pe : LegendreInputs.PrimeEstimates) : raw 34 105 (10399091/5000000) :=
  richPrice pe 34 105 _ (118/1) vTree105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote106_000 : ResidualQuote :=
  ⟨⟨645480319, 864, 209392079/10000000, 101427527/5000000, 202855051/10000000, 6452640, 524288/524287, 736929767/500000000000000000000000000⟩, 84, 16556158, 33244537/2000000, 5194459/312500, 78399999/5000000⟩

def vTree106 : ResidualTree :=
  (.leaf vQuote106_000)

private theorem raw106 (pe : LegendreInputs.PrimeEstimates) : raw 34 106 (2596207/1250000) :=
  richPrice pe 34 106 _ (118/1) vTree106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote107_000 : ResidualQuote :=
  ⟨⟨637633375, 860, 209340871/10000000, 101366371/5000000, 202732739/10000000, 6452640, 524288/524287, 151035843/100000000000000000000000000⟩, 84, 16759904, 83172499/5000000, 166345001/10000000, 78399999/5000000⟩

def vTree107 : ResidualTree :=
  (.leaf vQuote107_000)

private theorem raw107 (pe : LegendreInputs.PrimeEstimates) : raw 34 107 (1038187/500000) :=
  richPrice pe 34 107 _ (118/1) vTree107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part8 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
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
end S9Reprice.Row35
