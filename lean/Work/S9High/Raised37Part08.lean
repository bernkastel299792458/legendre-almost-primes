import S9High.Raised37Budget
namespace S9Reprice.Row37
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote96_000 : ResidualQuote :=
  ⟨⟨4495387820, 1650, 11097023/500000, 222263179/10000000, 27782897/1250000, 13797527, 524288/524287, 11714971/500000000000000000000000000⟩, 84, 13986542, 8226803/500000, 164536063/10000000, 82199999/5000000⟩

def vTree96 : ResidualTree :=
  (.leaf vQuote96_000)

private theorem raw96 (pe : LegendreInputs.PrimeEstimates) : raw 36 96 (1346439/625000) :=
  richPrice pe 36 96 _ (125/1) vTree96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote97_000 : ResidualQuote :=
  ⟨⟨4407984552, 1639, 13874291/625000, 55516709/2500000, 222066833/10000000, 13797527, 524288/524287, 24368311/1000000000000000000000000000⟩, 84, 14546703, 41232187/2500000, 164928751/10000000, 82199999/5000000⟩

def vTree97 : ResidualTree :=
  (.leaf vQuote97_000)

private theorem raw97 (pe : LegendreInputs.PrimeEstimates) : raw 36 97 (21504103/10000000) :=
  richPrice pe 36 97 _ (125/1) vTree97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote98_000 : ResidualQuote :=
  ⟨⟨4322280655, 1628, 111017201/5000000, 55467623/2500000, 221870489/10000000, 13797527, 524288/524287, 1267213/50000000000000000000000000⟩, 84, 15129297, 33064287/2000000, 82660719/5000000, 82199999/5000000⟩

def vTree98 : ResidualTree :=
  (.leaf vQuote98_000)

private theorem raw98 (pe : LegendreInputs.PrimeEstimates) : raw 36 98 (10733091/5000000) :=
  richPrice pe 36 98 _ (125/1) vTree98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote99_000 : ResidualQuote :=
  ⟨⟨4238243088, 1618, 222077709/10000000, 55418537/2500000, 44334829/2000000, 13797527, 524288/524287, 26359297/1000000000000000000000000000⟩, 84, 15735225, 82857061/5000000, 1325713/80000, 82199999/5000000⟩

def vTree99 : ResidualTree :=
  (.leaf vQuote99_000)

private theorem raw99 (pe : LegendreInputs.PrimeEstimates) : raw 36 99 (10714619/5000000) :=
  richPrice pe 36 99 _ (125/1) vTree99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote100_000 : ResidualQuote :=
  ⟨⟨4155839453, 1607, 222118587/10000000, 55369451/2500000, 221477801/10000000, 13797527, 524288/524287, 13707493/500000000000000000000000000⟩, 84, 16365420, 16610681/1000000, 166106813/10000000, 82199999/5000000⟩

def vTree100 : ResidualTree :=
  (.leaf vQuote100_000)

private theorem raw100 (pe : LegendreInputs.PrimeEstimates) : raw 36 100 (5348273/2500000) :=
  richPrice pe 36 100 _ (125/1) vTree100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote101_000 : ResidualQuote :=
  ⟨⟨4075037982, 1597, 44431409/2000000, 221281461/10000000, 110640729/5000000, 16684655, 524288/524287, 5702591/200000000000000000000000000⟩, 84, 17020855, 83249749/5000000, 166499501/10000000, 83149999/5000000⟩

def vTree101 : ResidualTree :=
  (.leaf vQuote101_000)

private theorem raw101 (pe : LegendreInputs.PrimeEstimates) : raw 36 101 (166871/78125) :=
  richPrice pe 36 101 _ (125/1) vTree101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote102_000 : ResidualQuote :=
  ⟨⟨3995807523, 1586, 55548273/2500000, 221085117/10000000, 110542557/5000000, 16684655, 524288/524287, 14827449/500000000000000000000000000⟩, 84, 17702540, 33378437/2000000, 41723047/2500000, 83149999/5000000⟩

def vTree102 : ResidualTree :=
  (.leaf vQuote102_000)

private theorem raw102 (pe : LegendreInputs.PrimeEstimates) : raw 36 102 (5330993/2500000) :=
  richPrice pe 36 102 _ (125/1) vTree102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote103_000 : ResidualQuote :=
  ⟨⟨3943844894, 1579, 22226957/1000000, 220954221/10000000, 110477109/5000000, 16684655, 524288/524287, 30441489/1000000000000000000000000000⟩, 84, 18411526, 167284873/10000000, 41821219/2500000, 83149999/5000000⟩

def vTree103 : ResidualTree :=
  (.leaf vQuote103_000)

private theorem raw103 (pe : LegendreInputs.PrimeEstimates) : raw 36 103 (10643663/5000000) :=
  richPrice pe 36 103 _ (125/1) vTree103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote104_000 : ResidualQuote :=
  ⟨⟨3918117533, 1576, 222333763/10000000, 220888773/10000000, 22088877/1000000, 16684655, 524288/524287, 1233703/40000000000000000000000000⟩, 84, 18899889, 33509333/2000000, 41886667/2500000, 83149999/5000000⟩

def vTree104 : ResidualTree :=
  (.leaf vQuote104_000)

private theorem raw104 (pe : LegendreInputs.PrimeEstimates) : raw 36 104 (10630957/5000000) :=
  richPrice pe 36 104 _ (125/1) vTree104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote105_000 : ResidualQuote :=
  ⟨⟨3841938060, 1566, 44451599/2000000, 220692429/10000000, 110346213/5000000, 16684655, 524288/524287, 32077819/1000000000000000000000000000⟩, 84, 19148907, 4191939/250000, 167677563/10000000, 83149999/5000000⟩

def vTree105 : ResidualTree :=
  (.leaf vQuote105_000)

private theorem raw105 (pe : LegendreInputs.PrimeEstimates) : raw 36 105 (2656731/1250000) :=
  richPrice pe 36 105 _ (125/1) vTree105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote106_000 : ResidualQuote :=
  ⟨⟨3767239734, 1555, 22228687/1000000, 110248043/5000000, 220496083/10000000, 16684655, 524288/524287, 16681267/500000000000000000000000000⟩, 84, 19915820, 21008781/1250000, 168070251/10000000, 83149999/5000000⟩

def vTree106 : ResidualTree :=
  (.leaf vQuote106_000)

private theorem raw106 (pe : LegendreInputs.PrimeEstimates) : raw 36 106 (10610429/5000000) :=
  richPrice pe 36 106 _ (125/1) vTree106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote107_000 : ResidualQuote :=
  ⟨⟨3942078776, 1579, 44548827/2000000, 110474871/5000000, 220949739/10000000, 20175912, 524288/524287, 17349351/500000000000000000000000000⟩, 84, 20713447, 33692587/2000000, 84231469/5000000, 84099999/5000000⟩

def vTree107 : ResidualTree :=
  (.leaf vQuote107_000)

private theorem raw107 (pe : LegendreInputs.PrimeEstimates) : raw 36 107 (169511/80000) :=
  richPrice pe 36 107 _ (125/1) vTree107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part8 (pe : LegendreInputs.PrimeEstimates) : List (Entry 36 prices pe) := [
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
end S9Reprice.Row37
