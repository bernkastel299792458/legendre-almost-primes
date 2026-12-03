import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote24_000 : ResidualQuote :=
  ⟨⟨1234941767, 1072, 8036911/400000, 104671449/5000000, 41868579/2000000, 965112, 524288/524287, 48179029/500000000000000000000000000⟩, 84, 1056251, 138702363/10000000, 69351183/5000000, 137799993/10000000⟩

def vTree24 : ResidualTree :=
  (.leaf vQuote24_000)

private theorem raw24 (pe : LegendreInputs.PrimeEstimates) : raw 34 24 (5919609/2500000) :=
  richPrice pe 34 24 _ (118/1) vTree24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote25_000 : ResidualQuote :=
  ⟨⟨1212491025, 1066, 40210747/2000000, 209159429/10000000, 104579713/5000000, 965112, 524288/524287, 99959467/1000000000000000000000000000⟩, 84, 1095728, 69534647/5000000, 139069297/10000000, 137799993/10000000⟩

def vTree25 : ResidualTree :=
  (.leaf vQuote25_000)

private theorem raw25 (pe : LegendreInputs.PrimeEstimates) : raw 34 25 (23627279/10000000) :=
  richPrice pe 34 25 _ (118/1) vTree25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote26_000 : ResidualQuote :=
  ⟨⟨1190448429, 1059, 100590999/5000000, 208975961/10000000, 104487979/5000000, 965112, 524288/524287, 2592387/25000000000000000000000000⟩, 84, 1136682, 139436239/10000000, 69718121/5000000, 137799993/10000000⟩

def vTree26 : ResidualTree :=
  (.leaf vQuote26_000)

private theorem raw26 (pe : LegendreInputs.PrimeEstimates) : raw 34 26 (2357111/1000000) :=
  richPrice pe 34 26 _ (118/1) vTree26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote27_000 : ResidualQuote :=
  ⟨⟨1247302466, 1076, 50412269/2500000, 52360623/2500000, 209442489/10000000, 1167061, 524288/524287, 107571127/1000000000000000000000000000⟩, 84, 1179165, 13980317/1000000, 139803173/10000000, 13969999/1000000⟩

def vTree27 : ResidualTree :=
  (.leaf vQuote27_000)

private theorem raw27 (pe : LegendreInputs.PrimeEstimates) : raw 34 27 (587889/250000) :=
  richPrice pe 34 27 _ (118/1) vTree27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote28_000 : ResidualQuote :=
  ⟨⟨1224627011, 1069, 100887107/5000000, 209259023/10000000, 10462951/500000, 1167061, 524288/524287, 27897907/250000000000000000000000000⟩, 84, 1223237, 14017011/1000000, 140170113/10000000, 13969999/1000000⟩

def vTree28 : ResidualTree :=
  (.leaf vQuote28_000)

private theorem raw28 (pe : LegendreInputs.PrimeEstimates) : raw 34 28 (23459121/10000000) :=
  richPrice pe 34 28 _ (118/1) vTree28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote29_000 : ResidualQuote :=
  ⟨⟨1283113366, 1086, 40448161/2000000, 104862777/5000000, 209725551/10000000, 1167061, 524288/524287, 28940599/250000000000000000000000000⟩, 84, 1268956, 140537049/10000000, 35134263/2500000, 13969999/1000000⟩

def vTree29 : ResidualTree :=
  (.leaf vQuote29_000)

private theorem raw29 (pe : LegendreInputs.PrimeEstimates) : raw 34 29 (23408693/10000000) :=
  richPrice pe 34 29 _ (118/1) vTree29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote30_000 : ResidualQuote :=
  ⟨⟨1259786884, 1080, 50590713/2500000, 104771043/5000000, 209542083/10000000, 1167061, 524288/524287, 120089047/1000000000000000000000000000⟩, 84, 1316384, 14090399/1000000, 140903993/10000000, 13969999/1000000⟩

def vTree30 : ResidualTree :=
  (.leaf vQuote30_000)

private theorem raw30 (pe : LegendreInputs.PrimeEstimates) : raw 34 30 (11679801/5000000) :=
  richPrice pe 34 30 _ (118/1) vTree30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote31_000 : ResidualQuote :=
  ⟨⟨1236884468, 1073, 40496449/2000000, 209358617/10000000, 104679307/5000000, 1167061, 524288/524287, 973261/7812500000000000000000000⟩, 84, 1365584, 70635463/5000000, 141270929/10000000, 13969999/1000000⟩

def vTree31 : ResidualTree :=
  (.leaf vQuote31_000)

private theorem raw31 (pe : LegendreInputs.PrimeEstimates) : raw 34 31 (11652699/5000000) :=
  richPrice pe 34 31 _ (118/1) vTree31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote32_000 : ResidualQuote :=
  ⟨⟨1303906087, 1092, 5074517/250000, 6558947/312500, 209886301/10000000, 1411269, 524288/524287, 127662463/1000000000000000000000000000⟩, 84, 1416623, 141637863/10000000, 70818933/5000000, 141599997/10000000⟩

def vTree32 : ResidualTree :=
  (.leaf vQuote32_000)

private theorem raw32 (pe : LegendreInputs.PrimeEstimates) : raw 34 32 (2906471/1250000) :=
  richPrice pe 34 32 _ (118/1) vTree32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote33_000 : ResidualQuote :=
  ⟨⟨1295956221, 1090, 203091539/10000000, 52456287/2500000, 41965029/2000000, 1411269, 524288/524287, 129233523/1000000000000000000000000000⟩, 84, 1451705, 141882491/10000000, 70941247/5000000, 141599997/10000000⟩

def vTree33 : ResidualTree :=
  (.leaf vQuote33_000)

private theorem raw33 (pe : LegendreInputs.PrimeEstimates) : raw 34 33 (464351/200000) :=
  richPrice pe 34 33 _ (118/1) vTree33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote34_000 : ResidualQuote :=
  ⟨⟨1272396261, 1083, 203064299/10000000, 209641679/10000000, 52410419/2500000, 1411269, 524288/524287, 67031831/500000000000000000000000000⟩, 84, 1469570, 71002401/5000000, 28400961/2000000, 141599997/10000000⟩

def vTree34 : ResidualTree :=
  (.leaf vQuote34_000)

private theorem raw34 (pe : LegendreInputs.PrimeEstimates) : raw 34 34 (5799303/2500000) :=
  richPrice pe 34 34 _ (118/1) vTree34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote35_000 : ResidualQuote :=
  ⟨⟨1249264611, 1077, 20317803/1000000, 209458211/10000000, 6545569/312500, 1411269, 524288/524287, 17384291/125000000000000000000000000⟩, 84, 1524495, 17796467/1250000, 142371739/10000000, 141599997/10000000⟩

def vTree35 : ResidualTree :=
  (.leaf vQuote35_000)

private theorem raw35 (pe : LegendreInputs.PrimeEstimates) : raw 34 35 (5787393/2500000) :=
  richPrice pe 34 35 _ (118/1) vTree35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part2 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
  ⟨24,window (raw24 pe) (by decide +kernel)⟩,
  ⟨25,window (raw25 pe) (by decide +kernel)⟩,
  ⟨26,window (raw26 pe) (by decide +kernel)⟩,
  ⟨27,window (raw27 pe) (by decide +kernel)⟩,
  ⟨28,window (raw28 pe) (by decide +kernel)⟩,
  ⟨29,window (raw29 pe) (by decide +kernel)⟩,
  ⟨30,window (raw30 pe) (by decide +kernel)⟩,
  ⟨31,window (raw31 pe) (by decide +kernel)⟩,
  ⟨32,window (raw32 pe) (by decide +kernel)⟩,
  ⟨33,window (raw33 pe) (by decide +kernel)⟩,
  ⟨34,window (raw34 pe) (by decide +kernel)⟩,
  ⟨35,window (raw35 pe) (by decide +kernel)⟩]
#print axioms part2
end S9Reprice.Row35
