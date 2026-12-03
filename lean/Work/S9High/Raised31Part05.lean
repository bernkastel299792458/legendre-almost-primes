import S9High.Raised31Budget
namespace S9Reprice.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote60_000 : ResidualQuote :=
  ⟨⟨94076438, 454, 180710341/10000000, 183596183/10000000, 9179809/500000, 308661, 524288/524287, 35654825429/1000000000000000000000000000⟩, 73, 354098, 15971661/1250000, 127773291/10000000, 126399987/10000000⟩

def vTree60 : ResidualTree :=
  (.leaf vQuote60_000)

private theorem raw60 (pe : LegendreInputs.PrimeEstimates) : raw 30 60 (1128791/500000) :=
  richPrice pe 30 60 _ (105/1) vTree60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote61_000 : ResidualQuote :=
  ⟨⟨92067711, 451, 45207059/2500000, 3667607/200000, 183380347/10000000, 308661, 524288/524287, 37227627487/1000000000000000000000000000⟩, 73, 369718, 128204957/10000000, 801281/62500, 126399987/10000000⟩

def vTree61 : ResidualTree :=
  (.leaf vQuote61_000)

private theorem raw61 (pe : LegendreInputs.PrimeEstimates) : raw 30 61 (22511533/10000000) :=
  richPrice pe 30 61 _ (105/1) vTree61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote62_000 : ResidualQuote :=
  ⟨⟨90101874, 448, 90471081/5000000, 183164517/10000000, 91582257/5000000, 373248, 524288/524287, 38869808831/1000000000000000000000000000⟩, 73, 386027, 8039789/625000, 128636627/10000000, 64149991/5000000⟩

def vTree62 : ResidualTree :=
  (.leaf vQuote62_000)

private theorem raw62 (pe : LegendreInputs.PrimeEstimates) : raw 30 62 (22453803/10000000) :=
  richPrice pe 30 62 _ (105/1) vTree62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote63_000 : ResidualQuote :=
  ⟨⟨94099960, 454, 90710509/5000000, 183598683/10000000, 4589967/250000, 373248, 524288/524287, 5073053739/125000000000000000000000000⟩, 73, 403056, 64534153/5000000, 129068309/10000000, 64149991/5000000⟩

def vTree63 : ResidualTree :=
  (.leaf vQuote63_000)

private theorem raw63 (pe : LegendreInputs.PrimeEstimates) : raw 30 63 (11195337/5000000) :=
  richPrice pe 30 63 _ (105/1) vTree63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote64_000 : ResidualQuote :=
  ⟨⟨92090731, 451, 90764979/5000000, 3667657/200000, 183382847/10000000, 373248, 524288/524287, 8474937237/200000000000000000000000000⟩, 73, 420835, 3237499/250000, 129499963/10000000, 64149991/5000000⟩

def vTree64 : ResidualTree :=
  (.leaf vQuote64_000)

private theorem raw64 (pe : LegendreInputs.PrimeEstimates) : raw 30 64 (22332089/10000000) :=
  richPrice pe 30 64 _ (105/1) vTree64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote65_000 : ResidualQuote :=
  ⟨⟨90124402, 448, 181635001/10000000, 183167017/10000000, 91583507/5000000, 373248, 524288/524287, 22121957031/500000000000000000000000000⟩, 73, 439399, 12993163/1000000, 129931633/10000000, 64149991/5000000⟩

def vTree65 : ResidualTree :=
  (.leaf vQuote65_000)

private theorem raw65 (pe : LegendreInputs.PrimeEstimates) : raw 30 65 (2227213/1000000) :=
  richPrice pe 30 65 _ (105/1) vTree65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote66_000 : ResidualQuote :=
  ⟨⟨88200059, 445, 181736161/10000000, 182951183/10000000, 9147559/500000, 451350, 524288/524287, 46195597131/1000000000000000000000000000⟩, 73, 458782, 130363303/10000000, 65181653/5000000, 65099991/5000000⟩

def vTree66 : ResidualTree :=
  (.leaf vQuote66_000)

private theorem raw66 (pe : LegendreInputs.PrimeEstimates) : raw 30 66 (22214667/10000000) :=
  richPrice pe 30 66 _ (105/1) vTree66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote67_000 : ResidualQuote :=
  ⟨⟨86316804, 441, 9091673/500000, 3654707/200000, 182735347/10000000, 451350, 524288/524287, 9646674529/200000000000000000000000000⟩, 73, 479020, 5231799/400000, 65397489/5000000, 65099991/5000000⟩

def vTree67 : ResidualTree :=
  (.leaf vQuote67_000)

private theorem raw67 (pe : LegendreInputs.PrimeEstimates) : raw 30 67 (22160501/10000000) :=
  richPrice pe 30 67 _ (105/1) vTree67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote68_000 : ResidualQuote :=
  ⟨⟨84473760, 438, 1421304/78125, 182519517/10000000, 91259757/5000000, 451350, 524288/524287, 12590259577/250000000000000000000000000⟩, 73, 500150, 16403329/1250000, 26245327/2000000, 65099991/5000000⟩

def vTree68 : ResidualTree :=
  (.leaf vQuote68_000)

private theorem raw68 (pe : LegendreInputs.PrimeEstimates) : raw 30 68 (345331/156250) :=
  richPrice pe 30 68 _ (105/1) vTree68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote69_000 : ResidualQuote :=
  ⟨⟨88222111, 445, 4560013/250000, 182953683/10000000, 2286921/125000, 451350, 524288/524287, 52582559343/1000000000000000000000000000⟩, 73, 522213, 131658307/10000000, 13165831/1000000, 65099991/5000000⟩

def vTree69 : ResidualTree :=
  (.leaf vQuote69_000)

private theorem raw69 (pe : LegendreInputs.PrimeEstimates) : raw 30 69 (22043507/10000000) :=
  richPrice pe 30 69 _ (105/1) vTree69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote70_000 : ResidualQuote :=
  ⟨⟨86338386, 441, 182489211/10000000, 3654757/200000, 182737847/10000000, 451350, 524288/524287, 5490207589/100000000000000000000000000⟩, 73, 545249, 132089977/10000000, 6604499/500000, 65099991/5000000⟩

def vTree70 : ResidualTree :=
  (.leaf vQuote70_000)

private theorem raw70 (pe : LegendreInputs.PrimeEstimates) : raw 30 70 (21986999/10000000) :=
  richPrice pe 30 70 _ (105/1) vTree70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote71_000 : ResidualQuote :=
  ⟨⟨85411660, 440, 36527721/2000000, 182629933/10000000, 18262993/1000000, 545795, 524288/524287, 28049962997/500000000000000000000000000⟩, 73, 569301, 33130411/2500000, 132521647/10000000, 66049993/5000000⟩

def vTree71 : ResidualTree :=
  (.leaf vQuote71_000)

private theorem raw71 (pe : LegendreInputs.PrimeEstimates) : raw 30 71 (10966827/5000000) :=
  richPrice pe 30 71 _ (105/1) vTree71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part5 (pe : LegendreInputs.PrimeEstimates) : List (Entry 30 prices pe) := [
  ⟨60,window (raw60 pe) (by decide +kernel)⟩,
  ⟨61,window (raw61 pe) (by decide +kernel)⟩,
  ⟨62,window (raw62 pe) (by decide +kernel)⟩,
  ⟨63,window (raw63 pe) (by decide +kernel)⟩,
  ⟨64,window (raw64 pe) (by decide +kernel)⟩,
  ⟨65,window (raw65 pe) (by decide +kernel)⟩,
  ⟨66,window (raw66 pe) (by decide +kernel)⟩,
  ⟨67,window (raw67 pe) (by decide +kernel)⟩,
  ⟨68,window (raw68 pe) (by decide +kernel)⟩,
  ⟨69,window (raw69 pe) (by decide +kernel)⟩,
  ⟨70,window (raw70 pe) (by decide +kernel)⟩,
  ⟨71,window (raw71 pe) (by decide +kernel)⟩]
#print axioms part5
end S9Reprice.Row31
