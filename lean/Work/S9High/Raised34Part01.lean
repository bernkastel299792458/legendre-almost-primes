import S9High.Raised34Budget
namespace S9Reprice.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote12_000 : ResidualQuote :=
  ⟨⟨761960503, 913, 195874427/10000000, 102257027/5000000, 204514051/10000000, 660003, 524288/524287, 171372539/1000000000000000000000000000⟩, 84, 699880, 1682333/125000, 134586643/10000000, 26799999/2000000⟩

def vTree12 : ResidualTree :=
  (.leaf vQuote12_000)

private theorem raw12 (pe : LegendreInputs.PrimeEstimates) : raw 33 12 (6075743/2500000) :=
  richPrice pe 33 12 _ (114/1) vTree12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote13_000 : ResidualQuote :=
  ⟨⟨748349205, 907, 24491773/1250000, 51083451/2500000, 204333801/10000000, 660003, 524288/524287, 177663227/1000000000000000000000000000⟩, 84, 716904, 134826971/10000000, 67413487/5000000, 26799999/2000000⟩

def vTree13 : ResidualTree :=
  (.leaf vQuote13_000)

private theorem raw13 (pe : LegendreInputs.PrimeEstimates) : raw 33 13 (2426601/1000000) :=
  richPrice pe 33 13 _ (114/1) vTree13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote14_000 : ResidualQuote :=
  ⟨⟨784341664, 922, 196400483/10000000, 102401777/5000000, 204803551/10000000, 660003, 524288/524287, 44967/244140625000000000000000⟩, 84, 743220, 8449217/625000, 5407499/400000, 26799999/2000000⟩

def vTree14 : ResidualTree :=
  (.leaf vQuote14_000)

private theorem raw14 (pe : LegendreInputs.PrimeEstimates) : raw 33 14 (24213167/10000000) :=
  richPrice pe 33 14 _ (114/1) vTree14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote15_000 : ResidualQuote :=
  ⟨⟨770330559, 916, 39306647/2000000, 25577913/1250000, 204623301/10000000, 660003, 524288/524287, 19094583/100000000000000000000000000⟩, 84, 770502, 67773987/5000000, 135547977/10000000, 26799999/2000000⟩

def vTree15 : ResidualTree :=
  (.leaf vQuote15_000)

private theorem raw15 (pe : LegendreInputs.PrimeEstimates) : raw 33 15 (12077683/5000000) :=
  richPrice pe 33 15 _ (114/1) vTree15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote16_000 : ResidualQuote :=
  ⟨⟨807380229, 931, 98499533/5000000, 102546527/5000000, 205093051/10000000, 798108, 524288/524287, 3093047/15625000000000000000000000⟩, 84, 798786, 67954241/5000000, 27181697/2000000, 135899991/10000000⟩

def vTree16 : ResidualTree :=
  (.leaf vQuote16_000)

private theorem raw16 (pe : LegendreInputs.PrimeEstimates) : raw 33 16 (4818751/2000000) :=
  richPrice pe 33 16 _ (114/1) vTree16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote17_000 : ResidualQuote :=
  ⟨⟨846211832, 945, 19746483/1000000, 51390701/2500000, 205562801/10000000, 798108, 524288/524287, 102610739/500000000000000000000000000⟩, 84, 828107, 5450759/400000, 68134489/5000000, 135899991/10000000⟩

def vTree17 : ResidualTree :=
  (.leaf vQuote17_000)

private theorem raw17 (pe : LegendreInputs.PrimeEstimates) : raw 33 17 (12020169/5000000) :=
  richPrice pe 33 17 _ (114/1) vTree17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote18_000 : ResidualQuote :=
  ⟨⟨831095509, 940, 197594087/10000000, 102691277/5000000, 205382551/10000000, 798108, 524288/524287, 106377341/500000000000000000000000000⟩, 84, 858505, 34157369/2500000, 136629479/10000000, 135899991/10000000⟩

def vTree18 : ResidualTree :=
  (.leaf vQuote18_000)

private theorem raw18 (pe : LegendreInputs.PrimeEstimates) : raw 33 18 (5996829/2500000) :=
  richPrice pe 33 18 _ (114/1) vTree18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote19_000 : ResidualQuote :=
  ⟨⟨816249217, 934, 98860343/5000000, 1603143/78125, 205202301/10000000, 798108, 524288/524287, 220564413/1000000000000000000000000000⟩, 84, 890019, 136989979/10000000, 68494991/5000000, 135899991/10000000⟩

def vTree19 : ResidualTree :=
  (.leaf vQuote19_000)

private theorem raw19 (pe : LegendreInputs.PrimeEstimates) : raw 33 19 (4787281/2000000) :=
  richPrice pe 33 19 _ (114/1) vTree19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote20_000 : ResidualQuote :=
  ⟨⟨855507381, 949, 198185609/10000000, 102836027/5000000, 205672051/10000000, 798108, 524288/524287, 228660821/1000000000000000000000000000⟩, 84, 922690, 34337621/2500000, 137350487/10000000, 135899991/10000000⟩

def vTree20 : ResidualTree :=
  (.leaf vQuote20_000)

private theorem raw20 (pe : LegendreInputs.PrimeEstimates) : raw 33 20 (1492541/625000) :=
  richPrice pe 33 20 _ (114/1) vTree20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote21_000 : ResidualQuote :=
  ⟨⟨840225006, 943, 198309177/10000000, 51372951/2500000, 205491801/10000000, 798108, 524288/524287, 237054429/1000000000000000000000000000⟩, 84, 956560, 68855493/5000000, 137710989/10000000, 135899991/10000000⟩

def vTree21 : ResidualTree :=
  (.leaf vQuote21_000)

private theorem raw21 (pe : LegendreInputs.PrimeEstimates) : raw 33 21 (11912639/5000000) :=
  richPrice pe 33 21 _ (114/1) vTree21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote22_000 : ResidualQuote :=
  ⟨⟨880636306, 958, 99386831/5000000, 102980777/5000000, 205961551/10000000, 965112, 524288/524287, 61439037/250000000000000000000000000⟩, 84, 991673, 27614297/2000000, 2157367/156250, 137799993/10000000⟩

def vTree22 : ResidualTree :=
  (.leaf vQuote22_000)

private theorem raw22 (pe : LegendreInputs.PrimeEstimates) : raw 33 22 (185704/78125) :=
  richPrice pe 33 22 _ (114/1) vTree22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote23_000 : ResidualQuote :=
  ⟨⟨864905040, 952, 198894227/10000000, 25722663/1250000, 205781301/10000000, 965112, 524288/524287, 127388643/500000000000000000000000000⟩, 84, 1028075, 27686397/2000000, 34607997/2500000, 137799993/10000000⟩

def vTree23 : ResidualTree :=
  (.leaf vQuote23_000)

private theorem raw23 (pe : LegendreInputs.PrimeEstimates) : raw 33 23 (23720719/10000000) :=
  richPrice pe 33 23 _ (114/1) vTree23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part1 (pe : LegendreInputs.PrimeEstimates) : List (Entry 33 prices pe) := [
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
end S9Reprice.Row34
