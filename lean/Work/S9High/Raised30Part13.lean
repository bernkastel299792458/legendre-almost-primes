import S9High.Raised30Budget
namespace S9Reprice.Row30
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote156_000 : ResidualQuote :=
  ⟨⟨7828513, 198, 85894081/5000000, 158732833/10000000, 15873283/1000000, 255250, 524288/524287, 3197933606433/250000000000000000000000000⟩, 69, 6341292, 156625929/10000000, 39156483/2500000, 62249993/5000000⟩

private def vQuote156_001 : ResidualQuote :=
  ⟨⟨12899520, 234, 176790109/10000000, 5116469/312500, 32745401/2000000, 373248, 524288/524287, 4711301582589/1000000000000000000000000000⟩, 79, 10453665, 16162463/1000000, 161624633/10000000, 64149991/5000000⟩

def vTree156 : ResidualTree :=
  (.split
    (.leaf vQuote156_000)
    (.leaf vQuote156_001))

private theorem raw156 (pe : LegendreInputs.PrimeEstimates) : raw 29 156 (4877183/2500000) :=
  richPrice pe 29 156 _ (100/1) vTree156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote157_000 : ResidualQuote :=
  ⟨⟨7671286, 197, 34329973/2000000, 3170599/200000, 158529947/10000000, 255250, 524288/524287, 13321454835303/1000000000000000000000000000⟩, 69, 6603892, 9814481/625000, 157031699/10000000, 62249993/5000000⟩

private def vQuote157_001 : ResidualQuote :=
  ⟨⟨12632265, 232, 88322633/5000000, 3270353/200000, 163517647/10000000, 373248, 524288/524287, 4912759896901/1000000000000000000000000000⟩, 79, 10900671, 40510837/2500000, 162043351/10000000, 64149991/5000000⟩

def vTree157 : ResidualTree :=
  (.split
    (.leaf vQuote157_000)
    (.leaf vQuote157_001))

private theorem raw157 (pe : LegendreInputs.PrimeEstimates) : raw 29 157 (9747807/5000000) :=
  richPrice pe 29 157 _ (100/1) vTree157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote158_000 : ResidualQuote :=
  ⟨⟨7565103, 196, 42891571/2500000, 158390567/10000000, 39597641/2500000, 255250, 524288/524287, 13873111575239/1000000000000000000000000000⟩, 69, 6877367, 157437463/10000000, 78718733/5000000, 62249993/5000000⟩

private def vQuote158_001 : ResidualQuote :=
  ⟨⟨12503469, 232, 88297227/5000000, 1276681/78125, 32683033/2000000, 373248, 524288/524287, 5122832699523/1000000000000000000000000000⟩, 79, 11366790, 10153879/625000, 162462067/10000000, 64149991/5000000⟩

def vTree158 : ResidualTree :=
  (.split
    (.leaf vQuote158_000)
    (.leaf vQuote158_001))

private theorem raw158 (pe : LegendreInputs.PrimeEstimates) : raw 29 158 (19482313/10000000) :=
  richPrice pe 29 158 _ (100/1) vTree158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote159_000 : ResidualQuote :=
  ⟨⟨7366241, 194, 171365939/10000000, 79062091/5000000, 158124179/10000000, 211081, 524288/524287, 1805951631771/125000000000000000000000000⟩, 69, 7162167, 15784323/1000000, 157843233/10000000, 122599971/10000000⟩

private def vQuote159_001 : ResidualQuote :=
  ⟨⟨12114252, 229, 22043503/1250000, 163098933/10000000, 16309893/1000000, 373248, 524288/524287, 5341888351567/1000000000000000000000000000⟩, 79, 11852842, 162880781/10000000, 10180049/625000, 64149991/5000000⟩

def vTree159 : ResidualTree :=
  (.split
    (.leaf vQuote159_000)
    (.leaf vQuote159_001))

private theorem raw159 (pe : LegendreInputs.PrimeEstimates) : raw 29 159 (19470411/10000000) :=
  richPrice pe 29 159 _ (100/1) vTree159 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote160_000 : ResidualQuote :=
  ⟨⟨7458760, 195, 85758763/5000000, 158248999/10000000, 39562249/2500000, 211081, 524288/524287, 15045905298961/1000000000000000000000000000⟩, 69, 7458760, 39562249/2500000, 158248999/10000000, 122599971/10000000⟩

private def vQuote160_001 : ResidualQuote :=
  ⟨⟨12359677, 231, 176568699/10000000, 326599/20000, 163299497/10000000, 308661, 524288/524287, 5570310965507/1000000000000000000000000000⟩, 79, 12359677, 163299497/10000000, 326599/20000, 126399987/10000000⟩

def vTree160 : ResidualTree :=
  (.split
    (.leaf vQuote160_000)
    (.leaf vQuote160_001))

private theorem raw160 (pe : LegendreInputs.PrimeEstimates) : raw 29 160 (4864409/2500000) :=
  richPrice pe 29 160 _ (100/1) vTree160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote161_000 : ResidualQuote :=
  ⟨⟨7767636, 198, 3438467/200000, 79327383/5000000, 158654763/10000000, 211081, 524288/524287, 3917243378137/250000000000000000000000000⟩, 69, 7767636, 158654763/10000000, 79327383/5000000, 122599971/10000000⟩

private def vQuote161_001 : ResidualQuote :=
  ⟨⟨12888185, 234, 44246867/2500000, 163718217/10000000, 81859107/5000000, 308661, 524288/524287, 5808501078713/1000000000000000000000000000⟩, 79, 12888185, 81859107/5000000, 163718217/10000000, 126399987/10000000⟩

def vTree161 : ResidualTree :=
  (.split
    (.leaf vQuote161_000)
    (.leaf vQuote161_001))

private theorem raw161 (pe : LegendreInputs.PrimeEstimates) : raw 29 161 (19455331/10000000) :=
  richPrice pe 29 161 _ (100/1) vTree161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote162_000 : ResidualQuote :=
  ⟨⟨8089303, 200, 86164587/5000000, 159060533/10000000, 15906053/1000000, 211081, 524288/524287, 4079460924061/250000000000000000000000000⟩, 69, 8089303, 15906053/1000000, 159060533/10000000, 122599971/10000000⟩

private def vQuote162_001 : ResidualQuote :=
  ⟨⟨13439292, 237, 44351559/2500000, 82068467/5000000, 164136931/10000000, 308661, 524288/524287, 6056876355797/1000000000000000000000000000⟩, 79, 13439292, 164136931/10000000, 82068467/5000000, 126399987/10000000⟩

def vTree162 : ResidualTree :=
  (.split
    (.leaf vQuote162_000)
    (.leaf vQuote162_001))

private theorem raw162 (pe : LegendreInputs.PrimeEstimates) : raw 29 162 (9734097/5000000) :=
  richPrice pe 29 162 _ (100/1) vTree162 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote163_000 : ResidualQuote :=
  ⟨⟨7244890, 193, 171226557/10000000, 157958071/10000000, 39489517/2500000, 211081, 524288/524287, 2124198042407/125000000000000000000000000⟩, 69, 7244890, 39489517/2500000, 157958071/10000000, 122599971/10000000⟩

def vTree163 : ResidualTree :=
  (.leaf vQuote163_000)

private theorem raw163 (pe : LegendreInputs.PrimeEstimates) : raw 29 163 (9750203/5000000) :=
  richPrice pe 29 163 _ (100/1) vTree163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote164_000 : ResidualQuote :=
  ⟨⟨7544909, 196, 8581619/500000, 158363837/10000000, 79181917/5000000, 211081, 524288/524287, 3539461635631/200000000000000000000000000⟩, 69, 7544909, 79181917/5000000, 158363837/10000000, 122599971/10000000⟩

def vTree164 : ResidualTree :=
  (.leaf vQuote164_000)

private theorem raw164 (pe : LegendreInputs.PrimeEstimates) : raw 29 164 (19556561/10000000) :=
  richPrice pe 29 164 _ (100/1) vTree164 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote165_000 : ResidualQuote :=
  ⟨⟨7857352, 198, 43009551/2500000, 39692401/2500000, 158769601/10000000, 211081, 524288/524287, 9215087014607/500000000000000000000000000⟩, 69, 7857352, 158769601/10000000, 39692401/2500000, 122599971/10000000⟩

def vTree165 : ResidualTree :=
  (.leaf vQuote165_000)

private theorem raw165 (pe : LegendreInputs.PrimeEstimates) : raw 29 165 (19644223/10000000) :=
  richPrice pe 29 165 _ (100/1) vTree165 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part13 (pe : LegendreInputs.PrimeEstimates) : List (Entry 29 prices pe) := [
  ⟨156,window (raw156 pe) (by decide +kernel)⟩,
  ⟨157,window (raw157 pe) (by decide +kernel)⟩,
  ⟨158,window (raw158 pe) (by decide +kernel)⟩,
  ⟨159,window (raw159 pe) (by decide +kernel)⟩,
  ⟨160,window (raw160 pe) (by decide +kernel)⟩,
  ⟨161,window (raw161 pe) (by decide +kernel)⟩,
  ⟨162,window (raw162 pe) (by decide +kernel)⟩,
  ⟨163,window (raw163 pe) (by decide +kernel)⟩,
  ⟨164,window (raw164 pe) (by decide +kernel)⟩,
  ⟨165,window (raw165 pe) (by decide +kernel)⟩]
#print axioms part13
end S9Reprice.Row30
