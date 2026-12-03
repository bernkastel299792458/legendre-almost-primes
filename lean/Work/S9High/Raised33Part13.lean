import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote156_000 : ResidualQuote :=
  ⟨⟨81156222, 432, 19521001/1000000, 182118867/10000000, 11382429/625000, 1411269, 524288/524287, 30229783053/250000000000000000000000000⟩, 84, 66119547, 45017437/2500000, 180069751/10000000, 141599997/10000000⟩

def vTree156 : ResidualTree :=
  (.leaf vQuote156_000)

private theorem raw156 (pe : LegendreInputs.PrimeEstimates) : raw 32 156 (19668743/10000000) :=
  richPrice pe 32 156 _ (112/1) vTree156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote157_000 : ResidualQuote :=
  ⟨⟨79757814, 430, 195084249/10000000, 90972527/5000000, 181945051/10000000, 1411269, 524288/524287, 12519649879/100000000000000000000000000⟩, 84, 68458445, 180417373/10000000, 5638043/312500, 141599997/10000000⟩

def vTree157 : ResidualTree :=
  (.leaf vQuote157_000)

private theorem raw157 (pe : LegendreInputs.PrimeEstimates) : raw 32 157 (4914849/2500000) :=
  richPrice pe 32 157 _ (112/1) vTree157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote158_000 : ResidualQuote :=
  ⟨⟨78383501, 427, 97478467/5000000, 90885621/5000000, 181771239/10000000, 1411269, 524288/524287, 25925034397/200000000000000000000000000⟩, 84, 70880079, 90382499/5000000, 180765001/10000000, 141599997/10000000⟩

def vTree158 : ResidualTree :=
  (.leaf vQuote158_000)

private theorem raw158 (pe : LegendreInputs.PrimeEstimates) : raw 32 158 (19650271/10000000) :=
  richPrice pe 32 158 _ (112/1) vTree158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote159_000 : ResidualQuote :=
  ⟨⟨77032870, 425, 48707017/2500000, 181597429/10000000, 90798713/5000000, 1411269, 524288/524287, 33552626021/250000000000000000000000000⟩, 84, 73387375, 181112623/10000000, 90556313/5000000, 141599997/10000000⟩

def vTree159 : ResidualTree :=
  (.leaf vQuote159_000)

private theorem raw159 (pe : LegendreInputs.PrimeEstimates) : raw 32 159 (19641347/10000000) :=
  richPrice pe 32 159 _ (112/1) vTree159 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote160_000 : ResidualQuote :=
  ⟨⟨75983364, 423, 194731293/10000000, 181460251/10000000, 22682531/1250000, 1411269, 524288/524287, 4342438647/31250000000000000000000000⟩, 84, 75983364, 22682531/1250000, 181460251/10000000, 141599997/10000000⟩

def vTree160 : ResidualTree :=
  (.leaf vQuote160_000)

private theorem raw160 (pe : LegendreInputs.PrimeEstimates) : raw 32 160 (245401/125000) :=
  richPrice pe 32 160 _ (112/1) vTree160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote161_000 : ResidualQuote :=
  ⟨⟨78671183, 428, 195078947/10000000, 45451969/2500000, 181807873/10000000, 1167061, 524288/524287, 143873507491/1000000000000000000000000000⟩, 84, 78671183, 181807873/10000000, 45451969/2500000, 13969999/1000000⟩

def vTree161 : ResidualTree :=
  (.leaf vQuote161_000)

private theorem raw161 (pe : LegendreInputs.PrimeEstimates) : raw 32 161 (19624979/10000000) :=
  richPrice pe 32 161 _ (112/1) vTree161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote162_000 : ResidualQuote :=
  ⟨⟨81454080, 433, 977133/50000, 182155501/10000000, 91077749/5000000, 1167061, 524288/524287, 37240714263/250000000000000000000000000⟩, 84, 81454080, 91077749/5000000, 182155501/10000000, 13969999/1000000⟩

def vTree162 : ResidualTree :=
  (.leaf vQuote162_000)

private theorem raw162 (pe : LegendreInputs.PrimeEstimates) : raw 32 162 (2453241/1250000) :=
  richPrice pe 32 162 _ (112/1) vTree162 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part13 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
  ⟨156,window (raw156 pe) (by decide +kernel)⟩,
  ⟨157,window (raw157 pe) (by decide +kernel)⟩,
  ⟨158,window (raw158 pe) (by decide +kernel)⟩,
  ⟨159,window (raw159 pe) (by decide +kernel)⟩,
  ⟨160,window (raw160 pe) (by decide +kernel)⟩,
  ⟨161,window (raw161 pe) (by decide +kernel)⟩,
  ⟨162,window (raw162 pe) (by decide +kernel)⟩]
#print axioms part13
end S9Reprice.Row33
