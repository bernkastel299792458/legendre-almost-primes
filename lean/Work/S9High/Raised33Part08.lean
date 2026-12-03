import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote96_000 : ResidualQuote :=
  ⟨⟨182174218, 566, 99286061/5000000, 95102371/5000000, 190204739/10000000, 2495500, 524288/524287, 18503261121/1000000000000000000000000000⟩, 84, 10117730, 161297997/10000000, 80649/5000, 29459999/2000000⟩

def vTree96 : ResidualTree :=
  (.leaf vQuote96_000)

private theorem raw96 (pe : LegendreInputs.PrimeEstimates) : raw 32 96 (10243897/5000000) :=
  richPrice pe 32 96 _ (112/1) vTree96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote97_000 : ResidualQuote :=
  ⟨⟨179035161, 563, 198534141/10000000, 190030929/10000000, 95015463/5000000, 2495500, 524288/524287, 9578895689/500000000000000000000000000⟩, 84, 10475632, 80822811/5000000, 258633/16000, 29459999/2000000⟩

def vTree97 : ResidualTree :=
  (.leaf vQuote97_000)

private theorem raw97 (pe : LegendreInputs.PrimeEstimates) : raw 32 97 (20466707/10000000) :=
  richPrice pe 32 97 _ (112/1) vTree97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote98_000 : ResidualQuote :=
  ⟨⟨188857869, 573, 99516577/5000000, 95282527/5000000, 190565051/10000000, 2495500, 524288/524287, 9803478903/500000000000000000000000000⟩, 84, 10846195, 161993247/10000000, 647973/40000, 29459999/2000000⟩

def vTree98 : ResidualTree :=
  (.leaf vQuote98_000)

private theorem raw98 (pe : LegendreInputs.PrimeEstimates) : raw 32 98 (10221711/5000000) :=
  richPrice pe 32 98 _ (112/1) vTree98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote99_000 : ResidualQuote :=
  ⟨⟨187766838, 572, 199051099/10000000, 190507117/10000000, 95253557/5000000, 2495500, 524288/524287, 4958868711/250000000000000000000000000⟩, 84, 11100491, 162224997/10000000, 6489/400, 29459999/2000000⟩

def vTree99 : ResidualTree :=
  (.leaf vQuote99_000)

private theorem raw99 (pe : LegendreInputs.PrimeEstimates) : raw 32 99 (20427113/10000000) :=
  richPrice pe 32 99 _ (112/1) vTree99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote100_000 : ResidualQuote :=
  ⟨⟨184531415, 569, 12434339/625000, 23791663/1250000, 190333301/10000000, 2495500, 524288/524287, 10268565267/500000000000000000000000000⟩, 84, 11229866, 20292609/1250000, 1298727/80000, 29459999/2000000⟩

def vTree100 : ResidualTree :=
  (.leaf vQuote100_000)

private theorem raw100 (pe : LegendreInputs.PrimeEstimates) : raw 32 100 (2553127/1250000) :=
  richPrice pe 32 100 _ (112/1) vTree100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote101_000 : ResidualQuote :=
  ⟨⟨181351742, 566, 198907867/10000000, 47539873/2500000, 190159489/10000000, 2495500, 524288/524287, 5315901609/250000000000000000000000000⟩, 84, 11627109, 81344249/5000000, 162688501/10000000, 29459999/2000000⟩

def vTree101 : ResidualTree :=
  (.leaf vQuote101_000)

private theorem raw101 (pe : LegendreInputs.PrimeEstimates) : raw 32 101 (10202247/5000000) :=
  richPrice pe 32 101 _ (112/1) vTree101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote102_000 : ResidualQuote :=
  ⟨⟨178226857, 562, 99432239/5000000, 189985679/10000000, 47496419/2500000, 2495500, 524288/524287, 22015780537/1000000000000000000000000000⟩, 84, 12038403, 81518061/5000000, 1304289/80000, 29459999/2000000⟩

def vTree102 : ResidualTree :=
  (.leaf vQuote102_000)

private theorem raw102 (pe : LegendreInputs.PrimeEstimates) : raw 32 102 (81537/40000) :=
  richPrice pe 32 102 _ (112/1) vTree102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote103_000 : ResidualQuote :=
  ⟨⟨175155818, 559, 49704817/2500000, 189811867/10000000, 23726483/1250000, 2495500, 524288/524287, 22794561877/1000000000000000000000000000⟩, 84, 12464247, 163383747/10000000, 130707/8000, 29459999/2000000⟩

def vTree103 : ResidualTree :=
  (.leaf vQuote103_000)

private theorem raw103 (pe : LegendreInputs.PrimeEstimates) : raw 32 103 (636383/312500) :=
  richPrice pe 32 103 _ (112/1) vTree103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote104_000 : ResidualQuote :=
  ⟨⟨172137697, 556, 2484653/125000, 94819027/5000000, 189638051/10000000, 2495500, 524288/524287, 2950111457/125000000000000000000000000⟩, 84, 12905155, 163731373/10000000, 10233211/625000, 29459999/2000000⟩

def vTree104 : ResidualTree :=
  (.leaf vQuote104_000)

private theorem raw104 (pe : LegendreInputs.PrimeEstimates) : raw 32 104 (20344313/10000000) :=
  richPrice pe 32 104 _ (112/1) vTree104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote105_000 : ResidualQuote :=
  ⟨⟨169171580, 553, 99361701/5000000, 94732121/5000000, 189464239/10000000, 2495500, 524288/524287, 12217872183/500000000000000000000000000⟩, 84, 13361659, 164078997/10000000, 164079/10000, 29459999/2000000⟩

def vTree105 : ResidualTree :=
  (.leaf vQuote105_000)

private theorem raw105 (pe : LegendreInputs.PrimeEstimates) : raw 32 105 (2540579/1250000) :=
  richPrice pe 32 105 _ (112/1) vTree105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote106_000 : ResidualQuote :=
  ⟨⟨168194276, 551, 49690793/2500000, 5918947/312500, 189406301/10000000, 2495500, 524288/524287, 6180135101/250000000000000000000000000⟩, 84, 13834311, 82213311/5000000, 1315413/80000, 29459999/2000000⟩

def vTree106 : ResidualTree :=
  (.leaf vQuote106_000)

private theorem raw106 (pe : LegendreInputs.PrimeEstimates) : raw 32 106 (20300203/10000000) :=
  richPrice pe 32 106 _ (112/1) vTree106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote107_000 : ResidualQuote :=
  ⟨⟨166256573, 549, 198700751/10000000, 189290429/10000000, 94645213/5000000, 2495500, 524288/524287, 2530012897/100000000000000000000000000⟩, 84, 13995549, 82271249/5000000, 164542501/10000000, 29459999/2000000⟩

def vTree107 : ResidualTree :=
  (.leaf vQuote107_000)

private theorem raw107 (pe : LegendreInputs.PrimeEstimates) : raw 32 107 (2029629/1000000) :=
  richPrice pe 32 107 _ (112/1) vTree107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part8 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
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
end S9Reprice.Row33
