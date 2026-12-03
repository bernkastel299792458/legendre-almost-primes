import S9High.Raised33Budget
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote0_000 : ResidualQuote :=
  ⟨⟨385489313, 727, 189959287/10000000, 98850121/5000000, 197700239/10000000, 451350, 524288/524287, 434178219/500000000000000000000000000⟩, 84, 474823, 32676743/2500000, 5228279/400000, 65099991/5000000⟩

def vTree0 : ResidualTree :=
  (.leaf vQuote0_000)

private theorem raw0 (pe : LegendreInputs.PrimeEstimates) : raw 32 0 (2374941/1000000) :=
  richPrice pe 32 0 _ (112/1) vTree0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote1_000 : ResidualQuote :=
  ⟨⟨378846921, 723, 190088031/10000000, 197526429/10000000, 98763213/5000000, 451350, 524288/524287, 449536743/500000000000000000000000000⟩, 84, 491619, 1023864/78125, 26210919/2000000, 65099991/5000000⟩

def vTree1 : ResidualTree :=
  (.leaf vQuote1_000)

private theorem raw1 (pe : LegendreInputs.PrimeEstimates) : raw 32 1 (23695169/10000000) :=
  richPrice pe 32 1 _ (112/1) vTree1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote2_000 : ResidualQuote :=
  ⟨⟨397323564, 735, 5954663/312500, 198002617/10000000, 99001307/5000000, 451350, 524288/524287, 116359639/125000000000000000000000000⟩, 84, 509010, 32850557/2500000, 131402231/10000000, 65099991/5000000⟩

def vTree2 : ResidualTree :=
  (.leaf vQuote2_000)

private theorem raw2 (pe : LegendreInputs.PrimeEstimates) : raw 32 2 (11821561/5000000) :=
  richPrice pe 32 2 _ (112/1) vTree2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote3_000 : ResidualQuote :=
  ⟨⟨390477254, 730, 95337529/5000000, 49457201/2500000, 197828801/10000000, 451350, 524288/524287, 963805753/1000000000000000000000000000⟩, 84, 527015, 131749841/10000000, 32937461/2500000, 65099991/5000000⟩

def vTree3 : ResidualTree :=
  (.leaf vQuote3_000)

private theorem raw3 (pe : LegendreInputs.PrimeEstimates) : raw 32 3 (11795293/5000000) :=
  richPrice pe 32 3 _ (112/1) vTree3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote4_000 : ResidualQuote :=
  ⟨⟨409521117, 742, 1911359/100000, 6197031/312500, 198304989/10000000, 451350, 524288/524287, 249474801/250000000000000000000000000⟩, 84, 545658, 5283899/400000, 66048739/5000000, 65099991/5000000⟩

def vTree4 : ResidualTree :=
  (.leaf vQuote4_000)

private theorem raw4 (pe : LegendreInputs.PrimeEstimates) : raw 32 4 (5883597/2500000) :=
  richPrice pe 32 4 _ (112/1) vTree4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote5_000 : ResidualQuote :=
  ⟨⟨402464631, 738, 191258881/10000000, 198131179/10000000, 24766397/1250000, 545795, 524288/524287, 1033198669/1000000000000000000000000000⟩, 84, 564960, 132445101/10000000, 8277819/625000, 66049993/5000000⟩

def vTree5 : ResidualTree :=
  (.leaf vQuote5_000)

private theorem raw5 (pe : LegendreInputs.PrimeEstimates) : raw 32 5 (7337/3125) :=
  richPrice pe 32 5 _ (112/1) vTree5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote6_000 : ResidualQuote :=
  ⟨⟨422093127, 750, 191719389/10000000, 198607367/10000000, 49651841/2500000, 545795, 524288/524287, 1069746809/1000000000000000000000000000⟩, 84, 584945, 13279273/1000000, 132792733/10000000, 66049993/5000000⟩

def vTree6 : ResidualTree :=
  (.leaf vQuote6_000)

private theorem raw6 (pe : LegendreInputs.PrimeEstimates) : raw 32 6 (23422741/10000000) :=
  richPrice pe 32 6 _ (112/1) vTree6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote7_000 : ResidualQuote :=
  ⟨⟨414820012, 745, 95919761/5000000, 99216777/5000000, 198433551/10000000, 545795, 524288/524287, 276896949/250000000000000000000000000⟩, 84, 605636, 133140343/10000000, 66570173/5000000, 66049993/5000000⟩

def vTree7 : ResidualTree :=
  (.leaf vQuote7_000)

private theorem raw7 (pe : LegendreInputs.PrimeEstimates) : raw 32 7 (4674581/2000000) :=
  richPrice pe 32 7 _ (112/1) vTree7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote8_000 : ResidualQuote :=
  ⟨⟨407672220, 741, 191957137/10000000, 99129871/5000000, 198259739/10000000, 545795, 524288/524287, 1146767361/1000000000000000000000000000⟩, 84, 627060, 66743987/5000000, 133487977/10000000, 66049993/5000000⟩

def vTree8 : ResidualTree :=
  (.leaf vQuote8_000)

private theorem raw8 (pe : LegendreInputs.PrimeEstimates) : raw 32 8 (11661017/5000000) :=
  richPrice pe 32 8 _ (112/1) vTree8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote9_000 : ResidualQuote :=
  ⟨⟨400647593, 737, 48018059/2500000, 198085929/10000000, 99042963/5000000, 545795, 524288/524287, 237466571/200000000000000000000000000⟩, 84, 649242, 133835607/10000000, 13383561/1000000, 66049993/5000000⟩

def vTree9 : ResidualTree :=
  (.leaf vQuote9_000)

private theorem raw9 (pe : LegendreInputs.PrimeEstimates) : raw 32 9 (23267997/10000000) :=
  richPrice pe 32 9 _ (112/1) vTree9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote10_000 : ResidualQuote :=
  ⟨⟨422628998, 750, 96281349/5000000, 99310027/5000000, 198620051/10000000, 660003, 524288/524287, 1215170619/1000000000000000000000000000⟩, 84, 672208, 134183229/10000000, 2096613/156250, 26799999/2000000⟩

def vTree10 : ResidualTree :=
  (.leaf vQuote10_000)

private theorem raw10 (pe : LegendreInputs.PrimeEstimates) : raw 32 10 (23213947/10000000) :=
  richPrice pe 32 10 _ (112/1) vTree10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote11_000 : ResidualQuote :=
  ⟨⟨420187471, 748, 96334469/5000000, 198562117/10000000, 99281057/5000000, 660003, 524288/524287, 245866661/200000000000000000000000000⟩, 84, 687968, 5376599/400000, 67207489/5000000, 26799999/2000000⟩

def vTree11 : ResidualTree :=
  (.leaf vQuote11_000)

private theorem raw11 (pe : LegendreInputs.PrimeEstimates) : raw 32 11 (23176683/10000000) :=
  richPrice pe 32 11 _ (112/1) vTree11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part0 (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := [
  ⟨0,window (raw0 pe) (by decide +kernel)⟩,
  ⟨1,window (raw1 pe) (by decide +kernel)⟩,
  ⟨2,window (raw2 pe) (by decide +kernel)⟩,
  ⟨3,window (raw3 pe) (by decide +kernel)⟩,
  ⟨4,window (raw4 pe) (by decide +kernel)⟩,
  ⟨5,window (raw5 pe) (by decide +kernel)⟩,
  ⟨6,window (raw6 pe) (by decide +kernel)⟩,
  ⟨7,window (raw7 pe) (by decide +kernel)⟩,
  ⟨8,window (raw8 pe) (by decide +kernel)⟩,
  ⟨9,window (raw9 pe) (by decide +kernel)⟩,
  ⟨10,window (raw10 pe) (by decide +kernel)⟩,
  ⟨11,window (raw11 pe) (by decide +kernel)⟩]
#print axioms part0
end S9Reprice.Row33
