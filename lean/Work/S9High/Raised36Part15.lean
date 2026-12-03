import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote180_000 : ResidualQuote :=
  ⟨⟨528481194, 808, 21332493/1000000, 200855179/10000000, 25106897/1250000, 6452640, 524288/524287, 2851540839/1000000000000000000000000000⟩, 84, 230668862, 24070617/1250000, 192564939/10000000, 78399999/5000000⟩

def vTree180 : ResidualTree :=
  (.leaf vQuote180_000)

private theorem raw180 (pe : LegendreInputs.PrimeEstimates) : raw 35 180 (391287/200000) :=
  richPrice pe 35 180 _ (122/1) vTree180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote181_000 : ResidualQuote :=
  ⟨⟨518539702, 803, 42640377/2000000, 200665273/10000000, 20066527/1000000, 6452640, 524288/524287, 592385799/200000000000000000000000000⟩, 84, 239598459, 48236187/2500000, 192944751/10000000, 78399999/5000000⟩

def vTree181 : ResidualTree :=
  (.leaf vQuote181_000)

private theorem raw181 (pe : LegendreInputs.PrimeEstimates) : raw 35 181 (19553037/10000000) :=
  richPrice pe 35 181 _ (122/1) vTree181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote182_000 : ResidualQuote :=
  ⟨⟨508785224, 798, 213077089/10000000, 200475367/10000000, 50118841/2500000, 6452640, 524288/524287, 307659047/100000000000000000000000000⟩, 84, 248873737, 193324561/10000000, 48331141/2500000, 78399999/5000000⟩

def vTree182 : ResidualTree :=
  (.leaf vQuote182_000)

private theorem raw182 (pe : LegendreInputs.PrimeEstimates) : raw 35 182 (9770973/5000000) :=
  richPrice pe 35 182 _ (122/1) vTree182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote183_000 : ResidualQuote :=
  ⟨⟨499214242, 793, 212950547/10000000, 200285461/10000000, 100142729/5000000, 6452640, 524288/524287, 798922673/250000000000000000000000000⟩, 84, 258508076, 193704373/10000000, 24213047/1250000, 78399999/5000000⟩

def vTree183 : ResidualTree :=
  (.leaf vQuote183_000)

private theorem raw183 (pe : LegendreInputs.PrimeEstimates) : raw 35 183 (9765543/5000000) :=
  richPrice pe 35 183 _ (122/1) vTree183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote184_000 : ResidualQuote :=
  ⟨⟨489823303, 788, 26602783/1250000, 100047777/5000000, 200095551/10000000, 5336070, 524288/524287, 3319401493/1000000000000000000000000000⟩, 84, 268515378, 97042093/5000000, 194084189/10000000, 77449999/5000000⟩

def vTree184 : ResidualTree :=
  (.leaf vQuote184_000)

private theorem raw184 (pe : LegendreInputs.PrimeEstimates) : raw 35 184 (2440057/1250000) :=
  richPrice pe 35 184 _ (122/1) vTree184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote185_000 : ResidualQuote :=
  ⟨⟨480609022, 783, 106346123/5000000, 12494103/625000, 39981129/2000000, 5336070, 524288/524287, 861975339/250000000000000000000000000⟩, 84, 278910080, 97231999/5000000, 194464001/10000000, 77449999/5000000⟩

def vTree185 : ResidualTree :=
  (.leaf vQuote185_000)

private theorem raw185 (pe : LegendreInputs.PrimeEstimates) : raw 35 185 (19510049/10000000) :=
  richPrice pe 35 185 _ (122/1) vTree185 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote186_000 : ResidualQuote :=
  ⟨⟨477576276, 781, 212674523/10000000, 99921173/5000000, 199842343/10000000, 5336070, 524288/524287, 10911971/3125000000000000000000000⟩, 84, 289707179, 194843811/10000000, 97421907/5000000, 77449999/5000000⟩

def vTree186 : ResidualTree :=
  (.leaf vQuote186_000)

private theorem raw186 (pe : LegendreInputs.PrimeEstimates) : raw 35 186 (609153/312500) :=
  richPrice pe 35 186 _ (122/1) vTree186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote187_000 : ResidualQuote :=
  ⟨⟨471568075, 778, 1328583/62500, 99857871/5000000, 199715739/10000000, 5336070, 524288/524287, 143255027/40000000000000000000000000⟩, 84, 293398309, 38994083/2000000, 97485209/5000000, 77449999/5000000⟩

def vTree187 : ResidualTree :=
  (.leaf vQuote187_000)

private theorem raw187 (pe : LegendreInputs.PrimeEstimates) : raw 35 187 (9746517/5000000) :=
  richPrice pe 35 187 _ (122/1) vTree187 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote188_000 : ResidualQuote :=
  ⟨⟨462697200, 773, 106213513/5000000, 49881459/2500000, 199525833/10000000, 5336070, 524288/524287, 186000851/50000000000000000000000000⟩, 84, 300922253, 195223623/10000000, 97611813/5000000, 77449999/5000000⟩

def vTree188 : ResidualTree :=
  (.leaf vQuote188_000)

private theorem raw188 (pe : LegendreInputs.PrimeEstimates) : raw 35 188 (30453/15625) :=
  richPrice pe 35 188 _ (122/1) vTree188 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote189_000 : ResidualQuote :=
  ⟨⟨453993200, 768, 106145917/5000000, 199335929/10000000, 99667963/5000000, 5336070, 524288/524287, 1932012707/500000000000000000000000000⟩, 84, 312571483, 48900859/2500000, 195603439/10000000, 77449999/5000000⟩

def vTree189 : ResidualTree :=
  (.leaf vQuote189_000)

private theorem raw189 (pe : LegendreInputs.PrimeEstimates) : raw 35 189 (9740101/5000000) :=
  richPrice pe 35 189 _ (122/1) vTree189 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote190_000 : ResidualQuote :=
  ⟨⟨445452935, 763, 212154927/10000000, 199146023/10000000, 9957301/500000, 5336070, 524288/524287, 2006804313/500000000000000000000000000⟩, 84, 324671674, 12248953/625000, 195983251/10000000, 77449999/5000000⟩

def vTree190 : ResidualTree :=
  (.leaf vQuote190_000)

private theorem raw190 (pe : LegendreInputs.PrimeEstimates) : raw 35 190 (19470699/10000000) :=
  richPrice pe 35 190 _ (122/1) vTree190 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote191_000 : ResidualQuote :=
  ⟨⟨438412370, 759, 42408843/2000000, 198986707/10000000, 12436669/625000, 5336070, 524288/524287, 1042245617/250000000000000000000000000⟩, 84, 337240285, 196363061/10000000, 24545383/1250000, 77449999/5000000⟩

def vTree191 : ResidualTree :=
  (.leaf vQuote191_000)

private theorem raw191 (pe : LegendreInputs.PrimeEstimates) : raw 35 191 (486531/250000) :=
  richPrice pe 35 191 _ (122/1) vTree191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part15 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
  ⟨180,window (raw180 pe) (by decide +kernel)⟩,
  ⟨181,window (raw181 pe) (by decide +kernel)⟩,
  ⟨182,window (raw182 pe) (by decide +kernel)⟩,
  ⟨183,window (raw183 pe) (by decide +kernel)⟩,
  ⟨184,window (raw184 pe) (by decide +kernel)⟩,
  ⟨185,window (raw185 pe) (by decide +kernel)⟩,
  ⟨186,window (raw186 pe) (by decide +kernel)⟩,
  ⟨187,window (raw187 pe) (by decide +kernel)⟩,
  ⟨188,window (raw188 pe) (by decide +kernel)⟩,
  ⟨189,window (raw189 pe) (by decide +kernel)⟩,
  ⟨190,window (raw190 pe) (by decide +kernel)⟩,
  ⟨191,window (raw191 pe) (by decide +kernel)⟩]
#print axioms part15
end S9Reprice.Row36
