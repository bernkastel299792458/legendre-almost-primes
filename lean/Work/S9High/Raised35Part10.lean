import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote120_000 : ResidualQuote :=
  ⟨⟨505409868, 796, 41784269/2000000, 50102201/2500000, 200408801/10000000, 6452640, 524288/524287, 1202000573/500000000000000000000000000⟩, 84, 26676336, 170992873/10000000, 42748219/2500000, 78399999/5000000⟩

def vTree120 : ResidualTree :=
  (.leaf vQuote120_000)

private theorem raw120 (pe : LegendreInputs.PrimeEstimates) : raw 34 120 (10240383/5000000) :=
  richPrice pe 34 120 _ (118/1) vTree120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote121_000 : ResidualQuote :=
  ⟨⟨502328403, 794, 208937551/10000000, 1565216/78125, 40069529/2000000, 6452640, 524288/524287, 608396411/250000000000000000000000000⟩, 84, 27336953, 85618749/5000000, 171237501/10000000, 78399999/5000000⟩

def vTree121 : ResidualTree :=
  (.leaf vQuote121_000)

private theorem raw121 (pe : LegendreInputs.PrimeEstimates) : raw 34 121 (10232243/5000000) :=
  richPrice pe 34 121 _ (118/1) vTree121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote122_000 : ResidualQuote :=
  ⟨⟨526318857, 807, 52331853/2500000, 200814179/10000000, 6275443/312500, 5336070, 524288/524287, 2524541579/1000000000000000000000000000⟩, 84, 27673372, 171359811/10000000, 85679907/5000000, 77449999/5000000⟩

def vTree122 : ResidualTree :=
  (.leaf vQuote122_000)

private theorem raw122 (pe : LegendreInputs.PrimeEstimates) : raw 34 122 (5115601/2500000) :=
  richPrice pe 34 122 _ (118/1) vTree122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote123_000 : ResidualQuote :=
  ⟨⟨516750593, 802, 209280697/10000000, 200630711/10000000, 50157677/2500000, 5336070, 524288/524287, 1309448509/500000000000000000000000000⟩, 84, 28707672, 42931687/2500000, 171726751/10000000, 77449999/5000000⟩

def vTree123 : ResidualTree :=
  (.leaf vQuote123_000)

private theorem raw123 (pe : LegendreInputs.PrimeEstimates) : raw 34 123 (10220967/5000000) :=
  richPrice pe 34 123 _ (118/1) vTree123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote124_000 : ResidualQuote :=
  ⟨⟨507356276, 797, 104616027/5000000, 100223621/5000000, 200447239/10000000, 5336070, 524288/524287, 2716779017/1000000000000000000000000000⟩, 84, 29780629, 86046843/5000000, 172093689/10000000, 77449999/5000000⟩

def vTree124 : ResidualTree :=
  (.leaf vQuote124_000)

private theorem raw124 (pe : LegendreInputs.PrimeEstimates) : raw 34 124 (10210867/5000000) :=
  richPrice pe 34 124 _ (118/1) vTree124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote125_000 : ResidualQuote :=
  ⟨⟨498132744, 792, 20918149/1000000, 200263773/10000000, 20026377/1000000, 5336070, 524288/524287, 1409159691/500000000000000000000000000⟩, 84, 30893688, 172460623/10000000, 86230313/5000000, 77449999/5000000⟩

def vTree125 : ResidualTree :=
  (.leaf vQuote125_000)

private theorem raw125 (pe : LegendreInputs.PrimeEstimates) : raw 34 125 (20401803/10000000) :=
  richPrice pe 34 125 _ (118/1) vTree125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote126_000 : ResidualQuote :=
  ⟨⟨489076892, 787, 209129013/10000000, 12505019/625000, 200080301/10000000, 5336070, 524288/524287, 2923654847/1000000000000000000000000000⟩, 84, 32048348, 4320689/250000, 172827563/10000000, 77449999/5000000⟩

def vTree126 : ResidualTree :=
  (.leaf vQuote126_000)

private theorem raw126 (pe : LegendreInputs.PrimeEstimates) : raw 34 126 (1019107/500000) :=
  richPrice pe 34 126 _ (118/1) vTree126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote127_000 : ResidualQuote :=
  ⟨⟨480185672, 783, 209074629/10000000, 49974209/2500000, 199896833/10000000, 5336070, 524288/524287, 1516463627/500000000000000000000000000⟩, 84, 33246164, 86597249/5000000, 173194501/10000000, 77449999/5000000⟩

def vTree127 : ResidualTree :=
  (.leaf vQuote127_000)

private theorem raw127 (pe : LegendreInputs.PrimeEstimates) : raw 34 127 (20362741/10000000) :=
  richPrice pe 34 127 _ (118/1) vTree127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote128_000 : ResidualQuote :=
  ⟨⟨477257998, 781, 26139293/1250000, 199835679/10000000, 49958919/2500000, 5336070, 524288/524287, 3070251541/1000000000000000000000000000⟩, 84, 34488749, 43390359/2500000, 173561439/10000000, 77449999/5000000⟩

def vTree128 : ResidualTree :=
  (.leaf vQuote128_000)

private theorem raw128 (pe : LegendreInputs.PrimeEstimates) : raw 34 128 (1016923/500000) :=
  richPrice pe 34 128 _ (118/1) vTree128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote129_000 : ResidualQuote :=
  ⟨⟨471456090, 778, 209047231/10000000, 199713367/10000000, 49928341/2500000, 5336070, 524288/524287, 3146283747/1000000000000000000000000000⟩, 84, 34913180, 43420937/2500000, 173683751/10000000, 77449999/5000000⟩

def vTree129 : ResidualTree :=
  (.leaf vQuote129_000)

private theorem raw129 (pe : LegendreInputs.PrimeEstimates) : raw 34 129 (10167357/5000000) :=
  richPrice pe 34 129 _ (118/1) vTree129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote130_000 : ResidualQuote :=
  ⟨⟨462885209, 773, 41792033/2000000, 99764949/5000000, 39905979/2000000, 5336070, 524288/524287, 326387697/100000000000000000000000000⟩, 84, 35777775, 173928373/10000000, 21741047/1250000, 77449999/5000000⟩

def vTree130 : ResidualTree :=
  (.leaf vQuote130_000)

private theorem raw130 (pe : LegendreInputs.PrimeEstimates) : raw 34 130 (20324769/10000000) :=
  richPrice pe 34 130 _ (118/1) vTree130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote131_000 : ResidualQuote :=
  ⟨⟨454470143, 768, 208900099/10000000, 199346429/10000000, 99673213/5000000, 5336070, 524288/524287, 3385865273/1000000000000000000000000000⟩, 84, 37114980, 174295311/10000000, 87147657/5000000, 77449999/5000000⟩

def vTree131 : ResidualTree :=
  (.leaf vQuote131_000)

private theorem raw131 (pe : LegendreInputs.PrimeEstimates) : raw 34 131 (10153089/5000000) :=
  richPrice pe 34 131 _ (118/1) vTree131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part10 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
  ⟨120,window (raw120 pe) (by decide +kernel)⟩,
  ⟨121,window (raw121 pe) (by decide +kernel)⟩,
  ⟨122,window (raw122 pe) (by decide +kernel)⟩,
  ⟨123,window (raw123 pe) (by decide +kernel)⟩,
  ⟨124,window (raw124 pe) (by decide +kernel)⟩,
  ⟨125,window (raw125 pe) (by decide +kernel)⟩,
  ⟨126,window (raw126 pe) (by decide +kernel)⟩,
  ⟨127,window (raw127 pe) (by decide +kernel)⟩,
  ⟨128,window (raw128 pe) (by decide +kernel)⟩,
  ⟨129,window (raw129 pe) (by decide +kernel)⟩,
  ⟨130,window (raw130 pe) (by decide +kernel)⟩,
  ⟨131,window (raw131 pe) (by decide +kernel)⟩]
#print axioms part10
end S9Reprice.Row35
