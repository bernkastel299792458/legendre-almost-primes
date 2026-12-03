import S9High.Raised31Budget
namespace S9Reprice.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote0_000 : ResidualQuote :=
  ⟨⟨135337857, 513, 1283524/78125, 3744657/200000, 187232847/10000000, 26108, 524288/524287, 3178950657/1000000000000000000000000000⟩, 73, 31570, 12949953/1250000, 103599627/10000000, 101699969/10000000⟩

private def vQuote0_001 : ResidualQuote :=
  ⟨⟨222012728, 605, 168389893/10000000, 96091227/5000000, 192182451/10000000, 38177, 524288/524287, 295329371/250000000000000000000000000⟩, 84, 40903, 21237917/2000000, 26547397/2500000, 26374971/2500000⟩

def vTree0 : ResidualTree :=
  (.split
    (.leaf vQuote0_000)
    (.leaf vQuote0_001))

private theorem raw0 (pe : LegendreInputs.PrimeEstimates) : raw 30 0 (27344273/10000000) :=
  richPrice pe 30 0 _ (105/1) vTree0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote1_000 : ResidualQuote :=
  ⟨⟨132448112, 509, 164635199/10000000, 187017017/10000000, 93508507/5000000, 31571, 524288/524287, 3319180207/1000000000000000000000000000⟩, 73, 32962, 20806221/2000000, 26007777/2500000, 103599941/10000000⟩

private def vQuote1_001 : ResidualQuote :=
  ⟨⟨217155089, 601, 168742099/10000000, 7678449/400000, 95980611/5000000, 38177, 524288/524287, 1234759433/1000000000000000000000000000⟩, 84, 42754, 106632179/10000000, 53316091/5000000, 26374971/2500000⟩

def vTree1 : ResidualTree :=
  (.split
    (.leaf vQuote1_000)
    (.leaf vQuote1_001))

private theorem raw1 (pe : LegendreInputs.PrimeEstimates) : raw 30 1 (27246671/10000000) :=
  richPrice pe 30 1 _ (105/1) vTree1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote2_000 : ResidualQuote :=
  ⟨⟨129620069, 506, 164973719/10000000, 186801183/10000000, 9340059/500000, 31571, 524288/524287, 3465595549/1000000000000000000000000000⟩, 73, 34416, 104462767/10000000, 10446277/1000000, 103599941/10000000⟩

private def vQuote2_001 : ResidualQuote :=
  ⟨⟨212403736, 596, 8454411/500000, 47934999/2500000, 191739993/10000000, 38177, 524288/524287, 1290619059/1000000000000000000000000000⟩, 84, 44688, 107074601/10000000, 26768651/2500000, 26374971/2500000⟩

def vTree2 : ResidualTree :=
  (.split
    (.leaf vQuote2_000)
    (.leaf vQuote2_001))

private theorem raw2 (pe : LegendreInputs.PrimeEstimates) : raw 30 2 (13573903/5000000) :=
  richPrice pe 30 2 _ (105/1) vTree2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote3_000 : ResidualQuote :=
  ⟨⟨126852411, 502, 165306733/10000000, 3731707/200000, 186585347/10000000, 31571, 524288/524287, 72369391/20000000000000000000000000⟩, 73, 35935, 104894669/10000000, 6555917/625000, 103599941/10000000⟩

private def vQuote3_001 : ResidualQuote :=
  ⟨⟨207756343, 592, 84714289/5000000, 191518767/10000000, 47879691/2500000, 46166, 524288/524287, 1349005733/1000000000000000000000000000⟩, 84, 46710, 53758567/5000000, 107517137/10000000, 107399987/10000000⟩

def vTree3 : ResidualTree :=
  (.split
    (.leaf vQuote3_000)
    (.leaf vQuote3_001))

private theorem raw3 (pe : LegendreInputs.PrimeEstimates) : raw 30 3 (13513717/5000000) :=
  richPrice pe 30 3 _ (105/1) vTree3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote4_000 : ResidualQuote :=
  ⟨⟨124143848, 498, 33126761/2000000, 186369517/10000000, 93184757/5000000, 31571, 524288/524287, 3778087113/1000000000000000000000000000⟩, 73, 37520, 105326293/10000000, 13165787/1250000, 103599941/10000000⟩

private def vQuote4_001 : ResidualQuote :=
  ⟨⟨203210634, 587, 10610189/625000, 95648769/5000000, 38259507/2000000, 48509, 524288/524287, 705016889/500000000000000000000000000⟩, 84, 48823, 53979783/5000000, 107959569/10000000, 21579009/2000000⟩

def vTree4 : ResidualTree :=
  (.split
    (.leaf vQuote4_000)
    (.leaf vQuote4_001))

private theorem raw4 (pe : LegendreInputs.PrimeEstimates) : raw 30 4 (13462449/5000000) :=
  richPrice pe 30 4 _ (105/1) vTree4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote5_000 : ResidualQuote :=
  ⟨⟨121493119, 495, 165955267/10000000, 186153683/10000000, 2326921/125000, 38177, 524288/524287, 394474571/100000000000000000000000000⟩, 73, 39175, 105757939/10000000, 52878971/5000000, 26374971/2500000⟩

private def vQuote5_001 : ResidualQuote :=
  ⟨⟨198764385, 583, 8504589/500000, 47769077/2500000, 38215261/2000000, 48509, 524288/524287, 46056959/31250000000000000000000000⟩, 84, 51032, 677513/62500, 108402083/10000000, 21579009/2000000⟩

def vTree5 : ResidualTree :=
  (.split
    (.leaf vQuote5_000)
    (.leaf vQuote5_001))

private theorem raw5 (pe : LegendreInputs.PrimeEstimates) : raw 30 5 (3353599/1250000) :=
  richPrice pe 30 5 _ (105/1) vTree5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote6_000 : ResidualQuote :=
  ⟨⟨118898988, 491, 41567787/2500000, 3718757/200000, 185937847/10000000, 38177, 524288/524287, 823751187/200000000000000000000000000⟩, 73, 40903, 21237917/2000000, 26547397/2500000, 26374971/2500000⟩

private def vQuote6_001 : ResidualQuote :=
  ⟨⟨194415421, 579, 170414659/10000000, 190855079/10000000, 47713769/2500000, 48509, 524288/524287, 1540497363/1000000000000000000000000000⟩, 84, 53340, 850347/78125, 108844419/10000000, 21579009/2000000⟩

def vTree6 : ResidualTree :=
  (.split
    (.leaf vQuote6_000)
    (.leaf vQuote6_001))

private theorem raw6 (pe : LegendreInputs.PrimeEstimates) : raw 30 6 (26732359/10000000) :=
  richPrice pe 30 6 _ (105/1) vTree6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote7_000 : ResidualQuote :=
  ⟨⟨117622769, 489, 10413783/625000, 185829933/10000000, 18582993/1000000, 38177, 524288/524287, 4208618697/1000000000000000000000000000⟩, 73, 42708, 53310707/5000000, 106621417/10000000, 26374971/2500000⟩

private def vQuote7_001 : ResidualQuote :=
  ⟨⟨192276753, 577, 170771897/10000000, 38148893/2000000, 95372231/5000000, 48509, 524288/524287, 157495743/100000000000000000000000000⟩, 84, 55753, 109286863/10000000, 54643433/5000000, 21579009/2000000⟩

def vTree7 : ResidualTree :=
  (.split
    (.leaf vQuote7_000)
    (.leaf vQuote7_001))

private theorem raw7 (pe : LegendreInputs.PrimeEstimates) : raw 30 7 (832083/312500) :=
  richPrice pe 30 7 _ (105/1) vTree7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote8_000 : ResidualQuote :=
  ⟨⟨116360248, 488, 41693443/2500000, 185722017/10000000, 92861007/5000000, 38177, 524288/524287, 26877763/6250000000000000000000000⟩, 73, 43639, 13354633/1250000, 106837067/10000000, 26374971/2500000⟩

private def vQuote8_001 : ResidualQuote :=
  ⟨⟨190161611, 575, 170928871/10000000, 3812677/200000, 190633847/10000000, 55826, 524288/524287, 1610188351/1000000000000000000000000000⟩, 84, 57001, 109508239/10000000, 54754121/5000000, 27324987/2500000⟩

def vTree8 : ResidualTree :=
  (.split
    (.leaf vQuote8_000)
    (.leaf vQuote8_001))

private theorem raw8 (pe : LegendreInputs.PrimeEstimates) : raw 30 8 (26570949/10000000) :=
  richPrice pe 30 8 _ (105/1) vTree8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote9_000 : ResidualQuote :=
  ⟨⟨113875714, 484, 166886547/10000000, 185506183/10000000, 9275309/500000, 38177, 524288/524287, 4490142747/1000000000000000000000000000⟩, 73, 44592, 13381637/1250000, 107053099/10000000, 26374971/2500000⟩

private def vQuote9_001 : ResidualQuote :=
  ⟨⟨186000875, 570, 171043793/10000000, 190412621/10000000, 95206309/5000000, 55826, 524288/524287, 1683032109/1000000000000000000000000000⟩, 84, 58276, 21945891/2000000, 54864729/5000000, 27324987/2500000⟩

def vTree9 : ResidualTree :=
  (.split
    (.leaf vQuote9_000)
    (.leaf vQuote9_001))

private theorem raw9 (pe : LegendreInputs.PrimeEstimates) : raw 30 9 (26525037/10000000) :=
  richPrice pe 30 9 _ (105/1) vTree9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote10_000 : ResidualQuote :=
  ⟨⟨111444231, 481, 6687439/400000, 3705807/200000, 185290347/10000000, 46166, 524288/524287, 468821147/100000000000000000000000000⟩, 73, 46559, 21496951/2000000, 53742379/5000000, 107399987/10000000⟩

private def vQuote10_001 : ResidualQuote :=
  ⟨⟨181931176, 566, 21432029/1250000, 5943481/312500, 190191389/10000000, 55826, 524288/524287, 1759171267/1000000000000000000000000000⟩, 84, 60912, 110171853/10000000, 6885741/625000, 27324987/2500000⟩

def vTree10 : ResidualTree :=
  (.split
    (.leaf vQuote10_000)
    (.leaf vQuote10_001))

private theorem raw10 (pe : LegendreInputs.PrimeEstimates) : raw 30 10 (6601399/2500000) :=
  richPrice pe 30 10 _ (105/1) vTree10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote11_000 : ResidualQuote :=
  ⟨⟨109064665, 477, 167479869/10000000, 185074517/10000000, 92537257/5000000, 48509, 524288/524287, 4895017381/1000000000000000000000000000⟩, 73, 48612, 21583251/2000000, 53958129/5000000, 21579009/2000000⟩

private def vQuote11_001 : ResidualQuote :=
  ⟨⟨177950522, 562, 85877441/5000000, 189970163/10000000, 2374627/125000, 55826, 524288/524287, 367750981/200000000000000000000000000⟩, 84, 63668, 27653593/2500000, 176983/16000, 27324987/2500000⟩

def vTree11 : ResidualTree :=
  (.split
    (.leaf vQuote11_000)
    (.leaf vQuote11_001))

private theorem raw11 (pe : LegendreInputs.PrimeEstimates) : raw 30 11 (26311893/10000000) :=
  richPrice pe 30 11 _ (105/1) vTree11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part0 (pe : LegendreInputs.PrimeEstimates) : List (Entry 30 prices pe) := [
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
end S9Reprice.Row31
