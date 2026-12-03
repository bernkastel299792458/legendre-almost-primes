import S9High.Raised36Budget
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote120_000 : ResidualQuote :=
  ⟨⟨1310496547, 1094, 54088233/2500000, 209936721/10000000, 104968359/5000000, 11409991, 524288/524287, 178780583/500000000000000000000000000⟩, 84, 29665823, 172055061/10000000, 21506883/1250000, 81249999/5000000⟩

def vTree120 : ResidualTree :=
  (.leaf vQuote120_000)

private theorem raw120 (pe : LegendreInputs.PrimeEstimates) : raw 35 120 (20508177/10000000) :=
  richPrice pe 35 120 _ (122/1) vTree120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote121_000 : ResidualQuote :=
  ⟨⟨1294009700, 1089, 216299169/10000000, 209810117/10000000, 104905057/5000000, 11409991, 524288/524287, 36673051/100000000000000000000000000⟩, 84, 30043792, 34436333/2000000, 43045417/2500000, 81249999/5000000⟩

def vTree121 : ResidualTree :=
  (.leaf vQuote121_000)

private theorem raw121 (pe : LegendreInputs.PrimeEstimates) : raw 35 121 (1281389/625000) :=
  richPrice pe 35 121 _ (122/1) vTree121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote122_000 : ResidualQuote :=
  ⟨⟨1269667515, 1082, 216236959/10000000, 209620211/10000000, 13101263/625000, 11409991, 524288/524287, 380927293/1000000000000000000000000000⟩, 84, 30814239, 172434873/10000000, 43108719/2500000, 81249999/5000000⟩

def vTree122 : ResidualTree :=
  (.leaf vQuote122_000)

private theorem raw122 (pe : LegendreInputs.PrimeEstimates) : raw 35 122 (20488153/10000000) :=
  richPrice pe 35 122 _ (122/1) vTree122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote123_000 : ResidualQuote :=
  ⟨⟨1245783242, 1076, 216211367/10000000, 6544697/312500, 209430301/10000000, 11409991, 524288/524287, 395673657/1000000000000000000000000000⟩, 84, 32007113, 86407343/5000000, 172814689/10000000, 81249999/5000000⟩

def vTree123 : ResidualTree :=
  (.leaf vQuote123_000)

private theorem raw123 (pe : LegendreInputs.PrimeEstimates) : raw 35 123 (10232089/5000000) :=
  richPrice pe 35 123 _ (122/1) vTree123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote124_000 : ResidualQuote :=
  ⟨⟨1222348266, 1069, 54045923/2500000, 104620199/5000000, 41848079/2000000, 11409991, 524288/524287, 2568693/6250000000000000000000000⟩, 84, 33246164, 86597249/5000000, 173194501/10000000, 81249999/5000000⟩

def vTree124 : ResidualTree :=
  (.leaf vQuote124_000)

private theorem raw124 (pe : LegendreInputs.PrimeEstimates) : raw 35 124 (20440497/10000000) :=
  richPrice pe 35 124 _ (122/1) vTree124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote125_000 : ResidualQuote :=
  ⟨⟨1199354136, 1062, 216153943/10000000, 52262623/2500000, 209050489/10000000, 11409991, 524288/524287, 426901059/1000000000000000000000000000⟩, 84, 34533182, 173574311/10000000, 86787157/5000000, 81249999/5000000⟩

def vTree125 : ResidualTree :=
  (.leaf vQuote125_000)

private theorem raw125 (pe : LegendreInputs.PrimeEstimates) : raw 35 125 (4083423/2000000) :=
  richPrice pe 35 125 _ (122/1) vTree125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote126_000 : ResidualQuote :=
  ⟨⟨1176792559, 1055, 108061063/5000000, 104430293/5000000, 208860583/10000000, 11409991, 524288/524287, 443427149/1000000000000000000000000000⟩, 84, 35870022, 173954123/10000000, 86977063/5000000, 81249999/5000000⟩

def vTree126 : ResidualTree :=
  (.leaf vQuote126_000)

private theorem raw126 (pe : LegendreInputs.PrimeEstimates) : raw 35 126 (10197011/5000000) :=
  richPrice pe 35 126 _ (122/1) vTree126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote127_000 : ResidualQuote :=
  ⟨⟨1154655397, 1049, 27011031/1250000, 208670679/10000000, 52167669/2500000, 11409991, 524288/524287, 14393531/31250000000000000000000000⟩, 84, 37258613, 34866787/2000000, 87166969/5000000, 81249999/5000000⟩

def vTree127 : ResidualTree :=
  (.leaf vQuote127_000)

private theorem raw127 (pe : LegendreInputs.PrimeEstimates) : raw 35 127 (20371219/10000000) :=
  richPrice pe 35 127 _ (122/1) vTree127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote128_000 : ResidualQuote :=
  ⟨⟨1132934667, 1042, 216052319/10000000, 208480773/10000000, 20848077/1000000, 11409991, 524288/524287, 119605839/250000000000000000000000000⟩, 84, 38700960, 43678437/2500000, 174713751/10000000, 81249999/5000000⟩

def vTree128 : ResidualTree :=
  (.leaf vQuote128_000)

private theorem raw128 (pe : LegendreInputs.PrimeEstimates) : raw 35 128 (5087207/2500000) :=
  richPrice pe 35 128 _ (122/1) vTree128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote129_000 : ResidualQuote :=
  ⟨⟨1111622536, 1035, 216014343/10000000, 208290867/10000000, 13018179/625000, 11409991, 524288/524287, 99388793/200000000000000000000000000⟩, 84, 40199142, 175093561/10000000, 43773391/2500000, 81249999/5000000⟩

def vTree129 : ResidualTree :=
  (.leaf vQuote129_000)

private theorem raw129 (pe : LegendreInputs.PrimeEstimates) : raw 35 129 (2540821/1250000) :=
  richPrice pe 35 129 _ (122/1) vTree129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote130_000 : ResidualQuote :=
  ⟨⟨1090711316, 1029, 21597433/1000000, 208100961/10000000, 104050479/5000000, 11409991, 524288/524287, 516181539/1000000000000000000000000000⟩, 84, 41755322, 175473373/10000000, 5483543/312500, 81249999/5000000⟩

def vTree130 : ResidualTree :=
  (.leaf vQuote130_000)

private theorem raw130 (pe : LegendreInputs.PrimeEstimates) : raw 35 130 (5076149/2500000) :=
  richPrice pe 35 130 _ (122/1) vTree130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote131_000 : ResidualQuote :=
  ⟨⟨1070193467, 1022, 53983071/2500000, 103955527/5000000, 207911051/10000000, 11409991, 524288/524287, 536163833/1000000000000000000000000000⟩, 84, 43371743, 87926593/5000000, 175853189/10000000, 81249999/5000000⟩

def vTree131 : ResidualTree :=
  (.leaf vQuote131_000)

private theorem raw131 (pe : LegendreInputs.PrimeEstimates) : raw 35 131 (2028291/1000000) :=
  richPrice pe 35 131 _ (122/1) vTree131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part10 (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := [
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
end S9Reprice.Row36
