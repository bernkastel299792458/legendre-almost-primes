import S9High.Raised35Budget
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote48_000 : ResidualQuote :=
  ⟨⟨1218222181, 1068, 205470551/10000000, 104603293/5000000, 209206583/10000000, 2063677, 524288/524287, 108005953/500000000000000000000000000⟩, 84, 2367865, 146774991/10000000, 73387497/5000000, 72699999/5000000⟩

def vTree48 : ResidualTree :=
  (.leaf vQuote48_000)

private theorem raw48 (pe : LegendreInputs.PrimeEstimates) : raw 34 48 (22575377/10000000) :=
  richPrice pe 34 48 _ (118/1) vTree48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote49_000 : ResidualQuote :=
  ⟨⟨1196075394, 1061, 205557777/10000000, 209023117/10000000, 104511557/5000000, 2063677, 524288/524287, 22408541/100000000000000000000000000⟩, 84, 2456365, 14714193/1000000, 147141933/10000000, 72699999/5000000⟩

def vTree49 : ResidualTree :=
  (.leaf vQuote49_000)

private theorem raw49 (pe : LegendreInputs.PrimeEstimates) : raw 34 49 (22530267/10000000) :=
  richPrice pe 34 49 _ (118/1) vTree49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote50_000 : ResidualQuote :=
  ⟨⟨1253198167, 1078, 206019011/10000000, 13093103/625000, 41897929/2000000, 2495500, 524288/524287, 29057583/125000000000000000000000000⟩, 84, 2548172, 73754433/5000000, 147508869/10000000, 29459999/2000000⟩

def vTree50 : ResidualTree :=
  (.leaf vQuote50_000)

private theorem raw50 (pe : LegendreInputs.PrimeEstimates) : raw 34 50 (11242057/5000000) :=
  richPrice pe 34 50 _ (118/1) vTree50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote51_000 : ResidualQuote :=
  ⟨⟨1230415531, 1071, 41220691/2000000, 209306179/10000000, 3270409/156250, 2495500, 524288/524287, 120574473/500000000000000000000000000⟩, 84, 2643411, 29575161/2000000, 4621119/312500, 29459999/2000000⟩

def vTree51 : ResidualTree :=
  (.leaf vQuote51_000)

private theorem raw51 (pe : LegendreInputs.PrimeEstimates) : raw 34 51 (22440493/10000000) :=
  richPrice pe 34 51 _ (118/1) vTree51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote52_000 : ResidualQuote :=
  ⟨⟨1208047074, 1065, 51546361/2500000, 209122711/10000000, 52280677/2500000, 2495500, 524288/524287, 125080977/500000000000000000000000000⟩, 84, 2742209, 74121371/5000000, 29648549/2000000, 29459999/2000000⟩

def vTree52 : ResidualTree :=
  (.leaf vQuote52_000)

private theorem raw52 (pe : LegendreInputs.PrimeEstimates) : raw 34 52 (22399339/10000000) :=
  richPrice pe 34 52 _ (118/1) vTree52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote53_000 : ResidualQuote :=
  ⟨⟨1186085266, 1058, 51566247/2500000, 104469621/5000000, 208939239/10000000, 2495500, 524288/524287, 129755913/500000000000000000000000000⟩, 84, 2844700, 1857621/125000, 148609683/10000000, 29459999/2000000⟩

def vTree53 : ResidualTree :=
  (.leaf vQuote53_000)

private theorem raw53 (pe : LegendreInputs.PrimeEstimates) : raw 34 53 (22354507/10000000) :=
  richPrice pe 34 53 _ (118/1) vTree53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote54_000 : ResidualQuote :=
  ⟨⟨1171666322, 1054, 206378231/10000000, 208816929/10000000, 104408463/5000000, 2495500, 524288/524287, 265938419/1000000000000000000000000000⟩, 84, 2951022, 7448831/500000, 148976623/10000000, 29459999/2000000⟩

def vTree54 : ResidualTree :=
  (.leaf vQuote54_000)

private theorem raw54 (pe : LegendreInputs.PrimeEstimates) : raw 34 54 (22310193/10000000) :=
  richPrice pe 34 54 _ (118/1) vTree54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote55_000 : ResidualQuote :=
  ⟨⟨1164522716, 1052, 103232337/5000000, 208755773/10000000, 20875577/1000000, 3017683, 524288/524287, 16825697/62500000000000000000000000⟩, 84, 3024101, 149221243/10000000, 74610623/5000000, 149199997/10000000⟩

def vTree55 : ResidualTree :=
  (.leaf vQuote55_000)

private theorem raw55 (pe : LegendreInputs.PrimeEstimates) : raw 34 55 (11139301/5000000) :=
  richPrice pe 34 55 _ (118/1) vTree55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote56_000 : ResidualQuote :=
  ⟨⟨1143352164, 1045, 103208391/5000000, 13035769/625000, 208572301/10000000, 3017683, 524288/524287, 279272993/1000000000000000000000000000⟩, 84, 3061317, 37335889/2500000, 149343559/10000000, 149199997/10000000⟩

def vTree56 : ResidualTree :=
  (.leaf vQuote56_000)

private theorem raw56 (pe : LegendreInputs.PrimeEstimates) : raw 34 56 (22266951/10000000) :=
  richPrice pe 34 56 _ (118/1) vTree56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote57_000 : ResidualQuote :=
  ⟨⟨1197956953, 1062, 206876517/10000000, 52259709/2500000, 209038833/10000000, 3017683, 524288/524287, 289710899/1000000000000000000000000000⟩, 84, 3175735, 29942099/2000000, 74855249/5000000, 149199997/10000000⟩

def vTree57 : ResidualTree :=
  (.leaf vQuote57_000)

private theorem raw57 (pe : LegendreInputs.PrimeEstimates) : raw 34 57 (22226711/10000000) :=
  richPrice pe 34 57 _ (118/1) vTree57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote58_000 : ResidualQuote :=
  ⟨⟨1176178580, 1055, 41389703/2000000, 208855367/10000000, 52213841/2500000, 3017683, 524288/524287, 300538923/1000000000000000000000000000⟩, 84, 3294429, 150077433/10000000, 37519359/2500000, 149199997/10000000⟩

def vTree58 : ResidualTree :=
  (.leaf vQuote58_000)

private theorem raw58 (pe : LegendreInputs.PrimeEstimates) : raw 34 58 (11093733/5000000) :=
  richPrice pe 34 58 _ (118/1) vTree58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote59_000 : ResidualQuote :=
  ⟨⟨1154796129, 1049, 41403623/2000000, 104335949/5000000, 41734379/2000000, 3017683, 524288/524287, 608929/1953125000000000000000000⟩, 84, 3417559, 15044437/1000000, 150444373/10000000, 149199997/10000000⟩

def vTree59 : ResidualTree :=
  (.leaf vQuote59_000)

private theorem raw59 (pe : LegendreInputs.PrimeEstimates) : raw 34 59 (22144673/10000000) :=
  richPrice pe 34 59 _ (118/1) vTree59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part4 (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := [
  ⟨48,window (raw48 pe) (by decide +kernel)⟩,
  ⟨49,window (raw49 pe) (by decide +kernel)⟩,
  ⟨50,window (raw50 pe) (by decide +kernel)⟩,
  ⟨51,window (raw51 pe) (by decide +kernel)⟩,
  ⟨52,window (raw52 pe) (by decide +kernel)⟩,
  ⟨53,window (raw53 pe) (by decide +kernel)⟩,
  ⟨54,window (raw54 pe) (by decide +kernel)⟩,
  ⟨55,window (raw55 pe) (by decide +kernel)⟩,
  ⟨56,window (raw56 pe) (by decide +kernel)⟩,
  ⟨57,window (raw57 pe) (by decide +kernel)⟩,
  ⟨58,window (raw58 pe) (by decide +kernel)⟩,
  ⟨59,window (raw59 pe) (by decide +kernel)⟩]
#print axioms part4
end S9Reprice.Row35
