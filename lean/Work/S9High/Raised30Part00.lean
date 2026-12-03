import S9High.Raised30Budget
namespace S9Reprice.Row30
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
private def vQuote0_000 : ResidualQuote :=
  ⟨⟨41259001, 345, 77226163/5000000, 876769/50000, 175353797/10000000, 14764, 524288/524287, 34204634959/1000000000000000000000000000⟩, 69, 16955, 97383179/10000000, 48691591/5000000, 95999469/10000000⟩

private def vQuote0_001 : ResidualQuote :=
  ⟨⟨74725529, 421, 159371961/10000000, 7251733/400000, 90646661/5000000, 22630, 524288/524287, 130345003/12500000000000000000000000⟩, 79, 23136, 2009829/200000, 100491453/10000000, 25067579/2500000⟩

def vTree0 : ResidualTree :=
  (.split
    (.leaf vQuote0_000)
    (.leaf vQuote0_001))

private theorem raw0 (pe : LegendreInputs.PrimeEstimates) : raw 29 0 (1365677/500000) :=
  richPrice pe 29 0 _ (100/1) vTree0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote1_000 : ResidualQuote :=
  ⟨⟨40430359, 343, 77389001/5000000, 175150917/10000000, 87575457/5000000, 14764, 524288/524287, 17810544083/500000000000000000000000000⟩, 69, 17657, 48894437/5000000, 97788877/10000000, 95999469/10000000⟩

private def vQuote1_001 : ResidualQuote :=
  ⟨⟨73177351, 418, 31941369/2000000, 181083967/10000000, 45270991/2500000, 22630, 524288/524287, 2718372799/250000000000000000000000000⟩, 79, 24125, 50455019/5000000, 100910041/10000000, 25067579/2500000⟩

def vTree1 : ResidualTree :=
  (.split
    (.leaf vQuote1_000)
    (.leaf vQuote1_001))

private theorem raw1 (pe : LegendreInputs.PrimeEstimates) : raw 29 1 (27201861/10000000) :=
  richPrice pe 29 1 _ (100/1) vTree1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote2_000 : ResidualQuote :=
  ⟨⟨39618359, 340, 31019639/2000000, 174948033/10000000, 17494803/1000000, 17854, 524288/524287, 1483847933/40000000000000000000000000⟩, 69, 18388, 49097267/5000000, 98194537/10000000, 97899827/10000000⟩

private def vQuote2_001 : ResidualQuote :=
  ⟨⟨71661248, 415, 160036387/10000000, 11304663/625000, 36174921/2000000, 22630, 524288/524287, 5669224369/500000000000000000000000000⟩, 79, 25157, 101328913/10000000, 25332229/2500000, 25067579/2500000⟩

def vTree2 : ResidualTree :=
  (.split
    (.leaf vQuote2_000)
    (.leaf vQuote2_001))

private theorem raw2 (pe : LegendreInputs.PrimeEstimates) : raw 29 2 (5422243/2000000) :=
  richPrice pe 29 2 _ (100/1) vTree2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote3_000 : ResidualQuote :=
  ⟨⟨38822667, 338, 155413347/10000000, 3494903/200000, 174745147/10000000, 17854, 524288/524287, 3863239449/100000000000000000000000000⟩, 69, 19150, 49300289/5000000, 98600581/10000000, 97899827/10000000⟩

private def vQuote3_001 : ResidualQuote :=
  ⟨⟨70176556, 412, 40090077/2500000, 722661/40000, 180665247/10000000, 26108, 524288/524287, 11823288167/1000000000000000000000000000⟩, 79, 26233, 101747733/10000000, 12718467/1250000, 101699969/10000000⟩

def vTree3 : ResidualTree :=
  (.split
    (.leaf vQuote3_000)
    (.leaf vQuote3_001))

private theorem raw3 (pe : LegendreInputs.PrimeEstimates) : raw 29 3 (6753531/2500000) :=
  richPrice pe 29 3 _ (100/1) vTree3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote4_000 : ResidualQuote :=
  ⟨⟨38042956, 336, 15572287/1000000, 174542267/10000000, 21817783/1250000, 17854, 524288/524287, 40232206303/1000000000000000000000000000⟩, 69, 19943, 99006333/10000000, 773487/78125, 97899827/10000000⟩

private def vQuote4_001 : ResidualQuote :=
  ⟨⟨68722624, 409, 160678363/10000000, 45113973/2500000, 180455889/10000000, 26108, 524288/524287, 2465771929/200000000000000000000000000⟩, 79, 27354, 102166179/10000000, 51083091/5000000, 101699969/10000000⟩

def vTree4 : ResidualTree :=
  (.split
    (.leaf vQuote4_000)
    (.leaf vQuote4_001))

private theorem raw4 (pe : LegendreInputs.PrimeEstimates) : raw 29 4 (1345231/500000) :=
  richPrice pe 29 4 _ (100/1) vTree4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote5_000 : ResidualQuote :=
  ⟨⟨37278905, 334, 39006789/2500000, 174339383/10000000, 8716969/500000, 17854, 524288/524287, 41898268159/1000000000000000000000000000⟩, 69, 20769, 49706083/5000000, 99412169/10000000, 97899827/10000000⟩

private def vQuote5_001 : ResidualQuote :=
  ⟨⟨67298815, 406, 160991307/10000000, 180246533/10000000, 18024653/1000000, 26108, 524288/524287, 1607006211/125000000000000000000000000⟩, 79, 28524, 10258501/1000000, 102585013/10000000, 101699969/10000000⟩

def vTree5 : ResidualTree :=
  (.split
    (.leaf vQuote5_000)
    (.leaf vQuote5_001))

private theorem raw5 (pe : LegendreInputs.PrimeEstimates) : raw 29 5 (1071521/400000) :=
  richPrice pe 29 5 _ (100/1) vTree5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote6_000 : ResidualQuote :=
  ⟨⟨36530199, 331, 156326089/10000000, 348273/20000, 174136497/10000000, 21590, 524288/524287, 43633323549/1000000000000000000000000000⟩, 69, 21629, 99817901/10000000, 6238619/625000, 49899927/5000000⟩

private def vQuote6_001 : ResidualQuote :=
  ⟨⟨65904504, 403, 161298813/10000000, 7201487/400000, 45009293/2500000, 26108, 524288/524287, 13405782719/1000000000000000000000000000⟩, 79, 29744, 51501913/5000000, 103003829/10000000, 101699969/10000000⟩

def vTree6 : ResidualTree :=
  (.split
    (.leaf vQuote6_000)
    (.leaf vQuote6_001))

private theorem raw6 (pe : LegendreInputs.PrimeEstimates) : raw 29 6 (13344607/5000000) :=
  richPrice pe 29 6 _ (100/1) vTree6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote7_000 : ResidualQuote :=
  ⟨⟨36161504, 330, 156656291/10000000, 87017529/5000000, 34807011/2000000, 21590, 524288/524287, 44527612099/1000000000000000000000000000⟩, 69, 22525, 100223809/10000000, 25055953/2500000, 49899927/5000000⟩

private def vQuote7_001 : ResidualQuote :=
  ⟨⟨65218220, 402, 161638489/10000000, 11245781/625000, 179932493/10000000, 26108, 524288/524287, 5475761/400000000000000000000000⟩, 79, 31016, 103422583/10000000, 51711293/5000000, 101699969/10000000⟩

def vTree7 : ResidualTree :=
  (.split
    (.leaf vQuote7_000)
    (.leaf vQuote7_001))

private theorem raw7 (pe : LegendreInputs.PrimeEstimates) : raw 29 7 (1661601/625000) :=
  richPrice pe 29 7 _ (100/1) vTree7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote8_000 : ResidualQuote :=
  ⟨⟨35796530, 329, 9800077/625000, 173933617/10000000, 86966807/5000000, 22630, 524288/524287, 1817609183/40000000000000000000000000⟩, 69, 22986, 20085281/2000000, 12553301/1250000, 25067579/2500000⟩

private def vQuote8_001 : ResidualQuote :=
  ⟨⟨64539082, 401, 16178773/1000000, 179827817/10000000, 89913907/5000000, 31571, 524288/524287, 13979022691/1000000000000000000000000000⟩, 79, 31672, 103631881/10000000, 25907971/2500000, 103599941/10000000⟩

def vTree8 : ResidualTree :=
  (.split
    (.leaf vQuote8_000)
    (.leaf vQuote8_001))

private theorem raw8 (pe : LegendreInputs.PrimeEstimates) : raw 29 8 (26535827/10000000) :=
  richPrice pe 29 8 _ (100/1) vTree8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote9_000 : ResidualQuote :=
  ⟨⟨35077595, 327, 156908611/10000000, 173730733/10000000, 17373073/1000000, 22630, 524288/524287, 9464392331/200000000000000000000000000⟩, 69, 23458, 100629667/10000000, 10062967/1000000, 25067579/2500000⟩

private def vQuote9_001 : ResidualQuote :=
  ⟨⟨63201948, 398, 40474381/2500000, 89809229/5000000, 35923691/2000000, 31571, 524288/524287, 14576774777/1000000000000000000000000000⟩, 79, 32342, 51920609/5000000, 103841221/10000000, 103599941/10000000⟩

def vTree9 : ResidualTree :=
  (.split
    (.leaf vQuote9_000)
    (.leaf vQuote9_001))

private theorem raw9 (pe : LegendreInputs.PrimeEstimates) : raw 29 9 (6619651/2500000) :=
  richPrice pe 29 9 _ (100/1) vTree9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote10_000 : ResidualQuote :=
  ⟨⟨34373100, 325, 157191899/10000000, 3470557/200000, 173527847/10000000, 22630, 524288/524287, 2464080921/50000000000000000000000000⟩, 69, 24429, 101035261/10000000, 789338/78125, 25067579/2500000⟩

private def vQuote10_001 : ResidualQuote :=
  ⟨⟨61892517, 395, 162188957/10000000, 1794091/100000, 179409097/10000000, 31571, 524288/524287, 15200087129/1000000000000000000000000000⟩, 79, 33725, 20851989/2000000, 26064987/2500000, 103599941/10000000⟩

def vTree10 : ResidualTree :=
  (.split
    (.leaf vQuote10_000)
    (.leaf vQuote10_001))

private theorem raw10 (pe : LegendreInputs.PrimeEstimates) : raw 29 10 (5276451/2000000) :=
  richPrice pe 29 10 _ (100/1) vTree10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def vQuote11_000 : ResidualQuote :=
  ⟨⟨33682754, 322, 78735189/5000000, 173324967/10000000, 43331241/2500000, 22630, 524288/524287, 51322426823/1000000000000000000000000000⟩, 69, 25441, 25360293/2500000, 4057647/400000, 25067579/2500000⟩

private def vQuote11_001 : ResidualQuote :=
  ⟨⟨60610216, 392, 32495023/2000000, 89599871/5000000, 179199739/10000000, 31571, 524288/524287, 15850052723/1000000000000000000000000000⟩, 79, 35167, 104678633/10000000, 26169659/2500000, 103599941/10000000⟩

def vTree11 : ResidualTree :=
  (.split
    (.leaf vQuote11_000)
    (.leaf vQuote11_001))

private theorem raw11 (pe : LegendreInputs.PrimeEstimates) : raw 29 11 (26288339/10000000) :=
  richPrice pe 29 11 _ (100/1) vTree11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def part0 (pe : LegendreInputs.PrimeEstimates) : List (Entry 29 prices pe) := [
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
end S9Reprice.Row30
