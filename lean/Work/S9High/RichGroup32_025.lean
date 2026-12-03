import S9High.RichTree
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.S9RichTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace S9RichCert.Row32Cell151
private def uQuote151_000 : ResidualQuote :=
  ⟨⟨50797584, 370, 47676073/2500000, 35486719/2000000, 22179199/1250000, 798108, 524288/524287, 207969942651/500000000000000000000000000⟩, 84, 50797584, 22179199/1250000, 35486719/2000000, 135899991/10000000⟩

private def uQuote151_001 : ResidualQuote :=
  ⟨⟨65452544, 403, 193239279/10000000, 179968361/10000000, 89984179/5000000, 965112, 524288/524287, 126640572693/500000000000000000000000000⟩, 84, 65452544, 89984179/5000000, 179968361/10000000, 137799993/10000000⟩

def uTree151 : ResidualTree :=
  (.split
    (.leaf uQuote151_000)
    (.leaf uQuote151_001))

theorem paid (pe : LegendreInputs.PrimeEstimates) : PaidIndex 31 151 := treePaid pe uTree151 _ _ (by decide +kernel)
#print axioms paid
end S9RichCert.Row32Cell151
