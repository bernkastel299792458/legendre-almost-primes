import WeightedTree
namespace S9Higher.Row34
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.S9Weighted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
private def uQuote313_000 : ResidualQuote :=
  ⟨⟨16232975, 253, 179301551/10000000, 83012777/5000000, 166025551/10000000, 103983, 20000/19999, 208762192893/62500000000000000000000000⟩, 84, 20000, 49517437/5000000, 99034877/10000000, 0⟩

private def uQuote313_001 : ResidualQuote :=
  ⟨⟨18779337, 265, 45189669/2500000, 167482679/10000000, 41870669/2500000, 103983, 20000/19999, 2495787259621/1000000000000000000000000000⟩, 84, 20000, 49517437/5000000, 99034877/10000000, 0⟩

def uTree313 : ResidualTree :=
  (.split
    (.leaf uQuote313_000)
    (.leaf uQuote313_001))

theorem paid313 : PaidIndex 33 313 := treePaid uTree313 _ _ (by decide +kernel)
#print axioms paid313
end S9Higher.Row34
