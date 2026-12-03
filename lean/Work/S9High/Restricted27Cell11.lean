import S9High.RestrictedTree
namespace S9RestrictedCert.Row27Cell11
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.S9RestrictedTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def uQuote11_000 : ResidualQuote :=
  ⟨⟨524286, 80, 65435593/5000000, 16462241/1250000, 5267917/400000, 5417, 1, 51240447702351/1000000000000000000000000000⟩, 69, 8579, 0, 1, 0⟩

private def uQuote11_001 : ResidualQuote :=
  ⟨⟨524286, 80, 4118551/312500, 16462241/1250000, 5267917/400000, 5417, 1, 31728543904231/1000000000000000000000000000⟩, 73, 9919, 0, 1, 0⟩

private def uQuote11_002 : ResidualQuote :=
  ⟨⟨524286, 80, 13232569/1000000, 16462241/1250000, 5267917/400000, 10557, 1, 24967137604753/1000000000000000000000000000⟩, 73, 10666, 0, 1, 0⟩

private def uQuote11_003 : ResidualQuote :=
  ⟨⟨524286, 80, 33163461/2500000, 16462241/1250000, 5267917/400000, 10557, 1, 4911649602139/250000000000000000000000000⟩, 79, 11469, 0, 1, 0⟩

private def uQuote11_004 : ResidualQuote :=
  ⟨⟨524286, 80, 133145247/10000000, 16462241/1250000, 5267917/400000, 10557, 1, 7729937551063/500000000000000000000000000⟩, 79, 12332, 0, 1, 0⟩

private def uQuote11_005 : ResidualQuote :=
  ⟨⟨524286, 80, 16692003/1250000, 16462241/1250000, 5267917/400000, 10557, 1, 12165349604197/1000000000000000000000000000⟩, 84, 13261, 0, 1, 0⟩

private def uQuote11_006 : ResidualQuote :=
  ⟨⟨524286, 80, 133855789/10000000, 16462241/1250000, 5267917/400000, 10557, 1, 9572893054743/1000000000000000000000000000⟩, 84, 14259, 0, 1, 0⟩

private def uQuote11_007 : ResidualQuote :=
  ⟨⟨524286, 80, 1046777/78125, 16462241/1250000, 5267917/400000, 10557, 1, 8491853900727/1000000000000000000000000000⟩, 84, 14786, 0, 1, 0⟩

private def uQuote11_008 : ResidualQuote :=
  ⟨⟨524286, 80, 26832797/2000000, 16462241/1250000, 5267917/400000, 10557, 1, 799801412789/100000000000000000000000000⟩, 84, 15057, 0, 1, 0⟩

def uTree11 : ResidualTree :=
  (.split
    (.split
      (.leaf uQuote11_000)
      (.split
        (.leaf uQuote11_001)
        (.leaf uQuote11_002)))
    (.split
      (.split
        (.leaf uQuote11_003)
        (.leaf uQuote11_004))
      (.split
        (.leaf uQuote11_005)
        (.split
          (.leaf uQuote11_006)
          (.split
            (.leaf uQuote11_007)
            (.leaf uQuote11_008))))))

theorem paid : PaidIndex 26 11 := treePaid uTree11 _ _ (by decide +kernel)
#print axioms paid
end S9RestrictedCert.Row27Cell11
