import S9High.AbelTree
namespace S9AbelCert.Row27Cell55
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.S9AbelTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def uQuote55_000 : ResidualQuote :=
  ⟨⟨1417185, 112, 144296749/10000000, 17705229/1250000, 141641829/10000000, 22630, 1, 40754297812491/200000000000000000000000000⟩, 69, 34121, 52188341/5000000, 1, 0⟩

private def uQuote55_001 : ResidualQuote :=
  ⟨⟨1781164, 121, 146484369/10000000, 71963889/5000000, 5757111/400000, 22630, 1, 64499821119549/500000000000000000000000000⟩, 73, 40333, 106049251/10000000, 1, 0⟩

private def uQuote55_002 : ResidualQuote :=
  ⟨⟨2238625, 130, 9292371/625000, 5848549/400000, 73106861/5000000, 22630, 1, 81664553634953/1000000000000000000000000000⟩, 79, 47677, 53861021/5000000, 1, 0⟩

private def uQuote55_003 : ResidualQuote :=
  ⟨⟨3002535, 144, 37812329/2500000, 37287419/2500000, 149149673/10000000, 48509, 1, 10339717544387/200000000000000000000000000⟩, 84, 56358, 109394793/10000000, 1, 0⟩

def uTree55 : ResidualTree :=
  (.split
    (.split
      (.leaf uQuote55_000)
      (.leaf uQuote55_001))
    (.split
      (.leaf uQuote55_002)
      (.leaf uQuote55_003)))

theorem paid : PaidIndex 26 55 := treePaid uTree55 _ _ (by decide +kernel)
#print axioms paid
end S9AbelCert.Row27Cell55
