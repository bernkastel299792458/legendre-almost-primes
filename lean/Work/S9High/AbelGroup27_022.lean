import S9High.AbelTree
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.S9AbelTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace S9AbelCert.Row27Cell138
private def uQuote138_000 : ResidualQuote :=
  ⟨⟨527578, 80, 144864991/10000000, 65880261/5000000, 131760519/10000000, 22630, 1, 352065653091521/125000000000000000000000000⟩, 69, 471633, 130639563/10000000, 1, 0⟩

private def uQuote138_001 : ResidualQuote :=
  ⟨⟨799031, 92, 148612097/10000000, 1061809/78125, 135911549/10000000, 48509, 1, 153486636714699/125000000000000000000000000⟩, 79, 524286, 5267917/400000, 1, 0⟩

private def uQuote138_002 : ResidualQuote :=
  ⟨⟨983336, 99, 30076071/2000000, 137987063/10000000, 6899353/500000, 48509, 1, 810744502455359/1000000000000000000000000000⟩, 84, 524286, 5267917/400000, 1, 0⟩

def uTree138 : ResidualTree :=
  (.split
    (.leaf uQuote138_000)
    (.split
      (.leaf uQuote138_001)
      (.leaf uQuote138_002)))

theorem paid : PaidIndex 26 138 := treePaid uTree138 _ _ (by decide +kernel)
#print axioms paid
end S9AbelCert.Row27Cell138
namespace S9AbelCert.Row27Cell139
private def uQuote139_000 : ResidualQuote :=
  ⟨⟨518771, 80, 72378787/5000000, 6579609/500000, 131592177/10000000, 22630, 1, 2912972202513737/1000000000000000000000000000⟩, 69, 487783, 65488129/5000000, 1, 0⟩

private def uQuote139_001 : ResidualQuote :=
  ⟨⟨785268, 92, 29692559/2000000, 27147561/2000000, 67868901/5000000, 48509, 1, 635655680444701/500000000000000000000000000⟩, 79, 524286, 5267917/400000, 1, 0⟩

private def uQuote139_002 : ResidualQuote :=
  ⟨⟨966137, 98, 150231113/10000000, 137810611/10000000, 8613163/625000, 48509, 1, 419932730843299/500000000000000000000000000⟩, 84, 524286, 5267917/400000, 1, 0⟩

def uTree139 : ResidualTree :=
  (.split
    (.leaf uQuote139_000)
    (.split
      (.leaf uQuote139_001)
      (.leaf uQuote139_002)))

theorem paid : PaidIndex 26 139 := treePaid uTree139 _ _ (by decide +kernel)
#print axioms paid
end S9AbelCert.Row27Cell139
