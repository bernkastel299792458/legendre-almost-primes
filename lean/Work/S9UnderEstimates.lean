import CertifiedPayments
import S9High.RichBank

namespace S9Work
/-- Each financial estimate can use the same prime estimate that the row proof already receives. -/
def knownUnder (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) :=
  (known i).merge (S9RichCert.batch pe i)

def missingUnder (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) :=
  remaining (revision i) (knownUnder pe i)
end S9Work
