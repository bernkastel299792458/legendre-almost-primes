import LegendreP2.Proofs.H23.PrimeTable
import LegendreP2.Proofs.H23.SieveData

/-! S9 §4. Computational certificates for consecutive prime blocks.
The initial table and every step are checked at the two adjacent endpoints. -/
namespace LegendreP2.Proofs.H23

inductive PrefixChecked : ℕ → Array SieveEntry → Prop where
  | initial : PrefixChecked 0 sieveInit
  | advance {a b : ℕ} {v w : Array SieveEntry} :
      PrefixChecked a v → a ≤ b → b ≤ 65536 →
      (primeList a b).foldl sieveStep v = w → PrefixChecked b w

end LegendreP2.Proofs.H23
