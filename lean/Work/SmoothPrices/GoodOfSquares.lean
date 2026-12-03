import SmoothPrices.UniformGood
import SmoothPrices.OddBridge

namespace K1Next.SmoothPrices.Uniform
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final

theorem goodOfSquares (pe : LegendreInputs.PrimeEstimates) (squares : ∀ i, SquaresOn i)
    (n : ℕ) (hn : 1 ≤ n) (lo : 339 ≤ logX n) : Good n :=
  good pe (fun i => oddAndSquares pe i (squares i)) n hn lo

#print axioms goodOfSquares
end K1Next.SmoothPrices.Uniform
