import LegendreP2.Skeleton.SieveSquare

open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G12
#check ∀ (k : Greaves) (hk : k.Valid) (q b : ℕ) (hb : 0 < b)
    (hq : q.Prime ∧ k.z ≤ q ∧ (q : ℝ) < k.y)
    (R C K : ℝ) (hr : 1 < R) (hc : 0 < C ∧ C ≤ k.cut q)
    (hK : k.W - k.w q ≤ K),
    let S := gramSupport R C
    let w := selbergCoeff S
    markCharge k q b ≤ K * (divisorPoly S w b)^2 +
      ∑ p ∈ primeBand b k.z (k.cut q),
        max 0 (k.w p - K * (1 + (if p ∈ S then w p else 0))^2) * siftIndicator (b/p) q
end LegendreP2.Proofs.G12
