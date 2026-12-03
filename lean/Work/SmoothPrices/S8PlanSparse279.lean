import S8.RealRows.Funded279
import SmoothPrices.Restore
import SmoothPrices.S8HybridWheel
namespace K1Next.SmoothPrices.S8Row279
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelTables
abbrev r := Funded279.r
abbrev context := Funded279.context
def values : Ledger.Heights := List.replicate 112 none ++ [some [(1496346719057930427/1000000000000000000),(28407/20000),(141223/100000),(17553/12500),(139637/100000),(6943/5000),(138107/100000),(137373/100000),(68261/50000)],some [(367766400801015353/250000000000000000),(135879/100000),(4223/3125),(134427/100000),(133731/100000),(33261/25000),(6619/5000),(8233/6250),(131111/100000),(813/625)],some [(182036410019761623/125000000000000000),(129903/100000),(64669/50000),(16099/12500),(64143/50000),(7991/6250),(127449/100000),(31751/25000),(126613/100000),(1489893987501213389/1000000000000000000)],some [(31307/25000),(125743/100000),(3917/3125),(124901/100000),(124457/100000),(24803/20000),(123519/100000),(24613/20000),(122593/100000),(60403/50000)],some [(121607/100000),(60821/50000),(120271/100000)],some [(30053/25000),(120631/100000),(620301136808693781/500000000000000000)]]
abbrev plan := Ledger.plan Funded279.plan values
def debit : ℚ := r.grant-1/100000
theorem affordable : debit<r.grant ∧ plan.check (GrantRows.recost r debit)=true := by decide +kernel
def p193 : PrimeTail where
  cutoff:=193
  primes:=[23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193]
  prime := by decide +kernel
  coprime:=by decide +kernel
  positive:=by decide +kernel
  factors:=by
    change ∀p∈([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] : List ℕ).prod.primeFactors,p≤193
    exact factors_of_prime_list _ 193 (by decide +kernel) (by decide +kernel)
#print axioms affordable
end
end K1Next.SmoothPrices.S8Row279
