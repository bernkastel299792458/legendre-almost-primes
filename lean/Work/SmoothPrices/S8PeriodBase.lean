import RowWheel
import Domains

namespace K1Next.SmoothPrices.Period2310
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open H25.FutureWheel37Base H25.FutureWheel37Sieve

def domain : WheelDomain := ⟨2310,11,by decide,by
  change ∀ p ∈ ([2,3,5,7,11] : List ℕ).prod.primeFactors, p≤11
  exact factors_of_prime_list _ 11 (by decide +kernel) (by decide +kernel)⟩

/-- A translate of a complete wheel period contains precisely 480 units. -/
theorem periods (k s : ℕ) : wheelCount 2310 s (2310*k)=480*k := by
  induction k with
  | zero => simp [wc_zero]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,wc_add,ih]
    exact congrArg (480*k+·) (le_antisymm (full2310 _).1 (full2310 _).2)

def caps (ks : List ℕ) : List (ℕ×ℕ) := ks.map (fun k=> (2310*k,480*k))

theorem capTable (ks : List ℕ) : domain.CapTable (caps ks) := by
  intro c hc s
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
  exact (periods k s).le

#print axioms capTable
end K1Next.SmoothPrices.Period2310
