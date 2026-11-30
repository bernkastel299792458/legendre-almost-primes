import LegendreP2.Proofs.H27b.BaseCheck

/-! S5 ASSEMBLY §2. Check the finite nine base choices against the Rosser
table and the interval bound for the wheel fee. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem base_checked : ∀ i : S5Index, BaseTest i
  | ⟨0, _⟩ => show BaseTest 0 from by decide +kernel
  | ⟨1, _⟩ => show BaseTest 1 from by decide +kernel
  | ⟨2, _⟩ => show BaseTest 2 from by decide +kernel
  | ⟨3, _⟩ => show BaseTest 3 from by decide +kernel
  | ⟨4, _⟩ => show BaseTest 4 from by decide +kernel
  | ⟨5, _⟩ => show BaseTest 5 from by decide +kernel
  | ⟨6, _⟩ => show BaseTest 6 from by decide +kernel
  | ⟨7, _⟩ => show BaseTest 7 from by decide +kernel
  | ⟨8, _⟩ => show BaseTest 8 from by decide +kernel
  | ⟨i+9, hi⟩ => by omega

theorem basePaid (i : S5Index) (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    BaseClaim i := baseTest_sound i (base_checked i) pe rs

theorem rootBasePaid (i : S5Index) (v : S5Model)
    (hb : ∀ n, v.base n = (s5Row i).unitMass n * (baseHeight i : ℝ))
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) : S5RootBase i v := by
  intro n hn hc
  rw [hb]
  exact basePaid i pe rs n hn hc

#print axioms basePaid
#print axioms rootBasePaid
end LegendreP2.Proofs.H27b
