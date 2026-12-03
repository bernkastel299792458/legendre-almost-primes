import PrimeAlternative.LowModulus
import LegendreP2.Assembly.Analytic
namespace K1Next.Wide.Physical
open LegendreP2.Proofs LegendreP2.Skeleton G28 PrimeAlternative Finset Real
noncomputable section
set_option maxHeartbeats 1500000

theorem lcmLowMass (Q S : Finset ℕ) (w : ℕ → ℝ) (Y : ℝ) :
    PhysicalAC.mass (PhysicalAC.low (lcmSignal Q S w) Y) ≤
      PhysicalAC.mass (PhysicalAC.low (tripleSignal Q S w) Y) := by
  let c := selbergCoeff S
  have upper (l : ℕ) : |lcmCoeff S c l| ≤ lcmCoeff S (fun d=>|c d|) l := by
    unfold lcmCoeff
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro d _
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun e=> c d*c e) (S.filter fun e => Nat.lcm d e=l)
  unfold PhysicalAC.mass PhysicalAC.low PhysicalAC.part lcmSignal tripleSignal
  simp only [sum_filter, sum_product,abs_mul]
  apply sum_le_sum
  intro q hq
  let F := fun l : ℕ => if (q:ℝ)*l ≤ Y then |w q| else 0
  calc
    (∑ l ∈ lcmSupport S, if (q:ℝ)*l ≤ Y then |w q| * |lcmCoeff S c l| else 0)
        ≤ ∑ l ∈ lcmSupport S, lcmCoeff S (fun d=>|c d|) l * F l := by
            apply sum_le_sum
            intro l _
            by_cases hit : (q:ℝ)*l ≤ Y
            · simpa only [F,if_pos hit,mul_comm |w q|] using mul_le_mul_of_nonneg_right (upper l) (abs_nonneg (w q))
            · simp [F,hit]
    _ = ∑ d∈S,∑ e∈S, |c d| * |c e| * F (Nat.lcm d e) := (LegendreP2.Assembly.selbergAPI.lcm S (fun d=>|c d|) F).symm
    _ = _ := by
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e _
        by_cases hit : (q:ℝ)*Nat.lcm d e ≤ Y
        · simp [F,hit,c];ring
        · simp [F,hit]

#print axioms lcmLowMass
end
end K1Next.Wide.Physical


