import ParityMoment
import MixedGram
import LegendreP2.Proofs.G15.Expansion
import LegendreP2.Proofs.G15.Products
namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton Finset
open private entry gram_mul_coeff from LegendreP2.Proofs.G15.Expansion
open private sum_divisor_products classWeight_mul_totient from LegendreP2.Proofs.G15.Products
set_option maxHeartbeats 0

/-- The first absolute sum on one divisor axis. The inequality is valid for every
    divisor-closed support, including the reduced axis of a mixed square. -/
theorem absoluteAxis (S : Finset ℕ) (hS : divClosed S) :
    gram S * (∑ d ∈ S, |selbergCoeff S d|) ≤ ∑ m ∈ S, classWeight 0 m := by
  classical
  have hg : 0 ≤ gram S := Finset.sum_nonneg (fun _ _ => by positivity)
  have col (m : ℕ) (hm : m ∈ S) : (∑ d ∈ S, |entry d m|) = classWeight 0 m := by
    obtain ⟨pos,sq⟩ := hS.2.1 m hm
    have ds : S.filter (· ∣ m) = m.divisors := by
      ext d
      exact ⟨fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,pos.ne'⟩,
        fun h => mem_filter.mpr ⟨hS.2.2 m hm d (Nat.mem_divisors.mp h).1,(Nat.mem_divisors.mp h).1⟩⟩
    have phi : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr pos)
    calc
      _ = ∑ d ∈ S.filter (· ∣ m), |G15.signedDivisor d| / (m.totient:ℝ) := by
        simp only [entry,Finset.sum_filter]
        apply sum_congr rfl
        intro d _
        split_ifs with hit <;> simp [abs_div,abs_of_pos phi]
      _ = (∑ d ∈ m.divisors, ∏ p ∈ d.primeFactors, (p:ℝ)) / m.totient := by
        rw [ds,Finset.sum_div]
        apply sum_congr rfl
        intro d hd
        have sd := sq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
        have mu : |(ArithmeticFunction.moebius d:ℝ)|=1 := by
          rw [←Int.cast_abs,ArithmeticFunction.abs_moebius_eq_one_of_squarefree sd,Int.cast_one]
        rw [G15.signedDivisor,abs_mul,mu,one_mul,abs_of_nonneg (Nat.cast_nonneg d),←Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree sd]
      _ = _ := by
        rw [sum_divisor_products m sq (fun p => (p:ℝ))]
        apply (div_eq_iff phi.ne').mpr
        simpa only [zero_add,pow_one] using (classWeight_mul_totient 0 m sq).symm
  rw [Finset.mul_sum]
  calc
    _ = ∑ d ∈ S, |gram S * selbergCoeff S d| := by simp only [abs_mul,abs_of_nonneg hg]
    _ ≤ ∑ d ∈ S, ∑ m ∈ S, |entry d m| := Finset.sum_le_sum fun d hd => by
      rw [gram_mul_coeff S hS]; exact abs_sum_le_sum_abs _ _
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl col

theorem absoluteAxis_cap (S : Finset ℕ) (hS : divClosed S) (R : ℝ) (hr : 0 ≤ R)
    (size : ∀ d ∈ S, (d:ℝ) ≤ R) :
    gram S * (∑ d ∈ S, |selbergCoeff S d|) ≤ (9/4)*R+30*Real.sqrt R :=
  (absoluteAxis S hS).trans (K1Next.Parity.sharpWeight S R hr (fun d hd =>
    ⟨(hS.2.1 d hd).1,(hS.2.1 d hd).2,size d hd⟩))

/-- A kernel uniform on a product of two supports pays the product of their one-axis
    prices. This includes the off-diagonal term of a pair of different Selberg squares. -/
theorem cross (S T : Finset ℕ) (a b : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (cap : ℝ)
    (bound : ∀ d ∈ S, ∀ e ∈ T, |F d e| ≤ cap) :
    |∑ d ∈ S, ∑ e ∈ T, a d*b e*F d e| ≤
    (∑ d ∈ S, |a d|)*(∑ e ∈ T, |b e|)*cap := by
  calc
    _ ≤ ∑ d ∈ S, |∑ e ∈ T, a d*b e*F d e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, ∑ e ∈ T, |a d| * |b e| * cap := Finset.sum_le_sum fun d hd =>
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e he => by
        rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (bound d hd e he) (mul_nonneg (abs_nonneg _) (abs_nonneg _))))
    _ = _ := by
      simp_rw [←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul]

#print axioms absoluteAxis_cap
#print axioms cross
end LegendreP2.Proofs.S8Mixed
