import WidePlan
import LegendreP2.Proofs.G28.GramMass
import LegendreP2.Proofs.G28.PrimeBlockCount
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
noncomputable section
set_option maxHeartbeats 2500000

private theorem divisorFactor (n : ℕ) (hn : Squarefree n) :
    (∑ d ∈ n.divisors, (d:ℝ)) = ∏ p ∈ n.primeFactors, (1 + (p:ℝ)) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_nbij' Nat.primeFactors (fun t => ∏ p ∈ t, p)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne_zero)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_, hn.ne_zero⟩
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)
  · intro t ht
    exact Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  · intro d hd
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]

theorem coeffNorm (S : Finset ℕ) (R : ℝ) (hR : 0 ≤ R) (closed : divClosed S)
    (bound : ∀ m∈S, (m:ℝ) ≤ R) :
    gram S * (∑ d∈S, |selbergCoeff S d|) ≤ 9/4*R + 30*sqrt R := by
  rw [coeffMass_sigma S closed]
  apply le_trans _ (K1Next.Parity.sharpWeight S R hR (fun m hm =>
    ⟨(closed.2.1 m hm).1,(closed.2.1 m hm).2,bound m hm⟩))
  apply le_of_eq
  apply sum_congr rfl
  intro u hu
  have sq := (closed.2.1 u hu).2
  have phi : u.totient = ∏ p ∈ u.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero),one_mul]
  rw [divisorFactor u sq,phi,Nat.cast_prod,classWeight,←prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have p1 := (Nat.prime_of_mem_primeFactors hp).one_le
  simp [Nat.cast_sub p1]

theorem normClean {R : ℝ} (large : 18 ≤ log R) (pos : 0<R) :
    9/4*R+30*sqrt R ≤ 2.26*R := by
  have threshold : (9000000:ℝ) ≤ exp 18 := by apply le_of_lt; interval_cert 24 16
  have R0 : (9000000:ℝ) ≤ R := (threshold.trans (exp_le_exp.mpr large)).trans_eq (exp_log pos)
  have sq := sq_sqrt pos.le
  have lo : 3000 ≤ sqrt R := (le_sqrt (by norm_num) pos.le).mpr (by linarith only [R0])
  nlinarith only [sq,mul_le_mul_of_nonneg_right lo (sqrt_nonneg R)]

/-- A single normalized mass bound applies to either original signal layout. -/
def normBy (layout : SquareLayout) (S : Finset ℕ) : ℝ :=
  match layout with
  | .lcm => ∑ l∈lcmSupport S, |lcmCoeff S (selbergCoeff S) l|
  | .ge => (∑ d∈S, |selbergCoeff S d|)^2

theorem bothNorm (layout : SquareLayout) {R : ℝ} (r1 : 1<R) (large : 18 ≤ log R) :
    normBy layout (gramSupport R R) ≤ (2.26*R/log R)^2 := by
  let S := gramSupport R R
  have pos := zero_lt_one.trans r1
  have lg := log_pos r1
  have closed : divClosed S := Q7.support_divClosed r1
  have cap (m : ℕ) (mem : m∈S) : (m:ℝ) ≤ R :=
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp mem).1)).le
  have clean := normClean large pos
  have G := (G13.full_gram R r1.le).1
  have gpos : 0<gram S := lg.trans_le G
  cases layout with
  | lcm =>
    change (∑ l∈lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ _
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos lg),mul_comm]
    have increase := pow_le_pow_left₀ lg.le G 2
    exact (mul_le_mul_of_nonneg_right increase (sum_nonneg fun _ _ => abs_nonneg _)).trans
      ((K1Next.Parity.parityMoment S R closed pos.le cap).trans (pow_le_pow_left₀ (by positivity) clean 2))
  | ge =>
    change (∑ d∈S, |selbergCoeff S d|)^2 ≤ _
    apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) _ 2
    apply (le_div_iff₀ lg).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right G (sum_nonneg fun _ _ => abs_nonneg _)).trans
      ((coeffNorm S R pos.le closed cap).trans clean)

def freqOrder (kappa : ℚ) (n : ℕ) : ℕ := ⌈exp ((kappa:ℝ)*logX n)⌉₊

def squareDC (layout : SquareLayout) (r : BandRow) (n : ℕ) (b : OuterBlock) (rad : ℚ) (K : ℕ) : ℝ :=
  let Q := blockPrimes r n b
  let S := gramSupport (r.cut n rad) (r.cut n rad)
  let w := squareWeight r n 1
  match layout with
  | .lcm => (lcmSignal Q S w).dc K
  | .ge => (tripleSignal Q S w).dc K

theorem dcFactor (layout : SquareLayout) (r : BandRow) (n : ℕ) (b : OuterBlock) (rad : ℚ) (K : ℕ) :
    squareDC layout r n b rad K = (∑ q∈blockPrimes r n b, |squareWeight r n 1 q|)*
      normBy layout (gramSupport (r.cut n rad) (r.cut n rad))/(K+1:ℝ) := by
  cases layout
  · exact lcmSignal_dc _ _ _ _
  · exact tripleSignal_dc _ _ _ _

#print axioms coeffNorm
#print axioms bothNorm
#print axioms dcFactor
end
end K1Next.Wide
