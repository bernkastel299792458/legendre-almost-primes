import LegendreP2.Proofs.H28.FreqGEBox
import LegendreP2.Proofs.H28.FreqGEAxes

/-! S7 FOURIER_PROOF §§II–IV. A square lcm box with the actual prime
and lcm coefficients. The orientation chooses which sparse first moment
occurs at a stationary phase. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

private theorem primeEnergies (Q : Finset ℕ) (w : ℕ → ℝ) (A ρ U : ℝ)
    (ap : 0≤A) (rp : 0≤ρ) (up : 0≤U) (count : (Q.card:ℝ) ≤ ρ*U)
    (amplitude : ∀ q ∈ Q, |w q| ≤ A) :
    (∑ q ∈ Q, |w q|^2) ≤ (A*Real.sqrt ρ)^2*U ∧
      (∑ q ∈ Q, |w q|)^2 ≤ (A*ρ*U)^2 := by
  have m := sum_le_sum amplitude
  simp only [sum_const,nsmul_eq_mul] at m
  have mass : (∑ q ∈ Q, |w q|) ≤ A*ρ*U :=
    m.trans ((mul_le_mul_of_nonneg_right count ap).trans_eq (by ring))
  refine ⟨?_,pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) mass 2⟩
  calc
    _ ≤ ∑ _q ∈ Q, A^2 := sum_le_sum (fun q hq => pow_le_pow_left₀ (abs_nonneg _) (amplitude q hq) 2)
    _ = (Q.card:ℝ)*A^2 := by simp
    _ ≤ (ρ*U)*A^2 := mul_le_mul_of_nonneg_right count (sq_nonneg _)
    _ = _ := by rw [mul_pow,Real.sq_sqrt rp]; ring

def lcmRectangleCost (swap : Bool) (U V Y L A ρ H : ℝ) : ℝ :=
  if swap then geRootTerms V U Y L H (A*Real.sqrt ρ) (A*ρ) 1
  else geRootTerms U V Y L (A*Real.sqrt ρ) H H 1

def lcmRectangle (swap : Bool) (U V : ℝ) : SpacingBox :=
  ⟨swap,(if swap then V else U)/2,if swap then V else U⟩

theorem lcmRectangle_bound (Q M : Finset ℕ) (qW mW : ℕ → ℝ) (swap : Bool) (U V Y L A ρ H : ℝ)
    (up : 1≤U) (vp : 1≤V) (yp : 0 < Y) (lp : 0≤L) (ap : 0≤A) (rp : 0≤ρ) (hp : 0≤H)
    (qbox : ∀ q ∈ Q, U/2 < (q:ℝ) ∧ (q:ℝ) ≤ U)
    (mbox : ∀ m ∈ M, V/2 < (m:ℝ) ∧ (m:ℝ) ≤ V)
    (qu : 1+Real.log (2*U+2) ≤ L) (mv : 1+Real.log (2*V+2) ≤ L)
    (qc : (Q.card:ℝ) ≤ ρ*U) (qbound : ∀ q ∈ Q, |qW q| ≤ A)
    (energy : (∑ m ∈ M, |mW m|^2) ≤ H^2*V) :
    (lcmRectangle swap U V).cost Q M qW mW Y ≤ lcmRectangleCost swap U V Y L A ρ H := by
  have u0 : 0 < U := by linarith
  have v0 : 0 < V := by linarith
  have qe := primeEnergies Q qW A ρ U ap rp u0.le qc qbound
  have allM : M ⊆ fullAxis (V/2) V := by
    intro m hm
    obtain ⟨l,r⟩ := mbox m hm
    have pos : 0 < m := by exact_mod_cast (show (0:ℝ) < m from (by positivity : (0:ℝ) < V/2).trans l)
    exact mem_Ioc.mpr ⟨(Nat.floor_lt' pos.ne').mpr l,Nat.le_floor r⟩
  have mc : (M.card:ℝ) ≤ V :=
    (by exact_mod_cast card_le_card allM : (M.card:ℝ) ≤ (fullAxis (V/2) V).card).trans (fullBoxCount V v0.le)
  cases swap
  · exact geDyadicBox Q M qW mW U V Y L _ H H 1 u0 vp yp lp (by norm_num) mbox mv
      (by simpa using fullBoxCount U u0.le) qe.1 energy (boxFirstMoment M mW V H v0.le hp mc energy)
  · exact geDyadicBox M Q mW qW V U Y L H _ (A*ρ) 1 v0 up yp lp (by norm_num) qbox qu
      (by simpa using fullBoxCount V v0.le) energy qe.1 qe.2

#print axioms lcmRectangle_bound
end
end LegendreP2.Proofs.H28
