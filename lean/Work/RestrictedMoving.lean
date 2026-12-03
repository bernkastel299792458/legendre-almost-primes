import RestrictedDC
import LegendreP2.Assembly.Analytic
namespace K1Next.Wide
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
noncomputable section

def restrictedAC (layout : SquareLayout) (r : BandRow) (n : ℕ) (b : OuterBlock) (rad cut : ℚ) (K : ℕ) : ℝ :=
  let Q := blockPrimes r n b
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let w := squareWeight r n 1
  match layout with
  | .lcm => (lcmSignal Q S w).ac ((n:ℝ)^2) (2*n) K
  | .ge => (tripleSignal Q S w).ac ((n:ℝ)^2) (2*n) K

def RestrictedNonzero (layout : SquareLayout) (r : BandRow) (b : OuterBlock) (rad cut kappa dcCap : ℚ) : Prop :=
  OnRow r fun n => restrictedAC layout r n b rad cut (freqOrder kappa n) ≤ r.unitMass n*(b.oscillation-dcCap:ℚ)

theorem restrictedOscFromAC (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (j : BlockJob) (rad cut kappa cap : ℚ) (model : j.model = .square rad cut 1)
    (checked : restrictedOK r j.block rad cut kappa cap=true) (layout : SquareLayout)
    (nonzero : RestrictedNonzero layout r j.block rad cut kappa cap) : OscillationJob r j := by
  intro n hn hc
  have dc := restrictedPayment pe r ha degree j.block rad cut kappa cap checked layout n hn hc
  have ac := nonzero n hn hc
  obtain ⟨hard,_,_,_,_,_,_,_,kk,_⟩ := of_decide_eq_true checked
  have Lpos := ((Rat.cast_pos (K:=ℝ)).mpr ha.1).trans_le hc.1
  have big : 1 ≤ freqOrder kappa n := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (exp_pos _))
  let Q := blockPrimes r n j.block
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let w := squareWeight r n 1
  let K := freqOrder kappa n
  have finish {ι : Type} (sig : HardSignal ι) (e : ι ≃ ℕ)
      (d : sig.dc K ≤ r.unitMass n*cap)
      (a : sig.ac ((n:ℝ)^2) (2*n) K ≤ r.unitMass n*(j.block.oscillation-cap:ℚ)) :
      sig.error ((n:ℝ)^2) (2*n) ≤ r.unitMass n*j.block.oscillation := by
    apply (le_abs_self _).trans ((sig.original_bound e Assembly.fourierAPI _ _ _ big).trans _)
    push_cast at a
    linarith only [d,a]
  change (∑ q∈Q, j.model.remainderAt r n q) ≤ _
  rw [model,lcmSignal_error r n j.block rad cut 1 hard]
  cases layout
  · exact finish (lcmSignal Q S w) Nat.pairEquiv dc ac
  · rw [tripleSignal_error H25.squareAPI]
    exact finish (tripleSignal Q S w) (((Equiv.refl ℕ).prodCongr Nat.pairEquiv).trans Nat.pairEquiv) dc ac

#print axioms restrictedOscFromAC
end
end K1Next.Wide
