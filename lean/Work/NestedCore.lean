import NestedPhaseBound
import MixedCore
namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton G25 H25 S9Weighted S9Wide Finset LegendreP2.Interval K2 K2.PhaseSquareA
open private phaseEstimate from S9High.OpenTree
open private scalar support_axis from MixedZero
set_option maxHeartbeats 0
set_option maxRecDepth 180000
noncomputable section

theorem threeCore (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n q R C A B D E : ℕ) (hn : 0<n)
    (hq : q.Prime ∧ (r.kernel n).z≤q ∧ (q:ℝ)<(r.kernel n).y) (hk : (r.kernel n).Valid)
    (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (hr : 1<R) (ha : 1<A) (he : 1<D)
    (st : gramSupport (A:ℝ) B ⊆ gramSupport (R:ℝ) C)
    (tu : gramSupport (D:ℝ) E ⊆ gramSupport (A:ℝ) B)
    (cut : 0<(C:ℝ) ∧ (C:ℝ)≤(r.kernel n).cut q) (α β K Q g₁ g₂ g₃ H h : ℝ)
    (ap : 0≤α) (a1 : α≤1) (bp : 0≤β) (b1 : β≤1) (k0 : 0≤K) (amp : (r.kernel n).W-(r.kernel n).w q ≤ K)
    (gp₁ : 0<g₁) (gS : g₁≤gram (gramSupport (R:ℝ) C))
    (gp₂ : 0<g₂) (gT : g₂≤gram (gramSupport (A:ℝ) B))
    (gp₃ : 0<g₃) (gU : g₃≤gram (gramSupport (D:ℝ) E))
    (ell : 0<(r.tau:ℝ)*logX n) (ellHi : (r.tau:ℝ)*logX n ≤ H) (ratio : (q:ℝ)/(2*n) ≤ Q)
    (bill : K*H*((1-α^2)/g₁+α^2*(1-β^2)/g₂+(α*β)^2/g₃+
       (Q^2*((1-α)^2*(Q5.PhaseUniform.phaseCostU R*(R:ℝ)^4/g₁^2)/(4*r.delta))+
        Q*(2*α*(1-α)*(R:ℝ)*((1-β)*A+β*D)+α^2*((1-β)*A+β*D)^2))/(1-r.delta)) ≤ h) :
    outerCharge r n q ≤ r.unitMass n*h/q +
      ∑ p∈pairSupport (r.kernel n) (gramSupport (R:ℝ) C) q, shortfall (r.kernel n)
        (nested (gramSupport (R:ℝ) C) (gramSupport (A:ℝ) B) α
          (blend (gramSupport (A:ℝ) B) (gramSupport (D:ℝ) E) β)) K p*
          quotientMass r n (p*q) (fun z=>siftIndicator z q) := by
  let S := gramSupport (R:ℝ) C
  let T := gramSupport (A:ℝ) B
  let U := gramSupport (D:ℝ) E
  let w := nested S T α (blend T U β)
  have hs : divClosed S := G12.support_divClosed (by exact_mod_cast hr)
  have ht : divClosed T := G12.support_divClosed (by exact_mod_cast ha)
  have hu : divClosed U := G12.support_divClosed (by exact_mod_cast he)
  have hb := three_outer squareAPI r n q hn hk hq ⟨hd.1.le,hd.2⟩ R C K α β
    (by exact_mod_cast hr) cut amp T U ht hu st tu
  change outerCharge r n q ≤ K*(((1-(r.delta:ℝ))*(2*n)/q)*
    ((1-α^2)/gram S+α^2*(1-β^2)/gram T+(α*β)^2/gram U)+phase r n q S w)+_ at hb
  let u := (q:ℝ)/(2*n)
  let c : ℝ := Q5.PhaseUniform.phaseCostU R
  have cq : 0 ≤ c := Rat.cast_nonneg.mpr (Q5.PhaseUniform.phaseCostU_nonneg R)
  have hp := phaseEstimate r n q R C g₁ c hn hq.1.pos hd gp₁ gS cq
    (Q5.PhaseUniform.phase_uniform R C (by omega) r n q hn hq.1.pos hd)
  have ph := nestedPhaseCap squareAPI r n q hn hq.1.pos hd S T U hs st tu α β R A D _
    ap a1 bp b1 (support_axis R C hr) (support_axis A B ha) (support_axis D E he) hp
  let F := (1-α)^2*(c*(R:ℝ)^4/g₁^2)/(4*r.delta)
  let X := 2*α*(1-α)*(R:ℝ)*((1-β)*A+β*D)+α^2*((1-β)*A+β*D)^2
  have bound : phase r n q S w ≤ u*F+X := ph.trans_eq (by dsimp [u,F,X];ring)
  have cp : 0≤1-α^2 := by nlinarith [mul_self_le_mul_self ap a1]
  have dp : 0≤1-β^2 := by nlinarith [mul_self_le_mul_self bp b1]
  have near : 0 ≤ 1-α := sub_nonneg.mpr a1
  have far : 0 ≤ 1-β := sub_nonneg.mpr b1
  have main := add_le_add (add_le_add (div_le_div_of_nonneg_left cp gp₁ gS)
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg α) dp) gp₂ gT))
    (div_le_div_of_nonneg_left (sq_nonneg (α*β)) gp₃ gU)
  have den : 0<1-(r.delta:ℝ) := by linarith [hd.2]
  have up : 0<u := div_pos (Nat.cast_pos.mpr hq.1.pos) (by positivity)
  have mass : (1-(r.delta:ℝ))*(2*n)/q=(1-r.delta)/u := by dsimp [u];field_simp <;> ring
  rw [mass] at hb
  have dpos := hd.1
  have pay := scalar u Q r.delta ((r.tau:ℝ)*logX n) H K ((1-α^2)/g₁+α^2*(1-β^2)/g₂+(α*β)^2/g₃)
    F X h up ratio ell ellHi den k0 (by positivity) (by dsimp [F];positivity) (by dsimp [X];positivity) bill
  apply hb.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left main (by positivity)) bound) k0).trans (pay.trans_eq ?_)
  change ((1-r.delta)/u/((r.tau:ℝ)*logX n))*h=(((1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*logX n))*h)/(q:ℝ)
  dsimp [u];field_simp <;> ring

#print axioms threeCore
end
end LegendreP2.Proofs.S8Mixed
