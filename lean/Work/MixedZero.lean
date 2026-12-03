import MixedPhase
import PanelTree
import S9High.SecondaryGram

namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton G25 H25 S9Weighted S9Wide Finset LegendreP2.Interval K2 K2.PhaseSquareA
open private phase_bilinear from MixedPhase
open private phaseEstimate from S9High.OpenTree
set_option maxHeartbeats 0
set_option maxRecDepth 120000
noncomputable section

private theorem support_axis (R C : ℕ) (rp : 1<R) :
    ∑ d∈gramSupport (R:ℝ) C, |selbergCoeff (gramSupport (R:ℝ) C) d| ≤ R := by
  let S := gramSupport (R:ℝ) C
  have h := (G12.optimal_square S (G12.support_divClosed (by exact_mod_cast rp))).2.1
  have card : S.card ≤ R := by exact (card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  exact (sum_le_sum h).trans (by simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using (Nat.cast_le (α:=ℝ)).mpr card)

private theorem crude {r : BandRow} {n q R C A B : ℕ} (hn : 0<n) (hq : 0<q)
    (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (hr : 1<R) (ha : 1<A) :
    |bilinear (gramSupport (R:ℝ) C) (gramSupport (A:ℝ) B) (selbergCoeff (gramSupport (R:ℝ) C))
      (selbergCoeff (gramSupport (A:ℝ) B)) (err r n q)| ≤ (R:ℝ)*A := by
  apply (cross _ _ _ _ _ 1 (fun d h e k => ?_)).trans
  · rw [mul_one]
    exact mul_le_mul (support_axis R C hr) (support_axis A B ha) (sum_nonneg fun _ _=>abs_nonneg _) (Nat.cast_nonneg _)
  · exact (G16.lattice_smooth _ _ _ _ _ (by positivity)
        (Nat.cast_pos.mpr (Nat.mul_pos hq (Nat.lcm_pos (mem_filter.mp h).2.1 (mem_filter.mp k).2.1))) hd).trans (min_le_left _ _)

private theorem scalar (u Q d E H K M F X h : ℝ) (up : 0<u) (uq : u≤Q) (ep : 0<E) (eh : E≤H)
    (dp : 0<1-d) (kp : 0≤K) (mp : 0≤M) (fp : 0≤F) (xp : 0≤X)
    (bill : K*H*(M+(Q^2*F+Q*X)/(1-d)) ≤ h) :
    K*((1-d)/u*M+(u*F+X)) ≤ ((1-d)/u/E)*h := by
  have fee := add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ up.le uq 2) fp) (mul_le_mul_of_nonneg_right uq xp)
  have z : 0 ≤ M+(u^2*F+u*X)/(1-d) := by positivity
  have b := (mul_le_mul (mul_le_mul_of_nonneg_left eh kp) (add_le_add le_rfl (div_le_div_of_nonneg_right fee dp.le))
    z (mul_nonneg kp (ep.le.trans eh))).trans bill
  calc
    _ = ((1-d)/u/E)*(K*E*(M+(u^2*F+u*X)/(1-d))) := by field_simp [up.ne',ep.ne',dp.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

/-- Once the auxiliary cutoff lies below z, the tilted square can absorb every marked prime. -/
theorem mixed_empty (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n q R C A B : ℕ) (hn : 0<n)
    (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y) (hk : (r.kernel n).Valid)
    (hd : 0<(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (hr : 1<R) (ha : 1<A) (subR : A≤R) (subC : B≤C)
    (cut : 0<(C:ℝ) ∧ (C:ℝ)≤(r.kernel n).cut q) (α K Q g₁ g₂ H h : ℝ)
    (a0 : 0≤α) (a1 : α≤1) (k0 : 0≤K) (amp : (r.kernel n).W-(r.kernel n).w q ≤ K)
    (gp₁ : 0<g₁) (gS : g₁≤gram (gramSupport (R:ℝ) C)) (gp₂ : 0<g₂) (gT : g₂≤gram (gramSupport (A:ℝ) B))
    (ell : 0<(r.tau:ℝ)*logX n) (ellHi : (r.tau:ℝ)*logX n ≤ H) (ratio : (q:ℝ)/(2*n) ≤ Q)
    (empty : ∀ p∈pairSupport (r.kernel n) (gramSupport (R:ℝ) C) q,
      (r.kernel n).w p ≤ K*(1+blend (gramSupport (R:ℝ) C) (gramSupport (A:ℝ) B) α p)^2)
    (bill : K*H*((1-α^2)/g₁+α^2/g₂+(Q^2*((1-α)^2*(Q5.PhaseUniform.phaseCostU R*(R:ℝ)^4/g₁^2)/(4*r.delta))+
        Q*(2*α*(1-α)*((R:ℝ)*A)+α^2*(A:ℝ)^2))/(1-r.delta)) ≤ h) :
    outerCharge r n q ≤ r.unitMass n*h/q := by
  let S := gramSupport (R:ℝ) C
  let T := gramSupport (A:ℝ) B
  have tclosed : divClosed T := G12.support_divClosed (by exact_mod_cast ha)
  have sub : T⊆S := by
    intro d dm
    obtain ⟨ran,pos,sq,fac⟩ := mem_filter.mp dm
    apply mem_filter.mpr
    exact ⟨mem_range.mpr ((mem_range.mp ran).trans_le (by simpa using subR)),pos,sq,fun p h=> (fac p h).trans_le (Nat.cast_le.mpr subC)⟩
  have hb := outer squareAPI r n q hn hk hq ⟨hd.1.le,hd.2⟩ R C K α (by exact_mod_cast hr) cut amp T tclosed sub
  change outerCharge r n q ≤ K*(_+phase r n q S (blend S T α))+_ at hb
  have zero : ∀ p∈pairSupport (r.kernel n) S q, shortfall (r.kernel n) (blend S T α) K p=0 := by
    intro p hp; exact max_eq_left (sub_nonpos.mpr (empty _ hp))
  have vanish : ∑ p∈pairSupport (r.kernel n) S q, shortfall (r.kernel n) (blend S T α) K p *
      quotientMass r n (p*q) (fun b=>siftIndicator b q) = 0 := sum_eq_zero (fun p hp=>by rw [zero p hp,zero_mul])
  rw [vanish,add_zero] at hb
  let u := (q:ℝ)/(2*n)
  let c : ℝ := Q5.PhaseUniform.phaseCostU R
  have cq : 0≤c := Rat.cast_nonneg.mpr (Q5.PhaseUniform.phaseCostU_nonneg R)
  have hph := phaseEstimate r n q R C g₁ c hn hq.1.pos hd gp₁ gS cq
    (Q5.PhaseUniform.phase_uniform R C (by omega) r n q hn hq.1.pos hd)
  have crossH := (le_abs_self _).trans (crude (R:=R) (C:=C) (A:=A) (B:=B) hn hq.1.pos hd hr ha)
  have aux : squarePhase r n q T ≤ (A:ℝ)^2 := by
    change phase r n q T (selbergCoeff T) ≤ _
    rw [phase_bilinear squareAPI]
    simpa only [pow_two] using (le_abs_self _).trans (crude (R:=A) (C:=B) (A:=A) (B:=B) hn hq.1.pos hd ha ha)
  have zc : 0≤2*α*(1-α) := by have := sub_nonneg.mpr a1; positivity
  have ph := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hph (sq_nonneg (1-α)))
    (mul_le_mul_of_nonneg_left crossH zc)) (mul_le_mul_of_nonneg_left aux (sq_nonneg α))
  rw [phase_eq squareAPI r n q S T sub α] at hb
  have den : 0 < 1-(r.delta:ℝ) := by linarith [hd.2]
  have up : 0<u := div_pos (Nat.cast_pos.mpr hq.1.pos) (by positivity)
  have ma : 0≤1-α^2 := by nlinarith [mul_self_le_mul_self a0 a1]
  have main := add_le_add (div_le_div_of_nonneg_left ma gp₁ gS) (div_le_div_of_nonneg_left (sq_nonneg α) gp₂ gT)
  let F := (1-α)^2*(c*(R:ℝ)^4/g₁^2)/(4*r.delta)
  let X := 2*α*(1-α)*((R:ℝ)*A)+α^2*(A:ℝ)^2
  have phi : _ ≤ u*F+X := ph.trans_eq (by dsimp [u,F,X] <;> ring)
  have mass : (1-(r.delta:ℝ))*(2*n)/q=(1-r.delta)/u := by dsimp [u];field_simp <;> ring
  rw [mass] at hb
  have dk := hd.1
  have pay := scalar u Q r.delta ((r.tau:ℝ)*logX n) H K ((1-α^2)/g₁+α^2/g₂) F X h up ratio ell ellHi den k0
    (by positivity) (by dsimp [F];positivity) (by dsimp [X];positivity) bill
  refine (hb.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left main (by positivity)) phi) k0)).trans (pay.trans_eq ?_)
  change ((1-r.delta)/u/((r.tau:ℝ)*logX n))*h = (((1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*logX n))*h)/(q:ℝ)
  dsimp [u];field_simp <;> ring

#print axioms mixed_empty
end
end LegendreP2.Proofs.S8Mixed
