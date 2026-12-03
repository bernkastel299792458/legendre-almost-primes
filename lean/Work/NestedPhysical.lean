import NestedGram
import MixedPhase
namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton Finset G25
open private phase_bilinear remove flip from MixedPhase
set_option maxHeartbeats 0
noncomputable section
theorem outer_normalized (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (hn : 0<n) (hk : (r.kernel n).Valid)
    (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y)
    (hd : 0≤(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (R C K : ℝ) (hR : 1<R)
    (hC : 0<C ∧ C≤(r.kernel n).cut q) (hK : (r.kernel n).W-(r.kernel n).w q ≤ K)
    (w : ℕ → ℝ) (h1 : w 1 = 1) :
    let S := gramSupport R C
    outerCharge r n q ≤ K*(((1-(r.delta:ℝ))*(2*n)/q)*(gramForm S w w)+phase r n q S w)+
      ∑ p ∈ pairSupport (r.kernel n) S q, shortfall (r.kernel n) w K p*quotientMass r n (p*q) (fun b => siftIndicator b q) := by
  let S := gramSupport R C
  have hs : divClosed S := G12.support_divClosed hR
  rw [outerCharge_eq_quotient _ _ _ hq.1.pos]
  have bound := quotientMass_mono r n q (f:=markCharge (r.kernel n) q)
    (g:=fun v=>K*(divisorPoly S w v)^2+residual (r.kernel n) q S w K v)
    (fun v hv=>normalized_singleton _ _ _ ((Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1) hq R C K hR hC hK w h1)
  have combined : quotientMass r n q (markCharge (r.kernel n) q) ≤
      quotientMass r n q (fun v=>K*(divisorPoly S w v)^2)+quotientMass r n q (residual (r.kernel n) q S w K) := by
    simpa only [quotientMass,mul_add,sum_add_distrib] using bound
  rw [quotient_price sq r n q hn hq.1.pos hd S (fun d m=>(hs.2.1 d m).1) w K,
      residual_price r n q hq.1.pos hk hq.2.2 R C K w hK] at combined
  exact combined

theorem nested_phase (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (S T : Finset ℕ) (sub : T⊆S) (α : ℝ) (v : ℕ → ℝ) :
    phase r n q S (nested S T α v) = (1-α)^2*squarePhase r n q S+
      2*α*(1-α)*bilinear S T (selbergCoeff S) (v) (err r n q)+α^2*phase r n q T v := by
  let w := selbergCoeff S
  let z := v
  let u := supported T z
  let F := err r n q
  have sym (d e : ℕ) : F d e=F e d := by simp [F,err,Nat.lcm_comm]
  have exp : bilinear S S (nested S T α v) (nested S T α v) F =
      (1-α)^2*bilinear S S w w F+α*(1-α)*bilinear S S w u F+
      α*(1-α)*bilinear S S u w F+α^2*bilinear S S u u F := by
    unfold bilinear
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact sum_congr rfl (fun d _=> sum_congr rfl (fun e _=>by dsimp [w,z,u,nested];ring))
  have diag : bilinear S S u u F=bilinear T T z z F := by
    rw [remove S S T sub u z F,flip S T u z F sym,remove T S T sub z z F]
  change phase r n q S (nested S T α v) = (1-α)^2*phase r n q S w + 2*α*(1-α)*bilinear S T w z F + α^2*phase r n q T z
  rw [phase_bilinear sq,phase_bilinear sq,phase_bilinear sq]
  change bilinear S S (nested S T α v) (nested S T α v) F = _
  rw [exp,diag,flip S S u w F sym,remove S S T sub w z F]
  ring

theorem three_outer (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (hn : 0<n) (hk : (r.kernel n).Valid)
    (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y)
    (hd : 0≤(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (R C K α β : ℝ) (hR : 1<R)
    (hC : 0<C ∧ C≤(r.kernel n).cut q) (hK : (r.kernel n).W-(r.kernel n).w q ≤ K)
    (T U : Finset ℕ) (ht : divClosed T) (hu : divClosed U) (st : T⊆gramSupport R C) (tu : U⊆T) :
    let S := gramSupport R C
    let w := nested S T α (blend T U β)
    outerCharge r n q ≤ K*(((1-(r.delta:ℝ))*(2*n)/q)*
      ((1-α^2)/gram S+α^2*(1-β^2)/gram T+(α*β)^2/gram U)+phase r n q S w)+
      ∑ p ∈ pairSupport (r.kernel n) S q, shortfall (r.kernel n) w K p*quotientMass r n (p*q) (fun b => siftIndicator b q) := by
  let S := gramSupport R C
  have hs : divClosed S := G12.support_divClosed hR
  have inner : blend T U β 1 = 1 := nested_one T U ht hu.1 β _ (G12.optimal_square U hu).1
  have norm := nested_one S T hs ht.1 α (blend T U β) inner
  have bound := outer_normalized sq r n q hn hk hq hd R C K hR hC hK _ norm
  let w := nested S T α (blend T U β)
  change outerCharge r n q ≤ K*(((1-(r.delta:ℝ))*(2*n)/q)*gramForm S w w+phase r n q S w)+
    ∑ p ∈ pairSupport (r.kernel n) S q, shortfall (r.kernel n) w K p*quotientMass r n (p*q) (fun b => siftIndicator b q) at bound
  have gm : gramForm S w w=(1-α^2)/gram S+α^2*(1-β^2)/gram T+(α*β)^2/gram U := three_main S T U hs ht hu st tu α β
  rw [gm] at bound
  exact bound

#print axioms outer_normalized
#print axioms nested_phase
#print axioms three_outer
end
end LegendreP2.Proofs.S8Mixed
