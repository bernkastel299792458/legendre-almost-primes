import LegendreP2.Proofs.G13.FullGram
import LegendreP2.Proofs.G28.SquarePrice
import LegendreP2.Proofs.K2.Tariff

/-! S9 §5. Fixed integer radius: Gram lower bound, vanishing/slack of residual pair coefficients, scalar price of the smoothed square.
Ported verbatim (namespace renamed) from the H25A task by work/port.py. -/

-- ==== from H25A FutureSquare26Part02.lean lines 119-600 ====
namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- A cube comparison certifies the remainder in the full Gram lower bound. -/
theorem lowerGram {R m g b : ℝ} (hR : 1 < R) (hm : 0 < m)
    (hc : m^3 ≤ R) (hb : b ≤ Real.log R) (hg : g ≤ b + 1.332 - 12/m) :
    g ≤ gram (gramSupport R R) := by
  have pr : 0 ≤ R := (zero_lt_one.trans hR).le
  have hroot : m ≤ R^(1/3:ℝ) := by
    have hh := Real.rpow_le_rpow (pow_nonneg hm.le 3) hc (by norm_num : 0 ≤ (1/3:ℝ))
    rwa [← Real.rpow_natCast m 3, ← Real.rpow_mul hm.le, show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,
      Real.rpow_one] at hh
  have hrem : R^(-(1/3):ℝ) ≤ 1/m := by
    rw [Real.rpow_neg pr, ← one_div]
    exact one_div_le_one_div_of_le hm hroot
  have H := (G13.full_gram R hR.le).2.2
  linarith only [hg,hb,mul_le_mul_of_nonneg_left hrem (by norm_num : (0:ℝ) ≤ 12),H,
    show (12:ℝ)/m = 12*(1/m) by ring]

private theorem affine_interval {k t z b x : ℝ} (hz : 0 ≤ k*z+t) (hb : 0 ≤ k*b+t)
    (hl : z ≤ x) (hr : x ≤ b) : 0 ≤ k*x+t := by
  rcases le_total 0 k with h | h
  · exact hz.trans (add_le_add (mul_le_mul_of_nonneg_left hl h) (le_refl t))
  · exact hb.trans (add_le_add (mul_le_mul_of_nonpos_left hr h) (le_refl t))

/-- A positive lower bound for the singleton Selberg polynomial clears
every marked prime if the affine inequalities hold at both endpoints. -/
theorem pair_zero {k : Greaves} {q p : ℕ} {R K g hi z zBase rho eta ell coef : ℝ}
    (hR : 1 < R) (hp : p ∈ pairSupport k (gramSupport R R) q)
    (hlog : Real.log R ≤ hi) (hG : g ≤ gram (gramSupport R R)) (hg : 0 < g)
    (hbase : 1 < zBase) (hpbase : zBase ≤ p) (hrho : 1 ≤ rho)
    (hratio : zBase ≤ rho*(zBase-1)) (hell : 0 < ell) (hlp : z ≤ Real.log p)
    (heta : 0 ≤ eta) (hK : 0 ≤ K) (hw : k.w p ≤ coef*(Real.log p/ell)^2)
    (hcoef : coef ≤ K*eta^2)
    (left : 0 ≤ 1-rho*(hi-z+1.48)/g-eta*z/ell)
    (right : 0 ≤ 1-rho*1.48/g-eta*hi/ell) :
    pairCoeff k (gramSupport R R) K p = 0 := by
  let S := gramSupport R R
  have hpr := (Finset.mem_filter.mp hp).2.1
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have p1 : 1 < (p:ℝ) := hbase.trans_le hpbase
  have hbnd : (p:ℝ) < R := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (show p ∈ gramSupport R R from (Finset.mem_filter.mp hp).1)).1)
  have hUp : Real.log p ≤ hi := (Real.log_le_log pp hbnd.le).trans hlog
  have hmul : (p:ℝ)/((p:ℝ)-1) ≤ rho := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [hratio, mul_nonneg (sub_nonneg.mpr hrho) (sub_nonneg.mpr hpbase)]
  have hmed := (G13.full_gram (R/p) ((one_le_div pp).mpr hbnd.le)).2.1
  rw [Real.log_div (zero_lt_one.trans hR).ne' pp.ne'] at hmed
  have sm0 : 0 ≤ gram (gramSupport (R/p) (R/p)) := Finset.sum_nonneg fun _ _ => by positivity
  have up : |selbergCoeff S p| * g ≤ rho*(hi-Real.log p+1.48) :=
    (mul_le_mul_of_nonneg_left hG (abs_nonneg _)).trans
      ((G28.primeCoeff_gram R R p hpr hR).trans (mul_le_mul hmul
        (hmed.trans (by linarith only [hlog])) sm0 (by linarith only [hrho])))
  have aff (x : ℝ) :
      (rho/g-eta/ell)*x + (1-rho*(hi+1.48)/g) =
        1-rho*(hi-x+1.48)/g-eta*x/ell := by ring
  have z1 : 0 ≤ (rho/g-eta/ell)*z + (1-rho*(hi+1.48)/g) := (aff z).symm ▸ left
  have b1 : 0 ≤ (rho/g-eta/ell)*hi + (1-rho*(hi+1.48)/g) := by
    rw [aff,sub_self,zero_add]; exact right
  have atp := affine_interval z1 b1 hlp hUp
  rw [aff] at atp
  have coefBound := (le_div_iff₀ hg).mpr up
  have poly : eta*(Real.log p/ell) ≤ 1+selbergCoeff S p := by
    have hn := neg_le_abs (selbergCoeff S p)
    rw [← mul_div_assoc]
    linarith only [coefBound,hn,atp]
  have hpos := mul_nonneg heta (div_nonneg (Real.log_natCast_nonneg p) hell.le)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos poly 2) hK
  change max 0 _ = 0
  apply max_eq_left
  have hc := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (Real.log p/ell))
  nlinarith only [hw,hc,hs]

theorem scalar_price {K Q n q ell ellHi R g G c delta height E : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < delta ∧ delta < 1)
    (he : 0 < ell) (heHi : ell ≤ ellHi) (hg : 0 < g) (hG : g ≤ G)
    (hk : 0 ≤ K) (hc : 0 ≤ c) (hsize : q/(2*n) ≤ Q)
    (hbound : E ≤ (q/(4*delta*(2*n)))*(c*R^4/g^2))
    (pay : K*ellHi*(1/g + c*(R^2*Q)^2/(4*delta*(1-delta)*g^2)) ≤ height) :
    K*(((1-delta)*(2*n)/q)/G+E) ≤ ((1-delta)*(2*n)/ell)*height/q := by
  let f := c/(4*delta*(1-delta)*g^2)
  let v := (q/(2*n))
  have hv : 0 ≤ v := div_nonneg hq.le (by positivity)
  have hf : 0 ≤ f := by
    dsimp [f]
    exact div_nonneg hc
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd.1.le) (sub_nonneg.mpr hd.2.le)) (sq_nonneg _))
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg R) hv) (mul_le_mul_of_nonneg_left hsize (sq_nonneg R)) 2) hf
  have hvG := one_div_le_one_div_of_le hg hG
  have ht : (1/G + f*(R^2*v)^2) ≤ (1/g + f*(R^2*Q)^2) := add_le_add hvG hm
  have hb := mul_le_mul_of_nonneg_left ht hk
  have hp := mul_le_mul hb heHi he.le (mul_nonneg hk (add_nonneg (by positivity) (mul_nonneg hf (sq_nonneg _))))
  have fee : K*(1/G + f*(R^2*v)^2)*ell ≤ height := hp.trans (by
    convert pay using 1 <;> dsimp [f] <;> ring)
  let scale := (1-delta)*(2*n)/(ell*q)
  have sc : 0 ≤ scale := by
    dsimp [scale]
    exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hd.2.le) (by positivity)) (mul_nonneg he.le hq.le)
  calc
    _ ≤ K*(((1-delta)*(2*n)/q)/G+(q/(4*delta*(2*n)))*(c*R^4/g^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hbound _) hk
    _ = scale*(K*(1/G + f*(R^2*v)^2)*ell) := by
      dsimp [v,f,scale]
      have hz : 1-delta ≠ 0 := (sub_pos.mpr hd.2).ne'
      field_simp [hz,hd.1.ne',hn.ne',he.ne',hq.ne',hg.ne',(hg.trans_le hG).ne']
      <;> ring
    _ ≤ scale*height := mul_le_mul_of_nonneg_left fee sc
    _ = _ := by
      dsimp [scale]; field_simp [he.ne',hq.ne'] <;> ring

end
end LegendreP2.Proofs.K2.MomentSquareA

namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem phaseEstimate (r : BandRow) (n q : ℕ) (R g c : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (hg : 0 < g) (hG : g ≤ gram (gramSupport R R))
    (mom : let S := gramSupport R R
      (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ)* |lcmCoeff S (selbergCoeff S) m|) ≤ c*R^4) :
    squarePhase r n q (gramSupport R R) ≤ ((q:ℝ)/(4*r.delta*(2*n)))*(c*R^4/g^2) := by
  let S := gramSupport R R
  let w := lcmCoeff S (selbergCoeff S)
  let E := fun d : ℕ => latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta
  let f : ℝ := q/(4*r.delta*(2*n))
  have hδ := hd.1
  have fn : 0 ≤ f := by dsimp [f]; positivity
  have pos : 0 ≤ ∑ m ∈ lcmSupport S, (m:ℝ)* |w m| := Finset.sum_nonneg (fun _ _ => by positivity)
  have m : (∑ m ∈ lcmSupport S, (m:ℝ)* |w m|) ≤ c*R^4/g^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hg)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hG 2) pos).trans mom
  apply le_trans _ (mul_le_mul_of_nonneg_left m fn)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hm
  obtain ⟨⟨u,v⟩,hprod,rfl⟩ := Finset.mem_image.mp hm
  have uv := Finset.mem_product.mp hprod
  have hu : 0 < u := (Finset.mem_filter.mp uv.1).2.1
  have hv : 0 < v := (Finset.mem_filter.mp uv.2).2.1
  let d := u.lcm v
  have hqd : 0 < q*d := Nat.mul_pos hq (Nat.lcm_pos hu hv)
  have h := G16.lattice_smooth ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta
    (by positivity) (Nat.cast_pos.mpr hqd) hd
  have ep : |E d| ≤ f*d := (h.trans (min_le_right _ _)).trans_eq (by
    dsimp [f]; rw [Nat.cast_mul]; ring)
  calc
    w d * E d ≤ |w d| * |E d| := by simpa only [abs_mul] using le_abs_self (w d*E d)
    _ ≤ |w d| * (f*d) := mul_le_mul_of_nonneg_left ep (abs_nonneg _)
    _ = f*((d:ℝ)* |w d|) := by ring

/-- A fixed-radius full square pays a particular prime on the original
window once its Gram, first moment and singleton discounts are certified. -/
theorem paidFixedAt (r : BandRow) (e : AbelStep) (n q : ℕ) (R K g Q ellHi c : ℝ) (hc : 0 ≤ c)
    (hn : 0 < n) (hp : q.Prime) (hk : (r.kernel n).Valid)
    (hz : (r.kernel n).z ≤ q) (hy : (q:ℝ) < (r.kernel n).y)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R) (hcut : R ≤ (r.kernel n).cut q)
    (hamp : (r.kernel n).W-(r.kernel n).w q ≤ K) (hK : 0 ≤ K)
    (hg : 0 < g) (hG : g ≤ gram (gramSupport R R))
    (he : 0 < (r.tau:ℝ)*logX n) (heHi : (r.tau:ℝ)*logX n ≤ ellHi)
    (hsize : (q:ℝ)/(2*n) ≤ Q)
    (zero : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q,
      pairCoeff (r.kernel n) (gramSupport R R) K p = 0)
    (mom : (gram (gramSupport R R))^2 * (∑ m ∈ lcmSupport (gramSupport R R),
      (m:ℝ)* |lcmCoeff (gramSupport R R) (selbergCoeff (gramSupport R R)) m|) ≤ c*R^4)
    (pay : K*ellHi*(1/g+c*(R^2*Q)^2/(4*(r.delta:ℝ)*(1-r.delta)*g^2)) ≤ (e.height:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*e.height/q := by
  have h := charge_le_square_and_pairs squareAPI r n q hk ⟨hp,hz,hy⟩ R R K hR
    ⟨zero_lt_one.trans hR,hcut⟩ hamp
  have e0 : quotientMass r n q (residualPairs (r.kernel n) q R R K) = 0 := by
    rw [residualPairs_price r n q hp.pos hk hy R R _ hamp]
    exact Finset.sum_eq_zero (fun p hm => by rw [zero p hm,zero_mul])
  rw [e0,add_zero,squarePart_price squareAPI r n q hn hp.pos ⟨hd.1.le,hd.2⟩ R R K hR] at h
  exact h.trans (scalar_price (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hp.pos)
    ⟨hd.1,hd.2.trans_lt (by norm_num)⟩ he heHi hg hG hK hc hsize
    (phaseEstimate r n q R g c hn hp.pos hd hg hG mom) pay)

/-- A fixed-radius full square pays a particular prime on the original
window once its Gram, first moment and singleton discounts are certified. -/
theorem paidFixed (r : BandRow) (e : AbelStep) (n q : ℕ) (R K g Q ellHi : ℝ)
    (hn : 0 < n) (hp : q.Prime) (hk : (r.kernel n).Valid)
    (hz : (r.kernel n).z ≤ q) (hy : (q:ℝ) < (r.kernel n).y)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R) (hcut : R ≤ (r.kernel n).cut q)
    (hamp : (r.kernel n).W-(r.kernel n).w q ≤ K) (hK : 0 ≤ K)
    (hg : 0 < g) (hG : g ≤ gram (gramSupport R R))
    (he : 0 < (r.tau:ℝ)*logX n) (heHi : (r.tau:ℝ)*logX n ≤ ellHi)
    (hsize : (q:ℝ)/(2*n) ≤ Q)
    (zero : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q,
      pairCoeff (r.kernel n) (gramSupport R R) K p = 0)
    (mom : (gram (gramSupport R R))^2 * (∑ m ∈ lcmSupport (gramSupport R R),
      (m:ℝ)* |lcmCoeff (gramSupport R R) (selbergCoeff (gramSupport R R)) m|) ≤ (3/10)*R^4)
    (pay : K*ellHi*(1/g+(3/10)*(R^2*Q)^2/(4*(r.delta:ℝ)*(1-r.delta)*g^2)) ≤ (e.height:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*e.height/q := paidFixedAt r e n q R K g Q ellHi (3/10) (by norm_num) hn hp hk hz hy hd hR hcut hamp hK
      hg hG he heHi hsize zero mom pay

#print axioms paidFixed
end
end LegendreP2.Proofs.K2.MomentSquareA


namespace LegendreP2.Proofs.K2.MomentSquareA
open LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem pair_slack {k : Greaves} {q p : ℕ} {R K g hi z zBase rho eta ell coef ε aP : ℝ}
    (hR : 1 < R) (hp : p ∈ pairSupport k (gramSupport R R) q)
    (hlog : Real.log R ≤ hi) (hG : g ≤ gram (gramSupport R R)) (hg : 0 < g)
    (hbase : 1 < zBase) (hpbase : zBase ≤ p) (hrho : 1 ≤ rho)
    (hratio : zBase ≤ rho*(zBase-1)) (hell : 0 < ell) (hlp : z ≤ Real.log p)
    (heta : 0 ≤ eta) (hK : 0 ≤ K) (hw : k.w p ≤ coef*(Real.log p/ell)^2)
    (hcoef : coef ≤ K*eta^2)
    (hε : 0 ≤ ε) (hPL : Real.log p ≤ aP)
    (left : -ε ≤ 1-rho*(hi-z+1.48)/g-eta*z/ell)
    (right : 0 ≤ 1-rho*1.48/g-eta*hi/ell) :
    pairCoeff k (gramSupport R R) K p ≤ 2*K*eta*(aP/ell)*ε := by
  let S := gramSupport R R
  have hpr := (Finset.mem_filter.mp hp).2.1
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have p1 : 1 < (p:ℝ) := hbase.trans_le hpbase
  have hbnd : (p:ℝ) < R := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp
    (show p ∈ gramSupport R R from (Finset.mem_filter.mp hp).1)).1)
  have hUp : Real.log p ≤ hi := (Real.log_le_log pp hbnd.le).trans hlog
  have hmul : (p:ℝ)/((p:ℝ)-1) ≤ rho := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [hratio, mul_nonneg (sub_nonneg.mpr hrho) (sub_nonneg.mpr hpbase)]
  have hmed := (G13.full_gram (R/p) ((one_le_div pp).mpr hbnd.le)).2.1
  rw [Real.log_div (zero_lt_one.trans hR).ne' pp.ne'] at hmed
  have sm0 : 0 ≤ gram (gramSupport (R/p) (R/p)) := Finset.sum_nonneg fun _ _ => by positivity
  have up : |selbergCoeff S p| * g ≤ rho*(hi-Real.log p+1.48) :=
    (mul_le_mul_of_nonneg_left hG (abs_nonneg _)).trans
      ((G28.primeCoeff_gram R R p hpr hR).trans (mul_le_mul hmul
        (hmed.trans (by linarith only [hlog])) sm0 (by linarith only [hrho])))
  have aff (x : ℝ) :
      (rho/g-eta/ell)*x + (1-rho*(hi+1.48)/g) =
        1-rho*(hi-x+1.48)/g-eta*x/ell := by ring
  have z1 : 0 ≤ (rho/g-eta/ell)*z + ((1-rho*(hi+1.48)/g)+ε) := by
    linarith only [aff z,left]
  have b1 : 0 ≤ (rho/g-eta/ell)*hi + ((1-rho*(hi+1.48)/g)+ε) := by
    have e := aff hi
    rw [sub_self,zero_add] at e
    linarith only [e,right,hε]
  have atp := affine_interval z1 b1 hlp hUp
  have cb := (le_div_iff₀ hg).mpr up
  let u := eta*(Real.log p/ell)
  let b := 1+selbergCoeff S p
  have hgap : u-b ≤ ε := by
    dsimp [u,b]
    have leA := neg_le_abs (selbergCoeff S p)
    rw [← mul_div_assoc]
    linarith only [cb,leA,atp,aff (Real.log p)]
  have u0 : 0 ≤ u := mul_nonneg heta (div_nonneg (Real.log_natCast_nonneg p) hell.le)
  have umax : u ≤ eta*(aP/ell) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hPL hell.le) heta
  have gapSq : u^2-b^2 ≤ 2*u*ε := by
    nlinarith only [mul_le_mul_of_nonneg_left hgap u0,sq_nonneg (u-b)]
  have fee : k.w p ≤ K*u^2 := by
    dsimp [u]
    have h := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (Real.log p/ell))
    nlinarith only [hw,h]
  have l := mul_le_mul_of_nonneg_left gapSq hK
  have uB := mul_le_mul_of_nonneg_right umax hε
  have uK := mul_le_mul_of_nonneg_left uB hK
  have epos : 0 ≤ K*(eta*(aP/ell))*ε :=
    mul_nonneg (mul_nonneg hK (u0.trans umax)) hε
  change max 0 (k.w p-K*b^2) ≤ _
  exact max_le (by linarith only [epos]) (by nlinarith only [fee,l,uK])

def smallPrimes (m P : ℕ) : Finset ℕ := (Nat.primesBelow P).filter (m ≤ ·)

private theorem pair_linear (r : BandRow) (n q p : ℕ) (hn : 0 < n) (hq : 11 < q)
    (hp : 0 < p) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    quotientMass r n (p*q) (fun v => siftIndicator v q) ≤
      (16/77:ℝ)*(((1-(r.delta:ℝ))*(2*n)/q)/p)+2311 := by
  have zq : 0 < q := by omega
  have h := MomentTariffA.pair_upper r n q p hn zq hp hd.1
  let x := ((1-(r.delta:ℝ))*(2*n))/(p*q:ℕ)
  let B := ⌈x⌉₊
  have hd' : 0 ≤ 1-(r.delta:ℝ) := by linarith only [hd.2]
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hd' (by positivity)) (by positivity)
  have hB : (B:ℝ) < x+1 := Nat.ceil_lt_add_one hx
  have hr : wheelCap 2310 (B%2310) ≤ 2310 := by
    apply Finset.sup_le
    intro j hj
    apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_range]
    exact (Nat.mod_lt B (by decide)).le
  have hdiv : (B/2310)*2310 ≤ B := Nat.div_mul_le_self _ _
  have hn0 : 2310*((B/2310)*480+wheelCap 2310 (B%2310)) ≤ 480*B+2310*2310 := by omega
  have hn1 : (2310:ℝ)*(((B/2310)*480+wheelCap 2310 (B%2310):ℕ):ℝ) ≤ 480*(B:ℝ)+2310*2310 := by
    exact_mod_cast hn0
  have eq : x = ((1-(r.delta:ℝ))*(2*n)/q)/p := by
    dsimp [x]; rw [Nat.cast_mul]; ring
  apply h.trans
  unfold MomentTariffA.pair
  simp only [show MomentTariffA.modulus q = 2310 by simp [MomentTariffA.modulus,hq]]
  change (((B/2310)*(2310:ℕ).totient+wheelCap 2310 (B%2310):ℕ):ℝ) ≤ _
  rw [show (2310:ℕ).totient = 480 by decide +kernel]
  change (((B/2310)*480+wheelCap 2310 (B%2310):ℕ):ℝ) ≤ _
  rw [← eq]
  linarith only [hn1,hB]

private theorem residual_cap (r : BandRow) (n q m P : ℕ) (R K D H N Q F T : ℝ)
    (hn : 0 < n) (hprime : q.Prime) (hq : 11 < q) (hk : (r.kernel n).Valid)
    (hy : (q:ℝ) < (r.kernel n).y) (hamp : (r.kernel n).W-(r.kernel n).w q ≤ K)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hdens : 0 ≤ D)
    (hsize : (q:ℝ)/(2*n) ≤ Q)
    (hF : 0 ≤ F) (hT : 0 ≤ T)
    (unit : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, p < P →
      quotientMass r n (p*q) (fun v => siftIndicator v q) ≤
        ((1-(r.delta:ℝ))*(2*n)/q)*(F/(p:ℝ)+T))
    (hsmall : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, p < P →
      m ≤ p ∧ pairCoeff (r.kernel n) (gramSupport R R) K p ≤ D)
    (hlarge : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, P ≤ p →
      pairCoeff (r.kernel n) (gramSupport R R) K p = 0)
    (hH : (∑ p ∈ smallPrimes m P, 1/(p:ℝ)) ≤ H) (hN : ((smallPrimes m P).card:ℝ) ≤ N) :
    quotientMass r n q (residualPairs (r.kernel n) q R R K) ≤
      ((1-(r.delta:ℝ))*(2*n)/q)*(D*(F*H+N*T)) := by
  let X := ((1-(r.delta:ℝ))*(2*n)/q)
  let A := pairSupport (r.kernel n) (gramSupport R R) q
  let f := fun p => pairCoeff (r.kernel n) (gramSupport R R) K p
  let g := fun p : ℕ => quotientMass r n (p*q) (fun v => siftIndicator v q)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hprime.pos
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < 1-(r.delta:ℝ) := by linarith only [hd.2]
  have hQ : 0 ≤ Q := (div_nonneg hq'.le (by positivity)).trans hsize
  have hX : 0 ≤ X := div_nonneg (mul_nonneg hd'.le (by positivity)) hq'.le
  let U := fun p : ℕ => F/(p:ℝ)+T
  have u0 (p : ℕ) : 0 ≤ U p := add_nonneg (div_nonneg hF (Nat.cast_nonneg _)) hT
  have sub : A.filter (· < P) ⊆ smallPrimes m P := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hl,(mem_filter.mp hm).2.1⟩,(hsmall p hm hl).1⟩
  have truncate : ∑ p ∈ A.filter (· < P), f p*g p = ∑ p ∈ A, f p*g p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hout
    have hl : P ≤ p := by simpa [hp] using hout
    rw [show f p = 0 from hlarge p hp hl,zero_mul]
  have each (p : ℕ) (hp : p ∈ A.filter (· < P)) : f p*g p ≤ X*D*U p := by
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    have pr := (mem_filter.mp hm).2.1
    have bound : g p ≤ X*U p := unit p hm hl
    have ff : 0 ≤ f p := le_max_left _ _
    calc
      _ ≤ f p*(X*U p) := mul_le_mul_of_nonneg_left bound ff
      _ ≤ D*(X*U p) := mul_le_mul_of_nonneg_right (hsmall p hm hl).2 (mul_nonneg hX (u0 p))
      _ = _ := by ring
  have totals : ∑ p ∈ smallPrimes m P, U p ≤ F*H+N*T := by
    calc
      _ = F*(∑ p ∈ smallPrimes m P, 1/(p:ℝ))+((smallPrimes m P).card:ℝ)*T := by
        simp [U,div_eq_mul_inv,Finset.sum_add_distrib,Finset.mul_sum,nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hH hF) (mul_le_mul_of_nonneg_right hN hT)
  rw [residualPairs_price r n q hprime.pos hk hy R R _ hamp]
  change (∑ p ∈ A, f p*g p) ≤ _
  rw [← truncate]
  calc
    _ ≤ ∑ p ∈ A.filter (· < P), X*D*U p := sum_le_sum each
    _ ≤ ∑ p ∈ smallPrimes m P, X*D*U p := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mul_nonneg (mul_nonneg hX hdens) (u0 p))
    _ = X*D*(∑ p ∈ smallPrimes m P, U p) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left totals (mul_nonneg hX hdens)).trans_eq (by dsimp [X]; ring)


theorem paidFixedPairsWith (r : BandRow) (e : AbelStep) (n q m P : ℕ) (R K g Q ellHi c D H N F T : ℝ) (hc : 0 ≤ c)
    (hn : 0 < n) (hp : q.Prime) (hq : 11 < q) (hk : (r.kernel n).Valid)
    (hz : (r.kernel n).z ≤ q) (hy : (q:ℝ) < (r.kernel n).y)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R) (hcut : R ≤ (r.kernel n).cut q)
    (hamp : (r.kernel n).W-(r.kernel n).w q ≤ K) (hK : 0 ≤ K)
    (hg : 0 < g) (hG : g ≤ gram (gramSupport R R))
    (he : 0 < (r.tau:ℝ)*logX n) (heHi : (r.tau:ℝ)*logX n ≤ ellHi)
    (hsize : (q:ℝ)/(2*n) ≤ Q)
    (hdens : 0 ≤ D)
    (hF : 0 ≤ F) (hT : 0 ≤ T)
    (unit : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, p < P →
      quotientMass r n (p*q) (fun v => siftIndicator v q) ≤
        ((1-(r.delta:ℝ))*(2*n)/q)*(F/(p:ℝ)+T))
    (hsmall : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, p < P →
      m ≤ p ∧ pairCoeff (r.kernel n) (gramSupport R R) K p ≤ D)
    (hlarge : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, P ≤ p →
      pairCoeff (r.kernel n) (gramSupport R R) K p = 0)
    (hH : (∑ p ∈ smallPrimes m P, 1/(p:ℝ)) ≤ H) (hN : ((smallPrimes m P).card:ℝ) ≤ N)
    (mom : (gram (gramSupport R R))^2 * (∑ m ∈ lcmSupport (gramSupport R R),
      (m:ℝ)* |lcmCoeff (gramSupport R R) (selbergCoeff (gramSupport R R)) m|) ≤ c*R^4)
    (pay : K*ellHi*(1/g+c*(R^2*Q)^2/(4*(r.delta:ℝ)*(1-r.delta)*g^2)) +
      ellHi*D*(F*H+N*T) ≤ (e.height:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*e.height/q := by
  let core := K*ellHi*(1/g+c*(R^2*Q)^2/(4*(r.delta:ℝ)*(1-r.delta)*g^2))
  let rate := D*(F*H+N*T)
  let ell := (r.tau:ℝ)*logX n
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < 1-(r.delta:ℝ) := by linarith only [hd.2]
  have hQ := (div_nonneg hq'.le (show 0 ≤ (2:ℝ)*n by positivity)).trans hsize
  have hH0 : 0 ≤ H := (Finset.sum_nonneg (fun _ _ => by positivity)).trans hH
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  have rate0 : 0 ≤ rate := by dsimp [rate]; positivity
  have hm : 0 ≤ r.unitMass n := div_nonneg (mul_nonneg hd'.le (by positivity)) he.le
  have hex : (r.unitMass n/q)*ell = X := by
    let a : ℝ := (1-(r.delta:ℝ))*(2*n)
    change (a/ell/q)*ell = a/q
    have he0 : ell ≠ 0 := he.ne'
    field_simp [he0,hq'.ne']
  have big := charge_le_square_and_pairs squareAPI r n q hk ⟨hp,hz,hy⟩ R R K hR
    ⟨zero_lt_one.trans hR,hcut⟩ hamp
  rw [squarePart_price squareAPI r n q hn hp.pos ⟨hd.1.le,hd.2⟩ R R K hR] at big
  have square := scalar_price hn' hq' ⟨hd.1,hd.2.trans_lt (by norm_num)⟩ he heHi hg hG hK hc hsize
    (phaseEstimate r n q R g c hn hp.pos hd hg hG mom) (show core ≤ core from le_rfl)
  have small := residual_cap r n q m P R K D H N Q F T hn hp hq hk hy hamp hd hdens hsize hF hT unit hsmall hlarge hH hN
  change _ ≤ X*rate at small
  have sc : X*rate ≤ (r.unitMass n/q)*(ellHi*rate) := by
    rw [← hex,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heHi rate0) (div_nonneg hm hq'.le)
  have c0 : _ ≤ r.unitMass n*core/q := square
  have budget : core+ellHi*rate ≤ (e.height:ℝ) := by
    dsimp [core,rate]; linarith only [pay]
  calc
    _ ≤ _ := big
    _ ≤ r.unitMass n*core/q+(r.unitMass n/q)*(ellHi*rate) := add_le_add c0 (small.trans sc)
    _ = (r.unitMass n/q)*(core+ellHi*rate) := by ring
    _ ≤ (r.unitMass n/q)*e.height := mul_le_mul_of_nonneg_left budget (div_nonneg hm hq'.le)
    _ = _ := by ring

theorem paidFixedPairs (r : BandRow) (e : AbelStep) (n q m P : ℕ) (R K g Q ellHi c D H N : ℝ) (hc : 0 ≤ c)
    (hn : 0 < n) (hp : q.Prime) (hq : 11 < q) (hk : (r.kernel n).Valid)
    (hz : (r.kernel n).z ≤ q) (hy : (q:ℝ) < (r.kernel n).y)
    (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R) (hcut : R ≤ (r.kernel n).cut q)
    (hamp : (r.kernel n).W-(r.kernel n).w q ≤ K) (hK : 0 ≤ K)
    (hg : 0 < g) (hG : g ≤ gram (gramSupport R R))
    (he : 0 < (r.tau:ℝ)*logX n) (heHi : (r.tau:ℝ)*logX n ≤ ellHi)
    (hsize : (q:ℝ)/(2*n) ≤ Q)
    (hdens : 0 ≤ D)
    (hsmall : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, p < P →
      m ≤ p ∧ pairCoeff (r.kernel n) (gramSupport R R) K p ≤ D)
    (hlarge : ∀ p ∈ pairSupport (r.kernel n) (gramSupport R R) q, P ≤ p →
      pairCoeff (r.kernel n) (gramSupport R R) K p = 0)
    (hH : (∑ p ∈ smallPrimes m P, 1/(p:ℝ)) ≤ H) (hN : ((smallPrimes m P).card:ℝ) ≤ N)
    (mom : (gram (gramSupport R R))^2 * (∑ m ∈ lcmSupport (gramSupport R R),
      (m:ℝ)* |lcmCoeff (gramSupport R R) (selbergCoeff (gramSupport R R)) m|) ≤ c*R^4)
    (pay : K*ellHi*(1/g+c*(R^2*Q)^2/(4*(r.delta:ℝ)*(1-r.delta)*g^2)) +
      ellHi*D*((16/77)*H+2311*N*Q/(1-r.delta)) ≤ (e.height:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*e.height/q := by
  let X := (1-(r.delta:ℝ))*(2*n)/q
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
  have hd' : 0 < 1-(r.delta:ℝ) := by linarith only [hd.2]
  have hQ : 0 ≤ Q := (div_nonneg hq'.le (by positivity)).trans hsize
  have addOne : 1 ≤ X*(Q/(1-r.delta)) := by
    have hr := (div_le_iff₀ (show (0:ℝ) < 2*n by positivity)).mp hsize
    calc
      (1:ℝ) ≤ (2*n)*Q/q := (le_div_iff₀ hq').mpr (by linarith only [hr])
      _ = _ := by dsimp [X]; field_simp [hq'.ne',hd'.ne'] <;> ring
  have unit (p : ℕ) (hm : p ∈ pairSupport (r.kernel n) (gramSupport R R) q) (_hl : p < P) :
      quotientMass r n (p*q) (fun v => siftIndicator v q) ≤ X*((16/77)/(p:ℝ)+2311*Q/(1-r.delta)) := by
    have pr := (mem_filter.mp hm).2.1
    apply (pair_linear r n q p hn hq pr.pos hd).trans
    change (16/77:ℝ)*(X/p)+2311 ≤ X*((16/77)/(p:ℝ)+2311*Q/(1-r.delta))
    calc
      _ ≤ (16/77:ℝ)*(X/p)+2311*(X*(Q/(1-r.delta))) := by
        apply add_le_add le_rfl
        simpa only [mul_one] using mul_le_mul_of_nonneg_left addOne (by norm_num : (0:ℝ) ≤ 2311)
      _ = _ := by ring
  apply paidFixedPairsWith r e n q m P R K g Q ellHi c D H N (16/77) (2311*Q/(1-r.delta))
    hc hn hp hq hk hz hy hd hR hcut hamp hK hg hG he heHi hsize hdens (by norm_num) (by positivity)
    unit hsmall hlarge hH hN mom
  convert pay using 1 <;> ring

#print axioms pair_slack
#print axioms paidFixedPairs

end
end LegendreP2.Proofs.K2.MomentSquareA
