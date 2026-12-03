import MixedGram
import LegendreP2.Proofs.H25.WheelSquareSingleton
import LegendreP2.Proofs.G25.PairPrice
import LegendreP2.Proofs.G25.SquarePrice

namespace LegendreP2.Proofs.S8Mixed
open LegendreP2.Skeleton Finset G25
open private quotient_divisor_mass square_lcm from LegendreP2.Proofs.G25.SquareLattice
noncomputable section

def shortfall (k : Greaves) (w : ℕ → ℝ) (K : ℝ) (p : ℕ) :=
  max 0 (k.w p - K*(1+w p)^2)

def residual (k : Greaves) (q : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (K : ℝ) (v : ℕ) :=
  ∑ p ∈ primeBand v k.z (k.cut q), max 0 (k.w p - K*(1+(if p∈S then w p else 0))^2)*siftIndicator (v/p) q

/-- The marked quotient proof uses only normalization of the chosen square weights. -/
theorem normalized_singleton (k : Greaves) (q v : ℕ) (hv : 0<v)
    (hq : q.Prime ∧ k.z ≤ q ∧ (q:ℝ)<k.y) (R C K : ℝ) (hR : 1<R)
    (hC : 0<C ∧ C≤k.cut q) (hK : k.W-k.w q≤K) (w : ℕ → ℝ) (h1 : w 1=1) :
    markCharge k q v ≤ K*(divisorPoly (gramSupport R C) w v)^2+residual k q (gramSupport R C) w K v := by
  classical
  let P : LegendreP2.Greaves.Params := ⟨k.D,k.g,k.U,k.V,k.z,k.Z⟩
  let S := gramSupport R C
  let B := primeBand v k.z (k.cut q)
  have hK0 : 0 ≤ K := (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W)).trans hK
  have sum_at (f : ℕ → ℝ) {p : ℕ} (hp : p ∈ B) (hs : LegendreP2.Greaves.Rough (v/p) q) :
      (∑ j ∈ B, f j * siftIndicator (v/j) q) = f p := by
    rw [sum_eq_single_of_mem p hp]
    · change ∀ j ∈ (v/p).primeFactors, (q:ℝ) ≤ (j:ℝ) at hs
      simp only [siftIndicator, if_pos hs, mul_one]
    · intro j hj hne
      have hn : ¬ LegendreP2.Greaves.Rough (v/j) q :=
        fun h => hne (LegendreP2.Greaves.mark_unique P hq.2.1 hj hp h)
      change ¬ ∀ t ∈ (v/j).primeFactors, (q:ℝ) ≤ (t:ℝ) at hn
      simp only [siftIndicator, if_neg hn, mul_zero]
  change _ * _ + (∑ p ∈ B, k.w p * siftIndicator (v/p) q) ≤
    K*(divisorPoly S w v)^2 + ∑ p ∈ B, _ * siftIndicator (v/p) q
  by_cases he : ∃ p ∈ B, LegendreP2.Greaves.Rough (v/p) q
  · obtain ⟨p,hp,hs⟩ := he
    have hnot := LegendreP2.Greaves.mark_exclusive P hp
    change ¬ ∀ t ∈ v.primeFactors, k.cut q ≤ (t:ℝ) at hnot
    obtain ⟨pf,_,_⟩ := mem_filter.mp hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pf
    have cq := hC.2.trans (P.cut_le hq.2.1)
    have sc : siftIndicator (v/p) C = 1 := by
      apply if_pos
      exact fun j hj => cq.trans (hs j hj)
    have poly := G12.poly_of_singleton h1 hR pp dv sc hv
    rw [sum_at k.w hp hs, sum_at _ hp hs, poly]
    simp only [siftIndicator,if_neg hnot,mul_zero,zero_add]
    linarith only [le_max_right 0 (k.w p - K*(1+(if p ∈ S then w p else 0))^2)]
  · have sum_zero (f : ℕ → ℝ) : (∑ p ∈ B, f p * siftIndicator (v/p) q) = 0 := by
      apply sum_eq_zero
      intro p hp
      have hn : ¬ ∀ t ∈ (v/p).primeFactors, (q:ℝ) ≤ (t:ℝ) := fun hr => he ⟨p,hp,hr⟩
      simp only [siftIndicator,if_neg hn,mul_zero]
    rw [sum_zero, sum_zero, add_zero, add_zero]
    by_cases hs : ∀ p ∈ v.primeFactors, k.cut q ≤ (p:ℝ)
    · have hsC : siftIndicator v C = 1 := if_pos (fun p hp => hC.2.trans (hs p hp))
      rw [G12.poly_of_sifted h1 hR hsC hv]
      simpa only [siftIndicator,if_pos hs,mul_one,one_pow] using hK
    · simpa only [siftIndicator,if_neg hs,mul_zero] using mul_nonneg hK0 (sq_nonneg (divisorPoly S w v))

private theorem pair_expansion (k : Greaves) (v q : ℕ) (hv : 0 < v)
    (hk : k.Valid) (hq : 0 < q) (hy : (q:ℝ) < k.y)
    (R C K : ℝ) (w : ℕ → ℝ) (hK : k.W-k.w q ≤ K) :
    let S := gramSupport R C
    residual k q S w K v =
      ∑ p ∈ pairSupport k S q, if p ∣ v then shortfall k w K p * siftIndicator (v/p) q else 0 := by
  classical
  let S := gramSupport R C
  let B := primeBand v k.z (k.cut q)
  change (∑ p ∈ B, _) = _
  rw [← sum_filter]
  have heq : (pairSupport k S q).filter (· ∣ v) = B.filter (· ∈ S) := by
    ext p
    simp only [pairSupport, B, primeBand, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hs,hp,hz,hc⟩,hd⟩
      exact ⟨⟨⟨hp,hd,hv.ne'⟩,hz,hc⟩,hs⟩
    · rintro ⟨⟨⟨hp,hd,_⟩,hz,hc⟩,hs⟩
      exact ⟨⟨hs,hp,hz,hc⟩,hd⟩
  rw [heq, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : p ∈ S
  · simp only [S, hs, shortfall, residual] at *
    simp_all
  · have h := (wheel_pair_amplitude k hk hq hy hp).trans hK
    change p ∉ gramSupport R C at hs
    simp [residual, shortfall,S, hs, max_eq_left (sub_nonpos.mpr h)]


theorem residual_price (r : BandRow) (n q : ℕ) (hq : 0 < q)
    (hk : (r.kernel n).Valid) (hy : (q:ℝ) < (r.kernel n).y)
    (R C K : ℝ) (w : ℕ → ℝ) (hK : (r.kernel n).W-(r.kernel n).w q ≤ K) :
    let k := r.kernel n
    let S := gramSupport R C
    quotientMass r n q (residual k q S w K) =
      ∑ p ∈ pairSupport k S q, shortfall k w K p *
        quotientMass r n (p*q) (fun w => siftIndicator w q) := by
  classical
  let k := r.kernel n
  let S := gramSupport R C
  let P := pairSupport k S q
  change (∑ v ∈ quotientWindow n q, _) = ∑ p ∈ P, _
  calc
    _ = ∑ v ∈ quotientWindow n q, ∑ p ∈ P, windowWeight n r.delta (v*q) *
        (if p ∣ v then shortfall k w K p * siftIndicator (v/p) q else 0) := by
      apply sum_congr rfl
      intro v hv
      rw [pair_expansion k v q (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1)
        hk hq hy R C K w hK, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      have hp' := (mem_filter.mp hp).2.1.pos
      rw [← quotientMass_divisor r n q p hp' (fun w => siftIndicator w q)]
      simp only [quotientMass, mul_sum]
      apply sum_congr rfl
      intro v _
      split <;> ring

theorem quotient_lattice (residue : type_of% residue_mass) (group : type_of% lcm_group)
    (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2) (S : Finset ℕ) (pos : ∀ d ∈ S, 0<d) (w : ℕ → ℝ) (K : ℝ) :
    quotientMass r n q (fun v => K*(divisorPoly S w v)^2) =
      K * ∑ d ∈ lcmSupport S, lcmCoeff S w d *
        ((1-(r.delta:ℝ))*(2*n)/((q*d:ℕ):ℝ) +
          latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta) := by
  classical
  change (∑ v ∈ quotientWindow n q, windowWeight n r.delta (v*q) * (K*(divisorPoly S w v)^2)) = _
  simp_rw [square_lcm group, mul_left_comm (windowWeight ..) K]
  rw [← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hd
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hpos := Nat.lcm_pos (pos i hi) (pos j hj)
  have hstep := Nat.mul_pos hq hpos
  have hx := residue n (q*Nat.lcm i j) 0 r.delta hn hstep hstep hδ
  simp only [Nat.cast_zero, neg_zero, zero_div] at hx
  rw [← hx, ← quotient_divisor_mass _ _ _ _ hq]
  unfold quotientMass
  rw [mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

def phase (r : BandRow) (n q : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ d ∈ lcmSupport S, lcmCoeff S w d*latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta

theorem quotient_price (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (hn : 0<n) (hq : 0<q)
    (hd : 0≤(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (S : Finset ℕ) (pos : ∀ d ∈ S, 0<d)
    (w : ℕ → ℝ) (K : ℝ) :
    quotientMass r n q (fun v => K*(divisorPoly S w v)^2) =
      K*(((1-(r.delta:ℝ))*(2*n)/q)*gramForm S w w+phase r n q S w) := by
  rw [quotient_lattice sq.residue sq.lcm r n q hn hq hd S pos w K]
  congr 1
  simp only [mul_add, sum_add_distrib, phase, Nat.cast_mul]
  congr 1
  let mass := (1-(r.delta:ℝ))*(2*n)/(q:ℝ)
  calc
    _ = ∑ d ∈ lcmSupport S, mass*(lcmCoeff S w d*(d:ℝ)⁻¹) := by
      apply sum_congr rfl
      intro d _
      dsimp [mass]; rw [div_mul_eq_div_div]; ring
    _ = _ := by
      rw [← mul_sum,←sq.lcm S w (fun d => (d:ℝ)⁻¹)]
      simp only [mass, gramForm, div_eq_mul_inv]

/-- Physical outer charge for the mixed Selberg square on the actual q and pq windows. -/
theorem outer (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (hn : 0<n) (hk : (r.kernel n).Valid)
    (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q:ℝ)<(r.kernel n).y)
    (hd : 0≤(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2) (R C K α : ℝ) (hR : 1<R)
    (hC : 0<C ∧ C≤(r.kernel n).cut q) (hK : (r.kernel n).W-(r.kernel n).w q ≤ K)
    (T : Finset ℕ) (hT : divClosed T) (sub : T⊆gramSupport R C) :
    let S := gramSupport R C
    let w := blend S T α
    outerCharge r n q ≤ K*(((1-(r.delta:ℝ))*(2*n)/q)*((1-α^2)/gram S+α^2/gram T)+phase r n q S w)+
      ∑ p ∈ pairSupport (r.kernel n) S q, shortfall (r.kernel n) w K p*quotientMass r n (p*q) (fun b => siftIndicator b q) := by
  let S := gramSupport R C
  let w := blend S T α
  have hs : divClosed S := G12.support_divClosed hR
  have h1 : w 1=1 := by
    simp [w,blend,supported,hT.1,(G12.optimal_square S hs).1,(G12.optimal_square T hT).1]
  rw [outerCharge_eq_quotient _ _ _ hq.1.pos]
  have bound := quotientMass_mono r n q (f:=markCharge (r.kernel n) q)
    (g:=fun v=>K*(divisorPoly S w v)^2+residual (r.kernel n) q S w K v)
    (fun v hv=>normalized_singleton _ _ _ ((Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1) hq R C K hR hC hK w h1)
  have combined : quotientMass r n q (markCharge (r.kernel n) q) ≤
      quotientMass r n q (fun v=>K*(divisorPoly S w v)^2)+quotientMass r n q (residual (r.kernel n) q S w K) := by
    simpa only [quotientMass,mul_add,sum_add_distrib] using bound
  rw [quotient_price sq r n q hn hq.1.pos hd S (fun d m=>(hs.2.1 d m).1) w K,
      main S T hs hT sub α,residual_price r n q hq.1.pos hk hq.2.2 R C K w hK] at combined
  exact combined

#print axioms outer
end
end LegendreP2.Proofs.S8Mixed
