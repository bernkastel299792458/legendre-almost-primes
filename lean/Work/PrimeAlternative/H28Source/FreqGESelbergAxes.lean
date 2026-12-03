import LegendreP2.Proofs.H28.MeanAxis
import LegendreP2.Proofs.H28.Interfaces
import LegendreP2.Proofs.H28.FreqGEAxes

/-! Convert the certified 12-by-16 Selberg second moments into a
dyadic energy at a real upper endpoint. At subsequent depths use the
pointwise Selberg optimum and the number of positive integers. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def GEMeanReceipt (R C : ℝ) (cap : ℕ → ℕ → ℝ) : Prop :=
  ∀ k j N : ℕ, j<12 → ∀ J : Finset ℕ,
    (∀ u ∈ J, k*u ∈ gramSupport R C ∧ R ≤ ((k*u:ℕ):ℝ)*(2:ℝ)^(j+1) ∧ u ≤ N) →
    (gram (gramSupport R C))^2*(∑ u ∈ J, (selbergCoeff (gramSupport R C) (k*u))^2) ≤
      ((k:ℝ)/k.totient)^2*(cap (k.gcd 210) j*1.0715)*N

theorem geMeanLift (R C G Z : ℝ) (k j N : ℕ) (J : Finset ℕ) (w cap : ℕ → ℕ → ℝ)
    (hR : 1<R) (hG : 0<G) (gramLower : G ≤ gram (gramSupport R C))
    (z0 : 0 ≤ Z) (kSq : Squarefree k) (kN : k ≤ N)
    (receipt : GEMeanReceipt R C cap)
    (w0 : 0 ≤ w (k.gcd 210) j)
    (head : j<12 → (((k.gcd 210:ℕ):ℝ)/(k.gcd 210).totient)^2 *
      (cap (k.gcd 210) j*1.0715) ≤ (G*w (k.gcd 210) j)^2)
    (tail : 12 ≤ j → 1 ≤ w (k.gcd 210) j)
    (loc : ∀ u ∈ J, k*u ∈ gramSupport R C ∧ R ≤ ((k*u:ℕ):ℝ)*(2:ℝ)^(j+1) ∧ (u:ℝ) ≤ Z) :
    (∑ u ∈ J, |selbergCoeff (gramSupport R C) (k*u)|^2) ≤
      (primeProduct totientExcess (largePrimes N) k) * (w (k.gcd 210) j)^2*Z := by
  let S := gramSupport R C
  let P := primeProduct totientExcess (largePrimes N) k
  let W := w (k.gcd 210) j
  have bigOne : 1 ≤ P := by
    change 1 ≤ ∏ p ∈ largePrimes N, _
    apply (prod_const_one (s:=largePrimes N) (M:=ℝ)).ge.trans
    apply prod_le_prod₀ (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1))
    intro p hp
    have prime := (mem_filter.mp hp).2.1
    have pp : (1:ℝ)<p := by exact_mod_cast prime.one_lt
    have h : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
    unfold totientExcess
    split <;> nlinarith [sq_nonneg (primeRatio p-1)]
  have p0 := zero_le_one.trans bigOne
  have support (u : ℕ) (hu : u ∈ J) : 0<u := Nat.pos_of_mul_pos_left (mem_filter.mp (loc u hu).1).2.1
  have Ncut (u : ℕ) (hu : u ∈ J) : u ≤ ⌊Z⌋₊ := Nat.le_floor (loc u hu).2.2
  by_cases short : j<12
  · have pay := receipt k j ⌊Z⌋₊ short J (fun u hu => ⟨(loc u hu).1,(loc u hu).2.1,Ncut u hu⟩)
    rw [splitTotient k N kSq kN] at pay
    simp only [sq_abs]
    apply le_of_mul_le_mul_left (a:=G^2) _ (sq_pos_of_pos hG)
    calc
      _ ≤ (gram S)^2*(∑ u ∈ J, (selbergCoeff S (k*u))^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG.le gramLower 2) (sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ _ := pay
      _ = P*((((k.gcd 210:ℕ):ℝ)/(k.gcd 210).totient)^2*(cap (k.gcd 210) j*1.0715))*⌊Z⌋₊ := by ring
      _ ≤ P*(G*W)^2*Z := mul_le_mul (mul_le_mul_of_nonneg_left (head short) p0) (Nat.floor_le z0)
        (Nat.cast_nonneg _) (mul_nonneg p0 (sq_nonneg _))
      _ = _ := by ring
  · have unit (u : ℕ) (hu : u ∈ J) : |selbergCoeff S (k*u)|^2 ≤ 1 :=
      (pow_le_pow_left₀ (abs_nonneg _) ((selberg.optimal S (G12.support_divClosed hR)).2.1 _ (loc u hu).1) 2).trans_eq
        (by norm_num)
    have sub : J ⊆ Icc 1 ⌊Z⌋₊ := fun u hu => mem_Icc.mpr ⟨support u hu,Ncut u hu⟩
    have card : J.card ≤ ⌊Z⌋₊ := by simpa using card_le_card sub
    have count : (J.card:ℝ) ≤ Z := (Nat.cast_le.mpr card).trans (Nat.floor_le z0)
    have ww : 1 ≤ W^2 := by have := tail (by omega); change 1 ≤ W at this; nlinarith [sq_nonneg (W-1)]
    have coefficient := one_le_mul_of_one_le_of_one_le bigOne ww
    exact (show (∑ u ∈ J, |selbergCoeff S (k*u)|^2) ≤ (J.card:ℝ) by simpa using sum_le_sum unit).trans
      (count.trans (by simpa using mul_le_mul_of_nonneg_right coefficient z0))

#print axioms geMeanLift
end
end LegendreP2.Proofs.H28

/-! The two energy receipts on the actual product and divisor fibers.
The sparse outer prime contributes its reciprocal sum, not its cardinal. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem geWeightSq (t : Bool) (f : ℕ → ℝ) (u : ℕ) :
    (transformWeight t f u)^2=(f u)^2 := by cases t <;> simp [transformWeight,sq_abs]

theorem geSelbergAxes (Q : Finset ℕ) (M g e : ℕ) (R C T G α recip : ℝ)
    (sq : Squarefree (g*e)) (hg : 0<g) (he : 0<e) (kg : g*e ≤ M^2)
    (w : ℕ → ℝ) (s : Bool) (W cap : ℕ → ℕ → ℝ) (receipt : GEMeanReceipt R C cap)
    (hr : 1<R) (ht : 0<T) (hG : 0<G) (gramLower : G ≤ gram (gramSupport R C))
    (ra : 0 ≤ recip) (amp : ∀ q ∈ Q, (w q)^2 ≤ α^2)
    (qsum : (∑ q ∈ Q, (q:ℝ)⁻¹) ≤ recip)
    (prime : ∀ q ∈ Q, q.Prime ∧ C ≤ (q:ℝ) ∧ (q:ℝ) ≤ T)
    (w0 : ∀ j, 0 ≤ W ((g*e).gcd 210) j)
    (head : ∀ j < 12, ((((g*e).gcd 210:ℕ):ℝ)/((g*e).gcd 210).totient)^2 *
      (cap ((g*e).gcd 210) j*1.0715) ≤ (G*W ((g*e).gcd 210) j)^2)
    (tail : ∀ j, 12 ≤ j → 1 ≤ W ((g*e).gcd 210) j) :
    let J := geAxis (gramSupport R C) M g e
    let P := primeProduct totientExcess (largePrimes (M^2)) (g*e)
    let d := (g*e).gcd 210
    let H := T*R/(g*e:ℕ)
    let V := R/(g*e:ℕ)
    let b := fun u => transformWeight s (selbergCoeff (gramSupport R C)) (g*e*u)
    let a := productWeight Q J (transformWeight s w) b
    (∀ j ∈ J.image (oddBin V), (∑ u ∈ boxFiber J (oddBin V) j, |b u|^2) ≤
      (Real.sqrt P*W d j)^2*oddBoxTop V j) ∧
    (∀ i ∈ (productAxis Q J).image (oddBin H),
      (∑ m ∈ boxFiber (productAxis Q J) (oddBin H) i, |a m|^2) ≤
      (α*Real.sqrt recip*(Real.sqrt P*W d i))^2*oddBoxTop H i) := by
  intro J P d H V b a
  have kp : (0:ℝ)<(g*e:ℕ) := by exact_mod_cast Nat.mul_pos hg he
  have vpos : 0<V := div_pos (zero_lt_one.trans hr) kp
  have hpos : 0<H := div_pos (mul_pos ht (zero_lt_one.trans hr)) kp
  have p0 : 0 ≤ P := by
    apply prod_nonneg
    intro p hp
    have primeP := (mem_filter.mp hp).2.1
    have pp : (1:ℝ)<p := by exact_mod_cast primeP.one_lt
    have h : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
    unfold totientExcess
    split <;> nlinarith [sq_nonneg (primeRatio p-1)]
  have axes := gePhysicalAxes Q (gramSupport R C) M g e T R hg he
    (fun q hq => ⟨(prime q hq).1.pos,(prime q hq).2.2⟩)
    (fun n hn => (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hn).1)).le)
  have lift (j : ℕ) (K : Finset ℕ) (Z : ℝ) (z0 : 0 ≤ Z)
      (loc : ∀ u ∈ K, g*e*u ∈ gramSupport R C ∧ R ≤ ((g*e*u:ℕ):ℝ)*(2:ℝ)^(j+1) ∧ (u:ℝ) ≤ Z) :
      (∑ u ∈ K, (b u)^2) ≤ (Real.sqrt P*W d j)^2*Z := by
    simp only [b,geWeightSq,mul_pow,Real.sq_sqrt p0]
    simpa only [sq_abs] using geMeanLift R C G Z (g*e) j (M^2) K W cap hr hG gramLower
      z0 sq kg receipt (w0 j) (head j) (tail j) loc
  constructor
  · intro j _
    simp only [sq_abs]
    apply lift _ _ _ (div_nonneg vpos.le (by positivity))
    intro u hu
    have bounds := geFiberBounds J V j axes.1 u hu
    have cut : oddBoxTop ((1:ℝ)*R/(g*e:ℕ)) j/2 < ((1*u:ℕ):ℝ) := by simpa [V] using bounds.1
    exact ⟨(mem_filter.mp (mem_filter.mp hu).1).2,geOuterCut hg he (by norm_num : (0:ℝ)<1)
      (by norm_num) cut,bounds.2⟩
  · intro i _
    let Z := oddBoxTop H i
    have zp : 0<Z := div_pos hpos (by positivity)
    have qpos (q : ℕ) (hq : q ∈ Q) : (0:ℝ)<q := by exact_mod_cast (prime q hq).1.pos
    have inn (q : ℕ) (hq : q ∈ Q) :
        (∑ u ∈ J.filter (fun u => oddBin H (q*u)=i), (b u)^2) ≤ (Real.sqrt P*W d i)^2*Z/q := by
      rw [mul_div_assoc]
      apply lift _ _ _ (div_nonneg zp.le (qpos q hq).le)
      intro u hu
      obtain ⟨uJ,bin⟩ := mem_filter.mp hu
      have pair : q*u ∈ productAxis Q J := mem_image.mpr ⟨(q,u),mem_product.mpr ⟨hq,uJ⟩,rfl⟩
      have loc := geFiberBounds (productAxis Q J) H i axes.2 (q*u) (mem_filter.mpr ⟨pair,bin⟩)
      refine ⟨(mem_filter.mp uJ).2,geOuterCut hg he ht (prime q hq).2.2 loc.1,?_⟩
      exact (le_div_iff₀ (qpos q hq)).mpr (by simpa only [Nat.cast_mul,mul_comm (u:ℝ)] using loc.2)
    have pay := geProductMean Q J (transformWeight s w) b H Z α (Real.sqrt P*W d i) i
      zp.le (geProductInj Q C R M g e (fun q hq => ⟨(prime q hq).1,(prime q hq).2.1⟩))
      (fun q hq => (prime q hq).1.pos) (fun q hq => by rw [geWeightSq]; exact amp q hq) inn
    apply pay.trans
    calc
      _ ≤ α^2*(Real.sqrt P*W d i)^2*recip*Z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left qsum (mul_nonneg (sq_nonneg _) (sq_nonneg _))) zp.le
      _ = _ := by simp only [mul_pow,Real.sq_sqrt ra]; ring

#print axioms geSelbergAxes
end
end LegendreP2.Proofs.H28
