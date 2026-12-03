import LegendreP2.Proofs.H28.FreqGeometry
import PrimeAlternative.H28Source.FreqGEGrid
import PrimeAlternative.H28Source.FreqGEPairSum
import PrimeAlternative.H28Source.FreqGESelbergAxes
import LegendreP2.Proofs.H28.FreqCharge

/-! Scale both spatial axes and the phase before summing over g,e.
The exponent of e contains twice the phase power. -/
namespace LegendreP2.Proofs.H28
noncomputable section

theorem geSeparatedPower (T R Y g e p q phase : ℝ)
    (ht : 0 < T) (hr : 0 < R) (hy : 0 < Y) (hg : 0 < g) (he : 0 < e) :
    (T*R/(g*e))^p*(R/(g*e))^q*(Y/(g*e^2))^phase =
      T^p*R^(p+q)*Y^phase*g^(-(p+q+phase))*e^(-(p+q+2*phase)) := by
  rw [Real.div_rpow (mul_pos ht hr).le (mul_pos hg he).le,Real.div_rpow hr.le (mul_pos hg he).le,
    Real.div_rpow hy.le (mul_pos hg (sq_pos_of_pos he)).le]
  simp only [Real.mul_rpow ht.le hr.le,
    Real.mul_rpow hg.le he.le,Real.mul_rpow hg.le (sq_nonneg e),← Real.rpow_natCast_mul he.le,
    Nat.cast_ofNat,Real.rpow_neg hg.le,Real.rpow_neg he.le,Real.rpow_add hr,Real.rpow_add hg,Real.rpow_add he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms geSeparatedPower
end
end LegendreP2.Proofs.H28

/-! g,e envelope for the original signed and unsigned transforms, at the
actual argument k·y. All quantities in the small-prime factor are global
row data. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def geShape (w : ℕ → ℕ → ℝ) (i : Fin 4) (d : ℕ) :=
  geAxisSeries (w d) 1 (dyadicRatio ((geP4 i:ℝ)/4)) 12 *
  geAxisSeries (w d) 1 (dyadicRatio ((geQ4 i:ℝ)/4)) 12

def geTransformRate (w : ℕ → ℕ → ℝ) (T R Y α recip : ℝ) (L : GESpacingLog := geLog339) :=
  ∑ i : Fin 4, (α*Real.sqrt recip*geCoeff i L) *
    (T^((geP4 i:ℝ)/4)*R^(((geP4 i:ℝ)/4)+((geQ4 i:ℝ)/4))*Y^(gePhase i))*
    gePairFactor ((geA4 i:ℝ)/4) ((geB4 i:ℝ)/4) (geShape w i)

private theorem primeProductMul (T : Finset ℕ) (v : ℕ → ℝ)
    (pr : ∀ p ∈ T, p.Prime) (g e : ℕ) (cop : g.Coprime e) :
    primeProduct v T (g*e) = primeProduct v T g * primeProduct v T e := by
  unfold primeProduct
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have no (pg : p ∣ g) (pe : p ∣ e) : False :=
    (pr p hp).not_dvd_one (by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd pg pe)
  by_cases pg : p ∣ g <;> by_cases pe : p ∣ e <;> simp_all [(pr p hp).dvd_mul]

set_option maxHeartbeats 0 in
theorem geTransformBound (L : GESpacingLog) (Q : Finset ℕ) (M k : ℕ) (T R C G y α recip : ℝ)
    (W cap : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (s : Bool)
    (ky : 0<(k:ℝ)*y) (ht : 0<T) (hr : 1<R) (hG : 0<G) (hα : 0≤α) (hrec : 0≤recip)
    (gramLower : G ≤ gram (gramSupport R C)) (receipt : GEMeanReceipt R C cap)
    (support : gramSupport R C ⊆ Icc 1 M) (logcap : 1+Real.log (2*R+2) ≤ L.logCap)
    (largePrime : ∀ q ∈ Q, (100:ℝ) ≤ q)
    (amp : ∀ q ∈ Q, a q ^ 2 ≤ α^2) (qsum : (∑ q ∈ Q, (q:ℝ)⁻¹) ≤ recip)
    (prime : ∀ q ∈ Q, q.Prime ∧ C ≤ (q:ℝ) ∧ (q:ℝ) ≤ T)
    (w0 : ∀ d j, 0 ≤ W d j)
    (head : ∀ d ∈ (210:ℕ).divisors, ∀ j<12, ((d:ℝ)/d.totient)^2 *
      (cap d j*1.0715) ≤ (G*W d j)^2)
    (tail : ∀ d j, 12 ≤ j → W d j=1) :
    let sig := tripleSignal Q (gramSupport R C) a
    ‖sig.transform (if s then (fun t => |sig.weight t|) else sig.weight) y k‖ ≤
      geTransformRate W T R (k*y) α recip L := by
  let S := gramSupport R C
  let Y := (k:ℝ)*y
  let N := M^2
  let Tpr := largePrimes N
  let P := primeProduct totientExcess Tpr
  let X := (Icc 1 M) ×ˢ (Icc 1 M)
  let Good := X.filter (fun z : ℕ × ℕ => Squarefree (z.1*z.2))
  let p := fun i : Fin 4 => (geP4 i:ℝ)/4
  let q := fun i : Fin 4 => (geQ4 i:ℝ)/4
  let aa := fun i : Fin 4 => (geA4 i:ℝ)/4
  let bb := fun i : Fin 4 => (geB4 i:ℝ)/4
  let C0 := fun i : Fin 4 => (α*Real.sqrt recip*geCoeff i L)*(T^p i*R^(p i+q i)*Y^gePhase i)
  let terms := fun (i : Fin 4) (z : ℕ × ℕ) =>
    ((z.1:ℝ)^(-aa i)*P z.1)*((z.2:ℝ)^(-bb i)*P z.2)*geShape W i ((z.1*z.2).gcd 210)
  let summand := fun g e : ℕ =>
    let J := geAxis S M g e
    let b := fun u => transformWeight s (selbergCoeff S) (g*e*u)
    (ArithmeticFunction.moebius e:ℂ)*singleSum (productAxis Q J) J
      (fun m => (productWeight Q J (transformWeight s a) b m:ℂ)) (fun u => (b u:ℂ)) (Y/(g*e^2:ℕ))
  have prs (p : ℕ) (hp : p ∈ Tpr) : p.Prime ∧ p.Coprime 210 ∧ 7<p ∧ 0≤totientExcess p := by
    obtain ⟨_,pp,no⟩ := mem_filter.mp hp
    have big : 7<p := by by_contra! low; interval_cases p <;> norm_num at *
    have gt : (1:ℝ)<p := by exact_mod_cast pp.one_lt
    have rat : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
    exact ⟨pp,pp.coprime_iff_not_dvd.mpr no,big,by unfold totientExcess; nlinarith [sq_nonneg (primeRatio p-1)]⟩
  have P0 (m : ℕ) : 0 ≤ P m := by
    apply prod_nonneg
    intro z hz
    have := (prs z hz).2.2.2
    split <;> linarith
  have posW (i : Fin 4) (d : ℕ) : 0 ≤ geShape W i d := by
    have each (v : ℝ) (vp : 0<v) : 0 ≤ geAxisSeries (W d) 1 (dyadicRatio v) 12 := by
      have r0 : 0 ≤ dyadicRatio v := Real.rpow_nonneg (by norm_num) _
      have r1 : dyadicRatio v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      apply add_nonneg (sum_nonneg (fun j _ => mul_nonneg (w0 d j) (pow_nonneg r0 _)))
      positivity
    apply mul_nonneg (each _ ?_) (each _ ?_)
    all_goals fin_cases i <;> norm_num [geP4,geQ4]
  have cutoff (z : ℕ × ℕ) (hz : z ∈ Good) :
      Squarefree (z.1*z.2) ∧ z.1 ≤ M ∧ z.2 ≤ M := by
    obtain ⟨pair,sq⟩ := mem_filter.mp hz
    obtain ⟨hl,hr⟩ := mem_product.mp pair
    exact ⟨sq,(mem_Icc.mp hl).2,(mem_Icc.mp hr).2⟩
  have loc (z : ℕ × ℕ) (hz : z ∈ Good) : ‖summand z.1 z.2‖ ≤
      ∑ i : Fin 4, C0 i*terms i z := by
    obtain ⟨pair,sq⟩ := mem_filter.mp hz
    obtain ⟨gM,eM⟩ := mem_product.mp pair
    obtain ⟨gp,gu⟩ := mem_Icc.mp gM
    obtain ⟨ep,eu⟩ := mem_Icc.mp eM
    have kg : z.1*z.2 ≤ M^2 := (Nat.mul_le_mul gu eu).trans_eq (by ring)
    have kp : (0:ℝ)<(z.1*z.2:ℕ) := by exact_mod_cast Nat.mul_pos gp ep
    have gp' : (0:ℝ)<z.1 := by exact_mod_cast gp
    have ep' : (0:ℝ)<z.2 := by exact_mod_cast ep
    let d := (z.1*z.2).gcd 210
    have dv : d ∈ (210:ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
    have energies := geSelbergAxes Q M z.1 z.2 R C T G α recip sq gp ep kg a s W cap receipt
      hr ht hG gramLower hrec amp qsum prime (w0 d) (head d dv) (fun j hj => (tail d j hj).ge)
    have axes := gePhysicalAxes Q S M z.1 z.2 T R gp ep (fun v hv =>
      ⟨(prime v hv).1.pos,(prime v hv).2.2⟩) (fun n hn => (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hn).1)).le)
    have Upos := div_pos (mul_pos ht (zero_lt_one.trans hr)) kp
    have Vpos := div_pos (zero_lt_one.trans hr) kp
    have Ypos : 0<Y/(z.1*z.2^2:ℕ) := div_pos ky (by positivity)
    have top : R/(z.1*z.2:ℕ) ≤ R := div_le_self (zero_lt_one.trans hr).le (by exact_mod_cast Nat.mul_pos gp ep)
    have LL := (add_le_add_right (Real.log_le_log (by positivity : 0<2*(R/(z.1*z.2:ℕ))+2)
      (by linarith : 2*(R/(z.1*z.2:ℕ))+2 ≤ 2*R+2)) 1).trans logcap
    let J := geAxis S M z.1 z.2
    let b := fun u => transformWeight s (selbergCoeff S) (z.1*z.2*u)
    have big (m : ℕ) (hm : m ∈ productAxis Q J) : (100:ℝ) ≤ m := by
      obtain ⟨⟨v,u⟩,pair,rfl⟩ := mem_image.mp hm
      obtain ⟨vq,uj⟩ := mem_product.mp pair
      have uv : 1 ≤ u := (mem_Icc.mp (mem_filter.mp uj).1).1
      exact (largePrime v vq).trans (by exact_mod_cast (Nat.le_mul_of_pos_right v uv))
    have pay := geProfileGrid L (productAxis Q J) J (productWeight Q J (transformWeight s a) b) b
      (T*R/(z.1*z.2:ℕ)) (R/(z.1*z.2:ℕ)) (Y/(z.1*z.2^2:ℕ))
      ((α*Real.sqrt recip)*Real.sqrt (P (z.1*z.2))) (Real.sqrt (P (z.1*z.2))) (W d)
      Upos Vpos Ypos (by positivity) (by positivity) axes.2 axes.1 big LL (w0 d)
      (fun j hj => (tail d j hj).le) (by simpa only [b,J,S,P,d,N,Tpr,mul_assoc] using energies.2) energies.1
    have mob : ‖(ArithmeticFunction.moebius z.2:ℂ)‖ ≤ 1 := by
      simpa using (show ((|ArithmeticFunction.moebius z.2|:ℤ):ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
    dsimp only [summand]
    rw [norm_mul]
    apply ((mul_le_of_le_one_left (norm_nonneg _) mob).trans pay).trans_eq
    apply sum_congr rfl
    intro i _
    have aeq : aa i=p i+q i+gePhase i := by fin_cases i <;> norm_num [aa,p,q,geA4,geP4,geQ4,gePhase]
    have beq : bb i=p i+q i+2*gePhase i := by fin_cases i <;> norm_num [bb,p,q,geB4,geP4,geQ4,gePhase]
    simp only [Nat.cast_mul,Nat.cast_pow]
    rw [geSeparatedPower T R Y _ _ _ _ _ ht (zero_lt_one.trans hr) ky gp' ep']
    have Psplit := primeProductMul Tpr totientExcess (fun n hn => (prs n hn).1) z.1 z.2 (Nat.coprime_of_squarefree_mul sq)
    change P (z.1*z.2)=P z.1*P z.2 at Psplit
    have prodRoot : ((α*Real.sqrt recip)*Real.sqrt (P (z.1*z.2)))*Real.sqrt (P (z.1*z.2)) =
        (α*Real.sqrt recip)*(P z.1*P z.2) := by
      rw [mul_assoc,Real.mul_self_sqrt (P0 _),Psplit]
    dsimp only [C0,terms,geShape]
    rw [aeq,beq,prodRoot]
    ring
  have zero (z : ℕ × ℕ) (hz : z ∈ X) (out : z ∉ Good) : summand z.1 z.2 = 0 := by
    have no : ¬Squarefree (z.1*z.2) := fun h => out (mem_filter.mpr ⟨hz,h⟩)
    have empty : geAxis S M z.1 z.2 = ∅ := eq_empty_iff_forall_notMem.mpr (fun u hu =>
      no ((mem_filter.mp (mem_filter.mp hu).2).2.2.1.squarefree_of_dvd (dvd_mul_right ..)))
    simp [summand,empty,singleSum]
  intro sig
  rw [tripleProduct Q S M support a y k s]
  change ‖∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M, summand g e‖ ≤ _
  rw [← sum_product' _ _ summand]
  have trim := sum_subset (s₁:=Good) (s₂:=X) (f:=fun z => summand z.1 z.2) (filter_subset ..) zero
  rw [← trim]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum loc).trans
  rw [sum_comm]
  unfold geTransformRate
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  have ha : 1<aa i := by fin_cases i <;> norm_num [aa,geA4]
  have hb : 1<bb i := by fin_cases i <;> norm_num [bb,geB4]
  have cf : 0≤geCoeff i L := by fin_cases i <;> norm_num [geCoeff,L.inv0]
  exact mul_le_mul_of_nonneg_left (gePairDirichlet Good Tpr M (aa i) (bb i) (geShape W i) ha hb
    (posW i) prs cutoff) (by dsimp [C0]; positivity)

#print axioms geTransformBound
end
end LegendreP2.Proofs.H28

/-! Convert the four-geometric-term charge at each physical endpoint
to the three independently checked Vaaler moments. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem geEndpointRate (L : GESpacingLog) (W : ℕ → ℕ → ℝ) (T R X H α recip : ℝ) (k : ℕ)
    (y : ℝ) (F : Fin 4 → ℝ) (ht : 0<T) (hr : 0<R) (hx : 0<X) (hh : 0≤H)
    (ha : 0≤α) (hk : 0<k) (lo : X≤y) (hi : y≤X+H) (ff : ∀ i, 0≤F i)
    (head : ∀ i, gePairFactor ((geA4 i:ℝ)/4) ((geB4 i:ℝ)/4) (geShape W i) ≤ F i) :
    let A := fun i : Fin 4 => (α*Real.sqrt recip*geCoeff i L)*
      (T^((geP4 i:ℝ)/4)*R^(((geP4 i:ℝ)/4)+((geQ4 i:ℝ)/4)))*F i
    geTransformRate W T R (k*y) α recip L ≤ (geEndpointBill A X H).rate k := by
  intro A
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have yp := hx.trans_le lo
  have cf (i : Fin 4) : 0≤geCoeff i L := by fin_cases i <;> norm_num [geCoeff,L.inv0]
  have ap (i : Fin 4) : 0≤A i := by dsimp only [A]; have := cf i; have := ff i; positivity
  have first : geTransformRate W T R (k*y) α recip L ≤ ∑ i : Fin 4, A i*(k*y)^gePhase i := by
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_left (head i) (by have := cf i; positivity)).trans_eq
    dsimp only [A]; ring
  apply first.trans
  have inv : (y:ℝ)^(-(1/2:ℝ)) ≤ X^(-(1/2:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hx lo (by norm_num)
  have grow := Real.rpow_le_rpow yp.le hi (by norm_num : 0 ≤ (1/4:ℝ))
  have fourth : (k:ℝ)^(1/4:ℝ)=Real.sqrt (Real.sqrt k) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul kp.le]
    norm_num
  simp [Fin.sum_univ_succ,gePhase]
  simp only [Real.mul_rpow kp.le yp.le,show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg yp.le,
    Real.rpow_neg kp.le,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow] at inv ⊢
  simp only [one_div] at fourth grow
  rw [fourth]
  have invPay := mul_le_mul_of_nonneg_left inv (mul_nonneg (ap 2) (inv_nonneg.mpr (Real.sqrt_nonneg (k:ℝ))))
  have hiPay := mul_le_mul_of_nonneg_left grow (mul_nonneg (ap 3) (Real.sqrt_nonneg (Real.sqrt k)))
  dsimp only [geEndpointBill,FrequencyEnvelope.rate,FrequencyPower.factor]
  simp only [one_div,div_eq_mul_inv]
  linarith only [invPay,hiPay]

#print axioms geEndpointRate
end
end LegendreP2.Proofs.H28
