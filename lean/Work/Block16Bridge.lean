import BudgetNumbers
import PairWheel
import Block16
import WaveGrid
import RectangleCaps
import PrimeUnits

/-! Source: WheelBudget.lean -/

namespace ClosedCusp.Budget16
open LegendreP2.Proofs H28 Finset Real
noncomputable section

theorem real_inv_three (n : ℕ) (hn : n∈Icc 1 210) :
    (n:ℝ)^(-(3/2):ℝ) ≤ (invThree n:ℝ) := by
  have inv := inv_ok n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have y : (1:ℝ) ≤ (invThree n:ℝ)^2*(n:ℝ)^3 := by exact_mod_cast inv.2
  have yy : 0≤(invThree n:ℝ) := by exact_mod_cast inv.1
  apply le_of_sq_le_sq _ yy
  apply le_of_mul_le_mul_right (a:=(n:ℝ)^3) _ (by positivity)
  apply le_trans _ y
  rw [← Real.rpow_mul_natCast np.le,show (-(3/2):ℝ)*(2:ℕ)= -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg np.le,Real.rpow_natCast,inv_mul_cancel₀ (by positivity)]

theorem real_inv (a n : ℕ) (ha : a=3 ∨ a=4 ∨ a=5) (hn : n∈Icc 1 210) :
    (n:ℝ)^(-((a:ℝ)/2)) ≤ (invPower a n:ℝ) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  rcases ha with rfl|rfl|rfl
  · simpa [invPower] using real_inv_three n hn
  · norm_num [invPower,Real.rpow_neg np.le,div_eq_mul_inv]
  · have eq : (n:ℝ)^(-(5/2):ℝ) = (n:ℝ)^(-(3/2):ℝ)/(n:ℝ) := by
      rw [show (-(5/2):ℝ) = -(3/2)-1 by norm_num,Real.rpow_sub np,Real.rpow_one]
    push_cast
    change (n:ℝ)^(-(5/2):ℝ) ≤ ((invThree n/(n:ℚ):ℚ):ℝ)
    push_cast
    rw [eq]
    exact div_le_div_of_nonneg_right (real_inv_three n hn) np.le

theorem wheel_le (a : ℕ) (ha : a=3 ∨ a=4 ∨ a=5) :
    dirichletWheelCap ((a:ℝ)/2) ≤ (wheel a:ℝ) := by
  have ap : (2:ℝ) < (a:ℝ) := by rcases ha with rfl|rfl|rfl <;> norm_num
  have eq : 1/( (a:ℝ)/2-1)=2/((a:ℝ)-2) := by field_simp <;> ring
  unfold dirichletWheelCap wheel
  push_cast
  apply add_le_add
  · rw [sum_filter]
    apply sum_le_sum
    intro n hn
    by_cases hp : n.Coprime 210
    · simpa only [coprimePower,if_pos hp] using real_inv a n ha hn
    · simp only [coprimePower,if_neg hp,le_refl]
  · rw [eq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤48)
    exact real_inv a 210 ha (by decide)

#print axioms real_inv
#print axioms wheel_le
end
end ClosedCusp.Budget16

/-! Source: RowPeaks.lean -/

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs Real
noncomputable section

def slope (p q phase : ℚ) := p*(row.tau*job.block.hi)+(p+q)*(row.tau*rad)+phase-1/2
def shape (n : ℕ) (p q phase : ℚ) : ℝ :=
  (T n)^(p:ℝ)*(radius n)^((p+q:ℚ):ℝ)*((n:ℝ)^2)^(phase:ℝ)/(n:ℝ)

theorem actual_shape (n : ℕ) (hn : 1≤n) (p q f : ℚ) :
    shape n p q f = exp (logX n*(slope p q f:ℝ)) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have nexp : exp (logX n/2) = n := by unfold logX; rw [Real.log_pow];norm_num;exact Real.exp_log np
  have sqexp : exp (logX n) = (n:ℝ)^2 := Real.exp_log (sq_pos_of_pos np)
  have sx : ((n:ℝ)^2)^(f:ℝ) = exp (logX n*(f:ℝ)) := by rw [←sqexp,Real.exp_mul]
  unfold shape T radius slope
  rw [cutExp,cutExp,←Real.exp_mul,←Real.exp_mul,sx,←Real.exp_add,←Real.exp_add,
    show ∀ x : ℝ,x/(n:ℝ)=x/exp (logX n/2) by intro x;rw [nexp],←Real.exp_sub]
  congr 1;push_cast;ring

private theorem at_lower (n : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n)) (p q f t : ℚ)
    (neg : slope p q f ≤ 0) (val : 226*slope p q f=t) :
    shape n p q f ≤ exp (t:ℝ) := by
  rw [actual_shape n hn]
  apply Real.exp_le_exp.mpr
  have lo : (226:ℝ)≤logX n := by exact_mod_cast onRow.1
  apply (mul_le_mul_of_nonpos_right lo (by exact_mod_cast neg : (slope p q f:ℝ)≤0)).trans_eq
  exact_mod_cast val

theorem all_peaks (n : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n)) :
    shape n 1 (1/2) 0 ≤ (Budget16.peak0:ℝ) ∧
    shape n (1/2) 1 0 ≤ (Budget16.peak1:ℝ) ∧
    shape n (3/2) (3/2) (-(1/2)) ≤ (Budget16.peak2:ℝ) ∧
    shape n (1/4) (3/4) (1/4) ≤ (Budget16.peak3:ℝ) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ Budget16.peak0_ok.le
    have h := at_lower n hn onRow 1 (1/2) 0 (-299729204166666666666667187107/23136800000000000000000040000) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h
  · apply le_trans _ Budget16.peak1_ok.le
    have h := at_lower n hn onRow (1/2) 1 0 (-889849367833333333333334869493/23136800000000000000000040000) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h
  · apply le_trans _ Budget16.peak2_ok.le
    have h := at_lower n hn onRow (3/2) (3/2) (-(1/2)) (-10283/200) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h
  · apply le_trans _ Budget16.peak3_ok.le
    have h := at_lower n hn onRow (1/4) (3/4) (1/4) (-255843205833333333333333773393/23136800000000000000000040000) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h

#print axioms all_peaks
end
end ClosedCusp.Block16

/-! Source: RectangleCharge.lean -/

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
noncomputable section

def outerAxis (n g e : ℕ) := T n*radius n/(g*e:ℝ)
def innerAxis (n g e : ℕ) := radius n/(g*e:ℝ)
def fourFee (n g e i j : ℕ) :=
  let w := wave (outerAxis n g e) (innerAxis n g e) (g*e)
  let x := X n g e
  2*Real.sqrt (primeMass n) *(
    (715/1000:ℝ)*(1261/1000)*w 1 (1/2) 0 i j +
    (1582/1000:ℝ)*(1261/1000)*w (1/2) 1 0 i j +
    (1206/100:ℝ)*(1261/1000)*x^(-(1/2):ℝ)*w (3/2) (3/2) 0 i j +
    (3761/1000:ℝ)*(21743/10000)*x^(1/4:ℝ)*(g:ℝ)^(-(1/4):ℝ)*w (1/4) (3/4) (1/4) i j)

theorem four_waves (n g e i j : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n))
    (hg : 0<g) (he : 0<e) : nineFee n g e i j ≤ fourFee n g e i j := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have xp : 0<X n g e := by unfold X;positivity
  have ub : 0≤U n g e i := by unfold U oddBoxTop;have := T_pos n;have := radius_pos n;positivity
  have vb : 0≤V n g e j := by unfold V oddBoxTop;have := radius_pos n;positivity
  have mi := multiplier_nonneg (g*e) i
  have mj := multiplier_nonneg (g*e) j
  have dd (k : ℕ) : 0≤discount k := Real.rpow_nonneg (by positivity) _
  have endpoint : (X n g e + H n g e)^(1/4:ℝ) =
      (X n g e)^(1/4:ℝ) * (1+2/(n:ℝ))^(1/4:ℝ) := by
    rw [←Real.mul_rpow xp.le (by positivity)]
    congr 1
    unfold X H;field_simp <;> ring
  have inverse : ((Real.sqrt (X n g e))⁻¹) = (X n g e)^(-(1/2):ℝ) := by
    rw [Real.rpow_neg xp.le,Real.sqrt_eq_rpow]
  let A := Real.sqrt (primeMass n)
  let u := U n g e i
  let v := V n g e j
  let ai := multiplier (g*e) i
  let bj := multiplier (g*e) j
  let z := X n g e
  let k0 := (1261/1000:ℝ)*u^(1:ℝ)*v^(1/2:ℝ)
  let k1 := (1261/1000:ℝ)*u^(1/2:ℝ)*v^(1:ℝ)
  let k2 := (1261/1000:ℝ)*z^(-(1/2):ℝ)*u^(3/2:ℝ)*v^(3/2:ℝ)
  let k3 := (21743/10000:ℝ)*z^(1/4:ℝ)*(g:ℝ)^(-(1/4):ℝ)*u^(1/4:ℝ)*v^(3/4:ℝ)*discount i*discount j
  have c0 := fixed_constants.1
  have c1 := fixed_constants.2
  have c2 := inverse_constant n g e j onRow hg he
  have c3 := stationary_constant n hn onRow
  have uu : 0≤u := ub
  have vv : 0≤v := vb
  have zz : 0≤z := xp.le
  have ki0 : 0≤k0 := by dsimp only [k0];positivity
  have ki1 : 0≤k1 := by dsimp only [k1];positivity
  have ki2 : 0≤k2 := by dsimp only [k2];positivity
  have ki3 : 0≤k3 := by dsimp only [k3];have := dd i;have := dd j;positivity
  let form := fun (a b c d : ℝ) => (2*A*ai*bj)*(a*k0+b*k1+c*k2+d*k3)
  calc
    _ = form (Real.sqrt (51/100)) (Real.sqrt (5/2)) (Real.sqrt (2*capLog v/Real.pi))
        (Real.sqrt (20/Real.sqrt 2)*(1+2/(n:ℝ))^(1/4:ℝ)) := by
          dsimp only [nineFee,bill,Rectangle.fixed,Rectangle.growing,Rectangle.decreasing,Rectangle.mono,
            form,k0,k1,k2,k3,z,A,ai,bj,u,v];rw [endpoint,div_eq_mul_inv _ (Real.sqrt _),inverse];ring
    _ ≤ form (715/1000) (1582/1000) (1206/100) (3761/1000) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [A,ai,bj];positivity)
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right c0 ki0)
        (mul_le_mul_of_nonneg_right c1 ki1)) (mul_le_mul_of_nonneg_right c2 ki2)) (mul_le_mul_of_nonneg_right c3 ki3)
    _ = _ := by
      dsimp only [form,fourFee,wave,k0,k1,k2,k3,A,ai,bj,z,u,v]
      simp only [show dyadicRatio 0=1 by simp [dyadicRatio],one_pow,mul_one,←discount_geom]
      change _ = 2*Real.sqrt (primeMass n)*_
      dsimp only [U,V,outerAxis,innerAxis];ring

#print axioms four_waves
end
end ClosedCusp.Block16

/-! Source: PhysicalPairs.lean -/
namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

def good (n : ℕ) := ((Icc 1 (M n)) ×ˢ (Icc 1 (M n))).filter
  (fun z : ℕ × ℕ => Squarefree (z.1*z.2))

def maskShape (p q : ℝ) (d : ℕ) :=
  axisCost (d.gcd 210) p*axisCost (d.gcd 210) q

theorem bad_empty (n g e : ℕ) (no : ¬Squarefree (g*e)) : J n g e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact no ((mem_filter.mp (mem_filter.mp hu).2).2.2.1.squarefree_of_dvd (dvd_mul_right ..))

theorem masked_good (n : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n)) :
    |∑ q∈primes n, job.model.remainderAt row n q| ≤ ∑ z∈good n,
    |(ArithmeticFunction.moebius z.2:ℝ)| *
    (∑ i∈leftLevels n z.1 z.2, ∑ j∈rightLevels n z.1 z.2, nineFee n z.1 z.2 i j) := by
  apply (masked_total n hn onRow).trans_eq
  rw [good,sum_filter, sum_product]
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro e he
  by_cases sq : Squarefree (g*e)
  · simp [sq]
  · simp [sq,rightLevels,bad_empty _ _ _ sq]

theorem excess_mul (N g e : ℕ) (cop : g.Coprime e) : excess N (g*e) = excess N g * excess N e := by
  unfold excess primeProduct
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have pr := (mem_filter.mp hp).2.1
  have no (pg : p ∣ g) (pe : p ∣ e) : False :=
    pr.not_dvd_one (by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd pg pe)
  by_cases pg : p∣g <;> by_cases pe : p∣e <;> simp_all [pr.dvd_mul]

theorem outer_pairs (n : ℕ) (a b p q : ℝ) (ha : 1<a) (hb : 1<b) (hp : 0<p) (hq : 0<q) :
    (∑ z∈good n, ((z.1:ℝ)^(-a)*(z.2:ℝ)^(-b)*excess ((M n)^2) (z.1*z.2))*
      maskShape p q ((z.1*z.2).gcd 210)) ≤ gePairFactor a b (maskShape p q) := by
  let T := largePrimes ((M n)^2)
  have prs (p : ℕ) (hp : p∈T) : p.Prime ∧ p.Coprime 210 ∧ 7<p ∧ 0≤totientExcess p := by
    obtain ⟨_,pp,no⟩ := mem_filter.mp hp
    have big : 7<p := by by_contra! low;interval_cases p <;> norm_num at *
    have gt : (1:ℝ)<p := by exact_mod_cast pp.one_lt
    have rat : 1≤primeRatio p := by unfold primeRatio;rw [one_le_div (by linarith)];linarith
    exact ⟨pp,pp.coprime_iff_not_dvd.mpr no,big,by unfold totientExcess;nlinarith [sq_nonneg (primeRatio p-1)]⟩
  have valid (z : ℕ × ℕ) (hz : z∈good n) : Squarefree (z.1*z.2) ∧ z.1≤M n ∧ z.2≤M n := by
    obtain ⟨pair,sq⟩ := mem_filter.mp hz
    obtain ⟨lg,rg⟩ := mem_product.mp pair
    exact ⟨sq,(mem_Icc.mp lg).2,(mem_Icc.mp rg).2⟩
  apply le_trans _ (gePairDirichlet (good n) T (M n) a b (maskShape p q) ha hb
    (fun d => mul_nonneg (axis_cost_nonneg d p hp) (axis_cost_nonneg d q hq)) prs valid)
  apply le_of_eq;apply sum_congr rfl
  intro z hz
  rw [excess_mul _ _ _ (Nat.coprime_of_squarefree_mul (valid z hz).1)]
  dsimp only [excess,T];ring

#print axioms masked_good
#print axioms outer_pairs
end
end ClosedCusp.Block16

/-! Source: ClassBudget.lean -/

namespace ClosedCusp.Budget16
open ClosedCusp.Block16 LegendreP2.Proofs H28 G28 Real Finset
noncomputable section

theorem rate_ok (a : ℕ) (ha : a=1 ∨ a=2 ∨ a=3) :
    dyadicRatio ((a:ℝ)/2) ≤ (rate a:ℝ) ∧ (rate a:ℝ)<1 := by
  rcases ha with rfl|rfl|rfl
  · unfold rate dyadicRatio;norm_num only [if_true];push_cast
    constructor
    · apply le_of_lt;interval_cert 36 24
    · norm_num
  · norm_num [dyadicRatio,rate,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  · unfold rate dyadicRatio;norm_num only [if_false];push_cast
    constructor
    · apply le_of_lt;interval_cert 36 24
    · norm_num

theorem axis_le (d a : ℕ) (hd : d∈(210:ℕ).divisors) (ha : a=1 ∨ a=2 ∨ a=3) :
    axisCost d ((a:ℝ)/2) ≤ (axis d a:ℝ) := by
  have R := rate_ok a ha
  have r0 : (0:ℝ)≤dyadicRatio ((a:ℝ)/2) := rpow_nonneg (by norm_num) _
  have s0 := r0.trans R.1
  unfold axisCost geAxisSeries axis
  push_cast
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have wp : 0≤(weight d i:ℝ) := by exact_mod_cast (weight_ok d hd i hi).1
    rw [unitProfile,if_pos (mem_range.mp hi)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 R.1 i) wp
  · simp only [one_mul]
    exact div_le_div₀ (pow_nonneg s0 _) (pow_le_pow_left₀ r0 R.1 _) (sub_pos.mpr R.2)
      (sub_le_sub_left R.1 1)

theorem factor_le (a b p q : ℕ) (ha : a=3 ∨ a=4 ∨ a=5) (hb : b=3 ∨ b=4 ∨ b=5)
    (hp : p=1 ∨ p=2 ∨ p=3) (hq : q=1 ∨ q=2 ∨ q=3) :
    gePairFactor ((a:ℝ)/2) ((b:ℝ)/2) (maskShape ((p:ℝ)/2) ((q:ℝ)/2)) ≤ (classBill a b p q:ℝ) := by
  have apos : 1<(a:ℝ)/2 := by rcases ha with rfl|rfl|rfl <;> norm_num
  have bpos : 1<(b:ℝ)/2 := by rcases hb with rfl|rfl|rfl <;> norm_num
  have ppos : 0<(p:ℝ)/2 := by rcases hp with rfl|rfl|rfl <;> norm_num
  have qpos : 0<(q:ℝ)/2 := by rcases hq with rfl|rfl|rfl <;> norm_num
  have wa0 : 0 ≤ dirichletWheelCap ((a:ℝ)/2) := by simpa using coprimeDirichlet _ apos 0
  have wb0 : 0 ≤ dirichletWheelCap ((b:ℝ)/2) := by simpa using coprimeDirichlet _ bpos 0
  have wa := wheel_le a ha
  have wb := wheel_le b hb
  have loc (z : ℕ × ℕ) (hz : z∈classes) :
      (z.1:ℝ)^(-((a:ℝ)/2))*(z.2:ℝ)^(-((b:ℝ)/2))*maskShape ((p:ℝ)/2) ((q:ℝ)/2) (z.1*z.2) ≤
      (invPower a z.1:ℝ)*(invPower b z.2:ℝ)*(axis (z.1*z.2) p:ℝ)*(axis (z.1*z.2) q:ℝ) := by
    obtain ⟨dz,cp⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp dz
    have d1 := (Nat.mem_divisors.mp h1).1
    have d2 := (Nat.mem_divisors.mp h2).1
    have prod := cp.mul_dvd_of_dvd_of_dvd d1 d2
    have hd : z.1*z.2∈(210:ℕ).divisors := Nat.mem_divisors.mpr ⟨prod,by decide⟩
    have l : z.1∈Icc 1 210 := mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos d1 (by decide),Nat.le_of_dvd (by decide) d1⟩
    have r : z.2∈Icc 1 210 := mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos d2 (by decide),Nat.le_of_dvd (by decide) d2⟩
    have id := Nat.gcd_eq_left prod
    unfold maskShape
    rw [id,←mul_assoc]
    have l0 := real_inv a z.1 ha l
    have r0 := real_inv b z.2 hb r
    have p0 := axis_cost_nonneg (z.1*z.2) _ ppos
    have q0 := axis_cost_nonneg (z.1*z.2) _ qpos
    rw [id] at p0 q0
    have incP := axis_le _ p hd hp
    have incQ := axis_le _ q hd hq
    have ia : 0≤(invPower a z.1:ℝ) := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans l0
    have ib : 0≤(invPower b z.2:ℝ) := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans r0
    have ab := p0.trans incP
    gcongr <;> positivity
  unfold gePairFactor classBill
  push_cast
  have fe := sum_le_sum loc
  have sa : 0 ≤ ∑ z∈gePairClasses, (z.1:ℝ)^(-((a:ℝ)/2))*(z.2:ℝ)^(-((b:ℝ)/2))*
      maskShape ((p:ℝ)/2) ((q:ℝ)/2) (z.1*z.2) := by
    apply sum_nonneg
    intro z hz
    unfold maskShape
    have := axis_cost_nonneg (z.1*z.2) _ ppos
    have := axis_cost_nonneg (z.1*z.2) _ qpos
    positivity
  change (∑ z∈classes, _)*_≤_
  rw [show (1.0715:ℝ)=2143/2000 by norm_num]
  have winc := mul_le_mul (mul_le_mul_of_nonneg_right wa (by norm_num : (0:ℝ)≤2143/2000))
    (mul_le_mul_of_nonneg_right wb (by norm_num : (0:ℝ)≤2143/2000)) (by positivity)
    (mul_nonneg (wa0.trans wa) (by norm_num))
  apply (mul_le_mul fe winc (by positivity) (sa.trans fe)).trans_eq
  ring

#print axioms axis_le
#print axioms factor_le
end
end ClosedCusp.Budget16

/-! Source: ScaleWaves.lean -/

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

private theorem separate_power (T R Y g e p q phase : ℝ)
    (ht : 0<T) (hr : 0<R) (hy : 0<Y) (hg : 0<g) (he : 0<e) :
    (T*R/(g*e))^p*(R/(g*e))^q*(Y/(g*e^2))^phase =
      T^p*R^(p+q)*Y^phase*g^(-(p+q+phase))*e^(-(p+q+2*phase)) := by
  rw [Real.div_rpow (mul_pos ht hr).le (mul_pos hg he).le,Real.div_rpow hr.le (mul_pos hg he).le,
    Real.div_rpow hy.le (mul_pos hg (sq_pos_of_pos he)).le]
  simp only [Real.mul_rpow ht.le hr.le,Real.mul_rpow hg.le he.le,Real.mul_rpow hg.le (sq_nonneg e),
    ← Real.rpow_natCast_mul he.le,Nat.cast_ofNat,Real.rpow_neg hg.le,Real.rpow_neg he.le,
    Real.rpow_add hr,Real.rpow_add hg,Real.rpow_add he]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

def waveBill (n g e : ℕ) (p q f s : ℚ) :=
  (∑ i∈leftLevels n g e, ∑ j∈rightLevels n g e,
    wave (outerAxis n g e) (innerAxis n g e) (g*e) (p:ℝ) (q:ℝ) (s:ℝ) i j)*
  X n g e^(f:ℝ)*(g:ℝ)^(-(s:ℝ))

theorem wave_estimate (n g e : ℕ) (hn : 1 ≤ n) (hg : 0<g) (he : 0<e) (sq : Squarefree (g*e))
    (mz : g*e ≤ (M n)^2) (p q f s : ℚ) (ps : 0<p+s) (qs : 0<q+s) :
    waveBill n g e p q f s  ≤  ((n:ℝ)*shape n p q f) *
      (((g:ℝ)^(-((p+q+f+s:ℚ):ℝ))*(e:ℝ)^(-((p+q+2*f:ℚ):ℝ))*excess ((M n)^2) (g*e))*
      maskShape ((p+s:ℚ):ℝ) ((q+s:ℚ):ℝ) ((g*e).gcd 210)) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have ep : 0<(e:ℝ) := by exact_mod_cast he
  have up : 0 ≤ outerAxis n g e := by unfold outerAxis;have := T_pos n;have := radius_pos n;positivity
  have vp : 0 ≤ innerAxis n g e := by unfold innerAxis;have := radius_pos n;positivity
  have xp : 0 ≤ X n g e := by unfold X;positivity
  have geom := separable_grid (leftLevels n g e) (rightLevels n g e) ((M n)^2) (g*e) sq mz
    (outerAxis n g e) (innerAxis n g e) (p:ℝ) (q:ℝ) (s:ℝ) up vp (by exact_mod_cast ps) (by exact_mod_cast qs)
  unfold waveBill
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right geom (Real.rpow_nonneg xp _))
    (Real.rpow_nonneg gp.le _)).trans_eq
  have sep := separate_power (T n) (radius n) ((n:ℝ)^2) (g:ℝ) (e:ℝ) (p:ℝ) (q:ℝ) (f:ℝ)
    (T_pos n) (radius_pos n) (sq_pos_of_pos np) gp ep
  change (outerAxis n g e)^(p:ℝ)*(innerAxis n g e)^(q:ℝ)*(X n g e)^(f:ℝ) = _ at sep
  have gpowers : (g:ℝ)^(-((p:ℝ)+q+f))*(g:ℝ)^(-(s:ℝ)) = (g:ℝ)^(-((p:ℝ)+q+f+s)) := by
    rw [←Real.rpow_add gp];congr 1;ring
  have scale : (n:ℝ)*shape n p q f = (T n)^(p:ℝ)*(radius n)^((p:ℝ)+q)*((n:ℝ)^2)^(f:ℝ) := by
    unfold shape;push_cast;field_simp
  rw [scale]
  push_cast;unfold maskShape
  simp only [Nat.gcd_assoc,Nat.gcd_self]
  rw [←gpowers]
  linear_combination excess ((M n)^2) (g*e)*(g:ℝ)^(-(s:ℝ))*
    axisCost ((g*e).gcd 210) ((p:ℝ)+s)*axisCost ((g*e).gcd 210) ((q:ℝ)+s) * sep

theorem summed_wave (n : ℕ) (hn : 1 ≤ n) (p q f s : ℚ) (ps : 0<p+s) (qs : 0<q+s)
    (a : 1<p+q+f+s) (b : 1<p+q+2*f) :
    (∑ z∈good n, waveBill n z.1 z.2 p q f s)  ≤  ((n:ℝ)*shape n p q f) *
      gePairFactor ((p+q+f+s:ℚ):ℝ) ((p+q+2*f:ℚ):ℝ) (maskShape ((p+s:ℚ):ℝ) ((q+s:ℚ):ℝ)) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have pos : 0 ≤ shape n p q f := by unfold shape;have := T_pos n;have := radius_pos n;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (outer_pairs n _ _ _ _ (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast ps) (by exact_mod_cast qs)) (mul_nonneg np.le pos))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨pair,sq⟩ := mem_filter.mp hz
  obtain ⟨g,e⟩ := mem_product.mp pair
  obtain ⟨glo,ghi⟩ := mem_Icc.mp g
  obtain ⟨elo,ehi⟩ := mem_Icc.mp e
  exact wave_estimate n z.1 z.2 hn glo elo sq ((Nat.mul_le_mul ghi ehi).trans_eq (by ring)) p q f s ps qs

#print axioms summed_wave
end
end ClosedCusp.Block16

/-! Source: FinalBlock.lean -/

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

private theorem wave_positive (n g e : ℕ) (p q f s : ℚ) : 0 ≤ waveBill n g e p q f s := by
  have up : 0 ≤ outerAxis n g e := by unfold outerAxis;have := T_pos n;have := radius_pos n;positivity
  have vp : 0 ≤ innerAxis n g e := by unfold innerAxis;have := radius_pos n;positivity
  have xp : 0 ≤ X n g e := by unfold X;positivity
  have ds : 0 ≤ dyadicRatio (s:ℝ) := Real.rpow_nonneg (by norm_num) _
  unfold waveBill
  apply mul_nonneg (mul_nonneg _ (Real.rpow_nonneg xp _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply sum_nonneg;intro i hi;apply sum_nonneg;intro j hj
  unfold wave oddBoxTop
  have := multiplier_nonneg (g*e) i
  have := multiplier_nonneg (g*e) j
  positivity

def body (a b c d : ℝ) :=
  (715/1000:ℝ)*(1261/1000)*a + (1582/1000:ℝ)*(1261/1000)*b+
  (1206/100:ℝ)*(1261/1000)*c + (3761/1000:ℝ)*(21743/10000)*d

private theorem physical_to_four (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    |∑ q∈primes n,job.model.remainderAt row n q| ≤ 
      2*Real.sqrt (primeMass n)*body
      (∑ z∈good n,waveBill n z.1 z.2 1 (1/2) 0 0)
      (∑ z∈good n,waveBill n z.1 z.2 (1/2) 1 0 0)
      (∑ z∈good n,waveBill n z.1 z.2 (3/2) (3/2) (-(1/2)) 0)
      (∑ z∈good n,waveBill n z.1 z.2 (1/4) (3/4) (1/4) (1/4)) := by
  have reduce (g e : ℕ) : (∑ i∈leftLevels n g e,∑ j∈rightLevels n g e,fourFee n g e i j) =
      2*Real.sqrt (primeMass n)*body (waveBill n g e 1 (1/2) 0 0) (waveBill n g e (1/2) 1 0 0)
        (waveBill n g e (3/2) (3/2) (-(1/2)) 0) (waveBill n g e (1/4) (3/4) (1/4) (1/4)) := by
    unfold waveBill fourFee body
    push_cast
    simp only [Real.rpow_zero,neg_zero,mul_one,sum_add_distrib,←mul_sum,←sum_mul]
    ring
  apply (masked_good n hn onRow).trans
  unfold body
  simp only [mul_add,mul_assoc,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  obtain ⟨pair,sq⟩ := mem_filter.mp hz
  obtain ⟨g,e⟩ := mem_product.mp pair
  have src (g e : ℕ) (hg : 0<g) (he : 0<e) :
      (∑ i∈leftLevels n g e,∑ j∈rightLevels n g e,nineFee n g e i j) ≤ 
      (∑ i∈leftLevels n g e,∑ j∈rightLevels n g e,fourFee n g e i j) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => four_waves n g e i j hn onRow hg he))
  have mob : |(ArithmeticFunction.moebius z.2:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have positive : 0 ≤ (∑ i∈leftLevels n z.1 z.2,∑ j∈rightLevels n z.1 z.2,fourFee n z.1 z.2 i j) := by
    rw [reduce];unfold body
    have := wave_positive n z.1 z.2 1 (1/2) 0 0
    have := wave_positive n z.1 z.2 (1/2) 1 0 0
    have := wave_positive n z.1 z.2 (3/2) (3/2) (-(1/2)) 0
    have := wave_positive n z.1 z.2 (1/4) (3/4) (1/4) (1/4)
    positivity
  simp_rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (src _ _ (mem_Icc.mp g).1 (mem_Icc.mp e).1) (abs_nonneg _)).trans
  apply (mul_le_of_le_one_left positive mob).trans_eq
  rw [reduce];unfold body;ring

private theorem bounded_wave (n : ℕ) (hn : 1 ≤ n) (p q f s : ℚ) (a b u v : ℕ)
    (ap : a=3 ∨ a=4 ∨ a=5) (bp : b=3 ∨ b=4 ∨ b=5) (up : u=1 ∨ u=2 ∨ u=3) (vp : v=1 ∨ v=2 ∨ v=3)
    (ae : p+q+f+s=(a:ℚ)/2) (be : p+q+2*f=(b:ℚ)/2) (ue : p+s=(u:ℚ)/2) (ve : q+s=(v:ℚ)/2)
    (peak cap : ℚ) (ph : shape n p q f ≤ (peak:ℝ)) (cc : Budget16.classBill a b u v ≤ cap) :
    (∑ z∈good n,waveBill n z.1 z.2 p q f s) ≤ (n:ℝ)*(peak:ℝ)*(cap:ℝ) := by
  have A : (1:ℚ)<(a:ℚ)/2 := by rcases ap with rfl|rfl|rfl <;> norm_num
  have B : (1:ℚ)<(b:ℚ)/2 := by rcases bp with rfl|rfl|rfl <;> norm_num
  have U : (0:ℚ)<(u:ℚ)/2 := by rcases up with rfl|rfl|rfl <;> norm_num
  have V : (0:ℚ)<(v:ℚ)/2 := by rcases vp with rfl|rfl|rfl <;> norm_num
  have bound := summed_wave n hn p q f s (ue.symm ▸ U) (ve.symm ▸ V) (ae.symm ▸ A) (be.symm ▸ B)
  rw [ae,be,ue,ve] at bound
  push_cast at bound
  have num := Budget16.factor_le a b u v ap bp up vp
  have c : (Budget16.classBill a b u v:ℝ) ≤ (cap:ℝ) := by exact_mod_cast cc
  have pos : 0 ≤ shape n p q f := by unfold shape;have := T_pos n;have := radius_pos n;positivity
  have cap0 : 0 ≤ (cap:ℝ) := by
    have x := Budget16.wheel_le a ap
    have y := Budget16.wheel_le b bp
    have nn := wave_positive n 1 1 p q f s
    apply le_trans _ (num.trans c)
    unfold gePairFactor
    have ar : 1<(a:ℝ)/2 := by rcases ap with rfl|rfl|rfl <;> norm_num
    have br : 1<(b:ℝ)/2 := by rcases bp with rfl|rfl|rfl <;> norm_num
    have ur : 0<(u:ℝ)/2 := by rcases up with rfl|rfl|rfl <;> norm_num
    have vr : 0<(v:ℝ)/2 := by rcases vp with rfl|rfl|rfl <;> norm_num
    have ax : 0 ≤ dirichletWheelCap ((a:ℝ)/2) := by simpa using coprimeDirichlet _ ar 0
    have bx : 0 ≤ dirichletWheelCap ((b:ℝ)/2) := by simpa using coprimeDirichlet _ br 0
    apply mul_nonneg _ (by positivity)
    apply sum_nonneg
    intro z hz
    unfold maskShape
    have := axis_cost_nonneg (z.1*z.2) _ ur
    have := axis_cost_nonneg (z.1*z.2) _ vr
    positivity
  exact bound.trans ((mul_le_mul_of_nonneg_left (num.trans c) (mul_nonneg (Nat.cast_nonneg _) pos)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ph (Nat.cast_nonneg _)) cap0))

def rawPrice := body ((Budget16.peak0:ℝ)*Budget16.sharedCap) ((Budget16.peak1:ℝ)*Budget16.sharedCap)
  ((Budget16.peak2:ℝ)*Budget16.inverseCap) ((Budget16.peak3:ℝ)*Budget16.sharedCap)

theorem priced_original (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    |∑ q∈primes n,job.model.remainderAt row n q| ≤ (2*(n:ℝ)*Real.sqrt (primeMass n))*rawPrice := by
  obtain ⟨p0,p1,p2,p3⟩ := all_peaks n hn onRow
  have k0 := bounded_wave n hn 1 (1/2) 0 0 3 3 2 1 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget16.peak0 Budget16.sharedCap p0 (by decide +kernel)
  have k1 := bounded_wave n hn (1/2) 1 0 0 3 3 1 2 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget16.peak1 Budget16.sharedCap p1 Budget16.shared_ok
  have k2 := bounded_wave n hn (3/2) (3/2) (-(1/2)) 0 5 4 3 3 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget16.peak2 Budget16.inverseCap p2 Budget16.inverse_ok
  have k3 := bounded_wave n hn (1/4) (3/4) (1/4) (1/4) 3 3 1 2 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget16.peak3 Budget16.sharedCap p3 Budget16.shared_ok
  apply (physical_to_four n hn onRow).trans
  have combined :
      body (∑ z∈good n,waveBill n z.1 z.2 1 (1/2) 0 0) (∑ z∈good n,waveBill n z.1 z.2 (1/2) 1 0 0)
        (∑ z∈good n,waveBill n z.1 z.2 (3/2) (3/2) (-(1/2)) 0) (∑ z∈good n,waveBill n z.1 z.2 (1/4) (3/4) (1/4) (1/4)) ≤ 
        (n:ℝ)*rawPrice := by
    unfold rawPrice body
    linarith only [k0,k1,k2,k3]
  exact (mul_le_mul_of_nonneg_left combined (by positivity : (0:ℝ) ≤ 2*Real.sqrt (primeMass n))).trans_eq (by ring)

theorem frozen_square_16 (pe : LegendreInputs.PrimeEstimates) : OscillationJob row job := by
  intro n hn onRow
  change (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*(job.block.oscillation:ℝ)
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (411/1000:ℝ)*(229/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget16.peak0 Budget16.peak1 Budget16.peak2 Budget16.peak3 Budget16.inverseCap Budget16.sharedCap
    norm_num
  have computed : (411/1000:ℝ)*(229/1000)*228*rawPrice ≤ (job.block.oscillation:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by
      have := Budget16.closed
      linarith only [this] : Budget16.spent ≤ Budget16.frozen)
    have same := registered.2.2.1
    rw [same]
    unfold Budget16.spent Budget16.constant Budget16.frozen at h
    push_cast at h ⊢
    simpa only [rawPrice,body,mul_assoc] using h
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ (job.block.oscillation:ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul score hi posL.le (by norm_num)) numer).trans computed
  unfold BandRow.unitMass
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tau posL)).mpr
  calc
    _ ≤ ((2*(n:ℝ)*Real.sqrt (primeMass n))*rawPrice)*((row.tau:ℝ)*logX n) :=
      mul_le_mul_of_nonneg_right (priced_original n hn onRow) (mul_pos tau posL).le
    _ = ((1-(row.delta:ℝ))*(2*n))*((sc*Real.sqrt (primeMass n))*logX n*rawPrice) := by
      unfold sc;field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left money (by positivity)

#print axioms priced_original
#print axioms frozen_square_16
end
end ClosedCusp.Block16
