import BudgetNumbers29
import JointTariffs
import FullMaskedEnergy
import Block16Bridge
import LegendreP2.Proofs.G28.Priority226
import FlatTariff
import RectangleFrequency
import EarlyMaskedEnergy
import PairWheel
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-! Source Block16.lean, specialized to block 29. -/

/-! Row 226–228, registered square block 16, physical axes and stationary
weight certified in the units of the frozen W1 plan. -/
namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Q6 Finset Real
open scoped BigOperators
noncomputable section

abbrev row := rowAt row226
abbrev job := job226_29
def rad : ℚ := 160475911033333333333333612781/769992704000000000000001331200

theorem registered : plan226.jobs[29] = job ∧ job.model = .square rad rad (361/400) ∧
    job.block.oscillation = 351601501765007/1000000000000000000 ∧
    row.tau*(job.block.hi+2*rad)=64/125 ∧ row.delta=8/25 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> decide +kernel

def T (n : ℕ) := row.cut n job.block.hi
def radius (n : ℕ) := row.cut n rad
def support (n : ℕ) := gramSupport (radius n) (radius n)
def primes (n : ℕ) := blockPrimes row n job.block
def M (n : ℕ) := ⌈radius n⌉₊
def J (n g e : ℕ) := geAxis (support n) (M n) g e
def I (n g e : ℕ) := productAxis (primes n) (J n g e)
def len (n : ℕ) : ℝ := (1-(8/25:ℝ))*(2*n)
def smooth (n : ℕ) : ℝ := (8/25:ℝ)*(2*n)

theorem cutExp (n : ℕ) (u : ℚ) : row.cut n u = exp ((row.tau:ℝ) * logX n * u) := by
  change exp _ ^ (u:ℝ) = _
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]

theorem T_pos (n : ℕ) : 0 < T n := by rw [T,cutExp]; positivity
theorem radius_pos (n : ℕ) : 0 < radius n := by rw [radius,cutExp]; positivity

theorem support_bound (n : ℕ) : support n ⊆ Icc 1 (M n) := by
  intro d h
  obtain ⟨hr,h0,_,_⟩ := mem_filter.mp h
  exact mem_Icc.mpr ⟨h0,(mem_range.mp hr).le⟩

theorem axis_bounds (n g e : ℕ) (hg : 0 < g) (he : 0 < e) :
    (∀ z ∈ J n g e, 0 < z ∧ (z:ℝ) ≤ radius n/(g*e:ℕ)) ∧
    (∀ u ∈ I n g e, 0 < u ∧ (u:ℝ) ≤ T n * radius n/(g*e:ℕ)) := by
  apply gePhysicalAxes (primes n) (support n) (M n) g e (T n) (radius n) hg he
  · intro q hq
    have qprime := (Nat.mem_primesBelow.mp (mem_filter.mp hq).1)
    exact ⟨qprime.2.pos, (Nat.lt_ceil.mp qprime.1).le⟩
  · intro d hd
    exact (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1)).le

def box (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) : FourierBox :=
  geBox (I n g e) (J n g e) (T n*radius n/(g*e:ℝ)) (radius n/(g*e:ℝ)) i j
    (by have := T_pos n; have := radius_pos n; positivity) (by have := radius_pos n; positivity)
    (by simpa only [Nat.cast_mul] using (axis_bounds n g e hg he).2)
    (by simpa only [Nat.cast_mul] using (axis_bounds n g e hg he).1)

theorem actual_remainder (n : ℕ) :
    (∑ q ∈ primes n, job.model.remainderAt row n q) =
    ∑ g ∈ Icc 1 (M n), ∑ e ∈ Icc 1 (M n),
      let v := fun u => selbergCoeff (support n) (g*e*u)
      (ArithmeticFunction.moebius e:ℝ) * boxLattice (I n g e) (J n g e)
        (productWeight (primes n) (J n g e) (squareWeight row n (361/400)) v) v
        ((n:ℝ)^2) (2*n) (g*e^2) 0 row.delta := by
  rw [registered.2.1]
  exact squareRemainder_eq_GE row n job.block rad rad (361/400) (M n) (support_bound n)

theorem rho_eq (n : ℕ) (hn : 1 ≤ n) :
    T n * radius n^2/(Real.pi*smooth n) =
      Real.exp ((3/250)*logX n) /(2*Real.pi*(8/25)) := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have en : exp (logX n / 2) = n := by
    unfold logX
    rw [Real.log_pow]
    norm_num
    exact Real.exp_log hnp
  have hlevel : (row.tau:ℝ)*((job.block.hi:ℝ)+2*(rad:ℝ))=64/125 := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) registered.2.2.2.1
    push_cast at h
    exact h
  have eq : (row.tau:ℝ)*logX n*job.block.hi +
      ((row.tau:ℝ)*logX n*rad + (row.tau:ℝ)*logX n*rad) = 3/250*logX n + logX n/2 := by
    linear_combination (logX n)*hlevel
  rw [T,radius,cutExp,cutExp,pow_two,← Real.exp_add,← Real.exp_add,eq,Real.exp_add,en]
  unfold smooth
  field_simp

set_option maxRecDepth 8000 in
theorem price_at_top : cuspCoeff (17/2) *
    (Real.exp ((3/250)*228)/(2*Real.pi*(8/25)))^(1/4:ℝ) < 18326/10000 := by
  unfold cuspCoeff
  interval_cert 40 28

theorem physical_cap (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    cuspCoeff (4*len n/smooth n) * (T n*radius n^2/(Real.pi*smooth n))^(1/4:ℝ) ≤ 18326/10000 := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 4*len n/smooth n = 17/2 := by unfold len smooth; field_simp; ring
  rw [rho_eq n hn,hd]
  apply le_trans _ price_at_top.le
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg (by norm_num))
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have U : logX n ≤ 228 := by
    have h := onRow.2 228 (by decide +kernel)
    exact_mod_cast h
  linarith

theorem actual_box (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) :
    stationary (box n g e i j hg he) (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ)) ≤
      (18326/10000:ℝ) * (g:ℝ)^(-(1/4):ℝ)*discount i*discount j := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < smooth n := by unfold smooth; positivity
  have hsl : smooth n ≤ len n := by unfold smooth len; linarith
  apply (ge_box_price hs hsl (T_pos n) (radius_pos n) (by exact_mod_cast hg)
    (by exact_mod_cast he) (I n g e) (J n g e) i j _ _).trans
  have h := physical_cap n hn onRow
  gcongr <;> unfold discount <;> positivity

def groupStart (cuts : Finset ℕ) (i : ℕ) := (cuts.filter (· ≤ i)).sup id

theorem groupStart_le (cuts : Finset ℕ) (i : ℕ) : groupStart cuts i ≤ i := by
  apply Finset.sup_le
  intro j hj
  exact (Finset.mem_filter.mp hj).2
end
end ClosedCusp.Block29


/-! Source Block16Spatial.lean, specialized to block 29. -/

/-! Exact partition of the registered smooth lattice error, using precisely
the dyadic boxes on which the discounted stationary sum was proved. -/
namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Q6 Finset Real
open scoped BigOperators
noncomputable section

def leftKey (n g e : ℕ) := oddBin (T n*radius n/(g*e:ℝ))
def rightKey (n g e : ℕ) := oddBin (radius n/(g*e:ℝ))
def leftLevels (n g e : ℕ) := (I n g e).image (leftKey n g e)
def rightLevels (n g e : ℕ) := (J n g e).image (rightKey n g e)
def rightWeight (n g e v : ℕ) := selbergCoeff (support n) (g*e*v)
def leftWeight (n g e : ℕ) := productWeight (primes n) (J n g e) (squareWeight row n (361/400)) (rightWeight n g e)

theorem actual_partition (n g e : ℕ) (hg : 0 < g) (he : 0 < e) (F : ℕ → ℕ → ℝ) :
    (∑ u ∈ I n g e, ∑ v ∈ J n g e, F u v) =
    ∑ i ∈ leftLevels n g e, ∑ j ∈ rightLevels n g e,
        ∑ u ∈ (box n g e i j hg he).left, ∑ v ∈ (box n g e i j hg he).right, F u v := by
  change _ = ∑ i ∈ (I n g e).image (leftKey n g e), ∑ j ∈ (J n g e).image (rightKey n g e),
    ∑ u ∈ (I n g e).filter (fun z => leftKey n g e z = i), ∑ v ∈ (J n g e).filter (fun z => rightKey n g e z = j), F u v
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (leftKey n g e) hi)
    (fun u => ∑ v ∈ J n g e, F u v)]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  exact (sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem (rightKey n g e) hv) (F u)).symm

def localError (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) :=
  let b := box n g e i j hg he
  boxLattice b.left b.right (leftWeight n g e) (rightWeight n g e) ((n:ℝ)^2) (2*n) (g*e^2) 0 row.delta

theorem actual_grid (n : ℕ) :
    (∑ q ∈ primes n, job.model.remainderAt row n q) =
    ∑ g ∈ Icc 1 (M n), ∑ e ∈ Icc 1 (M n),
      (ArithmeticFunction.moebius e:ℝ) *
        (if hg : 0 < g then if he : 0 < e then
         ∑ i ∈ leftLevels n g e, ∑ j ∈ rightLevels n g e, localError n g e i j hg he else 0 else 0) := by
  rw [actual_remainder]
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro e he
  have gp : 0 < g := (mem_Icc.mp hg).1
  have ep : 0 < e := (mem_Icc.mp he).1
  simp only [dite_eq_left gp, dite_eq_left ep]
  congr 1
  simp only [localError,boxLattice]
  exact actual_partition n g e (mem_Icc.mp hg).1 (mem_Icc.mp he).1 _

def localTariff (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) (P : ℕ → ℝ) :=
  ∑' k : ℕ, P (k+1)*smoothPrice (box n g e i j hg he) (k+1) (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ))

/-- Keep the other frequency charges in P, and discharge the k^(1/4)
component, at the actual Selberg weights, with the frozen row cap. -/
theorem local_error_bound (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (P : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (freq : FrequencyMajorant (box n g e i j hg he).left (box n g e i j hg he).right
      (fun u => |leftWeight n g e u|) (fun v => |rightWeight n g e v|)
      ((n:ℝ)^2/(g*e^2:ℝ)) ((2*n)/(g*e^2:ℝ)) (fun k => P k + A*(k:ℝ)^(1/4:ℝ)))
    (hP : Summable (fun k : ℕ => P (k+1)*smoothPrice (box n g e i j hg he) (k+1)
      (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ)))) :
    |localError n g e i j hg he| ≤ 2*(localTariff n g e i j hg he P +
      A*stationary (box n g e i j hg he) (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ))) := by
  let b := box n g e i j hg he
  let c : ℝ := g*e^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsl : smooth n ≤ len n := by unfold smooth len; linarith
  have hstat := (dyadic_smoothPrice_cusp b (l := len n/c) (s := smooth n/c)
    (by dsimp [smooth]; positivity) (div_le_div_of_nonneg_right hsl hc.le)
    (by dsimp [b,box,geBox]; linarith) (by dsimp [b,box,geBox]; linarith)).1
  let t := fun k : ℕ => smoothPrice b (k+1) (len n/c) (smooth n/c)
  have split (k : ℕ) : (P (k+1) + A*((k+1:ℕ):ℝ)^(1/4:ℝ))*t k =
      P (k+1)*t k + A*(((k:ℝ)+1)^(1/4:ℝ)*t k) := by push_cast; ring
  have hAstat := hstat.mul_left A
  have hl : (1-(row.delta:ℝ))*(2*n)/c = len n/c := by rw [registered.2.2.2.2]; norm_num [len]
  have hs : (row.delta:ℝ)*(2*n)/c = smooth n/c := by rw [registered.2.2.2.2]; norm_num [smooth]
  have hd : 0 < (row.delta:ℝ) ∧ (row.delta:ℝ) ≤ 1 := by rw [registered.2.2.2.2]; norm_num
  have sm : Summable (fun k : ℕ => (P (k+1)+A*((k+1:ℕ):ℝ)^(1/4:ℝ))*t k) := by
    simp_rw [split]
    exact hP.add hAstat
  have charge := boxLattice_bound b (leftWeight n g e) (rightWeight n g e) ((n:ℝ)^2) (2*n)
    c 0 row.delta (fun k => P k+A*(k:ℝ)^(1/4:ℝ)) hc hd.1 hd.2 (by positivity) freq
    (by rw [hl,hs]; exact sm)
  rw [hl,hs] at charge
  apply charge.trans
  change 2*(∑' k : ℕ, (P (k+1)+A*((k+1:ℕ):ℝ)^(1/4:ℝ))*t k) ≤ _
  simp_rw [split]
  rw [Summable.tsum_add hP hAstat, tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  exact le_rfl

#print axioms actual_grid
#print axioms local_error_bound
end
end ClosedCusp.Block29

/-! Source Block16Flat.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

theorem project_flat (b : FourierBox) (l s : ℝ) (k : ℕ) : smoothPrice b (k+1) l s =
    Real.pi⁻¹*Flat.price (lowFrequency b l) (highFrequency b s) k := by
  unfold smoothPrice Flat.price lowFrequency highFrequency
  push_cast
  have a : Real.pi*((k:ℝ)+1)*l/(b.u₀*b.v₀) = Real.pi*l/(b.u₀*b.v₀)*((k:ℝ)+1) := by ring
  have d : b.u₁*b.v₁/(Real.pi*((k:ℝ)+1)*s) = b.u₁*b.v₁/(Real.pi*s)/((k:ℝ)+1) := by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [a,d]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem rho_upper (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    T n * radius n^2/(Real.pi*smooth n) ≤ 8 := by
  rw [rho_eq n hn]
  have U : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  calc _ ≤ Real.exp ((3/250)*228)/(2*Real.pi*(8/25)) := by
             apply div_le_div_of_nonneg_right _ (by positivity)
             exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left U (by norm_num))
       _ ≤ _ := by apply le_of_lt; interval_cert 32 22

def ordinary (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) (k : ℕ) :=
  smoothPrice (box n g e i j hg he) (k+1) (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ))

private theorem coarse {A B : ℝ} (a0 : 0 ≤ A) (b0 : 0<B) (cap : B ≤ 48) :
    Summable (Flat.price A B) ∧ (∑' k,Flat.price A B k) ≤ (2:ℝ)*Real.pi := by
  have h := Flat.series (A:=A) (B:=B) a0 b0.le 47 (min_le_left 1 A)
  have num : (1:ℝ)+Flat.head 47+48/48 < 2*Real.pi := by
    norm_num [Flat.head,sum_range_succ];interval_cert 16 16
  refine ⟨h.1,h.2.trans ?_⟩
  norm_num only [Nat.cast_ofNat] at *
  linarith only [cap,num]

theorem flat_and_decaying (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) :
    let P := ordinary n g e i j hg he
    (Summable P ∧ (∑' k, P k) ≤ 2) ∧
    (Summable (fun k : ℕ => ((k:ℝ)+1)^(-(1/2):ℝ)*P k) ∧
      (∑' k : ℕ, ((k:ℝ)+1)^(-(1/2):ℝ)*P k) ≤ 2) := by
  let b := box n g e i j hg he
  let c := (g*e^2:ℝ)
  let l := len n / c
  let s := smooth n / c
  let P := ordinary n g e i j hg he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have gc : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hc : 0 < c := by dsimp [c]; positivity
  have hh : 0 < smooth n := by unfold smooth; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hl : 0 < l := by dsimp [l,len]; positivity
  have low : 0 ≤ lowFrequency b l := div_nonneg (mul_nonneg Real.pi_pos.le hl.le) (mul_pos b.hu b.hv).le
  have high : 0 < highFrequency b s := div_pos
    (mul_pos (b.hu.trans_le b.u_order) (b.hv.trans_le b.v_order)) (mul_pos Real.pi_pos hs)
  have ab : lowFrequency b l * highFrequency b s ≤ 17/2 := by
    have hu : b.u₁ ≤ 2*b.u₀ := by dsimp [b,box,geBox]; linarith
    have hv : b.v₁ ≤ 2*b.v₀ := by dsimp [b,box,geBox]; linarith
    have prod : b.u₁*b.v₁ ≤ 4*(b.u₀*b.v₀) := by
      have := mul_le_mul hu hv ((b.hv.trans_le b.v_order).le) (by linarith [b.hu]); linarith
    have ratio : 4*l/s = 17/2 := by dsimp [l,s,len,smooth]; field_simp; ring
    rw [← ratio]
    unfold lowFrequency highFrequency
    have hπ := Real.pi_pos
    have bu := b.hu
    have bv := b.hv
    field_simp
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr prod)]
  have scale : highFrequency b s = (T n*radius n^2/(Real.pi*smooth n))/g/(2:ℝ)^i/(2:ℝ)^j := by
    change (oddBoxTop (T n*radius n/(g*e:ℝ)) i * oddBoxTop (radius n/(g*e:ℝ)) j)/(Real.pi*(smooth n/(g*e^2:ℝ))) = _
    unfold oddBoxTop
    field_simp
  have h0 : 0 ≤ T n*radius n^2/(Real.pi*smooth n) := by have := T_pos n; positivity
  have clip : highFrequency b s ≤ 8 := by
    rw [scale]
    apply le_trans _ (rho_upper n hn onRow)
    apply (div_le_self (by positivity) (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))).trans
    apply (div_le_self (by positivity) (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))).trans
    exact div_le_self h0 gc
  have tariff := coarse low high (clip.trans (by norm_num))
  have each (k : ℕ) : P k = Real.pi⁻¹*Flat.price (lowFrequency b l) (highFrequency b s) k := project_flat b l s k
  have sm : Summable P := by simp_rw [funext each]; exact tariff.1.mul_left _
  have total : (∑' k, P k) ≤ 2 := by
    rw [funext each,tsum_mul_left]
    have h := mul_le_mul_of_nonneg_left tariff.2 (inv_nonneg.mpr Real.pi_pos.le)
    exact h.trans_eq (by field_simp)
  have pp (k : ℕ) : 0 ≤ P k := by rw [each]; unfold Flat.price; positivity
  have nonneg (k : ℕ) : 0 ≤ ((k:ℝ)+1)^(-(1/2):ℝ)*P k := mul_nonneg (by positivity) (pp k)
  have sub (k : ℕ) : ((k:ℝ)+1)^(-(1/2):ℝ)*P k ≤ P k := by
    exact mul_le_of_le_one_left (pp k) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num))
  have minus := Summable.of_nonneg_of_le nonneg sub sm
  exact ⟨⟨sm,total⟩,minus,(minus.tsum_le_tsum sub sm).trans total⟩

theorem enhanced (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    (∑' k : ℕ,ordinary n g e i j hg he k) ≤ ((3192/1000):ℝ)*SmallBoxes.scale g i j^(-(1/2):ℝ) ∧
    stationary (box n g e i j hg he) (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ)) ≤
      ((4015/1000):ℝ)*SmallBoxes.scale g i j^(-(3/4):ℝ) := by
  let b := box n g e i j hg he
  let c : ℝ := g*e^2
  have hc : 0<c := by dsimp [c];positivity
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<smooth n/c := by dsimp [smooth];positivity
  have hsl : smooth n ≤ len n := by unfold smooth len;linarith
  have hstat := (dyadic_smoothPrice_cusp b (l:=len n/c) (s:=smooth n/c) hs (div_le_div_of_nonneg_right hsl hc.le)
    (by dsimp [b,box,geBox];linarith) (by dsimp [b,box,geBox];linarith)).1
  have geom : highFrequency b (smooth n/c) = (T n*radius n^2/(Real.pi*smooth n))/SmallBoxes.scale g i j := by
    change (oddBoxTop (T n*radius n/(g*e:ℝ)) i * oddBoxTop (radius n/(g*e:ℝ)) j)/(Real.pi*(smooth n/(g*e^2:ℝ))) = _
    unfold oddBoxTop SmallBoxes.scale;field_simp
  have sc : 0<SmallBoxes.scale g i j := by unfold SmallBoxes.scale;positivity
  have hB : highFrequency b (smooth n/c) ≤ (8:ℝ)/SmallBoxes.scale g i j := by
    rw [geom];exact div_le_div_of_nonneg_right (rho_upper n hn onRow) sc.le
  have legacy := actual_box n g e i j hn onRow hg he
  have station : stationary b (len n/c) (smooth n/c) ≤ ((18326/10000):ℝ)*SmallBoxes.scale g i j^(-(1/4):ℝ) := by
    rw [SmallBoxes.split_scale];unfold SmallBoxes.decay
    rw [←ClosedCusp.Block16.discount_geom,←ClosedCusp.Block16.discount_geom]
    simpa only [mul_assoc] using legacy
  have plain := flat_and_decaying n g e i j hn onRow hg he
  apply SmallBoxes.joint_tariffs b (len n/c) (smooth n/c) (8:ℝ) (SmallBoxes.scale g i j) ((18326/10000):ℝ)
    ((3192/1000):ℝ) ((4015/1000):ℝ) hs sc (by norm_num) (by norm_num) hB plain.1.1 hstat plain.1.2 station
  · apply le_of_lt;interval_cert 48 32
  · apply le_of_lt;interval_cert 48 32


#print axioms enhanced
end
end ClosedCusp.Block29

/-! Source Block16Bill.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs Real Finset
noncomputable section

/-- Every remaining scalar series is priced for the actual smoothed box.
Only the uniform exponential-sum majorant is an input. -/
theorem all_frequency_bound (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (D E A : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (freq : FrequencyMajorant (box n g e i j hg he).left (box n g e i j hg he).right
      (fun u => |leftWeight n g e u|) (fun v => |rightWeight n g e v|)
      ((n:ℝ)^2/(g*e^2:ℝ)) ((2*n)/(g*e^2:ℝ))
      (fun k => (D+E*(k:ℝ)^(-(1/2):ℝ))+A*(k:ℝ)^(1/4:ℝ))) :
    |localError n g e i j hg he| ≤ 2*(D*((3192/1000)*((g:ℝ)^(-(1/2):ℝ)*SmallBoxes.decay (1/2) i*SmallBoxes.decay (1/2) j)) + E*(2) +
      A*((4015/1000)*((g:ℝ)^(-(3/4):ℝ)*SmallBoxes.decay (3/4) i*SmallBoxes.decay (3/4) j))) := by
  let p := ordinary n g e i j hg he
  let w := fun k : ℕ => D+E*(k:ℝ)^(-(1/2):ℝ)
  have paid := flat_and_decaying n g e i j hn onRow hg he
  have d := paid.1.1.mul_left D
  have ee := paid.2.1.mul_left E
  have equal (k : ℕ) : w (k+1)*p k = D*p k+E*(((k:ℝ)+1)^(-(1/2):ℝ)*p k) := by
    dsimp only [w]; push_cast; ring
  have sum : Summable (fun k => w (k+1)*p k) := by
    simp_rw [equal]; exact d.add ee
  have h := local_error_bound n g e i j hn onRow hg he w A hA freq sum
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have both := enhanced n g e i j hn onRow hg he
  rw [SmallBoxes.split_scale,SmallBoxes.split_scale] at both
  apply add_le_add _ (mul_le_mul_of_nonneg_left both.2 hA)
  change (∑' k : ℕ, w (k+1)*p k) ≤ D*((3192/1000)*((g:ℝ)^(-(1/2):ℝ)*SmallBoxes.decay (1/2) i*SmallBoxes.decay (1/2) j)) + E*(2)
  simp_rw [equal]
  rw [Summable.tsum_add d ee, tsum_mul_left, tsum_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left both.1 hD) (mul_le_mul_of_nonneg_left paid.2.2 hE)

#print axioms all_frequency_bound
end
end ClosedCusp.Block29

/-! Source Block16Paid.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs Real Finset H28 G28
open scoped BigOperators
noncomputable section

def U (n g e i : ℕ) := oddBoxTop (T n*radius n/(g*e:ℝ)) i
def V (n g e j : ℕ) := oddBoxTop (radius n/(g*e:ℝ)) j
def X (n g e : ℕ) := (n:ℝ)^2/(g*e^2:ℝ)
def H (n g e : ℕ) := (2*n:ℝ)/(g*e^2:ℝ)
def capLog (v : ℝ) := 1+Real.log (2*v+2)
def bill (u v x h A B g : ℝ) (i j : ℕ) :=
  2*((Rectangle.fixed u v A B (51/100))*((3192/1000)*(g^(-(1/2):ℝ)*SmallBoxes.decay (1/2) i*SmallBoxes.decay (1/2) j)) +
    (Rectangle.decreasing u v x (capLog v) A B)*(2) +
    Rectangle.growing u v (x+h) A B*((4015/1000)*(g^(-(3/4):ℝ)*SmallBoxes.decay (3/4) i*SmallBoxes.decay (3/4) j)))

theorem prime_large (n q : ℕ) (onRow : row.Contains (logX n)) (hq : q ∈ primes n) : (100:ℝ) ≤ q := by
  have τ : 0 < (row.tau:ℝ) := by change 0 < ((13/25:ℚ):ℝ); norm_num
  have lo : 0 < (job.block.lo:ℝ) := by exact_mod_cast (by decide +kernel : 0<job.block.lo)
  have U : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have c : (5:ℝ) ≤ (row.tau:ℝ)*226*job.block.lo := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr (by decide +kernel : (5:ℚ) ≤ row.tau*226*job.block.lo)
    push_cast at h
    exact h
  have ep : (100:ℝ) ≤ Real.exp 5 := by apply le_of_lt; interval_cert 12 12
  apply le_trans _ (mem_filter.mp hq).2
  rw [cutExp]
  exact ep.trans (Real.exp_le_exp.mpr (c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left U τ.le) lo.le)))

private theorem full_half (u : ℝ) (large : 100 ≤ u) : ((fullAxis (u/2) u).card:ℝ) ≤ (51/100)*u := by
  have nn : 0 ≤ u := by linarith
  have ord : ⌊u/2⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono (by linarith)
  rw [fullAxis,Nat.card_Ioc,Nat.cast_sub ord]
  linarith only [Nat.floor_le nn,Nat.lt_floor_add_one (u/2),large]

theorem actual_moment_bill (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (hi : i ∈ leftLevels n g e) (hj : j ∈ rightLevels n g e)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0≤B)
    (ea : (∑ m ∈ (box n g e i j hg he).left, (leftWeight n g e m)^2) ≤ A^2*U n g e i)
    (eb : (∑ v ∈ (box n g e i j hg he).right, (rightWeight n g e v)^2) ≤ B^2*V n g e j) :
    |localError n g e i j hg he| ≤ bill (U n g e i) (V n g e j) (X n g e) (H n g e) A B g i j := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have ax := axis_bounds n g e hg he
  have left : ∀ m ∈ I n g e, 0 < m ∧ (m:ℝ) ≤ T n*radius n/(g*e:ℝ) := by simpa only [Nat.cast_mul] using ax.2
  have right : ∀ v ∈ J n g e, 0 < v ∧ (v:ℝ) ≤ radius n/(g*e:ℝ) := by simpa only [Nat.cast_mul] using ax.1
  obtain ⟨m,hm,mi⟩ := mem_image.mp hi
  obtain ⟨v,hv,vj⟩ := mem_image.mp hj
  have im := geFiberBounds _ _ i left m (mem_filter.mpr ⟨hm,mi⟩)
  have jv := geFiberBounds _ _ j right v (mem_filter.mpr ⟨hv,vj⟩)
  have large : 100 ≤ U n g e i := by
    obtain ⟨⟨q,u⟩,hqu,rfl⟩ := mem_image.mp hm
    obtain ⟨hq,hu⟩ := mem_product.mp hqu
    have inc : (q:ℝ) ≤ ((q*u:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right q (right u hu).1
    exact (prime_large n q onRow hq).trans (inc.trans im.2)
  have up : 0 < U n g e i := by linarith
  have vone : 1 ≤ V n g e j := (show (1:ℝ)≤v by exact_mod_cast (right v hv).1).trans jv.2
  have vp : 0 < V n g e j := by linarith
  have xp : 0 < X n g e := by unfold X; positivity
  have hp : 0 ≤ H n g e := by unfold H; positivity
  have Lp : 0≤capLog (V n g e j) := by
    have l := Real.log_nonneg (show 1 ≤ 2*V n g e j+2 by linarith)
    unfold capLog; linarith
  have sub := geFiberFull _ _ i left
  have ins := geFiberBounds _ _ j right
  have size := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (geFiberFull _ _ j right))
  have charge := Rectangle.majorant (box n g e i j hg he).left (box n g e i j hg he).right
    (fun m => |leftWeight n g e m|) (fun v => |rightWeight n g e v|)
    (U n g e i) (V n g e j) (X n g e) (H n g e) (capLog _) A B (51/100) up vone xp hp Lp ha hb (by norm_num)
    sub ins le_rfl (full_half _ large) (size.trans (fullBoxCount _ vp.le))
    (by simpa only [sq_abs] using ea) (by simpa only [sq_abs] using eb)
  apply all_frequency_bound n g e i j hn onRow hg he _ _ _ _ _ _ charge
  all_goals simp only [Rectangle.fixed,Rectangle.decreasing,Rectangle.growing,Rectangle.mono] <;> positivity


end
end ClosedCusp.Block29


/-! Source PrimeUnits.lean, specialized to block 29. -/
namespace ClosedCusp.Block29
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Finset Real
noncomputable section

theorem row_degree : row.DegreeOK := by
  have test : row.DegreeTest 64 := by decide +kernel
  obtain ⟨he, hl, ht⟩ := test
  have hE := G01.expLowerSum_sound (row.lo/2) 64 (by positivity)
  have hT : (2 : ℝ) < (row.eps : ℝ) * row.lo * (expLowerSum (row.lo/2) 64 : ℝ) := by exact_mod_cast ht
  push_cast at hE
  have hP : (0 : ℝ) ≤ (row.eps : ℝ) * row.lo := by positivity
  unfold BandRow.DegreeOK
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hT.trans_le (mul_le_mul_of_nonneg_left hE hP))

theorem score_drop (n q : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) (hq : q ∈ primes n) :
    ((row.tau:ℝ)/(1-(row.delta:ℝ)))*|squareWeight row n (361/400) q| ≤ 267/1000 := by
  have valid := (G21.band_geometry row n hn onRow (by decide +kernel) row_degree).1
  have old := lcmSquareAmplitude row n job.block valid (by decide +kernel) q hq
  have drop : |squareWeight row n (361/400) q| ≤ (oddAmplitude row job.block.lo:ℝ)*((361/400):ℝ) := by
    have ratio : |squareWeight row n (361/400) q| = |squareWeight row n 1 q| * ((361/400):ℝ) := by
      unfold squareWeight;rw [abs_mul];norm_num
    rw [ratio];exact mul_le_mul_of_nonneg_right old (by norm_num)
  have positive : 0≤(row.tau:ℝ)/(1-(row.delta:ℝ)) := by change 0≤((13/25:ℚ):ℝ)/(1-((8/25:ℚ):ℝ)); norm_num
  have bound := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : row.tau/(1-row.delta)*(oddAmplitude row job.block.lo*(361/400)) ≤ 267/1000)
  push_cast at bound
  exact (mul_le_mul_of_nonneg_left drop positive).trans bound

theorem reciprocal_cap (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (onRow : row.Contains (logX n)) :
    (∑ q ∈ primes n, (q:ℝ)⁻¹) ≤ (99/1000:ℝ)^2 := by
  let E : ℚ := row.tau * 226
  let x := (row.tau:ℝ)*logX n
  have τ : 0 < (row.tau:ℝ) := by change 0 < ((13/25:ℚ):ℝ); norm_num
  have U : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have ex : (E:ℝ) ≤ x := by dsimp [E,x]; push_cast; gcongr
  have tier : (23:ℝ) ≤ (E:ℝ)*job.block.lo := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : 23 ≤ E*job.block.lo)
    push_cast at h; exact h
  have bill := gePrimeReciprocal pe (E:ℝ) x job.block.lo job.block.hi
    (by dsimp [E]; push_cast; positivity) ex (by exact_mod_cast (by decide +kernel : 0<job.block.lo))
    (by exact_mod_cast (by decide +kernel : job.block.lo ≤ job.block.hi)) tier
  have cap := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : job.block.hi/job.block.lo-1+(42/100)/(E*job.block.lo)^3 ≤ (99/1000)^2)
  push_cast at cap
  apply le_trans _ cap
  simpa only [primes,blockPrimes,cutExp,x] using bill

theorem weighted_outer_mass (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    ((row.tau:ℝ)/(1-(row.delta:ℝ)))^2 * (∑ q ∈ primes n, (squareWeight row n (361/400) q)^2/q) ≤
      ((267/1000:ℝ)*(99/1000))^2 := by
  let scale := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have sn : 0 ≤ scale := by change 0≤((13/25:ℚ):ℝ)/(1-((8/25:ℚ):ℝ)); norm_num
  have bounds (q : ℕ) (hq : q∈primes n) : scale^2*((squareWeight row n (361/400) q)^2/q) ≤ (267/1000:ℝ)^2*(q:ℝ)⁻¹ := by
    have d := pow_le_pow_left₀ (mul_nonneg sn (abs_nonneg _)) (score_drop n q hn onRow hq) 2
    simp only [mul_pow,sq_abs] at d
    exact (by simpa only [div_eq_mul_inv,←mul_assoc] using mul_le_mul_of_nonneg_right d (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) q)))
  change scale^2*_ ≤ _
  rw [mul_sum,mul_pow]
  apply (sum_le_sum bounds).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (reciprocal_cap pe n onRow) (sq_nonneg _)

#print axioms weighted_outer_mass
end
end ClosedCusp.Block29

/-! Source MaskedBill.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

def multiplier (z j : ℕ) := if j<12 then min 1 (Real.sqrt (AllMasks.maskRate z j)/25) else 1
def primeMass (n : ℕ) := ∑ q∈primes n, (squareWeight row n (361/400) q)^2/q

theorem gram_above_25 : (25:ℝ) < AllEndpoints.gramFloor 13 := by
  let t : ℚ := row.tau*226*rad
  have field : (row.tau:ℝ)*226*(rad:ℝ)=(t:ℝ) := by dsimp [t]; push_cast; rfl
  change 25 < (row.tau:ℝ)*226*(rad:ℝ) + fixedGramIntercept ((row.tau:ℝ)*226*(rad:ℝ))
  rw [field]
  apply lt_of_lt_of_le _ (add_le_add_right (le_max_right 0 _) _)
  change 25 < (t:ℝ) + (1.332-12*Real.exp (-(t:ℝ)/3))
  rw [show (1.332:ℝ) = 1332/1000 by norm_num]
  have val : t = 160475911033333333333333612781/769992704000000000000001331200 * (13/25)*226 := by decide +kernel
  rw [val]; push_cast; interval_cert 36 24

theorem multiplier_nonneg (z j : ℕ) : 0  ≤  multiplier z j := by
  unfold multiplier; split <;> positivity

private theorem min_energy {m top rate G : ℝ} (m0 : 0 ≤ m) (Gpos : 25 ≤ G) (rp : 0 ≤ rate) (base : m ≤ top)
    (masked : G^2*m ≤ rate*top) : m  ≤  (min 1 (Real.sqrt rate/25))^2*top := by
  rcases le_total 1 (Real.sqrt rate/25) with h|h
  · simpa [min_eq_left h] using base
  · rw [min_eq_right h, div_pow, Real.sq_sqrt rp]
    have hsmall : (25:ℝ)^2*m ≤ G^2*m := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) Gpos 2) m0
    nlinarith only [hsmall.trans masked]

private theorem rate_nonneg (z j : ℕ) (hj : j<12) : 0 ≤ AllMasks.maskRate z j := by
  have tab := (by decide +kernel : ∀ d ∈ (210:ℕ).divisors, ∀ i ∈ Finset.range 12, 0 ≤ meanAxisCap d i)
    (z.gcd 210) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., by decide⟩) j (mem_range.mpr hj)
  unfold AllMasks.maskRate
  have cp : (0:ℝ) ≤ ((meanAxisCap (z.gcd 210) j:ℚ):ℝ) := by
    exact_mod_cast tab
  positivity

theorem nine_right (n g e i j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    (∑ v∈(box n g e i j hg he).right, (rightWeight n g e v)^2)  ≤  multiplier (g*e) j ^2*V n g e j := by
  have base := AllEndpoints.actual_right_energy n g e i j 13 onRow hg he
  change (∑ v∈(box n g e i j hg he).right, (rightWeight n g e v)^2)  ≤  V n g e j at base
  by_cases hj : j<12
  · rw [multiplier,if_pos hj]
    exact min_energy (by positivity) gram_above_25.le (rate_nonneg (g*e) j hj) base
      (AllMasks.masked_right_energy n g e i j 13 onRow hg he hj)
  · simpa only [multiplier,if_neg hj,one_pow,one_mul] using base

theorem nine_left (n g e i j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    (∑ m∈(box n g e i j hg he).left, (leftWeight n g e m)^2)  ≤ 
      (Real.sqrt (primeMass n)*multiplier (g*e) i)^2 * U n g e i := by
  have p0 : 0 ≤ primeMass n := by unfold primeMass; positivity
  rw [show (Real.sqrt (primeMass n)*multiplier (g*e) i)^2*U n g e i = multiplier (g*e) i ^2 * (U n g e i*primeMass n) by rw [mul_pow,Real.sq_sqrt p0];ring]
  have base := AllEndpoints.actual_left_energy n g e i j 13 onRow hg he
  change (∑ m∈(box n g e i j hg he).left, (leftWeight n g e m)^2)  ≤  U n g e i * primeMass n at base
  by_cases hi : i<12
  · rw [multiplier,if_pos hi]
    apply min_energy (by positivity) gram_above_25.le (rate_nonneg (g*e) i hi) base
    have h := AllMasks.masked_left_energy n g e i j 13 onRow hg he hi
    change (AllEndpoints.gramFloor 13)^2*(∑ m∈(box n g e i j hg he).left,(leftWeight n g e m)^2) ≤ AllMasks.maskRate (g*e) i * U n g e i * primeMass n at h
    exact h.trans_eq (mul_assoc ..)
  · simpa only [multiplier,if_neg hi,one_pow,one_mul] using base

def nineFee (n g e i j : ℕ) := bill (U n g e i) (V n g e j) (X n g e) (H n g e)
    (Real.sqrt (primeMass n)*multiplier (g*e) i) (multiplier (g*e) j) g i j

theorem masked_box_paid (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0<g) (he : 0<e) (hi : i∈leftLevels n g e) (hj : j∈rightLevels n g e) :
    |localError n g e i j hg he|  ≤  nineFee n g e i j :=
  actual_moment_bill n g e i j hn onRow hg he hi hj _ _ (mul_nonneg (Real.sqrt_nonneg _) (multiplier_nonneg _ _))
    (multiplier_nonneg _ _) (nine_left n g e i j onRow hg he) (nine_right n g e i j onRow hg he)

theorem masked_total (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    |∑ q ∈ primes n, job.model.remainderAt row n q|  ≤  ∑ g ∈ Icc 1 (M n), ∑ e ∈ Icc 1 (M n),
    |(ArithmeticFunction.moebius e:ℝ)| *(∑ i∈leftLevels n g e, ∑ j∈rightLevels n g e, nineFee n g e i j) := by
  rw [actual_grid]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g hg
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  have gp : 0<g := (mem_Icc.mp hg).1
  have ep : 0<e := (mem_Icc.mp he).1
  simp only [abs_mul,dite_eq_left gp,dite_eq_left ep]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun j hj => masked_box_paid n g e i j hn onRow gp ep hi hj)

#print axioms masked_total
end
end ClosedCusp.Block29

/-! Source ProfileNine.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

def excess (N z : ℕ) := primeProduct totientExcess (largePrimes N) z

theorem excess_ge_one (N z : ℕ) : 1 ≤ excess N z := by
  change 1 ≤ ∏ p ∈ largePrimes N, _
  apply (prod_const_one (s:=largePrimes N) (M:=ℝ)).ge.trans
  apply prod_le_prod₀ (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1))
  intro p hp
  have prime := (mem_filter.mp hp).2.1
  have pp : (1:ℝ)<p := by exact_mod_cast prime.one_lt
  have h : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
  unfold totientExcess
  split <;> nlinarith [sq_nonneg (primeRatio p-1)]

def unitProfile (d j : ℕ) : ℝ := if j<12 then (Budget29.weight d j:ℝ) else 1

theorem profile_nonneg (z j : ℕ) : 0≤unitProfile (z.gcd 210) j := by
  unfold unitProfile
  split
  next hj =>
    exact_mod_cast (Budget29.weight_ok _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩)
      j (mem_range.mpr hj)).1
  next => norm_num

private theorem same_head : ∀ d∈(210:ℕ).divisors, ∀ j∈range 12,
    meanAxisCap d j = Budget29.cap d j := by decide +kernel

/-- Remove all dependence on z from each of the nine small-prime weights;
only the large-prime Euler product remains for the g,e Dirichlet series. -/
theorem profile_lift (N z j : ℕ) (sq : Squarefree z) (hz : z≤N) :
    multiplier z j ≤ Real.sqrt (excess N z)*unitProfile (z.gcd 210) j := by
  let d := z.gcd 210
  have dv : d∈(210:ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
  have pge := excess_ge_one N z
  have spos : 0≤Real.sqrt (excess N z) := Real.sqrt_nonneg _
  have p0 := zero_le_one.trans pge
  have ss := Real.sq_sqrt p0
  have s1 : 1≤Real.sqrt (excess N z) := by nlinarith only [ss,pge,spos]
  by_cases hj : j<12
  · rw [multiplier,if_pos hj,unitProfile,if_pos hj]
    obtain ⟨w0,one|small⟩ := Budget29.weight_ok d dv j (mem_range.mpr hj)
    · change min _ _ ≤ _ * (Budget29.weight d j:ℝ)
      rw [one,Rat.cast_one,mul_one]
      exact (min_le_left ..).trans s1
    · have w0' : 0≤(Budget29.weight d j:ℝ) := by exact_mod_cast w0
      have sm : ((d:ℝ)/(d.totient:ℝ))^2*(Budget29.cap d j:ℝ)*(2143/2000:ℝ) ≤
          (25*(Budget29.weight d j:ℝ))^2 := by
        have cast := (Rat.cast_le (K:=ℝ)).mpr small
        push_cast at cast;exact cast
      apply (min_le_right ..).trans
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<25)).mpr
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      unfold AllMasks.maskRate
      rw [same_head d dv j (mem_range.mpr hj),splitTotient z N sq hz]
      change ((d:ℝ)/d.totient)^2 * excess N z * _ * 1.0715 ≤ _
      calc
        _ = (((d:ℝ)/d.totient)^2*(Budget29.cap d j:ℝ)*(2143/2000))*excess N z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right sm p0
        _ = _ := by simp only [mul_pow,ss,d];ring
  · simpa only [multiplier,unitProfile,if_neg hj,mul_one] using s1

/-- A finite physical axis may omit arbitrary depths. The bound includes
the complete nine-term prefix and the full geometric tail. -/
theorem profile_axis (N z : ℕ) (sq : Squarefree z) (hz : z≤N) (J : Finset ℕ)
    (p : ℝ) (pp : 0<p) :
    (∑ j∈J, multiplier z j * dyadicRatio p^j) ≤
    Real.sqrt (excess N z) * geAxisSeries (unitProfile (z.gcd 210)) 1 (dyadicRatio p) 12 := by
  have r0 : 0≤dyadicRatio p := Real.rpow_nonneg (by norm_num) _
  have r1 : dyadicRatio p<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have head := geSeries J (unitProfile (z.gcd 210)) 1 (dyadicRatio p) 12
    (profile_nonneg z) zero_le_one r0 r1 (fun j hj => by simp only [unitProfile,if_neg (by omega : ¬j<12),le_refl])
  calc
    _ ≤ ∑ j∈J, (Real.sqrt (excess N z)*unitProfile (z.gcd 210) j)*dyadicRatio p^j :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (profile_lift N z j sq hz) (pow_nonneg r0 _))
    _ = _ := by simp_rw [mul_assoc]; rw [← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left head (Real.sqrt_nonneg _)

#print axioms profile_lift
#print axioms profile_axis
end
end ClosedCusp.Block29

/-! Source WaveGrid.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

def axisCost (d : ℕ) (s : ℝ) :=
  geAxisSeries (unitProfile d) 1 (dyadicRatio s) 12

def wave (A B : ℝ) (z : ℕ) (p q s : ℝ) (i j : ℕ) :=
  (multiplier z i*(oddBoxTop A i ^ p*dyadicRatio s^i)) *
  (multiplier z j*(oddBoxTop B j ^ q*dyadicRatio s^j))

theorem discount_geom (i : ℕ) : discount i = dyadicRatio (1/4)^i := by
  unfold discount dyadicRatio
  rw [←Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ) _,Real.rpow_mul_natCast (by norm_num)]

theorem axis_cost_nonneg (z : ℕ) (p : ℝ) (hp : 0<p) : 0 ≤ axisCost (z.gcd 210) p := by
  have r0 : 0 ≤ dyadicRatio p := Real.rpow_nonneg (by norm_num) _
  have r1 : dyadicRatio p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact add_nonneg (sum_nonneg (fun j _ => mul_nonneg (profile_nonneg z j) (pow_nonneg r0 _)))
    (div_nonneg (mul_nonneg zero_le_one (pow_nonneg r0 _)) (sub_pos.mpr r1).le)

theorem separable_axis (J : Finset ℕ) (N z : ℕ) (sq : Squarefree z) (hz : z ≤ N) (A p s : ℝ)
    (a0 : 0 ≤ A) (ps : 0<p+s) :
    (∑ i∈J, multiplier z i*(oddBoxTop A i^p*dyadicRatio s^i)) ≤
      A^p*(Real.sqrt (excess N z)*axisCost (z.gcd 210) (p+s)) := by
  have rat : dyadicRatio p * dyadicRatio s = dyadicRatio (p+s) := by
    unfold dyadicRatio;rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)];congr 1;ring
  have eq (i : ℕ) : multiplier z i*(oddBoxTop A i^p*dyadicRatio s^i) =
      A^p*(multiplier z i*dyadicRatio (p+s)^i) := by
    rw [dyadic_monomial A i p a0,←rat,mul_pow];ring
  simp_rw [eq]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (profile_axis N z sq hz J (p+s) ps) (Real.rpow_nonneg a0 _)

/-- All four rectangle waves reduce to one positive two-axis estimate. For
the stationary wave s=1/4, so the dyadic exponents become 1/2 and 1. -/
theorem separable_grid (I J : Finset ℕ) (N z : ℕ) (sq : Squarefree z) (hz : z≤N) (A B p q s : ℝ)
    (a0 : 0 ≤ A) (b0 : 0≤B) (ps : 0<p+s) (qs : 0<q+s) :
    (∑ i∈I, ∑ j∈J, wave A B z p q s i j) ≤
      A^p*B^q*excess N z*(axisCost (z.gcd 210) (p+s)*axisCost (z.gcd 210) (q+s)) := by
  unfold wave
  simp_rw [←mul_sum];rw [←sum_mul]
  have costp := axis_cost_nonneg z (p+s) ps
  have costq := axis_cost_nonneg z (q+s) qs
  have nr : 0≤dyadicRatio s := Real.rpow_nonneg (by norm_num) _
  have bb : ∀ j : ℕ, 0≤oddBoxTop B j := by intro j;unfold oddBoxTop;positivity
  have aa := separable_axis I N z sq hz A p s a0 ps
  have ab := separable_axis J N z sq hz B q s b0 qs
  apply (mul_le_mul aa ab (sum_nonneg (fun j _ => mul_nonneg (multiplier_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg (bb j) q) (pow_nonneg nr _)))) (by positivity)).trans_eq
  have ep := zero_le_one.trans (excess_ge_one N z)
  calc
    _ = A^p*B^q*(Real.sqrt (excess N z))^2*(axisCost (z.gcd 210) (p+s)*axisCost (z.gcd 210) (q+s)) := by ring
    _ = _ := by rw [Real.sq_sqrt ep]

#print axioms separable_grid
end
end ClosedCusp.Block29

/-! Source RectangleCaps.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
noncomputable section

theorem radius_exp_bound (n : ℕ) (onRow : row.Contains (logX n)) : radius n ≤ exp 34 := by
  have U : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have t : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ); norm_num
  have r : 0<(rad:ℝ) := by exact_mod_cast (by decide +kernel : 0<rad)
  rw [radius,cutExp]
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left U t.le) r.le).trans
  exact_mod_cast (by decide +kernel : row.tau*228*rad ≤ 34)

theorem spacing_log_bound (n g e j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    capLog (V n g e j) ≤ 228 := by
  have gr : (1:ℝ)≤g := by exact_mod_cast hg
  have er : (1:ℝ)≤e := by exact_mod_cast he
  have vp : 0 < V n g e j := by unfold V oddBoxTop; have := radius_pos n; positivity
  have e34 : 1≤exp 34 := Real.one_le_exp (by norm_num)
  have vcap : V n g e j≤exp 34 := by
    unfold V oddBoxTop
    apply (div_le_self (by have := radius_pos n;positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans
    exact (div_le_self (radius_pos n).le (one_le_mul_of_one_le_of_one_le gr er)).trans (radius_exp_bound n onRow)
  have four : (4:ℝ)≤exp 2 := by apply le_of_lt;interval_cert 14 14
  have up : 2*V n g e j+2 ≤ exp (2+34) :=
    (show 2*V n g e j+2 ≤4*exp 34 by linarith).trans
      (by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right four (Real.exp_pos _).le)
  have logged := Real.log_le_log (show 0<2*V n g e j+2 by linarith) up
  rw [Real.log_exp] at logged
  unfold capLog; linarith

theorem large_input (n : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n)) : (10000:ℝ) ≤ n := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have en : exp (logX n/2) = n := by
    unfold logX; rw [Real.log_pow];norm_num;exact Real.exp_log hnp
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have h : (10000:ℝ) ≤ exp 10 := by apply le_of_lt; interval_cert 25 21
  exact h.trans ((Real.exp_le_exp.mpr (show (10:ℝ)≤logX n/2 by linarith)).trans en.le)

theorem stationary_constant (n : ℕ) (hn : 1≤n) (onRow : row.Contains (logX n)) :
    Real.sqrt (20/Real.sqrt 2)*(1+2/(n:ℝ))^(1/4:ℝ) ≤ 3761/1000 := by
  have h := large_input n hn onRow
  have npos : 0<(n:ℝ) := by linarith
  have ratio := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<10000) h
  have cr : Real.sqrt (20/Real.sqrt 2)*(1+2/(10000:ℝ))^(1/4:ℝ) < 3761/1000 := by interval_cert 40 28
  apply le_trans _ cr.le
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.rpow_le_rpow (by positivity) (by linarith only [ratio]) (by norm_num)

theorem fixed_constants : Real.sqrt (51/100) ≤ 715/1000 ∧ Real.sqrt (5/2) ≤ 1582/1000 := by
  constructor <;> apply le_of_lt <;> interval_cert 36 24

theorem inverse_constant (n g e j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    Real.sqrt (2*capLog (V n g e j)/Real.pi) ≤ 1206/100 := by
  have cap : Real.sqrt (2*228/Real.pi)<1206/100 := by interval_cert 36 24
  apply le_trans _ cap.le
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (spacing_log_bound n g e j onRow hg he)
    (by norm_num)) Real.pi_pos.le

#print axioms fixed_constants
#print axioms inverse_constant
#print axioms stationary_constant
end
end ClosedCusp.Block29

/-! Source WheelBudget.lean, specialized to block 29. -/

namespace ClosedCusp.Budget29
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
end ClosedCusp.Budget29

/-! Source RowPeaks.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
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
    shape n 1 (1/2) 0 ≤ (Budget29.peak0:ℝ) ∧
    shape n (1/2) 1 0 ≤ (Budget29.peak1:ℝ) ∧
    shape n (3/2) (3/2) (-(1/2)) ≤ (Budget29.peak2:ℝ) ∧
    shape n (1/4) (3/4) (1/4) ≤ (Budget29.peak3:ℝ) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ Budget29.peak0_ok.le
    have h := at_lower n hn onRow 1 (1/2) 0 (-14117969844366666666666691301533/1480755200000000000000002560000) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h
  · apply le_trans _ Budget29.peak1_ok.le
    have h := at_lower n hn onRow (1/2) 1 0 (-63520986802033333333333442924387/1480755200000000000000002560000) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h
  · apply le_trans _ Budget29.peak2_ok.le
    have h := at_lower n hn onRow (3/2) (3/2) (-(1/2)) (-6554/125) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h
  · apply le_trans _ Budget29.peak3_ok.le
    have h := at_lower n hn onRow (1/4) (3/4) (1/4) (-22693604427633333333333372340067/1480755200000000000000002560000) (by decide +kernel) (by decide +kernel)
    push_cast at h;exact h

#print axioms all_peaks
end
end ClosedCusp.Block29

/-! Source RectangleCharge.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
noncomputable section

def outerAxis (n g e : ℕ) := T n*radius n/(g*e:ℝ)
def innerAxis (n g e : ℕ) := radius n/(g*e:ℝ)
def fourFee (n g e i j : ℕ) :=
  let w := wave (outerAxis n g e) (innerAxis n g e) (g*e)
  let x := X n g e
  2*Real.sqrt (primeMass n) *(
    (715/1000:ℝ)*(3192/1000)*(g:ℝ)^(-(1/2):ℝ)*w 1 (1/2) (1/2) i j +
    (1582/1000:ℝ)*(3192/1000)*(g:ℝ)^(-(1/2):ℝ)*w (1/2) 1 (1/2) i j +
    (1206/100:ℝ)*(2)*x^(-(1/2):ℝ)*w (3/2) (3/2) 0 i j +
    (3761/1000:ℝ)*(4015/1000)*x^(1/4:ℝ)*(g:ℝ)^(-(3/4):ℝ)*w (1/4) (3/4) (3/4) i j)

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
  let k0 := ((3192/1000)*((g:ℝ)^(-(1/2):ℝ)*SmallBoxes.decay (1/2) i*SmallBoxes.decay (1/2) j))*u^(1:ℝ)*v^(1/2:ℝ)
  let k1 := ((3192/1000)*((g:ℝ)^(-(1/2):ℝ)*SmallBoxes.decay (1/2) i*SmallBoxes.decay (1/2) j))*u^(1/2:ℝ)*v^(1:ℝ)
  let k2 := (2:ℝ)*z^(-(1/2):ℝ)*u^(3/2:ℝ)*v^(3/2:ℝ)
  let k3 := ((4015/1000)*((g:ℝ)^(-(3/4):ℝ)*SmallBoxes.decay (3/4) i*SmallBoxes.decay (3/4) j))*z^(1/4:ℝ)*u^(1/4:ℝ)*v^(3/4:ℝ)
  have c0 := fixed_constants.1
  have c1 := fixed_constants.2
  have c2 := inverse_constant n g e j onRow hg he
  have c3 := stationary_constant n hn onRow
  have uu : 0≤u := ub
  have vv : 0≤v := vb
  have zz : 0≤z := xp.le
  have dec (t : ℝ) (j : ℕ) : 0 ≤ SmallBoxes.decay t j := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
  have := dec (1/2) i
  have := dec (1/2) j
  have := dec (3/4) i
  have := dec (3/4) j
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
      simp only [show dyadicRatio 0=1 by simp [dyadicRatio],one_pow,mul_one,SmallBoxes.decay]
      change _ = 2*Real.sqrt (primeMass n)*_
      dsimp only [U,V,outerAxis,innerAxis];ring

#print axioms four_waves
end
end ClosedCusp.Block29

/-! Source PhysicalPairs.lean, specialized to block 29. -/
namespace ClosedCusp.Block29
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
end ClosedCusp.Block29

/-! Source ClassBudget.lean, specialized to block 29. -/

namespace ClosedCusp.Budget29
open ClosedCusp.Block29 LegendreP2.Proofs H28 G28 Real Finset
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
end ClosedCusp.Budget29

/-! Source ScaleWaves.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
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
end ClosedCusp.Block29

/-! Source FinalBlock.lean, specialized to block 29. -/

namespace ClosedCusp.Block29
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
  (715/1000:ℝ)*(3192/1000)*a + (1582/1000:ℝ)*(3192/1000)*b+
  (1206/100:ℝ)*(2)*c + (3761/1000:ℝ)*(4015/1000)*d

private theorem physical_to_four (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    |∑ q∈primes n,job.model.remainderAt row n q| ≤ 
      2*Real.sqrt (primeMass n)*body
      (∑ z∈good n,waveBill n z.1 z.2 1 (1/2) 0 (1/2))
      (∑ z∈good n,waveBill n z.1 z.2 (1/2) 1 0 (1/2))
      (∑ z∈good n,waveBill n z.1 z.2 (3/2) (3/2) (-(1/2)) 0)
      (∑ z∈good n,waveBill n z.1 z.2 (1/4) (3/4) (1/4) (3/4)) := by
  have reduce (g e : ℕ) : (∑ i∈leftLevels n g e,∑ j∈rightLevels n g e,fourFee n g e i j) =
      2*Real.sqrt (primeMass n)*body (waveBill n g e 1 (1/2) 0 (1/2)) (waveBill n g e (1/2) 1 0 (1/2))
        (waveBill n g e (3/2) (3/2) (-(1/2)) 0) (waveBill n g e (1/4) (3/4) (1/4) (3/4)) := by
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
    have := wave_positive n z.1 z.2 1 (1/2) 0 (1/2)
    have := wave_positive n z.1 z.2 (1/2) 1 0 (1/2)
    have := wave_positive n z.1 z.2 (3/2) (3/2) (-(1/2)) 0
    have := wave_positive n z.1 z.2 (1/4) (3/4) (1/4) (3/4)
    positivity
  simp_rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (src _ _ (mem_Icc.mp g).1 (mem_Icc.mp e).1) (abs_nonneg _)).trans
  apply (mul_le_of_le_one_left positive mob).trans_eq
  rw [reduce];unfold body;ring

private theorem bounded_wave (n : ℕ) (hn : 1 ≤ n) (p q f s : ℚ) (a b u v : ℕ)
    (ap : a=3 ∨ a=4 ∨ a=5) (bp : b=3 ∨ b=4 ∨ b=5) (up : u=1 ∨ u=2 ∨ u=3) (vp : v=1 ∨ v=2 ∨ v=3)
    (ae : p+q+f+s=(a:ℚ)/2) (be : p+q+2*f=(b:ℚ)/2) (ue : p+s=(u:ℚ)/2) (ve : q+s=(v:ℚ)/2)
    (peak cap : ℚ) (ph : shape n p q f ≤ (peak:ℝ)) (cc : Budget29.classBill a b u v ≤ cap) :
    (∑ z∈good n,waveBill n z.1 z.2 p q f s) ≤ (n:ℝ)*(peak:ℝ)*(cap:ℝ) := by
  have A : (1:ℚ)<(a:ℚ)/2 := by rcases ap with rfl|rfl|rfl <;> norm_num
  have B : (1:ℚ)<(b:ℚ)/2 := by rcases bp with rfl|rfl|rfl <;> norm_num
  have U : (0:ℚ)<(u:ℚ)/2 := by rcases up with rfl|rfl|rfl <;> norm_num
  have V : (0:ℚ)<(v:ℚ)/2 := by rcases vp with rfl|rfl|rfl <;> norm_num
  have bound := summed_wave n hn p q f s (ue.symm ▸ U) (ve.symm ▸ V) (ae.symm ▸ A) (be.symm ▸ B)
  rw [ae,be,ue,ve] at bound
  push_cast at bound
  have num := Budget29.factor_le a b u v ap bp up vp
  have c : (Budget29.classBill a b u v:ℝ) ≤ (cap:ℝ) := by exact_mod_cast cc
  have pos : 0 ≤ shape n p q f := by unfold shape;have := T_pos n;have := radius_pos n;positivity
  have cap0 : 0 ≤ (cap:ℝ) := by
    have x := Budget29.wheel_le a ap
    have y := Budget29.wheel_le b bp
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

def rawPrice := body ((Budget29.peak0:ℝ)*Budget29.sharedCap) ((Budget29.peak1:ℝ)*Budget29.sharedCap)
  ((Budget29.peak2:ℝ)*Budget29.inverseCap) ((Budget29.peak3:ℝ)*Budget29.sharedCap)

theorem priced_original (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    |∑ q∈primes n,job.model.remainderAt row n q| ≤ (2*(n:ℝ)*Real.sqrt (primeMass n))*rawPrice := by
  obtain ⟨p0,p1,p2,p3⟩ := all_peaks n hn onRow
  have k0 := bounded_wave n hn 1 (1/2) 0 (1/2) 4 3 3 2 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget29.peak0 Budget29.sharedCap p0 (by decide +kernel)
  have k1 := bounded_wave n hn (1/2) 1 0 (1/2) 4 3 2 3 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget29.peak1 Budget29.sharedCap p1 Budget29.shared_ok
  have k2 := bounded_wave n hn (3/2) (3/2) (-(1/2)) 0 5 4 3 3 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget29.peak2 Budget29.inverseCap p2 Budget29.inverse_ok
  have k3 := bounded_wave n hn (1/4) (3/4) (1/4) (3/4) 4 3 2 3 (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Budget29.peak3 Budget29.sharedCap p3 Budget29.shared_ok
  apply (physical_to_four n hn onRow).trans
  have combined :
      body (∑ z∈good n,waveBill n z.1 z.2 1 (1/2) 0 (1/2)) (∑ z∈good n,waveBill n z.1 z.2 (1/2) 1 0 (1/2))
        (∑ z∈good n,waveBill n z.1 z.2 (3/2) (3/2) (-(1/2)) 0) (∑ z∈good n,waveBill n z.1 z.2 (1/4) (3/4) (1/4) (3/4)) ≤ 
        (n:ℝ)*rawPrice := by
    unfold rawPrice body
    linarith only [k0,k1,k2,k3]
  exact (mul_le_mul_of_nonneg_left combined (by positivity : (0:ℝ) ≤ 2*Real.sqrt (primeMass n))).trans_eq (by ring)

theorem frozen_square_29 (pe : LegendreInputs.PrimeEstimates) : OscillationJob row job := by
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
  have score : sc*Real.sqrt (primeMass n) ≤ (267/1000:ℝ)*(99/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget29.peak0 Budget29.peak1 Budget29.peak2 Budget29.peak3 Budget29.inverseCap Budget29.sharedCap
    norm_num
  have computed : (267/1000:ℝ)*(99/1000)*228*rawPrice ≤ (job.block.oscillation:ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by
      have := Budget29.closed
      linarith only [this] : Budget29.spent ≤ Budget29.frozen)
    have same := registered.2.2.1
    rw [same]
    unfold Budget29.spent Budget29.constant Budget29.frozen at h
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
#print axioms frozen_square_29
end
end ClosedCusp.Block29
