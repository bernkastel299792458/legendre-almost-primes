import GEWindow
import GEWeights
import LegendreP2.Proofs.G28.Priority226
import LegendreP2.Interval.Tactic

/-! Row 226–228, registered square block 16, physical axes and stationary
weight certified in the units of the frozen W1 plan. -/
namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Q6 Finset Real
open scoped BigOperators
noncomputable section

abbrev row := rowAt row226
abbrev job := job226_16
def rad : ℚ := 3346574833333333333333339139/12031136000000000000000020800

theorem registered : plan226.jobs[16] = job ∧ job.model = .square rad rad 1 ∧
    job.block.oscillation = 72949556208303/50000000000000000 ∧
    row.tau*(job.block.hi+2*rad)=103/200 ∧ row.delta=8/25 := by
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
        (productWeight (primes n) (J n g e) (squareWeight row n 1) v) v
        ((n:ℝ)^2) (2*n) (g*e^2) 0 row.delta := by
  rw [registered.2.1]
  exact squareRemainder_eq_GE row n job.block rad rad 1 (M n) (support_bound n)

theorem rho_eq (n : ℕ) (hn : 1 ≤ n) :
    T n * radius n^2/(Real.pi*smooth n) =
      Real.exp ((3/200)*logX n) /(2*Real.pi*(8/25)) := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have en : exp (logX n / 2) = n := by
    unfold logX
    rw [Real.log_pow]
    norm_num
    exact Real.exp_log hnp
  have hlevel : (row.tau:ℝ)*((job.block.hi:ℝ)+2*(rad:ℝ))=103/200 := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) registered.2.2.2.1
    push_cast at h
    exact h
  have eq : (row.tau:ℝ)*logX n*job.block.hi +
      ((row.tau:ℝ)*logX n*rad + (row.tau:ℝ)*logX n*rad) = 3/200*logX n + logX n/2 := by
    linear_combination (logX n)*hlevel
  rw [T,radius,cutExp,cutExp,pow_two,← Real.exp_add,← Real.exp_add,eq,Real.exp_add,en]
  unfold smooth
  field_simp

set_option maxRecDepth 8000 in
theorem price_at_top : cuspCoeff (17/2) *
    (Real.exp ((3/200)*228)/(2*Real.pi*(8/25)))^(1/4:ℝ) < 21743/10000 := by
  unfold cuspCoeff
  interval_cert 40 28

theorem physical_cap (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    cuspCoeff (4*len n/smooth n) * (T n*radius n^2/(Real.pi*smooth n))^(1/4:ℝ) ≤ 21743/10000 := by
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
      (21743/10000:ℝ) * (g:ℝ)^(-(1/4):ℝ)*discount i*discount j := by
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

/-- Zero-based group starts returned by W1's grouped_ratio on this block. -/
def leftCuts : Finset ℕ := range 17 ∪ {18,20,24}
def rightCuts : Finset ℕ := range 19 ∪ {20}

example : leftCuts.card = 20 ∧ rightCuts.card = 20 := by decide

theorem grouped_block16 (n g e : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (L R : Finset ℕ) (w v : ℕ → ℝ)
    (hw : ∀ i ∈ L, 0 ≤ w i) (hv : ∀ j ∈ R, 0 ≤ v j) :
    (∑ i ∈ L, ∑ j ∈ R, w i*v j*stationary (box n g e i j hg he)
      (len n/(g*e^2:ℝ)) (smooth n/(g*e^2:ℝ))) ≤
    (21743/10000:ℝ)*(g:ℝ)^(-(1/4):ℝ)*
      (∑ i ∈ L, w i*discount (groupStart leftCuts i))*
      (∑ j ∈ R, v j*discount (groupStart rightCuts j)) := by
  apply grouped_axes (by positivity) hw hv _ _
    (fun i _ => groupStart_le leftCuts i) (fun j _ => groupStart_le rightCuts j)
  exact fun i _ j _ => actual_box n g e i j hn onRow hg he

#print axioms actual_remainder
#print axioms grouped_block16

end
end ClosedCusp.Block16
