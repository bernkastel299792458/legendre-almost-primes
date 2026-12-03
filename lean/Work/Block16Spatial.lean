import Block16

/-! Exact partition of the registered smooth lattice error, using precisely
the dyadic boxes on which the discounted stationary sum was proved. -/
namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Q6 Finset Real
open scoped BigOperators
noncomputable section

def leftKey (n g e : ℕ) := oddBin (T n*radius n/(g*e:ℝ))
def rightKey (n g e : ℕ) := oddBin (radius n/(g*e:ℝ))
def leftLevels (n g e : ℕ) := (I n g e).image (leftKey n g e)
def rightLevels (n g e : ℕ) := (J n g e).image (rightKey n g e)
def rightWeight (n g e v : ℕ) := selbergCoeff (support n) (g*e*v)
def leftWeight (n g e : ℕ) := productWeight (primes n) (J n g e) (squareWeight row n 1) (rightWeight n g e)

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
      A*((21743/10000:ℝ)*(g:ℝ)^(-(1/4):ℝ)*discount i*discount j)) := by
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
  exact mul_le_mul_of_nonneg_left (actual_box n g e i j hn onRow hg he) hA

#print axioms actual_grid
#print axioms local_error_bound
end
end ClosedCusp.Block16
