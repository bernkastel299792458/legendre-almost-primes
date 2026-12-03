import RectangleFrequency
import Block16Bill

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs Real Finset H28 G28
open scoped BigOperators
noncomputable section

def U (n g e i : ℕ) := oddBoxTop (T n*radius n/(g*e:ℝ)) i
def V (n g e j : ℕ) := oddBoxTop (radius n/(g*e:ℝ)) j
def X (n g e : ℕ) := (n:ℝ)^2/(g*e^2:ℝ)
def H (n g e : ℕ) := (2*n:ℝ)/(g*e^2:ℝ)
def capLog (v : ℝ) := 1+Real.log (2*v+2)
def bill (u v x h A B g : ℝ) (i j : ℕ) :=
  2*((Rectangle.fixed u v A B (51/100) + Rectangle.decreasing u v x (capLog v) A B)*(1261/1000) +
    Rectangle.growing u v (x+h) A B*((21743/10000:ℝ)*g^(-(1/4):ℝ)*discount i*discount j))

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
    (A B : ℝ) (ha : 0≤A) (hb : 0≤B)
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

def normA (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) := Real.sqrt (
  (∑ m ∈ (box n g e i j hg he).left, (leftWeight n g e m)^2)/U n g e i)
def normB (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) := Real.sqrt (
  (∑ v ∈ (box n g e i j hg he).right, (rightWeight n g e v)^2)/V n g e j)

def explicitFee (n g e i j : ℕ) (hg : 0 < g) (he : 0 < e) :=
  bill (U n g e i) (V n g e j) (X n g e) (H n g e) (normA n g e i j hg he) (normB n g e i j hg he) g i j

theorem actual_box_paid (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) (hi : i ∈ leftLevels n g e) (hj : j ∈ rightLevels n g e) :
    |localError n g e i j hg he| ≤ explicitFee n g e i j hg he := by
  have up : 0 < U n g e i := by unfold U oddBoxTop; have := T_pos n; have := radius_pos n; positivity
  have vp : 0 < V n g e j := by unfold V oddBoxTop; have := radius_pos n; positivity
  apply actual_moment_bill n g e i j hn onRow hg he hi hj (normA n g e i j hg he) (normB n g e i j hg he) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · unfold normA; rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ up.ne']
  · unfold normB; rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ vp.ne']

#print axioms actual_moment_bill
#print axioms actual_box_paid

def totalFee (n : ℕ) := ∑ g ∈ Icc 1 (M n), ∑ e ∈ Icc 1 (M n),
  |(ArithmeticFunction.moebius e:ℝ)| * (if hg : 0 < g then if he : 0 < e then
    ∑ i ∈ leftLevels n g e, ∑ j ∈ rightLevels n g e, explicitFee n g e i j hg he else 0 else 0)

theorem actual_total_bound (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    |∑ q ∈ primes n, job.model.remainderAt row n q| ≤ totalFee n := by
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
  exact sum_le_sum (fun j hj => actual_box_paid n g e i j hn onRow gp ep hi hj)

#print axioms actual_total_bound
end
end ClosedCusp.Block16
