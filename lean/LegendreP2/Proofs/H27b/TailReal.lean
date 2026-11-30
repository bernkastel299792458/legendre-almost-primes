import LegendreP2.Proofs.H27b.TailShapes

/-! S5 ASSEMBLY §4. Identify the reflected six-term fee with the analytic
upper bound on the actual signed-tree shell sum. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Interval LegendreP2.Proofs.G27
local instance reifiedAdd : Add Expr := ⟨Expr.add⟩
local instance reifiedSub : Sub Expr := ⟨Expr.sub⟩
local instance reifiedMul : Mul Expr := ⟨Expr.mul⟩
local instance reifiedDiv : Div Expr := ⟨Expr.div⟩
local instance reifiedNat (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩

private theorem fourth_eq (e : Expr) (h : 0 ≤ val e) (n : ℕ) :
    val (fourthPow e n) = (val e)^((n:ℝ)/4) := by
  have sqrt2 : Real.sqrt (Real.sqrt (val e)) = (val e)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h]; norm_num
  unfold fourthPow
  split
  · simp [val,Expr.denote]
  · simpa [val,Expr.denote] using sqrt2
  · simpa [val,Expr.denote,Real.sqrt_eq_rpow] using
      congrArg ((val e)^·) (show (1/2:ℝ) = (2:ℝ)/4 by norm_num)
  · change Real.sqrt (val e)*Real.sqrt (Real.sqrt (val e)) = _
    rw [sqrt2, Real.sqrt_eq_rpow, ← Real.rpow_add' h (by norm_num)]; norm_num
  · simp [val,Expr.denote]
  · change val e*Real.sqrt (val e) = _
    calc
      _ = (val e)^(1:ℝ)*(val e)^(1/2:ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (val e)^(1+(1/2):ℝ) := (Real.rpow_add' h (by norm_num)).symm
      _ = _ := by norm_num
  · change (Real.sqrt (Real.sqrt (val e))) ^ ((n:ℕ):ℤ) = _
    rw [zpow_natCast,sqrt2, ← Real.rpow_natCast, ← Real.rpow_mul h]
    congr 1; ring

private theorem of_two (n : ℕ) :
    val (fourthPow 2 n) = (2:ℝ)^((n:ℝ)/4) := by
  rw [fourth_eq _ (by norm_num [val,Expr.denote])]
  norm_num [val,Expr.denote]

private theorem of_tag (n : ℕ) :
    val (fourthPow (.lit (10331/100000)) n) = (10331/100000:ℝ)^((n:ℝ)/4) := by
  rw [fourth_eq _ (by norm_num [val,Expr.denote])]
  norm_num [val,Expr.denote]

private theorem add_eq (x y : Expr) : val (x+y) = val x + val y := rfl
private theorem sub_eq (x y : Expr) : val (x-y) = val x - val y := rfl
private theorem mul_eq (x y : Expr) : val (x*y) = val x * val y := rfl
private theorem div_eq (x y : Expr) : val (x/y) = val x / val y := rfl
private theorem rt_eq (x : Expr) : val (.sqrt x) = Real.sqrt (val x) := rfl
private theorem lit_eq (x : ℚ) : val (.lit x) = (x:ℝ) := rfl
private theorem nat_eq (n : ℕ) : val (OfNat.ofNat n) = (n:ℝ) := by
  change ((n:ℚ):ℝ) = n
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem charge_eq (c : S5Cell) (κ : ℚ) (hc : c.method = .bilinear false κ)
    (m : Bool) (L : ℝ) :
    charge m c L = (tau:ℝ)*(amplitude m c:ℝ)*L/2 *
      normalizedShells ((tau*c.lo:ℚ):ℝ) ((tau*c.hi:ℚ):ℝ) ((c.level-tau*c.hi:ℚ):ℝ)
        (κ:ℝ) (density (tau*c.lo):ℝ) L := by
  simp only [charge,terms,hc,numbers,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Term.value,shellRay,normalizedShells,ShellTotal,space,weights,flat]
  -- Expr's arithmetic instances are definitionally its named nodes. Expose
  -- their heads so that all fourth roots can be rewritten symbolically.
  simp only [mul_eq,sub_eq,add_eq,div_eq,rt_eq,lit_eq,of_two,of_tag,
    nat_eq 0,nat_eq 1,nat_eq 2,nat_eq 8,
    Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),one_div,
    Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,Rat.cast_zero,Rat.cast_add,
    Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_neg,Nat.cast_ofNat]
  norm_num only [Real.sqrt_one,Real.sqrt_zero,Real.exp_zero,Real.rpow_one,Real.rpow_zero,
    zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,Rat.cast_ofNat]
  ring_nf

end LegendreP2.Proofs.H27b.Tail
