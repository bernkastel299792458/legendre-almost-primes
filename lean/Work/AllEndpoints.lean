import Block16

/-! All seventeen registered square jobs on the [226,228] priority row use
only five distinct physical frequency ceilings. -/
namespace ClosedCusp.AllEndpoints
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset Real
open scoped BigOperators
noncomputable section

inductive Level | l504 | l512 | l515 | l518 | l520
def Level.value : Level → ℚ
  | .l504 => 63/125 | .l512 => 64/125 | .l515 => 103/200 | .l518 => 259/500 | .l520 => 13/25
def Level.cap : Level → ℝ
  | .l504 => 11615/10000 | .l512 => 18326/10000 | .l515 => 21743/10000
  | .l518 => 25798/10000 | .l520 => 28913/10000

def levels (k : Fin 17) : Level := match k.val with
  | 0 => .l515 | 1 => .l518 | 2 | 3 | 4 | 5 | 6 | 7 => .l520 | 14 => .l504 | _ => .l512
def job (k : Fin 17) := plan226.jobs[16+k.val]'(by change 16+k.val < 109; omega)
def rad (k : Fin 17) : ℚ := match (job k).model with
  | .square r _ _ => r | _ => 0
def share (k : Fin 17) : ℚ := match k.val with
  | 13 | 15 | 16 => 361/400 | _ => 1

theorem square_registered (k : Fin 17) : (job k).model = .square (rad k) (rad k) (share k) := by
  fin_cases k <;> rfl

theorem level_registered : ∀ k : Fin 17, Block16.row.tau*((job k).block.hi+2*rad k)=(levels k).value := by
  decide +kernel

theorem half_le (a : Level) : (1/2:ℝ) ≤ (a.value:ℝ) := by cases a <;> norm_num [Level.value]

set_option maxRecDepth 8000 in
theorem certified (a : Level) : cuspCoeff (17/2) *
    (Real.exp (((a.value:ℝ)-1/2)*228)/(2*Real.pi*(8/25)))^(1/4:ℝ) < a.cap := by
  cases a <;> norm_num [Level.value, Level.cap] <;> unfold cuspCoeff <;> interval_cert 40 28

theorem rho_exact (n : ℕ) (hn : 1 ≤ n) (k : Fin 17) :
    Block16.row.cut n (job k).block.hi*(Block16.row.cut n (rad k))^2/(Real.pi*Block16.smooth n) =
    Real.exp ((((levels k).value:ℝ)-1/2)*logX n)/(2*Real.pi*(8/25)) := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have en : exp (logX n / 2) = n := by
    unfold logX
    rw [Real.log_pow]
    norm_num
    exact Real.exp_log hnp
  have hlevel := congrArg (fun x : ℚ => (x:ℝ)) (level_registered k)
  push_cast at hlevel
  have eq : (Block16.row.tau:ℝ)*logX n*(job k).block.hi +
      ((Block16.row.tau:ℝ)*logX n*rad k + (Block16.row.tau:ℝ)*logX n*rad k) =
      (((levels k).value:ℝ)-1/2)*logX n + logX n/2 := by linear_combination (logX n)*hlevel
  rw [Block16.cutExp,Block16.cutExp,pow_two,← Real.exp_add,← Real.exp_add,eq,Real.exp_add,en]
  unfold Block16.smooth
  field_simp

theorem physical_cap (n : ℕ) (hn : 1 ≤ n) (onRow : Block16.row.Contains (logX n)) (k : Fin 17) :
    cuspCoeff (4*Block16.len n/Block16.smooth n) *
    (Block16.row.cut n (job k).block.hi*(Block16.row.cut n (rad k))^2/(Real.pi*Block16.smooth n))^(1/4:ℝ) ≤ (levels k).cap := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 4*Block16.len n/Block16.smooth n = 17/2 := by unfold Block16.len Block16.smooth; field_simp; ring
  rw [rho_exact n hn k, hd]
  apply le_trans _ (certified (levels k)).le
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg (by norm_num))
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (half_le _))
  exact_mod_cast onRow.2 228 (by decide +kernel)

#print axioms square_registered
#print axioms physical_cap

def T (n : ℕ) (k : Fin 17) := Block16.row.cut n (job k).block.hi
def radius (n : ℕ) (k : Fin 17) := Block16.row.cut n (rad k)
def support (n : ℕ) (k : Fin 17) := gramSupport (radius n k) (radius n k)
def J (n g e : ℕ) (k : Fin 17) := geAxis (support n k) ⌈radius n k⌉₊ g e
def I (n g e : ℕ) (k : Fin 17) := productAxis (blockPrimes Block16.row n (job k).block) (J n g e k)

theorem axes (n g e : ℕ) (k : Fin 17) (hg : 0 < g) (he : 0 < e) :
    (∀ v ∈ J n g e k, 0 < v ∧ (v:ℝ) ≤ radius n k/(g*e:ℝ)) ∧
    (∀ u ∈ I n g e k, 0 < u ∧ (u:ℝ) ≤ T n k*radius n k/(g*e:ℝ)) := by
  rw [← Nat.cast_mul]
  apply gePhysicalAxes _ (support n k) ⌈radius n k⌉₊ g e (T n k) (radius n k) hg he
  · intro q hq
    have h := Nat.mem_primesBelow.mp (mem_filter.mp hq).1
    exact ⟨h.2.pos, (Nat.lt_ceil.mp h.1).le⟩
  · intro d hd
    exact (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1)).le

theorem T_pos (n : ℕ) (k : Fin 17) : 0 < T n k := by rw [T,Block16.cutExp]; positivity
theorem radius_pos (n : ℕ) (k : Fin 17) : 0 < radius n k := by rw [radius,Block16.cutExp]; positivity

def box (n g e i j : ℕ) (k : Fin 17) (hg : 0 < g) (he : 0 < e) : FourierBox :=
  geBox (I n g e k) (J n g e k) (T n k*radius n k/(g*e:ℝ)) (radius n k/(g*e:ℝ)) i j
    (by have := T_pos n k; have := radius_pos n k; positivity) (by have := radius_pos n k; positivity)
    (axes n g e k hg he).2 (axes n g e k hg he).1

theorem actual_boxes (n g e i j : ℕ) (k : Fin 17) (hn : 1 ≤ n) (onRow : Block16.row.Contains (logX n))
    (hg : 0 < g) (he : 0 < e) :
    stationary (box n g e i j k hg he) (Block16.len n/(g*e^2:ℝ)) (Block16.smooth n/(g*e^2:ℝ)) ≤
      (levels k).cap * (g:ℝ)^(-(1/4):ℝ)*discount i*discount j := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < Block16.smooth n := by unfold Block16.smooth; positivity
  have hl : Block16.smooth n ≤ Block16.len n := by unfold Block16.smooth Block16.len; linarith
  apply (ge_box_price hs hl (T_pos n k) (radius_pos n k) (by exact_mod_cast hg)
    (by exact_mod_cast he) (I n g e k) (J n g e k) i j _ _).trans
  have h : cuspCoeff (4*Block16.len n/Block16.smooth n) * (T n k*radius n k^2/(Real.pi*Block16.smooth n))^(1/4:ℝ) ≤ (levels k).cap := physical_cap n hn onRow k
  gcongr <;> unfold discount <;> positivity

#print axioms actual_boxes

/-- Exact signed smooth decomposition for each registered square, including
the three jobs whose share equals 361/400. -/
theorem actual_remainders (n : ℕ) (k : Fin 17) :
    let Q := blockPrimes Block16.row n (job k).block
    let M := ⌈radius n k⌉₊
    (∑ q ∈ Q, (job k).model.remainderAt Block16.row n q) =
    ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
      let v := fun u => selbergCoeff (support n k) (g*e*u)
      (ArithmeticFunction.moebius e:ℝ) * Q6.boxLattice (I n g e k) (J n g e k)
        (productWeight Q (J n g e k) (squareWeight Block16.row n (share k)) v) v
        ((n:ℝ)^2) (2*n) (g*e^2) 0 Block16.row.delta := by
  dsimp only
  rw [square_registered]
  apply squareRemainder_eq_GE Block16.row n (job k).block (rad k) (rad k) (share k) ⌈radius n k⌉₊
  intro d h
  obtain ⟨hr,h0,_,_⟩ := mem_filter.mp h
  exact mem_Icc.mpr ⟨h0,(mem_range.mp hr).le⟩

#print axioms actual_remainders
end
end ClosedCusp.AllEndpoints
