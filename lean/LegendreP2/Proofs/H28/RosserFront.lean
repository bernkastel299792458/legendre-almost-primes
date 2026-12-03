import LegendreP2.Proofs.G11.Layer64
import LegendreP2.Proofs.G28.OddBlocks

/-! S7, odd-tree front prices. Two nonnegative rational profiles on a
common grid suffice for every query. The difference of successive iterates
of the Rosser operator pays one layer. The budget telescopes at each column. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G11 G28 Finset
noncomputable section

abbrev Profiles := Bool → ℕ → ℚ

def frontDirect (g W : ℕ) (K : ℚ) (j : ℕ) (f : ℕ → ℚ) : ℚ :=
  (K-1)*f (j-g) + (K/(j:ℚ)) * ∑ i ∈ range (W-(j-g)), f (j-g+i)

def frontStep (g W : ℕ) (K : ℚ) (b : Profiles) : Profiles := fun odd j =>
  if (if odd then g else 2*g) ≤ j ∧ j < W then
    if odd = true ∧ j < 3*g then
      (3*K/gridPoint g j) * frontDirect g W K (3*g) (b (!odd))
    else frontDirect g W K j (b (!odd))
  else 0

private theorem direct_mono {g W j : ℕ} {K : ℚ} (hK : 1 ≤ K) {a b : ℕ → ℚ}
    (h : ∀ i, a i ≤ b i) : frontDirect g W K j a ≤ frontDirect g W K j b := by
  unfold frontDirect
  apply add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hK))
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h _)
    (div_nonneg (by linarith) (Nat.cast_nonneg _))

private theorem step_mono {g W : ℕ} {K : ℚ} (hK : 1 ≤ K) {a b : Profiles}
    (h : ∀ p i, a p i ≤ b p i) : ∀ p i, frontStep g W K a p i ≤ frontStep g W K b p i := by
  intro p i
  unfold frontStep
  by_cases dom : (if p then g else 2*g) ≤ i ∧ i < W
  · simp only [ite_eq_left dom]
    by_cases short : p = true ∧ i < 3*g
    · simp only [ite_eq_left short]
      exact mul_le_mul_of_nonneg_left (direct_mono hK (h _))
        (div_nonneg (by linarith : 0 ≤ 3*K) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    · simp only [ite_eq_right short]; exact direct_mono hK (h _)
  · simp only [ite_eq_right dom, le_refl]

private theorem direct_sub (g W j : ℕ) (K : ℚ) (a b : ℕ → ℚ) :
    frontDirect g W K j (fun k => a k - b k) =
    frontDirect g W K j a - frontDirect g W K j b := by
  simp only [frontDirect, sum_sub_distrib]; ring

private theorem step_sub (g W : ℕ) (K : ℚ) (a b : Profiles) (p : Bool) (j : ℕ) :
    frontStep g W K (fun s i => a s i - b s i) p j =
      frontStep g W K a p j - frontStep g W K b p j := by
  unfold frontStep
  split_ifs <;> simp only [direct_sub, mul_sub, sub_self]

def FrontCheck (g W : ℕ) (K : ℚ) (B : Profiles) : Prop :=
  (∀ p j, 0 ≤ B p j) ∧ (∀ p j, frontStep g W K B p j ≤ B p j) ∧
    (∀ j, g ≤ j → j < 3*g →
      3*K/gridPoint g j - 1 ≤ B true j - frontStep g W K B true j)

private def iterFront (g W : ℕ) (K : ℚ) (B : Profiles) : ℕ → Profiles
  | 0 => B
  | n+1 => frontStep g W K (iterFront g W K B n)

private theorem direct_le (g W n j : ℕ) (K : ℚ) (f : ℕ → ℚ) (hg : 0 < g)
    (hK : 1 ≤ K) (hf : ∀ j, 0 ≤ f j) (hj : g ≤ j) (hw : (n+2)*g ≤ W) :
    gridDirectPrice g n j K (fun _ => f) ≤ frontDirect g W K j f := by
  have hl : (n+3)*g-j ≤ W-(j-g) := by
    rw [show (n+3)*g = (n+2)*g+g by ring]
    omega
  have ha := sum_le_sum_of_subset_of_nonneg (range_mono hl) (f := fun i => f (j-g+i))
    (fun i _ _ => hf _)
  unfold gridDirectPrice gridPoint frontDirect
  have hg' : (g:ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hj' : (j:ℚ) ≠ 0 := by exact_mod_cast (hg.trans_le hj).ne'
  rw [show K / ((j:ℚ)/g) * (1/(g:ℚ) * _) = K/(j:ℚ) *
    ∑ i ∈ range ((n+3)*g-j), f (j-g+i) by
      field_simp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ K/(j:ℚ))) _

/-- A single super-solution certifies all upper queries through layer 64. -/
theorem front_sound (g W : ℕ) (K : ℚ) (B : Profiles) (hg : 0 < g)
    (hw : 66*g ≤ W) (hK : 1 ≤ K) (hc : FrontCheck g W K B)
    (j : ℕ) (s : ℝ) (hj : g ≤ j) (hl : gridPoint g j ≤ s)
    (hr : s < gridPoint g (j+1)) :
    layerSum .upper K s 64 ≤ (B true j : ℝ) := by
  let U := iterFront g W K B
  let d := fun n p i => U n p i - U (n+1) p i
  have dec (n : ℕ) : ∀ p i, U (n+1) p i ≤ U n p i := by
    induction n with
    | zero => exact hc.2.1
    | succ n ih => exact step_mono hK ih
  have nonneg (n : ℕ) (p : Bool) (i : ℕ) : 0 ≤ d n p i := sub_nonneg.mpr (dec n p i)
  have posU (n : ℕ) : ∀ p i, 0 ≤ U n p i := by
    induction n with
    | zero => exact hc.1
    | succ n ih =>
      intro p i
      have hh := step_mono (g := g) (W := W) hK (a := fun _ _ => 0) ih p i
      simpa [U, iterFront, frontStep, frontDirect] using hh
  have next (n : ℕ) (p : Bool) (i : ℕ) :
      d (n+1) p i = frontStep g W K (d n) p i :=
    (step_sub g W K (U n) (U (n+1)) p i).symm
  let H := fun n i => d (n-1) (decide (Odd n)) i
  have C : RosserGridChecks ℚ g 64 K H := by
    constructor
    · exact fun n i => nonneg _ _ _
    · exact hc.2.2
    · intro n hn hd i hi hend
      have flip : Bool.not (decide (Odd (n+1))) = decide (Odd n) := by
        by_cases h : Odd n
        · have h' : ¬Odd (n+1) := fun k => (Nat.odd_add_one.mp k) h
          simp [h,h']
        · have h' : Odd (n+1) := Nat.odd_add_one.mpr h
          simp [h,h']
      have top : (n+3)*g ≤ W := (Nat.mul_le_mul_right g (by omega)).trans hw
      have dom : (if decide (Odd (n+1)) then g else 2*g) ≤ i := by
        split_ifs at hi ⊢ <;> simp_all <;> omega
      have ig : g ≤ i := by split at hi <;> omega
      have long : ¬(decide (Odd (n+1)) = true ∧ i < 3*g) := by
        rintro ⟨ho,hh⟩
        have ho' : Odd (n+1) := of_decide_eq_true ho
        rw [ite_eq_left ho'] at hi
        omega
      have unroll (p : Bool) (k : ℕ) : d n p k = frontStep g W K (d (n-1)) p k := by
        conv_lhs => rw [show n = (n-1)+1 by omega]
        exact next _ _ _
      change _ ≤ d n _ i
      rw [unroll]
      unfold frontStep
      simp only [if_pos (And.intro dom (hend.trans_le top)), if_neg long, flip]
      simpa only [gridDirectPrice, H] using direct_le g W n i K
        (d (n-1) (decide (Odd n))) hg hK (nonneg _ _) ig
        ((Nat.mul_le_mul_right g (by omega)).trans hw)
    · intro n hn hd ho i hi hend
      have odd : decide (Odd (n+1)) = true := decide_eq_true ho
      have top : 3*g < W := (Nat.mul_lt_mul_of_pos_right (by decide : 3 < 66) hg).trans_le hw
      change _ * d n (decide (Odd (n+1))) (3*g) ≤ d n (decide (Odd (n+1))) i
      have unroll (k : ℕ) : d n true k = frontStep g W K (d (n-1)) true k := by
        conv_lhs => rw [show n = (n-1)+1 by omega]
        exact next _ _ _
      rw [odd, unroll, unroll]
      simp [frontStep, hi, hend, hend.trans top, top, show g ≤ 3*g by omega]
  have telescope (m : ℕ) : (∑ k ∈ range m, d k true j) =
      B true j - U m true j := by
    induction m with
    | zero => simp [U, iterFront]
    | succ m ih => rw [sum_range_succ, ih]; dsimp only [d]; ring
  unfold layerSum
  rw [sum_range_succ']
  simp only [reduceCtorEq, if_false, Nat.zero_mod, Nat.zero_ne_one, add_zero]
  calc
    _ ≤ ∑ k ∈ range 64, (d k true j : ℝ) := by
      apply sum_le_sum
      intro k hk
      by_cases odd : Odd (k+1)
      · have odd' := Nat.odd_iff.mp odd
        have h := rosserGrid_sound hg (by exact_mod_cast hK : (1:ℝ) ≤ K) C.castReal (k+1)
          (by omega) (by have := mem_range.mp hk; omega) j (by simpa [odd] using hj) s hl hr
        simpa [H, odd, odd'] using h
      · simp [show (k+1)%2 ≠ 1 from fun h => odd (Nat.odd_iff.mpr h)]
        exact_mod_cast nonneg k true j
    _ ≤ _ := by
      exact_mod_cast (telescope 64).le.trans (sub_le_self _ (posU 64 true j))

theorem oddNorm : OddNorm64 := G11.lossLayer64_bound _ (by norm_num)

#print axioms front_sound
#print axioms oddNorm
end
end LegendreP2.Proofs.H28
