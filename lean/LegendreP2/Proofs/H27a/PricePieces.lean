import LegendreP2.Proofs.G11.GridCertificate

/-! S8 §3 and S7 §4. Compress a fine left-rectangle Rosser table with
affine heights on blocks of 256 columns. Its tail sums are quadratic. -/
namespace LegendreP2.Proofs.H27a.Price
open Finset

abbrev m : ℕ := 256
abbrev coarse : ℕ := 128
abbrev grid : ℕ := coarse*m
abbrev scale : ℕ := 10^16
abbrev K : ℚ := 100027/100000

structure Piece where
  l : ℕ
  r : ℕ
  tail : ℕ
  deriving Inhabited

def line (p : Piece) (u : ℚ) : ℚ := (1-u)*p.l+u*p.r

/-- Twice the sum of the unscaled heights from position u to the end
of the row, including the remaining fine rectangles in this block. -/
def suffix (p : Piece) (u : ℚ) : ℚ :=
  p.tail + 2*m*p.r*(1-u) + ((p.l:ℚ)-p.r)*(1-u)*(m*(1-u)+1)

theorem suffix_step (p : Piece) (u : ℚ) :
    suffix p u = 2*line p u + suffix p (u+1/m) := by
  unfold suffix line
  norm_num
  ring

abbrev Table := ℕ → ℕ → Piece
def subcol (j : ℕ) : ℚ := (j%m:ℕ)/ (m:ℚ)
def height (t : Table) (n j : ℕ) : ℚ := line (t n (j/m)) (subcol j)
def cumulative (t : Table) (n j : ℕ) : ℚ := suffix (t n (j/m)) (subcol j)

theorem subcol_bounds (j : ℕ) : 0 ≤ subcol j ∧ subcol j ≤ 1 := by
  unfold subcol
  refine ⟨by positivity, (div_le_one (by norm_num)).mpr ?_⟩
  exact_mod_cast (Nat.mod_lt j (by decide : 0 < m)).le

theorem height_nn (t : Table) (n j : ℕ) : 0 ≤ height t n j :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (subcol_bounds j).2) (Nat.cast_nonneg _))
    (mul_nonneg (subcol_bounds j).1 (Nat.cast_nonneg _))

theorem cumulative_nn (t : Table) (n j : ℕ) : 0 ≤ cumulative t n j := by
  let p := t n (j/m)
  let u := subcol j
  have hu : 0 ≤ u ∧ u ≤ 1 := subcol_bounds j
  have hm : 0 ≤ (m:ℚ)*(1+u)-1 := by dsimp [m]; linarith
  have h1 : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  change 0 ≤ suffix p u
  calc
    0 ≤ (p.tail:ℚ)+(p.l:ℚ)*(1-u)*(m*(1-u)+1)+(p.r:ℚ)*(1-u)*(m*(1+u)-1) := by positivity
    _ = _ := by unfold suffix; ring

/-- Three Bernstein coefficients of a polynomial of degree at most two. -/
def quadraticOK (f : ℚ → ℚ) : Bool :=
  decide (0 ≤ f 0 ∧ 0 ≤ 4*f (1/2)-f 0-f 1 ∧ 0 ≤ f 1)

theorem quadraticOK_sound {f : ℚ → ℚ} (h : quadraticOK f = true)
    (heq : ∀ u, f u = (1-u)^2*f 0 + u*(1-u)*(4*f (1/2)-f 0-f 1) + u^2*f 1)
    {u : ℚ} (hl : 0 ≤ u) (hr : u ≤ 1) : 0 ≤ f u := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true h
  rw [heq]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) ha)
    (mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hr)) hb)) (mul_nonneg (sq_nonneg _) hc)

def fineIndex (j : ℕ) (u : ℚ) : ℚ := (m:ℚ)*(j+u)
def firstGap (p : Piece) (j : ℕ) (u : ℚ) : ℚ :=
  fineIndex j u*(line p u+scale)-3*K*grid*scale
def shortGap (p cut : Piece) (j : ℕ) (u : ℚ) : ℚ :=
  fineIndex j u*line p u-3*K*grid*cut.l
def directGap (p prev : Piece) (j : ℕ) (u : ℚ) : ℚ :=
  fineIndex j u*(line p u-(K-1)*line prev u)-K*suffix prev u/2

theorem firstGap_sound {p j} (ck : quadraticOK (firstGap p j) = true) {u : ℚ}
    (hu : 0 ≤ u ∧ u ≤ 1) : 0 ≤ firstGap p j u := by
  apply quadraticOK_sound ck _ hu.1 hu.2
  intro x; unfold firstGap fineIndex line; ring

theorem shortGap_sound {p cut j} (ck : quadraticOK (shortGap p cut j) = true) {u : ℚ}
    (hu : 0 ≤ u ∧ u ≤ 1) : 0 ≤ shortGap p cut j u := by
  apply quadraticOK_sound ck _ hu.1 hu.2
  intro x; unfold shortGap fineIndex line; ring

theorem directGap_sound {p prev j} (ck : quadraticOK (directGap p prev j) = true) {u : ℚ}
    (hu : 0 ≤ u ∧ u ≤ 1) : 0 ≤ directGap p prev j u := by
  apply quadraticOK_sound ck _ hu.1 hu.2
  intro x; unfold directGap fineIndex line suffix; ring

def CellOK (t : Table) (n j : ℕ) : Prop :=
  let p := t n j
  (p.tail:ℚ) = suffix (t n (j+1)) 0 ∧
  (n = 1 → coarse ≤ j → quadraticOK (firstGap p j) = true) ∧
  (2 ≤ n → (if Odd n then 3*coarse else 2*coarse) ≤ j →
    quadraticOK (directGap p (t (n-1) (j-coarse)) j) = true) ∧
  (2 ≤ n → Odd n → coarse ≤ j → j < 3*coarse →
    quadraticOK (shortGap p (t n (3*coarse)) j) = true)

instance (t : Table) (n j : ℕ) : Decidable (CellOK t n j) := by
  unfold CellOK; dsimp only; infer_instance

def Valid (t : Table) (depth : ℕ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ depth → ∀ j, j < (n+2)*coarse → CellOK t n j

theorem fineIndex_sub (j : ℕ) : fineIndex (j/m) (subcol j) = (j:ℚ) := by
  have h := Nat.div_add_mod j m
  have hc : (m:ℚ)*(j/m:ℕ)+(j%m:ℕ) = (j:ℚ) := by exact_mod_cast h
  unfold fineIndex subcol
  norm_num at hc ⊢
  linarith

theorem cumulative_step {t : Table} {n j : ℕ} (ck : CellOK t n (j/m)) :
    cumulative t n j = 2*height t n j + cumulative t n (j+1) := by
  have link := ck.1
  have hj := Nat.mod_lt j (by decide : 0 < m)
  unfold cumulative height
  rw [suffix_step]
  congr 1
  by_cases h : j%m+1 < m
  · have h₁ : (j+1)/m=j/m := by dsimp [m] at *; omega
    have h₂ : (j+1)%m=j%m+1 := by dsimp [m] at *; omega
    rw [h₁]
    congr 1
    unfold subcol
    rw [h₂]
    push_cast
    ring
  · have h₁ : (j+1)/m=j/m+1 := by dsimp [m] at *; omega
    have h₂ : (j+1)%m=0 := by dsimp [m] at *; omega
    have h₃ : j%m=255 := by dsimp [m] at *; omega
    unfold subcol
    rw [h₁,h₂,h₃]
    norm_num [suffix] at link ⊢
    linarith

theorem sum_le_cumulative {t : Table} {n depth : ℕ} (v : Valid t depth)
    (hn : 1 ≤ n) (hd : n ≤ depth) (j k : ℕ) (he : j+k ≤ (n+2)*grid) :
    2*(∑ i ∈ range k, height t n (j+i)) ≤ cumulative t n j := by
  have eq : 2*(∑ i ∈ range k, height t n (j+i)) + cumulative t n (j+k) = cumulative t n j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have c := cumulative_step (j:=j+k) (v n hn hd _ (by
        dsimp [grid,coarse,m] at *; omega))
      rw [sum_range_succ,mul_add,add_assoc,Nat.add_succ,← c]
      exact ih (by omega)
  linarith only [eq,cumulative_nn t n (j+k)]

end LegendreP2.Proofs.H27a.Price
