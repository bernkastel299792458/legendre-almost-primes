import LegendreP2.Proofs.H27a.PricePieces

/-! S8 §3, S7 §4. Clear the three fixed Bernstein-node denominators
once. The frozen affine Rosser table can then be checked using integers. -/
namespace LegendreP2.Proofs.H27a.Price

private def line2 (p : Piece) (x : ℤ) : ℤ := (2-x)*p.l+x*p.r
private def suffix4 (p : Piece) (x : ℤ) : ℤ :=
  4*p.tail + 4*m*p.r*(2-x) + ((p.l:ℤ)-p.r)*(2-x)*(m*(2-x)+2)
private def index2 (j : ℕ) (x : ℤ) : ℤ := m*(2*(j:ℤ)+x)

private theorem line2_eq (p : Piece) (x : ℤ) :
    (line2 p x:ℚ) = 2*line p ((x:ℚ)/2) := by
  unfold line2 line
  push_cast
  ring

private theorem suffix4_eq (p : Piece) (x : ℤ) :
    (suffix4 p x:ℚ) = 4*suffix p ((x:ℚ)/2) := by
  unfold suffix4 suffix
  push_cast
  ring

private theorem index2_eq (j : ℕ) (x : ℤ) :
    (index2 j x:ℚ) = 2*fineIndex j ((x:ℚ)/2) := by
  unfold index2 fineIndex
  push_cast
  ring

private def firstI (p : Piece) (j : ℕ) (x : ℤ) : ℤ :=
  100000*index2 j x*(line2 p x+2*scale)-12*100027*grid*scale
private def shortI (p cut : Piece) (j : ℕ) (x : ℤ) : ℤ :=
  100000*index2 j x*line2 p x-12*100027*grid*cut.l
private def directI (p prev : Piece) (j : ℕ) (x : ℤ) : ℤ :=
  2*index2 j x*(100000*line2 p x-27*line2 prev x)-100027*suffix4 prev x

private theorem firstI_eq (p : Piece) (j : ℕ) (x : ℤ) :
    (firstI p j x:ℚ) = 400000*firstGap p j ((x:ℚ)/2) := by
  unfold firstI firstGap
  push_cast
  rw [index2_eq,line2_eq]
  unfold K
  ring

private theorem shortI_eq (p cut : Piece) (j : ℕ) (x : ℤ) :
    (shortI p cut j x:ℚ) = 400000*shortGap p cut j ((x:ℚ)/2) := by
  unfold shortI shortGap
  push_cast
  rw [index2_eq,line2_eq]
  unfold K
  ring

private theorem directI_eq (p prev : Piece) (j : ℕ) (x : ℤ) :
    (directI p prev j x:ℚ) = 800000*directGap p prev j ((x:ℚ)/2) := by
  unfold directI directGap
  push_cast
  rw [index2_eq,line2_eq,line2_eq,suffix4_eq]
  unfold K
  ring

private def nodesOK (f : ℤ → ℤ) : Bool :=
  decide (0 ≤ f 0 ∧ 0 ≤ 4*f 1-f 0-f 2 ∧ 0 ≤ f 2)

private theorem nodes_sound {f : ℤ → ℤ} {q : ℚ → ℚ} {c : ℚ} (hc : 0 < c)
    (h : ∀ x, (f x:ℚ) = c*q ((x:ℚ)/2)) (ok : nodesOK f = true) : quadraticOK q = true := by
  obtain ⟨left,middle,right⟩ := of_decide_eq_true ok
  have a : (0:ℚ) ≤ (f 0:ℤ) := by exact_mod_cast left
  have b : (0:ℚ) ≤ 4*(f 1:ℤ)-(f 0:ℤ)-(f 2:ℤ) := by exact_mod_cast middle
  have d : (0:ℚ) ≤ (f 2:ℤ) := by exact_mod_cast right
  rw [h] at a d
  rw [h,h,h] at b
  norm_num only [Int.cast_zero,Int.cast_one,Int.cast_ofNat,zero_div,
    show (2:ℚ)/2=1 by norm_num] at a b d
  apply decide_eq_true
  refine ⟨nonneg_of_mul_nonneg_right a hc,nonneg_of_mul_nonneg_right ?_ hc,nonneg_of_mul_nonneg_right d hc⟩
  linarith only [b]

def integerCell (t : Table) (n j : ℕ) : Bool :=
  let p := t n j
  let next := t n (j+1)
  decide (p.tail = next.tail+(m+1)*next.l+(m-1)*next.r) &&
  (if n=1 ∧ coarse ≤ j then nodesOK (firstI p j) else true) &&
  (if 2 ≤ n ∧ (if Odd n then 3*coarse else 2*coarse) ≤ j then
    nodesOK (directI p (t (n-1) (j-coarse)) j) else true) &&
  (if 2 ≤ n ∧ Odd n ∧ coarse ≤ j ∧ j < 3*coarse then
    nodesOK (shortI p (t n (3*coarse)) j) else true)

theorem integerCell_sound (t : Table) (n j : ℕ) (ok : integerCell t n j = true) : CellOK t n j := by
  simp only [integerCell,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tail,ha⟩,hb⟩,hc⟩ := ok
  refine ⟨?_,?_,?_,?_⟩
  · rw [tail]
    unfold suffix
    push_cast
    norm_num [m]
    ring
  · intro hn hj
    exact nodes_sound (by norm_num) (firstI_eq _ _) (by simpa only [if_pos (And.intro hn hj)] using ha)
  · intro hn hj
    exact nodes_sound (by norm_num) (directI_eq _ _ _) (by simpa only [if_pos (And.intro hn hj)] using hb)
  · intro hn ho hj he
    exact nodes_sound (by norm_num) (shortI_eq _ _ _)
      (by simpa only [if_pos (And.intro hn (And.intro ho (And.intro hj he)))] using hc)

def integerScan (t : Table) (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => integerCell t n k && integerScan t n k

theorem integerScan_sound (t : Table) (n k : ℕ) (h : integerScan t n k = true)
    (j : ℕ) (hj : j < k) : CellOK t n j := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : j=k
    · exact he ▸ integerCell_sound t n k h₁
    · exact ih h₂ (by omega)

end LegendreP2.Proofs.H27a.Price
