import LegendreP2.Proofs.G27.SlabGeometry

/-! S5 ASSEMBLY §§2,4. Generalize G27's finite Fourier envelope from
[339,340] to arbitrary positive logarithmic slab endpoints. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.FiniteSlab
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

def endExp (left right e : ℝ) : ℝ := Real.exp (max (left*e) (right*e))

theorem endExp_le {left right L : ℝ} (hL : left ≤ L ∧ L ≤ right) (e : ℝ) :
    Real.exp (e*L) ≤ endExp left right e := by
  apply Real.exp_le_exp.mpr
  by_cases he : 0 < e
  · apply le_trans _ (le_max_right _ _)
    simpa only [mul_comm e] using mul_le_mul_of_nonneg_left hL.2 he.le
  · apply le_trans _ (le_max_left _ _)
    simpa only [mul_comm e] using mul_le_mul_of_nonpos_left hL.1 (le_of_not_gt he)

theorem spaceBound {n : ℕ} (hn : 0 < n) {left right : ℝ} (hc : left ≤ logX n ∧ logX n ≤ right)
    (tag σ t d p s : ℝ) (htag : 0 ≤ tag) :
    (tag*Real.exp (σ*logX n))^d * (Real.exp (t*logX n))^p * Real.exp (s*logX n) ≤
      (n:ℝ) * (tag^d * endExp left right (d*σ+p*t+s-1/2)) := by
  rw [Real.mul_rpow htag (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
  have he : Real.exp (σ*logX n*d) * Real.exp (t*logX n*p) * Real.exp (s*logX n) =
      Real.exp (logX n/2) * Real.exp ((d*σ+p*t+s-1/2)*logX n) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = tag^d * (Real.exp (logX n/2) * Real.exp ((d*σ+p*t+s-1/2)*logX n)) := by rw [← he]; ring
    _ ≤ tag^d * ((n:ℝ) * endExp left right (d*σ+p*t+s-1/2)) := by
      rw [slabHalf hn]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (endExp_le hc _) (Nat.cast_nonneg _)) (Real.rpow_nonneg htag _)
    _ = _ := by ring

def phaseCap (left : ℝ) : ℝ := (1+2*Real.exp (-(left/2)))/2

theorem upperPhase {n : ℕ} (hn : 0 < n) {left right : ℝ} (hc : left ≤ logX n ∧ logX n ≤ right) :
    (n:ℝ)^2/2+n ≤ Real.exp (logX n)*phaseCap left := by
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  have hl := (hc).1
  have hi : 1/(n:ℝ) ≤ Real.exp (-(left/2)) := by
    rw [← slabHalf hn, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (logX n) = (n:ℝ)^2 := Real.exp_log (sq_pos_of_pos hn')
  have h1 := (div_le_iff₀ hn').mp hi
  unfold phaseCap
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left h1 hn'.le]

theorem normalized {n : ℕ} {left right tau amt a fee : ℝ}
    (hc : left ≤ logX n ∧ logX n ≤ right) (hl : 0 < left) (ht : 0 < tau)
    (h : amt ≤ n*a) (ha : 0 ≤ a) (hp : tau*(right/2)*a ≤ fee) :
    amt ≤ (2*n/(tau*logX n))*fee := by
  have hL := hl.trans_le hc.1
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ht hL)]
  have hcap : tau*logX n*a ≤ 2*fee := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc.2 ht.le) ha]
  nlinarith only [mul_le_mul_of_nonneg_right h (mul_pos ht hL).le,
    mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α:=ℝ) n)]

def geo (left right : ℝ) (t1 sigma d p phase : ℝ) (boxes : ℕ) : ℝ :=
  (∑ j ∈ range boxes, ((2:ℝ)^(-p))^j) *
    (10331/100000:ℝ)^d * endExp left right (d*sigma+p*t1+phase-1/2) / (1-(2:ℝ)^(-d))

def charge (left right tau : ℝ) (t1 sigma amplitude b tailRate : ℝ) (boxes K : ℕ) : ℝ :=
  let a : ℝ := 33/128
  let w := slabFlatCap (K/2)
  let P := 4+3/Real.pi*(right + Real.log (34*K))
  let L := 1+right*t1
  let xmax := (1+2*Real.exp (-left/2))/2
  tau*amplitude*(right/2) * (
    128*tailRate*endExp left right (t1-1/2) +
    a*b/(K+1)*geo left right t1 sigma 1 1 0 boxes +
    2*Real.sqrt (a*a*b)*w*geo left right t1 sigma 1 (1/2) 0 boxes +
    2*b*Real.sqrt (a*P)*w*geo left right t1 sigma (1/2) 1 0 boxes +
    2*Real.sqrt (a*b*L/Real.pi)*w*geo left right t1 sigma (3/2) (3/2) (-1/2) boxes +
    8*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*xmax^(1/4:ℝ)*
      (K:ℝ)^(1/4:ℝ)*w*geo left right t1 sigma (1/4) (3/4) (1/4) boxes)

theorem spaceSum (n : ℕ) (hn : 0 < n) {left right : ℝ} (hc : left ≤ logX n ∧ logX n ≤ right)
    (σ t d p s : ℝ) (hd : 0 < d) (E : Finset ℕ) (boxes : ℕ) (hE : E ⊆ range boxes) :
    (∑ j ∈ E, slabSpace n σ t d p s j) ≤ (n:ℝ)*geo left right t σ d p s boxes := by
  let z := (2:ℝ)^(-p)
  let D := 1-(2:ℝ)^(-d)
  have hD : 0 < D := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hz : 0 ≤ z := Real.rpow_nonneg (by norm_num) _
  have single (j : ℕ) :
      slabSpace n σ t d p s j ≤ z^j * ((n:ℝ)*((10331/100000:ℝ)^d*endExp left right (d*σ+p*t+s-1/2)))/D := by
    have power : (denTop (Real.exp (t*logX n)) j)^p = (Real.exp (t*logX n))^p*z^j := by
      unfold denTop z
      rw [Real.div_rpow (Real.exp_pos _).le (by positivity),
        ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) p j,
        Real.rpow_neg (by norm_num), inv_pow, div_eq_mul_inv]
    rw [slabSpace,power,shellGeometric]
    apply (le_of_eq ?_).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (spaceBound hn hc (10331/100000) σ t d p s (by norm_num))
        (pow_nonneg hz j)) hD.le)
    dsimp only [D]
    ring
  let A := (n:ℝ)*((10331/100000:ℝ)^d*endExp left right (d*σ+p*t+s-1/2))
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le)
  calc
    _ ≤ ∑ j ∈ E, z^j*A/D := sum_le_sum fun j _ => single j
    _ ≤ ∑ j ∈ range boxes, z^j*A/D := sum_le_sum_of_subset_of_nonneg hE
      (fun j _ _ => div_nonneg (mul_nonneg (pow_nonneg hz j) hA) hD.le)
    _ = _ := by rw [← sum_div, ← sum_mul]; unfold geo; dsimp only [A,D,z]; ring

theorem highPhase (n K : ℕ) (hn : 0 < n) {left right : ℝ} (hc : left ≤ logX n ∧ logX n ≤ right) :
    ((K:ℝ)*((n:ℝ)^2/2+n))^(1/4:ℝ) ≤
      (K:ℝ)^(1/4:ℝ)*(phaseCap left)^(1/4:ℝ)*Real.exp ((1/4)*logX n) := by
  have hx : 0 ≤ phaseCap left := by unfold phaseCap; positivity
  have h := mul_le_mul_of_nonneg_left (upperPhase hn hc) (Nat.cast_nonneg (α:=ℝ) K)
  apply (Real.rpow_le_rpow (by positivity) h (by norm_num : 0 ≤ (1/4:ℝ))).trans_eq
  rw [Real.mul_rpow (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le hx),
    Real.mul_rpow (Real.exp_pos _).le hx, ← Real.exp_mul, mul_comm (logX n)]
  ring

end LegendreP2.Proofs.H27b.FiniteSlab
