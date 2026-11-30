import LegendreP2.Proofs.H27b.FiniteScaling
import LegendreP2.Proofs.G27.ShellBand

/-! S5 ASSEMBLY §§2,4. Generalize G27's finite Fourier envelope from
[339,340] to arbitrary positive logarithmic slab endpoints. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.FiniteSlab
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

private theorem smallSlab (n : ℕ) (hn : 0 < n) {left right : ℝ} (hc : left ≤ logX n ∧ logX n ≤ right)
    (t rate : ℝ) (hrate : 0 ≤ rate) (N : ℝ)
    (hN : N ≤ rate*Real.exp (t*logX n)) :
    128*N ≤ n*(128*rate*endExp left right (t-1/2)) := by
  have h := spaceBound hn hc 1 0 t 0 1 0 (by norm_num)
  simp only [Real.rpow_zero, Real.rpow_one, zero_mul, add_zero, zero_add,
    one_mul, Real.exp_zero, mul_one] at h
  nlinarith only [hN,mul_le_mul_of_nonneg_left h hrate]

private theorem shellGeo_nn (cap d : ℝ) (hc : 0 ≤ cap) (hd : 0 < d) :
    0 ≤ shellGeometric cap d := div_nonneg (Real.rpow_nonneg hc _)
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))

theorem shellBudget (n m boxes : ℕ) (hn : 0 < n) {left right : ℝ} (hc : left ≤ logX n ∧ logX n ≤ right)
    {tau : ℝ} (hl : 0 < left) (hτ : 0 < tau) (hm : 0 < m) (t σ amp b tailRate fee : ℝ) (ht : 0 ≤ t) (hamp : 0 ≤ amp) (hb : 0 ≤ b)
    (E : Finset ℕ) (hE : E ⊆ range boxes) (N : ℕ → ℕ)
    (hV : ∀ j ∈ E, 2 ≤ denTop (Real.exp (t*logX n)) j)
    (hCount : ∀ j ∈ E, (N j:ℝ)/denTop (Real.exp (t*logX n)) j ≤ b)
    (hTail : (∑ j ∈ E, (N j:ℝ)) ≤ tailRate*Real.exp (t*logX n))
    (hp : charge left right tau t σ amp b tailRate boxes (2*m) ≤ fee) :
    amp*(∑ j ∈ E, treeShellPrice ((10331/100000)*Real.exp (σ*logX n))
      (denTop (Real.exp (t*logX n)) j) (N j) n (2*m)) ≤ (2*n/(tau*logX n))*fee := by
  have hRight : 0 ≤ right := hl.le.trans (hc.1.trans hc.2)
  let K := 2*m
  let cap : ℝ := (10331/100000)*Real.exp (σ*logX n)
  let V := denTop (Real.exp (t*logX n))
  let a : ℝ := 33/128
  let H := 1+right*t
  let P := slabPoisson right K
  let W := slabFlatCap m
  let X := (n:ℝ)^2/2
  let X1 := (n:ℝ)^2/2+n
  let A := a*b/(K+1:ℝ)
  let B := 2*Real.sqrt (a*a*b)*W
  let C := 2*b*Real.sqrt (a*P)*W
  let F := 2*Real.sqrt (a*b*H/Real.pi)*W
  let G := 8*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*(phaseCap left)^(1/4:ℝ)*(K:ℝ)^(1/4:ℝ)*W
  have hW : 0 ≤ W := by
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
    unfold W slabFlatCap
    positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have ha : 0 ≤ a := by norm_num [a]
  have hx : 0 ≤ phaseCap left := by unfold phaseCap; positivity
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have htRate : 0 ≤ tailRate := nonneg_of_mul_nonneg_left
    ((sum_nonneg (fun j _ => Nat.cast_nonneg (N j))).trans hTail) (Real.exp_pos _)
  let M := slabSpace n σ t
  let Z := fun d p s : ℝ => geo left right t σ d p s boxes
  let amount := 128*tailRate*endExp left right (t-1/2) + A*Z 1 1 0 + B*Z 1 (1/2) 0 +
    C*Z (1/2) 1 0 + F*Z (3/2) (3/2) (-1/2) + G*Z (1/4) (3/4) (1/4)
  have major (j : ℕ) (hj : j ∈ E) :
      treeShellPrice cap (V j) (N j) n K ≤ 128*(N j:ℝ) +
        (A*M 1 1 0 j + B*M 1 (1/2) 0 j + C*M (1/2) 1 0 j +
         F*M (3/2) (3/2) (-1/2) j + G*M (1/4) (3/4) (1/4) j) := by
    have vpos : 0 ≤ V j := by linarith [hV j hj]
    have vtop : V j ≤ Real.exp (t*logX n) := by
      dsimp [V, denTop]
      apply div_le_self (Real.exp_pos _).le
      exact one_le_pow₀ (by norm_num)
    have hlog : 1+Real.log (V j) ≤ H := by
      have lv := Real.log_le_log (by linarith [hV j hj] : 0 < V j) vtop
      rw [Real.log_exp] at lv
      dsimp [H]
      linarith only [lv,mul_le_mul_of_nonneg_left (hc).2 ht]
    apply (treeShell_six_raw cap (V j) b H right (N j) n m hcap (hV j hj) hn hm (hCount j hj)
      hlog (hc).2).trans
    apply add_le_add le_rfl
    let factor := 2*W*(4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*(V j)^(3/4:ℝ))*
      shellGeometric cap (1/4)
    have hf : 0 ≤ factor := by
      have hs := shellGeo_nn cap (1/4) hcap (by norm_num)
      dsimp only [factor]
      positivity
    have upper := mul_le_mul_of_nonneg_left (highPhase n K hn hc) hf
    have lower := slabZeroPhase n hn (mul_nonneg (mul_nonneg ha hb) hH)
    change Real.sqrt (a*b*H/(2*Real.pi))/Real.sqrt X = _ at lower
    change (oddSlabTerms (V j) a b H P X X1 K W).bound cap ≤ _
    simp only [oddSlabTerms, ShellTerms.bound, M, slabSpace,
      zero_mul, Real.exp_zero, mul_one, Real.rpow_one]
    change _ ≤ A*(shellGeometric cap 1*(V j)) +
      B*(shellGeometric cap 1*(V j)^(1/2:ℝ)) + C*(shellGeometric cap (1/2)*(V j)) +
      F*(shellGeometric cap (3/2)*(V j)^(3/2:ℝ)*Real.exp ((-1/2)*logX n)) +
      G*(shellGeometric cap (1/4)*(V j)^(3/4:ℝ)*Real.exp ((1/4)*logX n))
    rw [show Real.sqrt (a*b*H/(2*Real.pi))*(V j)^(3/2:ℝ)/Real.sqrt X =
      (Real.sqrt (a*b*H/(2*Real.pi))/Real.sqrt X)*(V j)^(3/2:ℝ) by ring, lower,
      Real.sqrt_eq_rpow (V j)]
    change factor*((K:ℝ)*X1)^(1/4:ℝ) ≤ factor*_ at upper
    dsimp only [factor] at upper
    dsimp only [A,B,C,F,G]
    linear_combination upper
  have bound : (∑ j ∈ E, treeShellPrice cap (V j) (N j) n K) ≤ n*amount := by
    apply (sum_le_sum major).trans
    simp only [sum_add_distrib, ← mul_sum]
    have grow (d p s : ℝ) (hd : 0 < d) :
        ∑ j ∈ E, M d p s j ≤ n * Z d p s := spaceSum n hn hc σ t d p s hd E boxes hE
    dsimp only [amount]
    have hsmall := smallSlab n hn hc t tailRate htRate _ hTail
    have hdc := mul_le_mul_of_nonneg_left (grow 1 1 0 (by norm_num)) hA
    have hdiag := mul_le_mul_of_nonneg_left (grow 1 (1/2) 0 (by norm_num)) hB
    have hpoisson := mul_le_mul_of_nonneg_left (grow (1/2) 1 0 (by norm_num)) hC
    have hzero := mul_le_mul_of_nonneg_left (grow (3/2) (3/2) (-1/2) (by norm_num)) hF
    have hstat := mul_le_mul_of_nonneg_left (grow (1/4) (3/4) (1/4) (by norm_num)) hG
    linear_combination hsmall + hdc + hdiag + hpoisson + hzero + hstat
  have half : K/2 = m := by dsimp [K]; omega
  have price : tau*(right/2)*(amp*amount) ≤ fee := by
    change charge left right tau t σ amp b tailRate boxes K ≤ fee at hp
    simp only [charge,half] at hp
    dsimp only [amount,A,B,C,F,G,Z,W,P,H,X1,X,a,slabPoisson,phaseCap]
    simp only [neg_div] at hp ⊢
    linear_combination hp
  have hsum : 0 ≤ ∑ j ∈ E, treeShellPrice cap (V j) (N j) n K := by
    apply sum_nonneg
    intro j _
    unfold treeShellPrice
    exact add_nonneg (by positivity) (sum_nonneg (fun _ _ => le_max_left _ _))
  have weighted : amp * (∑ j ∈ E, treeShellPrice cap (V j) (N j) n K) ≤
      n*(amp*amount) := calc
    _ ≤ amp * ((n:ℝ)*amount) := mul_le_mul_of_nonneg_left bound hamp
    _ = _ := by ring
  exact normalized hc hl hτ weighted
    (mul_nonneg hamp (nonneg_of_mul_nonneg_right (hsum.trans bound) (Nat.cast_pos.mpr hn))) price

end LegendreP2.Proofs.H27b.FiniteSlab
