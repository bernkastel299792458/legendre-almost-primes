import LegendreP2.Proofs.H27b.TailShapes
import LegendreP2.Proofs.H27b.TailGeometry
import LegendreP2.Proofs.H27b.TailRaw

/-! S5 ASSEMBLY §4. Price an arbitrary subset of a positive coarse prime
block on the unbounded row, with its full signed-tree Fourier majorant. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27 LegendreP2.Skeleton Finset

theorem shells_sum (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 0 < n)
    (t₀ t₁ σ κ : ℝ) (hL : 950 ≤ logX n) (h₀ : 24 ≤ 950*t₀)
    (h₀₁ : t₀ ≤ t₁) (h₁ : t₁ ≤ 1/2) (hκ : 65 ≤ 950*κ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Real.exp (t₀*logX n) ≤ p ∧ (p:ℝ) ≤ Real.exp (t₁*logX n)) :
    let L := logX n
    let K := 2*(⌊Real.exp (κ*L)/2⌋₊+1)
    let b := 950*t₀-7/10
    let ρ := 1/(2*b)+(42/100)/b^3
    bandShellPrice P ((10331/100000)*Real.exp (σ*L)) (Real.exp (t₁*L)) n K ≤
      n*normalizedShells t₀ t₁ σ κ ρ L := by
  dsimp only
  let L := logX n
  let V := Real.exp (t₁*L)
  let cap := (10331/100000)*Real.exp (σ*L)
  let E := P.image (denShell V)
  let top j := denTop V j
  let N j := (denSlice P V j).card
  let K := 2*(⌊Real.exp (κ*L)/2⌋₊+1)
  let b := 950*t₀-7/10
  let ρ := 1/(2*b)+(42/100)/b^3
  have hL₀ : 0 ≤ L := le_trans (by norm_num) hL
  have hρ : 0 ≤ ρ := by
    have hb : 0 < b := by dsimp [b]; linarith
    dsimp only [ρ]; positivity
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  obtain ⟨facts,small⟩ := prime_shells pe hL h₀ h₀₁ P hP
  change (∑ j ∈ E, (N j:ℝ)) ≤ 2*ρ*V at small
  let A := weights ρ L κ
  let M j := fun d p s => productTerm cap (top j) d p s L
  have single (j : ℕ) (hj : j ∈ E) :
      treeShellPrice cap (top j) (N j) n K ≤ 128*(N j:ℝ) + ShellTotal A (M j) κ := by
    obtain ⟨h2,_,hcount⟩ := facts j hj
    have pos : 0 < top j := lt_of_lt_of_le (by norm_num) h2
    have up : top j ≤ V := div_le_self (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
    have hh := Real.log_le_log pos up
    change Real.log (top j) ≤ Real.log (Real.exp _) at hh
    rw [Real.log_exp] at hh
    apply raw_cost hn hcap h2 ((div_le_iff₀ pos).mpr hcount) _ hL hκ rfl
    change 1+Real.log (top j) ≤ L
    nlinarith only [hh,hL,mul_le_mul_of_nonneg_right h₁ hL₀]
  have all := sum_le_sum single
  let Z := fun d p s => space (10331/100000) t₀ t₁ σ d p s L
  have grow (d p s : ℝ) (hd : 0 < d) (hp : 0 < p) :
      (∑ j ∈ E, M j d p s) ≤ n * Z d p s :=
    spatial_sum n hn _ _ _ _ _ _ _ (by norm_num) h₀₁ hd hp E (fun j hj => (facts j hj).2.1) hL₀
  have hκ₀ : 0 ≤ κ := by linarith
  have hflat : 0 ≤ flat κ L := by unfold flat; positivity
  have hpos : 0 ≤ A.dc ∧ 0 ≤ A.diagonal ∧ 0 ≤ A.poisson ∧ 0 ≤ A.zero ∧ 0 ≤ A.stationary := by
    dsimp only [A,weights]; exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩
  obtain ⟨hA,hB,hC,hF,hG⟩ := hpos
  have paidSmall : 128*(∑ j ∈ E, (N j:ℝ)) ≤ n*(256*ρ*Real.exp ((t₁-1/2)*L)) := by
    have half : V = (n:ℝ)*Real.exp ((t₁-1/2)*L) := by
      rw [← slabHalf hn, ← Real.exp_add]; unfold V; congr 1; dsimp [L]; ring
    rw [half] at small; linarith only [small]
  change (∑ j ∈ E, treeShellPrice cap (top j) (N j) n K) ≤ _
  apply all.trans
  simp only [ShellTotal,sum_add_distrib,← mul_sum]
  change _ ≤ n*(256*ρ*Real.exp ((t₁-1/2)*L)+ShellTotal A Z κ)
  unfold ShellTotal
  have dc := mul_le_mul_of_nonneg_left (grow 1 1 (-κ) (by norm_num) (by norm_num)) hA
  have diag := mul_le_mul_of_nonneg_left (grow 1 (1/2) 0 (by norm_num) (by norm_num)) hB
  have pois := mul_le_mul_of_nonneg_left (grow (1/2) 1 0 (by norm_num) (by norm_num)) hC
  have zero := mul_le_mul_of_nonneg_left (grow (3/2) (3/2) (-1/2) (by norm_num) (by norm_num)) hF
  have stat := mul_le_mul_of_nonneg_left (grow (1/4) (3/4) ((1+κ)/4) (by norm_num) (by norm_num)) hG
  linear_combination paidSmall + dc + diag + pois + zero + stat

end LegendreP2.Proofs.H27b.Tail
