import LegendreP2.Proofs.H27b.TailShapes
import LegendreP2.Proofs.H27b.TailFrequency
import LegendreP2.Proofs.G27.SlabGeometry

/-! S5 ASSEMBLY §4, six contributions of one occupied dyadic prime box.
Use the actual even frequency cutoff at the current window. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem raw_cost {cap V ρ κ : ℝ} {n m N : ℕ} (hn : 0 < n) (hc : 0 ≤ cap)
    (hV : 2 ≤ V) (hcnt : (N:ℝ)/V ≤ ρ) (hlog : 1+Real.log V ≤ logX n)
    (hL : 950 ≤ logX n) (hκ : 65 ≤ 950*κ)
    (hm : m = ⌊Real.exp (κ*logX n)/2⌋₊+1) :
    treeShellPrice cap V N n (2*m) ≤ 128*N +
      ShellTotal (weights ρ (logX n) κ) (fun d p s => productTerm cap V d p s (logX n)) κ := by
  let a : ℝ := 33/128
  let L := logX n
  let K : ℕ := 2*m
  let W := slabFlatCap m
  let P := slabPoisson L K
  let B := flat κ L
  let X := (n:ℝ)^2/2
  let X₁ := X+n
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (by linarith)).trans hcnt
  have ha : 0 ≤ a := by norm_num [a]
  have hv₀ : 0 ≤ V := by linarith
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hm₀ : 0 < m := by rw [hm]; omega
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hπ := Real.pi_gt_three
  have hfreq := frequency_bounds hL hκ
  rw [← hm] at hfreq
  obtain ⟨w,po,dc,hi⟩ := hfreq
  change W ≤ B at w
  change P ≤ 9+(1+κ)*L at po
  change Real.exp (κ*L) ≤ (K:ℝ)+1 at dc
  change (K:ℝ) ≤ 2*Real.exp (κ*L) at hi
  have hw : 0 ≤ W := by
    have h := Real.log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm₀)
    dsimp [W,slabFlatCap]; positivity
  have hB := hw.trans w
  have hgeom (d : ℝ) (hd : 0 < d) : 0 ≤ shellGeometric cap d :=
    div_nonneg (Real.rpow_nonneg hc _)
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
  have h₁ := hgeom 1 (by norm_num)
  have h₂ := hgeom (1/2) (by norm_num)
  have h₃ := hgeom (3/2) (by norm_num)
  have h₄ := hgeom (1/4) (by norm_num)
  have freq := treeShell_six_raw cap V ρ L L N n m hc hV hn hm₀ hcnt hlog le_rfl
  apply freq.trans
  apply add_le_add le_rfl
  have hdc : ((K:ℝ)+1)⁻¹ ≤ Real.exp (-κ*L) := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) dc
  have hpo : Real.sqrt (a*P) ≤ Real.sqrt a * Real.sqrt (9+(1+κ)*L) := by
    rw [← Real.sqrt_mul ha]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left po ha)
  have hz : Real.sqrt (a*ρ*L/(2*Real.pi))/Real.sqrt X ≤
      Real.sqrt (a*ρ)*Real.sqrt L*Real.exp ((-1/2)*L) := by
    rw [slabZeroPhase n hn (by positivity), ← Real.sqrt_mul (by positivity : 0 ≤ a*ρ)]
    gcongr
    exact div_le_self (by positivity) (by linarith)
  have hn₂ : 2 ≤ n := by
    by_contra! h
    have h1 : n=1 := by omega
    norm_num [h1,logX] at hL
  have hX : X₁ ≤ Real.exp L := by
    have he : Real.exp L = (n:ℝ)^2 := Real.exp_log (sq_pos_of_pos (Nat.cast_pos.mpr hn))
    rw [he]; dsimp only [X₁,X]
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn₂
    nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg (α:=ℝ) n)]
  have hphase : ((K:ℝ)*X₁)^(1/4:ℝ) ≤ 2*Real.exp (((1+κ)/4)*L) := by
    have hX0 : 0 ≤ X₁ := by dsimp [X₁,X]; positivity
    have h := mul_le_mul hi hX hX0 (by positivity : 0 ≤ 2*Real.exp (κ*L))
    rw [mul_assoc, ← Real.exp_add] at h
    apply (Real.rpow_le_rpow (by positivity) h (by norm_num : 0 ≤ (1/4:ℝ))).trans
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    rw [show (κ*L+L)*(1/4) = ((1+κ)/4)*L by ring]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ))
      (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hπp : (2/Real.pi)^(1/4:ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one Real.pi_pos).mpr (by linarith)) (by norm_num)
  change (oddSlabTerms V a ρ L P X X₁ K W).bound cap ≤ _
  simp only [oddSlabTerms,ShellTerms.bound,ShellTotal,weights,productTerm, Real.rpow_one,
    zero_mul,Real.exp_zero,mul_one]
  change _ ≤ (a*ρ)*(shellGeometric cap 1*V*Real.exp (-κ*L)) +
      (2*Real.sqrt (a*a*ρ)*B)*(shellGeometric cap 1*V^(1/2:ℝ)) +
      (2*ρ*Real.sqrt a*B*Real.sqrt (9+(1+κ)*L))*(shellGeometric cap (1/2)*V) +
      (2*Real.sqrt (a*ρ)*B*Real.sqrt L)*(shellGeometric cap (3/2)*V^(3/2:ℝ)*Real.exp ((-1/2)*L)) +
      (16*Real.sqrt a*ρ*B)*(shellGeometric cap (1/4)*V^(3/4:ℝ)*Real.exp (((1+κ)/4)*L))
  have dc₁ := mul_le_mul_of_nonneg_left hdc (show 0 ≤ a*ρ*V*shellGeometric cap 1 by positivity)
  have diag := mul_le_mul_of_nonneg_right w
    (show 0 ≤ 2*Real.sqrt (a*a*ρ)*V^(1/2:ℝ)*shellGeometric cap 1 by positivity)
  have pois := mul_le_mul_of_nonneg_right (mul_le_mul w hpo (Real.sqrt_nonneg _) hB)
    (show 0 ≤ 2*ρ*V*shellGeometric cap (1/2) by positivity)
  have z := mul_le_mul_of_nonneg_right (mul_le_mul w hz (by positivity) hB)
    (show 0 ≤ 2*V^(3/2:ℝ)*shellGeometric cap (3/2) by positivity)
  have hi' := mul_le_mul_of_nonneg_right (mul_le_mul w
    (mul_le_mul hπp hphase (by positivity) (by norm_num)) (by positivity) hB)
    (show 0 ≤ 8*Real.sqrt a*ρ*V^(3/4:ℝ)*shellGeometric cap (1/4) by positivity)
  rw [Real.sqrt_eq_rpow V]
  linear_combination dc₁ + diag + pois + z + hi'

end LegendreP2.Proofs.H27b.Tail
