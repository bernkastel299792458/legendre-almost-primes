import LegendreP2.Proofs.G27.Tight
import LegendreP2.Proofs.G27.SupportFee
import LegendreP2.Interval.Exp

/-! S5 MAIN_S5 §1 and S7's absolute positive cells. Bound the discrepancy
of each hard-window odd lattice and count the retained squarefree moduli
using the actual wheel of period 22050. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

/-- In each block of length 22050 the CRT residues have at most
1×8×24×48 choices. This also handles the last incomplete block. -/
theorem roughModuli_wheel (b y : ℝ) (hy : 0 ≤ y) :
    roughModuliCount b y ≤ (9216/22050 : ℝ)*y + 9216 := by
  classical
  let N := ⌊y⌋₊
  let s := (Icc 1 N).filter fun d : ℕ => Odd d ∧ Squarefree d ∧
    ∀ p ∈ d.primeFactors, (p : ℝ) < b
  let box := (range (N/22050+1)) ×ˢ (Icc 1 8) ×ˢ (Icc 1 24) ×ˢ (Icc 1 48)
  let f (d : ℕ) := (d/22050, d%9, d%25, d%49)
  have hc : s.card ≤ box.card := by
    apply Finset.card_le_card_of_injOn f
    · intro d hd
      obtain ⟨hN,_,hs,_⟩ := mem_filter.mp hd
      have hn := (mem_Icc.mp hN).2
      have h3 := Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)
      have h5 := Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide)
      have h7 := Nat.squarefree_iff_prime_squarefree.mp hs 7 (by decide)
      have h9 : d%9 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have h25 : d%25 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
      have h49 : d%49 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
      simp only [box, f, mem_coe, mem_product, mem_range, mem_Icc]
      omega
    · intro u hu v hv he
      obtain ⟨ku, hku⟩ := (mem_filter.mp hu).2.1
      obtain ⟨kv, hkv⟩ := (mem_filter.mp hv).2.1
      have h2 : Nat.ModEq 2 u v := by unfold Nat.ModEq; omega
      obtain ⟨hquo,h9,h25,h49⟩ :
          u/22050 = v/22050 ∧ Nat.ModEq 9 u v ∧ Nat.ModEq 25 u v ∧ Nat.ModEq 49 u v := by
        simpa [f, Nat.ModEq] using he
      have h18 : Nat.ModEq 18 u v :=
        (Nat.modEq_and_modEq_iff_modEq_mul (m := 2) (n := 9) (by decide)).mp ⟨h2,h9⟩
      have h450 : Nat.ModEq 450 u v :=
        (Nat.modEq_and_modEq_iff_modEq_mul (m := 18) (n := 25) (by decide)).mp ⟨h18,h25⟩
      have hfinal : Nat.ModEq 22050 u v :=
        (Nat.modEq_and_modEq_iff_modEq_mul (m := 450) (n := 49) (by decide)).mp ⟨h450,h49⟩
      unfold Nat.ModEq at hfinal
      omega
  have hn : s.card ≤ (N/22050+1)*9216 := by
    simpa [box, Nat.card_Icc, Nat.mul_assoc] using hc
  have hq : (N/22050)*22050 ≤ N := Nat.div_mul_le_self _ _
  have hqr : (↑(N/22050) : ℝ)*22050 ≤ N := by exact_mod_cast hq
  have hcr : (s.card : ℝ) ≤ (↑(N/22050) + 1 : ℝ)*9216 := by exact_mod_cast hn
  change (s.card : ℝ) ≤ _
  linarith [Nat.floor_le hy]

def tightRootLevel (n : ℕ) : ℝ := Real.exp ((317/678)*logX n)

def exp11Cap : ℚ := 1670170079024565931263551737 / 10^32

theorem exp11_bound : Real.exp (-11) ≤ (exp11Cap : ℝ) := by
  have h : (LegendreP2.Interval.expPoint 38 (-11)).hi ≤ exp11Cap := by decide +kernel
  have hreal := (LegendreP2.Interval.expPoint_sound 38 (-11)).2
  norm_num only [Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal.trans (Rat.cast_le.mpr h)

theorem tightLinExp {L d : ℝ} (hL : 339 ≤ L) (hd : 1 ≤ d*339) :
    L * Real.exp (-(d*L)) ≤ 339 * Real.exp (-(d*339)) := by
  have h0 := Real.add_one_le_exp (d*(L-339))
  have h1 : L ≤ 339 * Real.exp (d*(L-339)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hL)]
  apply (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(d*L))).le).trans_eq
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The hard-window base's actual support-count allowance, uniformly over
the entire slab. The second summand pays the incomplete 22050 period. -/
theorem tightRootSupportFee : OnRow tightRow fun n =>
    (tightRow.kernel n).W * roughModuliCount (tightC n) (0.10331 * tightRootLevel n) ≤
      tightRow.unitMass n * (tightMoney 58674294021213248623 : ℝ) := by
  intro n hn hc
  let L := logX n
  let w : ℚ := tightRow.U-tightRow.V
  let τ : ℝ := 13/25
  let T : ℝ := 317/678
  let A : ℝ := (9216/22050)*0.10331
  have hw : (tightRow.kernel n).W = (w : ℝ) := by simp [w, BandRow.kernel, Skeleton.Greaves.W]
  have hw0 : 0 ≤ (w : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hlo : tightRow.lo = 339 := rfl
  have hτ : tightRow.tau = 13/25 := rfl
  have hδ : tightRow.delta = 0 := rfl
  have hL : 339 ≤ L := by simpa only [hlo, Rat.cast_ofNat] using hc.1
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnExp : Real.exp (L/2) = n := by
    dsimp [L, logX]
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log hn0]
  have unit : tightRow.unitMass n = 2*n/(τ*L) := by
    simp [BandRow.unitMass, hτ, hδ, τ, L]
  have h1 := tightLinExp (L := L) (d := 1/2-T) hL (by norm_num [T])
  have h2 := tightLinExp (L := L) (d := 1/2) hL (by norm_num)
  have eL : Real.exp (-(1/2*L)) = 1/(n:ℝ) := by
    rw [one_div_mul_eq_div, Real.exp_neg, hnExp, one_div]
  have eT : Real.exp (-((1/2-T)*L)) = Real.exp (T*L)/n := by
    rw [← hnExp, ← Real.exp_sub]
    congr 1
    ring
  rw [show -((1/2-T)*339) = -11 by norm_num [T], eT] at h1
  rw [eL] at h2
  have e339 : Real.exp (-(1/2*339)) ≤ (exp11Cap:ℝ)^12 := by
    calc
      _ ≤ Real.exp (12 * (-11)) := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp (-11))^12 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp11_bound _
  have log_main := h1.trans (mul_le_mul_of_nonneg_left exp11_bound (by norm_num))
  have log_extra := h2.trans (mul_le_mul_of_nonneg_left e339 (by norm_num))
  have num : (w*(13/25)/2)*339 *
      ((9216/22050)*(10331/100000)*exp11Cap + 9216*exp11Cap^12) ≤
      tightMoney 58674294021213248623 := by decide +kernel
  have numeric := (Rat.cast_le (K := ℝ)).mpr num
  push_cast at numeric
  have scaled : (w:ℝ)*(τ/2) *
      (A * (L * (Real.exp (T*L) / n)) + 9216*(L*(1/n))) ≤
      (tightMoney 58674294021213248623 : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left log_main (by norm_num [A] : 0 ≤ A))
      (mul_le_mul_of_nonneg_left log_extra (by norm_num : (0:ℝ) ≤ 9216)))
      (mul_nonneg hw0 (by norm_num [τ]))) 
    dsimp [τ, A]
    linarith only [numeric]
  have cap := roughModuli_wheel (tightC n) (0.10331*tightRootLevel n) (by
    unfold tightRootLevel
    positivity)
  rw [hw, unit]
  apply (mul_le_mul_of_nonneg_left cap hw0).trans
  have hτp : 0 < τ := by norm_num [τ]
  have hmass : 0 < 2*(n:ℝ)/(τ*L) := by positivity
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left scaled hmass.le)
  change (w : ℝ) * (9216/22050*(0.10331*Real.exp (T*L))+9216) =
    2*(n:ℝ)/(τ*L) * ((w:ℝ)*(τ/2) *
      (A * (L * (Real.exp (T*L) / n)) + 9216*(L*(1/n))))
  dsimp only [A]
  field_simp [ne_of_gt hn0, ne_of_gt hτp, ne_of_gt hL0]

/-- The remaining root-base obligation is a density on a finite prime
set evaluated at the actual endpoints. Its discrepancy was paid separately. -/
def TightBaseDensity : Prop := OnRow tightRow fun n => ∃ tags : ℕ → ℝ,
  ModulusCap .lower tags (tightC n) (tightRootLevel n) (0.10331*tightRootLevel n) ∧
  tightRow.unitMass n * (tightMoney 3161631858214104108451511 : ℝ) ≤
    (tightRow.kernel n).W * ((n : ℝ) *
      densityMain .lower (oddPrimes (tightC n)) tags (tightRootLevel n))

theorem tightBase_of_density (rs : RosserAPI) (residue : type_of% residue_mass)
    (density : TightBaseDensity) : OnRow tightRow fun n =>
    tightRow.unitMass n * (tightBaseNet : ℝ) ≤
      (tightRow.kernel n).W * quotientSift n tightRow.delta 1 (tightC n) := by
  intro n hn hc
  obtain ⟨tags, hcap, hmain⟩ := density n hn hc
  have hδ : tightRow.delta = 0 := rfl
  have hlo : tightRow.lo = 339 := rfl
  have hτ : tightRow.tau = 13/25 := rfl
  have hL : (339 : ℝ) ≤ logX n := by simpa only [hlo, Rat.cast_ofNat] using hc.1
  have hC : 2 < tightC n := by
    unfold tightC BandRow.cut BandRow.kernel
    dsimp only
    rw [← Real.exp_mul, hτ]
    push_cast
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith
  have W0 : 0 ≤ (tightRow.kernel n).W := by
    change 0 ≤ (tightRow.U : ℝ) - (tightRow.V : ℝ)
    exact sub_nonneg.mpr (Rat.cast_le.mpr (by decide +kernel))
  have hS := (quotientTree_bounds rs n 0 1 (tightC n) tags (tightRootLevel n) hC).1
  rw [quotientTree_expansion residue .lower _ _ _ _ _ _ hn (by decide) (by norm_num)] at hS
  norm_num only [sub_zero, one_mul, Nat.cast_one, mul_one,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hS
  have he := treeLatticeError_hard .lower n 1 (tightC n) tags (tightRootLevel n)
    (0.10331*tightRootLevel n) hn (by decide) (by unfold tightRootLevel; positivity) hcap
  have hE := (mul_le_mul_of_nonneg_left he W0).trans (tightRootSupportFee n hn hc)
  rw [hδ, Rat.cast_zero, tightBaseNet, Rat.cast_sub]
  linarith only [hmain, mul_le_mul_of_nonneg_left hS W0, hE,
    mul_le_mul_of_nonneg_left (neg_abs_le (treeLatticeError .lower n 0 1 (tightC n) tags
      (tightRootLevel n))) W0]

end LegendreP2.Proofs.G27
