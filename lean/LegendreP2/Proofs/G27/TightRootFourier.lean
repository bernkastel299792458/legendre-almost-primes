import LegendreP2.Proofs.G27.RosserHardShells
import LegendreP2.Proofs.G27.TightRootBlock
import Mathlib.Analysis.Complex.ExponentialBounds

/-! S7 FOURIER_PROOF §4 on [339,340]. All 34 root cuts fit one odd prime
box, with the denominator as the Cauchy axis. The frozen truncation and
finite shell cost are independent of the selected tree tags. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def rootFourierK (i : Fin 34) : ℕ :=
  if i.val < 13 then 262144 else if i.val < 25 then 524288 else 1048576

def rootPrimeTop (i : Fin 34) (n : ℕ) := tightRow.cut n (rootBlockHi i)

theorem rootPrimeBox (i : Fin 34) (n : ℕ) (hc : tightRow.Contains (logX n)) :
    2 ≤ rootPrimeTop i n ∧ rootBlockPrimes i n ⊆ oddAxis (rootPrimeTop i n) := by
  let e := (13/25:ℝ)*logX n*(rootBlockLo i:ℝ)
  let δ := (13/25:ℝ)*logX n/1600
  have hL : 339 ≤ logX n := by
    simpa only [show tightRow.lo=339 by rfl,Rat.cast_ofNat] using hc.1
  have hR : logX n ≤ 340 := by
    simpa only [Rat.cast_ofNat] using hc.2 (340:ℚ) (by rfl)
  have he : 2 < Real.exp e := by
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    have hlo : (1/10:ℝ) ≤ (rootBlockLo i:ℝ) := by
      unfold rootBlockLo
      push_cast
      linarith only [Nat.cast_nonneg (α:=ℝ) i.val]
    exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 13/25*339*(1/10)+1)
      (add_le_add (mul_le_mul (by linarith : (13/25:ℝ)*339 ≤ 13/25*logX n) hlo
        (by norm_num) (by linarith)) le_rfl)
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδlog : δ < Real.log 2 := by
    apply lt_trans _ Real.log_two_gt_d9
    dsimp [δ]
    linarith
  have hcut : rootBlockCut i n = Real.exp e := by
    unfold rootBlockCut BandRow.cut BandRow.kernel
    dsimp only
    rw [← Real.exp_mul, show tightRow.tau=13/25 by rfl]
    push_cast <;> rfl
  have htop : rootPrimeTop i n = Real.exp (e+δ) := by
    unfold rootPrimeTop BandRow.cut BandRow.kernel
    dsimp only
    rw [← Real.exp_mul, show tightRow.tau=13/25 by rfl]
    congr 1
    dsimp [e,δ,rootBlockHi,rootBlockLo]
    push_cast
    ring
  have hV : 2 ≤ rootPrimeTop i n := by
    rw [htop]
    exact he.le.trans (Real.exp_le_exp.mpr (by linarith only [hδ]))
  refine ⟨hV,?_⟩
  intro p hp
  obtain ⟨hpr,hlo,hhi,_⟩ := rootBlock_mem hp
  rw [hcut] at hlo
  have h2 : 2 < p := by exact_mod_cast he.trans_le hlo
  have hhalf : rootPrimeTop i n/2 < p := by
    have hlt : Real.exp δ < 2 := by
      simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using (Real.exp_lt_exp.mpr hδlog)
    rw [htop,Real.exp_add]
    apply lt_of_lt_of_le _ hlo
    apply (div_lt_iff₀ (by norm_num)).mpr
    exact mul_lt_mul_of_pos_left hlt (Real.exp_pos e)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : 0 ≤ rootPrimeTop i n/2)).mpr
    hhalf,Nat.le_floor hhi.le⟩,hpr.odd_of_ne_two (by omega)⟩

/-- A scalar inequality for one row index. Its only discrete prime input
is the size of the half-open outer prime cell. No sieve tags occur. -/
def TightRootShellBudget (i : Fin 34) : Prop := OnRow tightRow fun n =>
  (tightRow.kernel n).W * treeShellPrice (0.10331*rootBlockLevel i n) (rootPrimeTop i n)
    (rootBlockPrimes i n).card n (rootFourierK i) ≤ tightRow.unitMass n*(tightRootFee i:ℝ)

theorem tightRootFourier_of_shellBudget (f : FourierAPI) (i : Fin 34)
    (cost : TightRootShellBudget i) : TightRootBlockFourier i := by
  intro n hn hc
  dsimp only
  intro t ht
  have hk : 1 ≤ rootFourierK i := by unfold rootFourierK; split_ifs <;> decide
  obtain ⟨hV,hJ⟩ := rootPrimeBox i n hc
  have h := treeShell_abs_bound f .upper (rootBlockCut i n) t (rootBlockLevel i n) _
    (rootPrimeTop i n) (rootBlockPrimes i n) n _ hn hk hV hJ ht
  have hW : 0 ≤ (tightRow.kernel n).W := by
    change 0 ≤ (tightRow.U:ℝ)-(tightRow.V:ℝ)
    exact sub_nonneg.mpr (Rat.cast_le.mpr (by decide +kernel))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hW).trans (cost n hn hc)

end LegendreP2.Proofs.G27
