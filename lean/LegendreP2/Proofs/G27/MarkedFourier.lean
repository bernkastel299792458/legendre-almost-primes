import LegendreP2.Proofs.G27.MarkedBlocks
import LegendreP2.Proofs.G27.RosserHardShells
import Mathlib.Analysis.Complex.ExponentialBounds

/-! S7 FOURIER_PROOF §4. For each common lower tree on [339,340], retain
only the primes with an adverse signed lattice error. The B4b/B5 bound is
uniform for every such subset of each prime shell. This pays the frozen
fine weights with the one coarse amplitude used in the S7 certificate. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def markedFourierK (i : Fin 15) : ℕ := 2 ^ min 21 (i.val+8)
def markedPrimeTop (i : Fin 15) (n : ℕ) := tightRow.cut n (markedBlockHi i)
def markedShells (i : Fin 15) (n : ℕ) :=
  (markedBlockPrimes i n).image (denShell (markedPrimeTop i n))

theorem markedShells_subset (i : Fin 15) (n : ℕ) (hc : tightRow.Contains (logX n)) :
    markedShells i n ⊆ range 3 := by
  intro j hj
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
  obtain ⟨hpAxis, hg⟩ := mem_filter.mp hp
  have hpr := (Nat.mem_primesBelow.mp (mem_filter.mp hpAxis).1).2
  obtain ⟨hlo,hhi⟩ := markedPrime_between n p hpAxis hc
  rw [hg] at hlo hhi
  have hL := hc.1
  rw [show tightRow.lo = 339 from rfl, Rat.cast_ofNat] at hL
  have hR : logX n ≤ 340 := by
    simpa only [Rat.cast_ofNat] using hc.2 (340:ℚ) (by rfl)
  have width := (show ∀ k : Fin 15, markedBlockHi k - markedBlockLo k ≤ 1/120
    by decide +kernel) i
  have hw := (Rat.cast_le (K := ℝ)).mpr width
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hw
  let ell := (13/25:ℝ)*logX n
  have he0 : 0 ≤ ell := by dsimp [ell]; linarith
  have he : ell ≤ 177 := by dsimp [ell]; linarith
  have hgap : ell*((markedBlockHi i:ℝ)-(markedBlockLo i:ℝ)) < 3*Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_left hw he0, he, Real.log_two_gt_d9]
  have h8 : Real.exp (ell*((markedBlockHi i:ℝ)-(markedBlockLo i:ℝ))) < 8 := by
    apply (Real.exp_lt_exp.mpr hgap).trans_eq
    rw [show (3:ℝ)*Real.log 2 = (3:ℕ)*Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    norm_num
  have cut (v : ℚ) : tightRow.cut n v = Real.exp (ell*(v:ℝ)) := by
    change Real.exp ((tightRow.tau:ℝ)*logX n) ^ (v:ℝ) = _
    rw [← Real.exp_mul, show tightRow.tau=13/25 from rfl]
    push_cast
    rfl
  have htop : markedPrimeTop i n < (p:ℝ)*8 := by
    calc
      _ = tightRow.cut n (markedBlockLo i) *
          Real.exp (ell*((markedBlockHi i:ℝ)-(markedBlockLo i:ℝ))) := by
        rw [markedPrimeTop, cut, cut, ← Real.exp_add]
        congr 1
        ring
      _ < tightRow.cut n (markedBlockLo i) * 8 := mul_lt_mul_of_pos_left h8
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by norm_num)
  apply mem_range.mpr
  by_contra! h
  have hpow : (8:ℝ) ≤ 2 ^ denShell (markedPrimeTop i n) p :=
    (show (8:ℝ)=2^3 by norm_num) ▸ pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
  have hd := (le_div_iff₀ (by positivity)).mp (denShell_spec hpr.pos hhi.le).2
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg p)).trans hd)) htop

/-- A scalar budget for at most three prime shells. A shell may use any
subset size up to its full prime count because the adverse sign depends
on the tree. This obligation has no tag function or lattice discrepancy. -/
def MarkedShellBudget (i : Fin 15) : Prop := OnRow tightRow fun n =>
  let J := markedBlockPrimes i n
  let V := markedPrimeTop i n
  ∀ N : ℕ → ℕ, (∀ j ∈ markedShells i n, N j ≤ (denSlice J V j).card) →
    (markedWeight (markedBlockHi i):ℝ) * (∑ j ∈ markedShells i n,
      treeShellPrice (0.10331 * markedCommonLevel i n) (denTop V j) (N j) n
        (markedFourierK i)) ≤ tightRow.unitMass n * (tightMarkedFee i:ℝ)

theorem marked_shell_axis (i : Fin 15) (n : ℕ) (hc : tightRow.Contains (logX n))
    (j : ℕ) (p : ℕ) (hp : p ∈ denSlice (markedBlockPrimes i n) (markedPrimeTop i n) j) :
    2 ≤ denTop (markedPrimeTop i n) j ∧ p ∈ oddAxis (denTop (markedPrimeTop i n) j) := by
  obtain ⟨hpJ, he⟩ := mem_filter.mp hp
  obtain ⟨hpAxis, hgroup⟩ := mem_filter.mp hpJ
  have hpr := (Nat.mem_primesBelow.mp (mem_filter.mp hpAxis).1).2
  have htop := (markedPrime_between n p hpAxis hc).2
  rw [hgroup] at htop
  have hden := denShell_spec hpr.pos htop.le
  change (markedPrimeTop i n / 2 ^ denShell (markedPrimeTop i n) p)/2 < (p:ℝ) ∧
    (p:ℝ) ≤ markedPrimeTop i n / 2 ^ denShell (markedPrimeTop i n) p at hden
  rw [he] at hden
  have hV : 2 ≤ denTop (markedPrimeTop i n) j :=
    le_trans (by exact_mod_cast hpr.two_le) hden.2
  have hL := hc.1
  rw [show tightRow.lo=339 from rfl, Rat.cast_ofNat] at hL
  have hcut : 2 < (tightRow.kernel n).z := by
    change 2 < Real.exp ((tightRow.tau:ℝ)*logX n) ^ (tightRow.a:ℝ)
    rw [← Real.exp_mul, show tightRow.tau=13/25 from rfl, show tightRow.a=7/100 from rfl]
    push_cast
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith
  have hgt : 2 < p := by exact_mod_cast hcut.trans_le (mem_filter.mp hpAxis).2
  have h0 : 0 ≤ denTop (markedPrimeTop i n) j := by linarith
  refine ⟨hV, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor hden.2⟩, hpr.odd_of_ne_two (by omega)⟩⟩
  exact (Nat.floor_lt (by positivity : 0 ≤ denTop (markedPrimeTop i n) j/2)).mpr hden.1

theorem markedFourier_of_shellBudget (f : FourierAPI) (i : Fin 15) (cost : MarkedShellBudget i) :
    MarkedFourierError i := by
  classical
  intro n hn hc
  dsimp only
  intro tags hcap
  let Y := markedCommonLevel i n
  let Z := (tightRow.kernel n).Z
  let A : ℝ := markedWeight (markedBlockHi i)
  let err (p : ℕ) := treeLatticeError .lower n 0 p Z tags Y
  let J := markedBlockPrimes i n
  let V := markedPrimeTop i n
  let K := markedFourierK i
  let B := J.filter fun p => err p < 0
  let F (j : ℕ) := denSlice B V j
  have hA : 0 ≤ A := Rat.cast_nonneg.mpr
    ((show ∀ k : Fin 15, 0 ≤ markedWeight (markedBlockHi k) by decide +kernel) i)
  have hk : 1 ≤ K := Nat.one_le_pow _ _ (by decide)
  have hsub {j : ℕ} : F j ⊆ denSlice J V j := by
    intro p hp
    obtain ⟨hb, hj⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1,hj⟩
  have hpay := cost n hn hc (fun j => (F j).card) (fun _ _ => card_le_card hsub)
  apply le_trans _ hpay
  calc
    _ ≤ ∑ p ∈ B, A * (-err p) := by
      rw [show B = J.filter (fun p => err p < 0) from rfl, sum_filter]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpAxis, hi⟩ := mem_filter.mp hp
      have hs := markedGrid_at n p hc hpAxis
      have ha0 := (Rat.cast_pos (K := ℝ)).mpr hs.2.1
      have hhi : (markedWeight (markedAt n p).1:ℝ) ≤ A := by
        apply Rat.cast_le.mpr
        exact hs.2.2.2.1.trans_eq (congrArg (fun k => markedWeight (markedBlockHi k)) hi)
      change -(markedWeight (markedAt n p).1:ℝ) * err p ≤ _
      by_cases h : err p < 0
      · rw [if_pos h, neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_right hhi (neg_nonneg.mpr h.le)
      · rw [if_neg h]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) (le_of_not_gt h)
    _ = A * ∑ j ∈ markedShells i n, -(∑ p ∈ F j, err p) := by
      have hpartition : (∑ j ∈ markedShells i n, ∑ p ∈ F j, err p) = ∑ p ∈ B, err p :=
        sum_fiberwise_of_maps_to
          (fun p hp => mem_image_of_mem (denShell V) (mem_filter.mp hp).1) err
      rw [← mul_sum, sum_neg_distrib, sum_neg_distrib, hpartition]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply sum_le_sum
      intro j hj
      obtain ⟨p, hp, he⟩ := mem_image.mp hj
      have ha := marked_shell_axis i n hc j p (mem_filter.mpr ⟨hp, he⟩)
      have bound := treeShell_abs_bound f .lower Z tags Y _ (denTop V j) (F j) n K
        hn hk ha.1 (fun q hq => (marked_shell_axis i n hc j q (hsub hq)).2) hcap
      exact (neg_le_abs _).trans bound

end LegendreP2.Proofs.G27
