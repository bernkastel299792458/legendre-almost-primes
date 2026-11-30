import LegendreP2.Proofs.H27b.MarkedChecker
import LegendreP2.Proofs.H27b.RootWindow
import LegendreP2.Proofs.G27.RootShellCounts
import Mathlib.Analysis.Complex.ExponentialBounds

/-! S5 ASSEMBLY §2. On a narrow finite prime block the entire prime axis
lies in one dyadic shell. Strict reciprocal prefixes bound its cardinality
and also the cardinality of every subset chosen by the signed tree. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

def rootPrimeRate (r : BandRow) (c : S5Cell) : ℚ :=
  c.hi/c.lo-1+markedErr (r.lo*r.tau) c.lo+markedErr (r.lo*r.tau) c.hi

theorem rootPrimeRate_sound (pe : LegendreInputs.PrimeEstimates) (i : S5Index)
    (c : S5Cell) (n : ℕ) (hc : (s5Row i).Contains (logX n))
    (hlo : 0 < c.lo) (hle : c.lo ≤ c.hi) (h11 : 11 ≤ (s5Row i).lo*(s5Row i).tau*c.lo)
    (P : Finset ℕ) (hP : P ⊆ axisPrimes ((s5Row i).cut n c.lo) ((s5Row i).cut n c.hi)) :
    (P.card:ℝ)/(s5Row i).cut n c.hi ≤ (rootPrimeRate (s5Row i) c : ℝ) := by
  let r := s5Row i
  have hL : 0 < logX n := (Rat.cast_pos.mpr (s5Frozen i).lo).trans_le hc.1
  have ht : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr (s5Frozen i).tau
  have hD : 1 ≤ (r.kernel n).D := Real.one_le_exp_iff.mpr (mul_pos ht hL).le
  have hcard := primeSubset_card (lo:=r.cut n c.lo) (hi:=r.cut n c.hi) (Real.rpow_pos_of_pos (Real.exp_pos _) (c.hi:ℝ))
    (Real.rpow_le_rpow_of_exponent_le hD (Rat.cast_le.mpr hle))
    P (fun p hp => axis_mem.mp (hP hp))
  have hpos : 0 < r.lo*r.tau := mul_pos (s5Frozen i).lo (s5Frozen i).tau
  have h11' := h11.trans (mul_le_mul_of_nonneg_left hle hpos.le)
  have hlow := (abs_le.mp (knot pe i n hc c.lo hlo h11)).1
  have hhigh := (abs_le.mp (knot pe i n hc c.hi (hlo.trans_le hle) h11')).2
  have hlo' : (0:ℝ) < c.lo := Rat.cast_pos.mpr hlo
  have hhi' : (0:ℝ) < c.hi := Rat.cast_pos.mpr (hlo.trans_le hle)
  have logr := Real.log_le_sub_one_of_pos (div_pos hhi' hlo')
  rw [Real.log_div hhi'.ne' hlo'.ne'] at logr
  apply hcard.trans
  change markedPrefixH (s5Row i) n c.hi - markedPrefixH (s5Row i) n c.lo ≤ _
  unfold rootPrimeRate
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one]
  linarith only [hlow,hhigh,logr]

theorem finiteRootBand_shell (i : S5Index) (c : S5Cell) (right : ℚ) (n : ℕ)
    (hc : (s5Row i).Contains (logX n)) (rightEq : (s5Row i).hi = some right)
    (hle : c.lo ≤ c.hi) (hwidth : (s5Row i).tau*(c.hi-c.lo)*right < 69/100)
    (p : ℕ) (hp : p ∈ axisPrimes ((s5Row i).cut n c.lo) ((s5Row i).cut n c.hi)) :
    denShell ((s5Row i).cut n c.hi) p = 0 := by
  let r := s5Row i
  let V := r.cut n c.hi
  have hu : logX n ≤ (right:ℝ) := hc.2 right (by rw [rightEq]; simp)
  have hq : 0 ≤ r.tau*(c.hi-c.lo) := mul_nonneg (s5Frozen i).tau.le (sub_nonneg.mpr hle)
  have ht : ((r.tau*(c.hi-c.lo):ℚ):ℝ)*logX n < Real.log 2 := by
    apply (mul_le_mul_of_nonneg_left hu (Rat.cast_nonneg.mpr hq)).trans_lt
    have h := (Rat.cast_lt (K:=ℝ)).mpr hwidth
    rw [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  have he : V < r.cut n c.lo * 2 := by
    change Real.exp ((r.tau:ℝ)*logX n) ^ (c.hi:ℝ) <
      Real.exp ((r.tau:ℝ)*logX n) ^ (c.lo:ℝ) * 2
    rw [← Real.exp_mul,← Real.exp_mul, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    dsimp only [r] at ht ⊢
    push_cast at ht
    linarith only [ht]
  obtain ⟨hpr,hlp,hpv⟩ := axis_mem.mp hp
  have hs := (denShell_spec hpr.pos hpv.le).2
  change (p:ℝ) ≤ V / 2^denShell V p at hs
  have hm := (le_div_iff₀ (by positivity)).mp hs
  by_contra hn
  have h1 : 1 ≤ denShell V p := Nat.one_le_iff_ne_zero.mpr hn
  have pow2 : (2:ℝ) ≤ 2^denShell V p := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h1
  have pp : (0:ℝ) ≤ p := Nat.cast_nonneg p
  change r.cut n c.lo ≤ (p:ℝ) at hlp
  linarith only [he, hlp, hm, mul_le_mul_of_nonneg_left pow2 pp]

theorem bandShell_one (P : Finset ℕ) (cap V : ℝ) (n K : ℕ)
    (all : ∀ p ∈ P, denShell V p = 0) :
    bandShellPrice P cap V n K ≤ treeShellPrice cap V P.card n K := by
  classical
  by_cases h : P.Nonempty
  · have him : P.image (denShell V) = {0} := by
      ext j
      simp only [mem_image,mem_singleton]
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact all p hp
      · rintro rfl
        obtain ⟨p,hp⟩ := h
        exact ⟨p,hp,all p hp⟩
    have slice : denSlice P V 0 = P := filter_eq_self.mpr all
    simp [bandShellPrice,him,slice,denTop]
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [bandShellPrice,image_empty,sum_empty,card_empty]
    unfold treeShellPrice
    exact add_nonneg (by norm_num) (sum_nonneg (fun j _ => le_max_left _ _))

end LegendreP2.Proofs.H27b
