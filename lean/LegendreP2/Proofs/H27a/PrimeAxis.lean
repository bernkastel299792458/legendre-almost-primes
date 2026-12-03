import LegendreP2.Proofs.G27.Middle
import LegendreP2.Proofs.G27.TightWindow

/-! S8 §3, S7 §4. Convert pointwise lower sieve heights on a sequence
of contiguous half-open prime intervals into strict prefix differences. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset
noncomputable section

structure PrimeCell where
  hi : ℚ
  height : ℚ
  deriving DecidableEq

def AxisLower (r : BandRow) (n : ℕ) (a : ℚ) : List PrimeCell → Prop
  | [] => True
  | c :: cs =>
    (∀ p ∈ axisPrimes (r.cut n a) (r.cut n c.hi),
      r.unitMass n * (c.height:ℝ) / p ≤ (r.kernel n).w p *
        quotientSift n r.delta p (r.kernel n).Z) ∧ AxisLower r n c.hi cs

def Fits (a b : ℚ) : List PrimeCell → Bool
  | [] => decide (a = b)
  | c :: cs => decide (a < c.hi ∧ 0 ≤ c.height) && Fits c.hi b cs

def prefixSum (H : ℚ → ℝ) (a : ℚ) : List PrimeCell → ℝ
  | [] => 0
  | c :: cs => (c.height:ℝ)*(H c.hi-H a) + prefixSum H c.hi cs

theorem fits_le {a b : ℚ} {cs : List PrimeCell} (h : Fits a b cs = true) : a ≤ b := by
  induction cs generalizing a with
  | nil => exact (of_decide_eq_true h : a=b).le
  | cons c cs ih =>
    obtain ⟨⟨hl,_⟩,hr⟩ : (a < c.hi ∧ 0 ≤ c.height) ∧ Fits c.hi b cs = true := by simpa [Fits] using h
    exact hl.le.trans (ih hr)

private theorem mem_axis {a b : ℝ} {p : ℕ} :
    p ∈ axisPrimes a b ↔ p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) < b := by
  simp only [axisPrimes, LegendreInputs.primesLT, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

theorem axis_split (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ p ∈ axisPrimes a c, f p = (∑ p ∈ axisPrimes a b, f p) + ∑ p ∈ axisPrimes b c, f p := by
  classical
  have hu : axisPrimes a c = axisPrimes a b ∪ axisPrimes b c := by
    ext p
    simp only [mem_union,mem_axis]
    grind
  rw [hu]
  exact sum_union (Finset.disjoint_left.mpr fun p h₁ h₂ =>
    (not_lt.mpr (mem_axis.mp h₂).2.1) (mem_axis.mp h₁).2.2)

theorem strict_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    LegendreInputs.Hleft b - LegendreInputs.Hleft a = ∑ p ∈ axisPrimes a b, (p:ℝ)⁻¹ := by
  have h (t : ℝ) : axisPrimes 0 t = LegendreInputs.primesLT t := by
    apply Finset.filter_true_of_mem
    intro p _
    positivity
  have hs := axis_split 0 a b ha hab (fun p => (p:ℝ)⁻¹)
  rw [h, h] at hs
  unfold LegendreInputs.Hleft
  linarith

theorem cut_exp (r : BandRow) (n : ℕ) (a : ℚ) :
    r.cut n a = Real.exp ((a:ℝ)*((r.tau:ℝ)*logX n)) := by
  change Real.exp _ ^ (a:ℝ) = _
  rw [← Real.exp_mul,mul_comm]

theorem axisLower_sum (r : BandRow) (n : ℕ) (he : 0 < (r.tau:ℝ)*logX n)
    (a b : ℚ) (cs : List PrimeCell) (hf : Fits a b cs = true) (h : AxisLower r n a cs) :
    r.unitMass n * prefixSum (fun x => LegendreInputs.Hleft (r.cut n x)) a cs ≤
    markedAxis n r.delta (r.cut n a) (r.cut n b) (r.kernel n).w (fun _ => (r.kernel n).Z) := by
  have mono : Monotone (r.cut n) := by
    intro x y hxy
    rw [cut_exp,cut_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hxy) he.le)
  induction cs generalizing a with
  | nil =>
    have eq := of_decide_eq_true hf
    subst a
    have hempty : axisPrimes (r.cut n b) (r.cut n b) = ∅ := by
      ext p
      simp only [mem_axis,notMem_empty,iff_false]
      grind
    simp [prefixSum,markedAxis,hempty]
  | cons c cs ih =>
    obtain ⟨⟨hlt,_⟩,hr⟩ : (a < c.hi ∧ 0 ≤ c.height) ∧ Fits c.hi b cs = true := by simpa [Fits] using hf
    have hm := mono hlt.le
    have hp : 0 ≤ r.cut n a := (cut_exp r n a) ▸ (Real.exp_pos _).le
    have tail := ih c.hi hr h.2
    rw [prefixSum,mul_add,strict_mass hp hm]
    unfold markedAxis at tail ⊢
    rw [axis_split _ (r.cut n c.hi) _ hm (mono (fits_le hr))]
    apply add_le_add _ tail
    simp only [Finset.mul_sum]
    exact sum_le_sum fun p hmem => by simpa only [div_eq_mul_inv,mul_assoc] using h.1 p hmem

end
end LegendreP2.Proofs.H27a
