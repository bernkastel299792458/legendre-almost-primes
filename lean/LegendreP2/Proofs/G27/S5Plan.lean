import LegendreP2.Skeleton.Bands

/-! S5 MAIN_S5 and ASSEMBLY §2. The level and, for B+, the axis and
Fourier cutoff belong to an entire prime block. The two main sums and
four error caps below come from distinct columns of certificate_s5.log. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

inductive S5Method where
  | absolute
  | bilinear (primeOuter : Bool) (kappa : ℚ)
  deriving DecidableEq

structure S5Cell where
  lo : ℚ
  hi : ℚ
  level : ℚ
  method : S5Method

structure S5Grid where
  cut : ℚ
  baseLevel : ℚ
  fineScale : ℕ
  deduct : List S5Cell
  marked : List S5Cell

structure S5Caps where
  rootMain : ℚ
  baseError : ℚ
  deductError : ℚ
  markedMain : ℚ
  markedAbs : ℚ
  markedB : ℚ

def S5Chain : ℚ → List S5Cell → ℚ → Bool
  | a, [], b => decide (a = b)
  | a, c :: cs, b => decide (a = c.lo ∧ a < c.hi) && S5Chain c.hi cs b

/-- The proof permits closed row endpoints and half-open prime cells. -/
theorem s5Chain_sum (F : ℚ → ℝ) {a b : ℚ} {cs : List S5Cell}
    (h : S5Chain a cs b = true) :
    (cs.map (fun c => F c.hi - F c.lo)).sum = F b - F a := by
  induction cs generalizing a with
  | nil =>
    have hab : a = b := of_decide_eq_true h
    simp [hab]
  | cons c cs ih =>
    obtain ⟨⟨he, _⟩, hr⟩ := (show (a = c.lo ∧ a < c.hi) ∧ S5Chain c.hi cs b = true by
      simpa [S5Chain] using h)
    simp only [List.map_cons, List.sum_cons, ih hr, he]
    ring

end LegendreP2.Proofs.G27
