import LegendreP2.Proofs.H27b.MarkedDensity

/-! S5 ASSEMBLY §2. Both absolute and Fourier coarse cells use the same
unnormalized marked model. The absolute test is decided on every fine step. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

abbrev MarkedRules := S5Cell → ℚ × ℕ × ℕ

def markedLocalTest (i : S5Index) (book : S5Cell → MarkedBlock) (rule : MarkedRules)
    (c : S5Cell) : Bool :=
  if c.method.isAbsolute then
    decide ((s5Row i).a ≤ c.lo) && markedCover c.lo c.hi (book c).steps &&
      (book c).steps.all (supportCheck (s5Row i))
  else markedDensityCheck i c (rule c).1 book

theorem markedLocal_sound (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (f : FourierAPI) (i : S5Index) (book : S5Cell → MarkedBlock) (rule : MarkedRules)
    (c : S5Cell) (ok : markedLocalTest i book rule c = true) (freq : ℕ → ℕ)
    (positive : c.method.isAbsolute = false → ∀ n, 1 ≤ freq n)
    (budget : c.method.isAbsolute = false →
      MarkedShellJob i c (rule c).1 (markAmp (s5Row i) c.hi) (markedMoney (book c).fee) freq) :
    S5MarkedCell i (markedModel i book) c := by
  cases h : c.method.isAbsolute with
  | true =>
    simp only [markedLocalTest,h,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    exact markedAbsolute_fromFine i book c ok.1.1 h ok.1.2 (fun s hs =>
      supportCheck_sound pe rs i s (ok.2 s hs))
  | false =>
    apply markedB_checked pe rs f i book c (rule c).1 freq h _ (positive h) (budget h)
    simpa only [markedLocalTest,h,Bool.false_eq_true,ite_false] using ok

end LegendreP2.Proofs.H27b
