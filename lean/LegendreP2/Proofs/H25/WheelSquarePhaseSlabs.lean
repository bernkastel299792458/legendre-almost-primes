import LegendreP2.Proofs.H25.WheelSquareFrozen
import LegendreP2.Proofs.H25.WheelSquareMerged
import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Pay a frozen square with a checked signed lcm phase and independent
rational width estimates on dyadic logarithmic windows. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def squarePhaseSlabs (d : SquareData) (M : ℕ) : ℕ → BandRow → ℚ → AbelStep → Bool
  | 0, r, b, e => squareCellCheck {d with momentMax := M} r b e ⌊(profileWidths r b e).lo⌋₊
  | depth+1, r, b, e =>
    let m := (r.lo+b)/2
    squarePhaseSlabs d M depth (restrictWindow r r.lo m) m e &&
    squarePhaseSlabs d M depth (restrictWindow r m b) b e

theorem squarePhaseSlabs_paid (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    (T M : ℕ) (a : Array ℤ) (weights : integerWeightCheck d.R d.C T a = true)
    (price : LcmPrice d.R d.C T M a) (depth : ℕ)
    {r : BandRow} {b : ℚ} {e : AbelStep} (hb : r.hi = some b)
    (ok : squarePhaseSlabs d M depth r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction depth generalizing r b with
  | zero =>
    exact squareCell_paid_withPhase api d facts M hb ok n hn hc hk
      (fun q hq hd => squarePhase_of_lcmPrice api _ _ T M a weights price r n q hn hq hd) domain
  | succ dep ih =>
    simp only [squarePhaseSlabs, Bool.and_eq_true] at ok
    let m := (r.lo+b)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ih (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ih (r := restrictWindow r m b) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 b (by simp [hb])⟩ hk domain

def squarePhaseSlabAt (d : SquareData) (M depth : ℕ) (i : Fin 38) (j : ℕ) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some c,some b => decide (recipeNumber c ≠ 0) && squarePhaseSlabs d M depth (frozenRow i).band b (rowStep i c)
  | _,_ => false

theorem squarePhaseSlabAt_paid (api : SelbergAPI) (d : SquareData) (checked : d.check = true)
    (T M : ℕ) (a : Array ℤ) (weights : integerWeightCheck d.R d.C T a = true)
    (price : LcmPrice d.R d.C T M a) (depth : ℕ) (i : Fin 38) (j : ℕ)
    (ok : squarePhaseSlabAt d M depth i j = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c) := by
  unfold squarePhaseSlabAt at ok
  cases he : (packedRow i).codes[j]? with
  | none => simp [he] at ok
  | some c =>
    cases hb : (frozenRow i).band.hi with
    | none => simp [he,hb] at ok
    | some b =>
      refine ⟨c,rfl,?_⟩
      intro n hn hc
      have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
      have hk := (G21.band_geometry _ n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).1
      simp only [he,hb,Bool.and_eq_true] at ok
      exact squarePhaseSlabs_paid api d (d.sound checked) T M a weights price depth hb ok.2 n hn hc hk
        (fun q h => cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? he) hk h.1 h.2)

end LegendreP2.Proofs.H25