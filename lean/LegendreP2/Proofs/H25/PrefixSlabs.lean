import LegendreP2.Proofs.H25.PrefixCell
import LegendreP2.Proofs.H25.Payment

/-! S9 §5, L9. A prime-prefix witness may change within a frozen row.
The leaf must pay the complete original q interval at its original height.
The outer-prime domain and valid kernel are transported definitionally
across the L subdivision; the receipt keeps its original Abel knots. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

inductive PrefixSlab
  | leaf (prime capacity : ℕ)
  | split (lower upper : PrefixSlab)
  deriving Repr

def PrefixSlab.check (tables : ℕ → Prefix.DensityTable) :
    PrefixSlab → BandRow → ℚ → AbelStep → Bool
  | .leaf p k, r, b, e => prefixCellCheck (tables p) k r b e
  | .split l h, r, b, e =>
      let m := (r.lo+b)/2
      l.check tables (restrictWindow r r.lo m) m e && h.check tables (restrictWindow r m b) b e

theorem PrefixSlab.sound (tables : ℕ → Prefix.DensityTable) (t : PrefixSlab)
    {r : BandRow} {b : ℚ} {e : AbelStep} (hb : r.hi = some b)
    (ok : t.check tables r b e = true) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (hk : (r.kernel n).Valid) (domain : ∀ q, InCell r n e q →
      (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y) : singletonPaid r n e := by
  induction t generalizing r b with
  | leaf p k => exact prefixCell_paid (tables p) k hb ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [check, Bool.and_eq_true] at ok
    let m := (r.lo+b)/2
    by_cases hm : logX n ≤ (m : ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1, by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m b) rfl ok.2
        ⟨le_of_not_ge hm, by simpa [restrictWindow] using hc.2 b (by simp [hb])⟩ hk domain

def prefixSlabAt (tables : ℕ → Prefix.DensityTable) (i : Fin 38) (j : ℕ) (t : PrefixSlab) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some c, some b => t.check tables (frozenRow i).band b (rowStep i c)
  | _, _ => false

theorem prefixSlabAt_sound (tables : ℕ → Prefix.DensityTable) (i : Fin 38) (j : ℕ) (t : PrefixSlab)
    (ok : prefixSlabAt tables i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c) := by
  unfold prefixSlabAt at ok
  cases he : (packedRow i).codes[j]? with
  | none => simp [he] at ok
  | some c =>
    cases hb : (frozenRow i).band.hi with
    | none => simp [he, hb] at ok
    | some b =>
      refine ⟨c, rfl, ?_⟩
      intro n hn hc
      have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
      have hk := (G21.band_geometry _ n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).1
      apply t.sound tables hb (by simpa [he, hb] using ok) n hn hc hk
      intro q h
      exact cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? he) hk h.1 h.2

end LegendreP2.Proofs.H25
