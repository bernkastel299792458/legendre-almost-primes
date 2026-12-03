import LegendreP2.Final.K1Rows
import LegendreP2.Proofs.H27b.RootRow6
import LegendreP2.Proofs.H27b.RootRow7
import LegendreP2.Proofs.H27b.TailRow
import LegendreP2.Proofs.H27b.MarkedRow6
import LegendreP2.Proofs.H27b.MarkedRow7
import LegendreP2.Proofs.H27b.MarkedRow8
import LegendreP2.Proofs.G27.BadRows
import LegendreP2.Proofs.G26.TailPower

/-! Q1 · Positive registrations of K1 rows 6–8 (`[565,625]`, `[625,950]`, `[950,∞)`).

These are the original S5 rows 6–8; the positive column does not depend on the
outer grid (K1 §1.7, V11 F5), so H27b's row replays `rootReplay6..8`,
`markedReplay6..8` and G27's `s5BadPrices` apply verbatim. Only these six H27b
row theorems are used (not `H27b.rootRows`, which also contains S5 rows 0–5). -/

namespace LegendreP2.Final

open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G27

theorem k1S5Positive (h : LegendreInputs.PrimeEstimates) :
    ∀ r ∈ k1S5Rows, ∃ p : PositiveReceipt, PositiveRegistration r p := by
  have key : ∀ i : S5Index, RootJob (s5Row i) (s5Positive (s5Row i)) →
      MarkedJob (s5Row i) (s5Positive (s5Row i)) →
      ∃ p : PositiveReceipt, PositiveRegistration (s5Row i) p := by
    intro i hr hm
    have hmem : s5Row i ∈ s5Rows := List.getElem_mem ..
    exact ⟨s5Positive (s5Row i), List.all_eq_true.mp s5PositiveChecks _ hmem, hr, hm,
      G27.s5BadPrices Assembly.selbergAPI G26.tail_power _ hmem⟩
  intro r hr
  simp only [k1S5Rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨v, hb, hp, hm, he⟩ :=
      H27b.rootReplay6 h Assembly.rosserAPI Assembly.fourierAPI G26.tail_power
    obtain ⟨w, hp', hm', he'⟩ :=
      H27b.markedReplay6 h Assembly.rosserAPI Assembly.fourierAPI G26.tail_power
    exact key 6 (s5RootRow 6 v hb hp hm he) (s5MarkedRow 6 w hp' hm' he')
  · obtain ⟨v, hb, hp, hm, he⟩ :=
      H27b.rootReplay7 h Assembly.rosserAPI Assembly.fourierAPI G26.tail_power
    obtain ⟨w, hp', hm', he'⟩ :=
      H27b.markedReplay7 h Assembly.rosserAPI Assembly.fourierAPI G26.tail_power
    exact key 7 (s5RootRow 7 v hb hp hm he) (s5MarkedRow 7 w hp' hm' he')
  · obtain ⟨v, hb, hp, hm, he⟩ :=
      H27b.rootReplay8 h Assembly.rosserAPI Assembly.fourierAPI G26.tail_power
    obtain ⟨w, hp', hm', he'⟩ :=
      H27b.markedReplay8 h Assembly.rosserAPI Assembly.fourierAPI G26.tail_power
    exact key 8 (s5RootRow 8 v hb hp hm he) (s5MarkedRow 8 w hp' hm' he')

end LegendreP2.Final
