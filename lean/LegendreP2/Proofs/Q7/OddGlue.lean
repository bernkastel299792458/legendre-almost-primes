import LegendreP2.Proofs.Q7.PairBlocks
import LegendreP2.Proofs.G28.OddPrice

/-! Q7 · glue of the odd-tree pair charge to G28 `OddTariff` (the price obligation of an
odd-tree / Fourier-Rosser step, `oddCell_price`).

`oddMarks` (Q7) is `oddRemainingMarks` (G28) verbatim; `oddTariff_of_pairs` splits the tariff into
its main Rosser part (height `hm`, other checkers) and the Q7 block charge. -/

namespace LegendreP2.Proofs.Q7
open LegendreP2.Skeleton
open LegendreP2.Proofs.G28 (quotientTotal OddTariff oddRemainingMarks)
noncomputable section

theorem oddMarks_eq (k : Greaves) (q : ℕ) (M : ℝ) : oddMarks k q M = oddRemainingMarks k q M := rfl

theorem oddTariff_of_pairs (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hiL : ℚ}
    {B : PairBlock} (hck : B.check r hiL = true) (hkind : B.kind = .odd) (lev cut : ℚ)
    (hcut : B.cut = min cut (lev/3)) (s : AbelStep) (hm : ℚ)
    (hsub : B.pq.t ≤ s.lo ∧ s.hi ≤ B.pq.t1)
    (hmain : OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q:ℝ) →
      ((r.kernel n).W - (r.kernel n).w q) * (((1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ))) *
        tagMean hybridC 463181 (r.cut n cut)
          (fun t => densityMain .upper (oddPrimes (r.cut n cut)) t (r.cut n lev))) ≤
        r.unitMass n * hm / q)
    (hsum : hm + B.claim ≤ s.height) : OddTariff r s lev cut := by
  intro n hn hc q hq hlo
  have F := PairBlock.facts hck
  have hr := RowFacts.of_check F hn hc
  obtain ⟨hstop, pp⟩ := Nat.mem_primesBelow.mp hq
  have hqhi : (q:ℝ) < r.cut n s.hi := Nat.lt_ceil.mp hstop
  have hqt : r.cut n B.pq.t ≤ q := (cut_mono r n hr.base hsub.1).trans hlo
  have hqt1 : (q:ℝ) < r.cut n B.pq.t1 := hqhi.trans_le (cut_mono r n hr.base hsub.2)
  have pair := oddPairs_le pe hck hkind hn hc q pp hqt hqt1
  rw [hcut, oddMarks_eq] at pair
  have main := hmain n hn hc q hq hlo
  have hq' : (0:ℝ) < q := by exact_mod_cast pp.pos
  have hum : 0 ≤ r.unitMass n := by
    rw [unitMass_eq]
    have hδ : (r.delta:ℝ) ≤ 1/2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr F.delta.2; push_cast at h; exact h
    have : (0:ℝ) ≤ 1 - r.delta := by linarith
    exact div_nonneg (by positivity) hr.ell_pos.le
  have hs : ((hm + B.claim : ℚ) : ℝ) ≤ s.height := by exact_mod_cast hsum
  push_cast at hs
  dsimp only
  calc _ ≤ r.unitMass n * hm / q + r.unitMass n * B.claim / q := add_le_add main pair
    _ = r.unitMass n * (hm + B.claim) / q := by ring
    _ ≤ r.unitMass n * s.height / q := by
      apply div_le_div_of_nonneg_right _ hq'.le
      exact mul_le_mul_of_nonneg_left hs hum

end
end LegendreP2.Proofs.Q7
