import SmoothPrices.Envelope
import SmoothPrices.Scalar
import OddPricing
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
def stretch (r : BandRow) := {r with lo:=325, hi:=some 565, grant:=envelope.grant,cost:=envelope.cost}
def Scope (r : BandRow) := ∀ n : ℕ, r.Contains (logX n) → (stretch r).Contains (logX n)
theorem windowScope {l h g c : ℚ} (left : 325≤l) (right : h≤565) : Scope (window l h g c) :=
  fun _ hc=>inside left right hc
theorem windowShape (l h g c : ℚ) : stretch (window l h g c)=envelope := rfl
theorem squareTariff (pe : LegendreInputs.PrimeEstimates) {r : BandRow} (scope : Scope r)
    {B : PairBlock} (hck : B.check (stretch r) 565 = true) (rad g d I : ℚ)
    (hkind : B.kind = .square rad g d I)
    (hGram : ∀ ℓ : ℝ, ((ellLo (stretch r) : ℚ) : ℝ) ≤ ℓ →
      (g:ℝ)*ℓ + d ≤ gram (gramSupport (Real.exp (rad*ℓ)) (Real.exp (B.cut*ℓ))))
    (valid : OnRow r fun n => (r.kernel n).Valid) (s : AbelStep) (hm : ℚ)
    (hsub : B.pq.t ≤ s.lo ∧ s.hi ≤ B.pq.t1)
    (hmain : OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi), r.cut n s.lo ≤ (q:ℝ) →
      ((r.kernel n).W - (r.kernel n).w q) * (((1-(r.delta:ℝ))*(2*n)/q) *
        (1/gram (gramSupport (r.cut n rad) (r.cut n B.cut)))) ≤ r.unitMass n * hm / q)
    (hsum : hm + B.claim ≤ s.height) : G28.SquareTariff r s rad B.cut := by
  intro n hn hc q hq hlo
  have F := PairBlock.facts hck
  have hr := RowFacts.of_check F hn (scope n hc)
  obtain ⟨hstop, pp⟩ := Nat.mem_primesBelow.mp hq
  have hqhi : (q:ℝ) < r.cut n s.hi := Nat.lt_ceil.mp hstop
  have hqt : r.cut n B.pq.t ≤ q := (cut_mono r n hr.base hsub.1).trans hlo
  have hqt1 : (q:ℝ) < r.cut n B.pq.t1 := hqhi.trans_le (cut_mono r n hr.base hsub.2)
  have pair := squarePairs_le pe hck rad g d I hkind hGram hn (scope n hc) (valid n hn hc) q pp hqt hqt1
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


theorem oddTariff (pe : LegendreInputs.PrimeEstimates) {r : BandRow} (scope : Scope r)
    {B : PairBlock} (hck : B.check (stretch r) 565 = true) (hkind : B.kind = .odd) (lev cut : ℚ)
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
  have hr := RowFacts.of_check F hn (scope n hc)
  obtain ⟨hstop, pp⟩ := Nat.mem_primesBelow.mp hq
  have hqhi : (q:ℝ) < r.cut n s.hi := Nat.lt_ceil.mp hstop
  have hqt : r.cut n B.pq.t ≤ q := (cut_mono r n hr.base hsub.1).trans hlo
  have hqt1 : (q:ℝ) < r.cut n B.pq.t1 := hqhi.trans_le (cut_mono r n hr.base hsub.2)
  have pair := oddPairs_le pe hck hkind hn (scope n hc) q pp hqt hqt1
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

#print axioms squareTariff
#print axioms oddTariff
end
end K1Next.SmoothPrices
