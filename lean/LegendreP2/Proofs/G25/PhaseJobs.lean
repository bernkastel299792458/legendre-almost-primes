import LegendreP2.Proofs.G25.Negative
import LegendreP2.Proofs.G25.SquarePrice
import LegendreP2.Proofs.G25.PairPrice

/-! S9 §5. Three independently checkable estimates for a selected
phase-square cell. All three use the same two radii, amplitude and prices.
The pair price is for the trapezoid in the original n-window at p*q. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

structure PhasePrices where
  amplitude : ℕ → ℕ → ℝ
  phase : ℕ → ℕ → ℝ
  pair : ℕ → ℕ → ℕ → ℝ

def PhaseErrorJob (r : BandRow) (e : AbelStep) (a c : ℚ) (t : PhasePrices) : Prop :=
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q, InCell r n e q →
    squarePhase r n q (gramSupport (r.cut n a) (r.cut n c)) ≤ t.phase n q

def PairCountJob (r : BandRow) (e : AbelStep) (a c : ℚ) (t : PhasePrices) : Prop :=
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q, InCell r n e q →
    let k := r.kernel n
    let S := gramSupport (r.cut n a) (r.cut n c)
    ∀ p ∈ pairSupport k S q, 0 < pairCoeff k S (t.amplitude n q) p →
      quotientMass r n (p*q) (fun v => siftIndicator v q) ≤ t.pair n q p

def PhaseBudgetJob (r : BandRow) (e : AbelStep) (a c : ℚ) (t : PhasePrices) : Prop :=
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q, InCell r n e q →
    let k := r.kernel n
    let S := gramSupport (r.cut n a) (r.cut n c)
    let K := t.amplitude n q
    k.W-k.w q ≤ K ∧
      K * (((1-(r.delta:ℝ))*(2*n)/q) / gram S + t.phase n q) +
        ∑ p ∈ pairSupport k S q, pairCoeff k S K p * t.pair n q p ≤
          r.unitMass n * e.height / q

theorem phaseCellJob_of_prices (sq : SelbergAPI) (r : BandRow) (e : AbelStep)
    (a c : ℚ) (t : PhasePrices)
    (errors : PhaseErrorJob r e a c t) (pairs : PairCountJob r e a c t)
    (budget : PhaseBudgetJob r e a c t)
    (delta : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (domain : ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q, InCell r n e q →
      (r.kernel n).Valid ∧ (q:ℝ) < (r.kernel n).y ∧ 1 < r.cut n a) :
    PhaseCellJob r e a c := by
  intro n hn hc q hq
  let k := r.kernel n
  let S := gramSupport (r.cut n a) (r.cut n c)
  let K := t.amplitude n q
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hq.1)
  obtain ⟨hk,hy,hR⟩ := domain n hn hc q hq
  obtain ⟨hK,ht⟩ := budget n hn hc q hq
  have hKn : 0 ≤ K := (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W)).trans hK
  refine ⟨K, _, _, hK, squarePart_le_budget sq r n q hn hp.pos delta
    _ _ K (t.phase n q) _ hR hKn (errors n hn hc q hq) le_rfl, ?_, ht⟩
  rw [residualPairs_price r n q hp.pos hk hy _ _ K hK]
  apply sum_le_sum
  intro p hmem
  rcases (le_max_left 0 _ : 0 ≤ pairCoeff k S K p).lt_or_eq with h | h
  · exact mul_le_mul_of_nonneg_left (pairs n hn hc q hq p hmem h) h.le
  · change 0 = pairCoeff k S K p at h
    change pairCoeff k S K p * _ ≤ pairCoeff k S K p * _
    rw [← h, zero_mul, zero_mul]

/-- The finite data and the admissible row already prove the domain
conditions. Row workers supply only the three prices above. -/
theorem rowSquareJob_of_prices (table : type_of% lowTableChecks) (sq : SelbergAPI) (geom : type_of% band_geometry)
    (degree : type_of% degreeOK_of_test) (i : Fin 38) (ck : RowCheck i)
    (jobs : ∀ code ∈ (packedRow i).codes, recipeNumber code ≠ 0 →
      ¬ ShortCell (frozenRow i).band (rowStep i code) →
      ∀ a c, (packedRow i).squareRadii code = some (a,c) →
      let r := (frozenRow i).band
      let e := rowStep i code
      ∃ t, PhaseErrorJob r e a c t ∧ PairCountJob r e a c t ∧ PhaseBudgetJob r e a c t) :
    RowSquareJob i := by
  intro code hm hw hlong a c heq
  obtain ⟨t, herr, hpair, hbudget⟩ := jobs code hm hw hlong a c heq
  let r := (frozenRow i).band
  have tab := table (frozenRow i) (List.getElem_mem ..)
  obtain ⟨_,_,_,hd,hhalf,_⟩ := tab.1
  apply phaseCellJob_of_prices sq r _ a c t herr hpair hbudget
  · refine ⟨Rat.cast_nonneg.mpr hd, ?_⟩
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hhalf
  · intro n hn hc q hq
    obtain ⟨hk,_,_⟩ := geom r n hn hc tab.1 (degree _ _ tab.2.1)
    have hy := (cell_outer_domain _ _ n q code ck hm hk hq.1 hq.2).2
    obtain ⟨a',c',hs,hfit⟩ := radius_of_check (frozen_radius_check i) code hm hw
    rw [heq] at hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact ⟨hk,hy,(cell_square_domain _ _ n q code a c hk hq.1 hq.2 hfit).1⟩

end
end LegendreP2.Proofs.G25
