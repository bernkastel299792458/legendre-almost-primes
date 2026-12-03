import LegendreP2.Skeleton.BandsTasks

/-! U2t, S5 §§1–2. Combine certified prices on adjoining closed subintervals
without changing any parameter of the original negative receipt. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton

def wheelSubrow (r : BandRow) (a b : ℚ) : BandRow := {r with lo := a, hi := some b}

theorem wheelSubrow_degree (r : BandRow) (a b : ℚ) (valid : r.Admissible)
    (degree : r.DegreeOK) (lo : r.lo ≤ a) : (wheelSubrow r a b).DegreeOK := by
  have increasing := (Rat.cast_le (K:=ℝ)).mpr lo
  have eps : (0 : ℝ) ≤ r.eps := by exact_mod_cast valid.2.2.1.le
  change 2 * Real.exp (-(a : ℝ)/2) < (r.eps : ℝ) * a
  refine lt_of_le_of_lt ?_ (degree.trans_le (mul_le_mul_of_nonneg_left increasing eps))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith only [increasing])

theorem wheelSubrow_join (r : BandRow) (a mid b : ℚ) (j : BlockJob) (s : AbelStep)
    (left : PrimeHeightJob (wheelSubrow r a mid) j s)
    (right : PrimeHeightJob (wheelSubrow r mid b) j s) :
    PrimeHeightJob (wheelSubrow r a b) j s := by
  intro n hn hc
  have lower : (a : ℝ) ≤ logX n := hc.1
  have upper : logX n ≤ (b : ℝ) := hc.2 b (by simp [wheelSubrow])
  by_cases side : logX n ≤ (mid : ℝ)
  · exact left n hn ⟨lower, by simpa [wheelSubrow] using side⟩
  · exact right n hn ⟨le_of_not_ge side, by simpa [wheelSubrow] using upper⟩

theorem wheelSubrow_original (r : BandRow) (top : ℚ) (j : BlockJob) (s : AbelStep)
    (stop : r.hi = some top) (paid : PrimeHeightJob (wheelSubrow r r.lo top) j s) :
    PrimeHeightJob r j s := by
  have eq : wheelSubrow r r.lo top = r := by cases r; simp_all [wheelSubrow]
  exact eq ▸ paid

#print axioms wheelSubrow_join
end LegendreP2.Proofs.H28
