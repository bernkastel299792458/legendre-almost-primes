import Curve194
import LegendreP2.Proofs.H25.Payment

namespace ClosedCusp.LocalFunds
open LegendreP2.Skeleton LegendreP2.Proofs H25
open PositiveReserve

def Debited (r : BandRow) (gain : ℚ) : Prop :=
  ∃ (c : ℚ) (v : OuterPlan), c < r.grant + gain ∧ NegativeRegistration (funded r c gain) v

theorem contains {r : BandRow} {a b : ℚ} {x : ℝ} (lo : r.lo ≤ a)
    (hi : ∀ t ∈ r.hi, b ≤ t) (here : (restrictWindow r a b).Contains x) : r.Contains x := by
  refine ⟨(Rat.cast_le.mpr lo).trans here.1,?_⟩
  intro t ht
  exact (here.2 b (by simp [restrictWindow])).trans (Rat.cast_le.mpr (hi t ht))

theorem credit {r : BandRow} {gain a b : ℚ} {p : PositiveReceipt} (c : Credit r gain p)
    (lo : r.lo ≤ a) (hi : ∀ t ∈ r.hi, b ≤ t) : Credit (restrictWindow r a b) gain p :=
  ⟨c.price,fun n hn h => c.root n hn (contains lo hi h),
    fun n hn h => c.marked n hn (contains lo hi h),fun n hn h => c.bad n hn (contains lo hi h)⟩

theorem geometry {r : BandRow} {a b : ℚ} (ha : r.Admissible)
    (hd : r.DegreeOK) (lo : r.lo ≤ a) :
    (restrictWindow r a b).Admissible ∧ (restrictWindow r a b).DegreeOK := by
  refine ⟨⟨ha.1.trans_le lo,ha.2⟩,?_⟩
  change 2 * Real.exp (-(a:ℝ)/2) < (r.eps:ℝ)*a
  have l : (r.lo:ℝ) ≤ a := Rat.cast_le.mpr lo
  have h : Real.exp (-(a:ℝ)/2) ≤ Real.exp (-(r.lo:ℝ)/2) := Real.exp_le_exp.mpr (by linarith)
  exact ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_lt hd).trans_le
    (mul_le_mul_of_nonneg_left l ((Rat.cast_pos.mpr ha.2.2.1).le))

theorem onWindow {r : BandRow} {gain a b : ℚ} {p : PositiveReceipt} (pe : LegendreInputs.PrimeEstimates)
    (c : Credit r gain p) (ha : r.Admissible) (hd : r.DegreeOK) (lo : r.lo ≤ a)
    (hi : ∀ t ∈ r.hi, b ≤ t) (debit : Debited (restrictWindow r a b) gain)
    (n : ℕ) (hn : 1 ≤ n) (here : (restrictWindow r a b).Contains (logX n)) : Good n := by
  obtain ⟨v,plan,lt,paid⟩ := debit
  have g := geometry (b:=b) ha hd lo
  exact (credit c lo hi).good pe g.1 g.2 v lt plan paid.check paid.price paid.osc n hn here

/-- The two negative plans and prices can differ throughout. The original positive receipt
    supplies its entire gain to each subinterval. -/
theorem split {r : BandRow} {gain m t : ℚ} {p : PositiveReceipt} (pe : LegendreInputs.PrimeEstimates)
    (c : Credit r gain p) (ha : r.Admissible) (hd : r.DegreeOK)
    (top : r.hi=some t) (lm : r.lo ≤ m) (mt : m ≤ t)
    (left : Debited (restrictWindow r r.lo m) gain) (right : Debited (restrictWindow r m t) gain)
    (n : ℕ) (hn : 1 ≤ n) (here : r.Contains (logX n)) : Good n := by
  by_cases h : logX n ≤ (m:ℝ)
  · apply onWindow pe c ha hd le_rfl (fun u hu => ?_) left n hn ⟨here.1,by simpa [restrictWindow] using h⟩
    have eq : u=t := (show t=u by simpa [top] using hu).symm
    simpa only [eq] using mt
  · apply onWindow pe c ha hd lm (fun u hu => ?_) right n hn
      ⟨le_of_not_ge h,by simpa [restrictWindow] using here.2 t (by simp [top])⟩
    have eq : u=t := (show t=u by simpa [top] using hu).symm
    simp only [eq,le_refl]

theorem curve194 (pe : LegendreInputs.PrimeEstimates)
    (left : Debited (restrictWindow Curve194.band 194 196) Curve194.gain)
    (right : Debited (restrictWindow Curve194.band 196 198) Curve194.gain)
    (n : ℕ) (hn : 1 ≤ n) (here : Curve194.old.Contains (logX n)) : Good n :=
  split pe (Curve194.credit pe) (by decide +kernel) Curve194.degree rfl
    (by decide +kernel) (by decide +kernel) left right n hn here

#print axioms split
#print axioms curve194
end ClosedCusp.LocalFunds
