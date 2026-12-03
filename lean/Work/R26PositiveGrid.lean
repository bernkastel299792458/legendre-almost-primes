import LegendreP2.Primes.FiniteGridStart
import Mertens.Anchor

namespace SignedFirst
open LegendreP2 LegendreP2.Primes

def mUpper : ℚ := 261497232/1000000000

def lowerMesh (a b : GridPoint) (c : ℚ) : GridTree → Bool
  | .leaf => decide (c ≤ a.hLo-b.dHi-mUpper)
  | .split m l r => lowerMesh a m c l && lowerMesh m b c r

theorem lower_mesh_sound (t : GridTree) (a b : GridPoint) (c : ℚ)
    (checked : t.check (5/2) a b = true) (lower : lowerMesh a b c t = true)
    (sa : a.State) (x : ℝ) (hx : (a.x:ℝ) ≤ x) (hy : x ≤ (b.x:ℝ)) :
    (c:ℝ) ≤ Hleft x - Real.log (Real.log x) - mertensConstant := by
  induction t generalizing a b with
  | leaf =>
    have sb := (GridTree.sound .leaf a b _ checked sa).1
    have ah := (GridPoint.h_bounds sa).1
    have aa : (1:ℝ) < a.x := by exact_mod_cast (show 1<a.x by have := sa.bounds.1; omega)
    have ax : (1:ℝ) < x := aa.trans_le hx
    have mx : Hleft (a.x:ℝ) ≤ Hleft x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hpa,pp⟩ := (mem_primesLT_real (by positivity : 0 ≤ (a.x:ℝ))).mp hp
      exact (mem_primesLT_real (by linarith : 0 ≤ x)).mpr ⟨hpa.trans_le hx,pp⟩
    have lx := Real.log_le_log (Real.log_pos ax) (Real.log_le_log (by linarith) hy)
    have ld := sb.logs.2.2.2
    have mm : mertensConstant ≤ (mUpper:ℝ) := by
      simpa [mUpper] using DusartWork.mertensNumerical.2
    have rat : c ≤ a.hLo-b.dHi-mUpper := of_decide_eq_true lower
    have real : (c:ℝ) ≤ (a.hLo:ℝ)-(b.dHi:ℝ)-(mUpper:ℝ) := by exact_mod_cast rat
    linarith only [ah,mx,lx,ld,mm,real]
  | split m l r il ir =>
    simp only [GridTree.check,Bool.and_eq_true] at checked
    simp only [lowerMesh,Bool.and_eq_true] at lower
    by_cases h : x ≤ (m.x:ℝ)
    · exact il a m checked.1 lower.1 sa hx h
    · exact ir m b checked.2 lower.2 (l.sound a m _ checked.1 sa).1 (le_of_not_ge h) hy

#print axioms lower_mesh_sound
end SignedFirst
