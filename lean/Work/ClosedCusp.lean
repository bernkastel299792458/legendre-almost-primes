import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! A Peano-kernel certificate for the three-branch smoothed Fourier cusp sum. -/
namespace ClosedCusp
open Set Real Filter
open scoped BigOperators Topology

noncomputable section

def kernel (j x : ℝ) : ℝ := (x-j)*(j+1-x)/2

theorem kernel_bounds {j x : ℝ} (lo : j ≤ x) (hi : x ≤ j+1) :
    0 ≤ kernel j x ∧ kernel j x ≤ 1/8 := by
  unfold kernel
  constructor
  · positivity
  · nlinarith [sq_nonneg (x-j-1/2)]

/-- The potential on a single smooth piece. The cutoff at positive curvature
allows us to join this potential at a downward derivative jump. -/
def potential (j : ℝ) (f df F H : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x-j-1/2)*f x + kernel j x * df x - F x - H x/8

theorem potential_deriv {j x : ℝ} {f df F H : ℝ → ℝ} {ddf dh : ℝ}
    (hf : HasDerivAt f (df x) x) (hd : HasDerivAt df ddf x)
    (hF : HasDerivAt F (f x) x) (hH : HasDerivAt H dh x) :
    HasDerivAt (potential j f df F H) (kernel j x * ddf - dh/8) x := by
  unfold potential kernel
  convert ((((((hasDerivAt_id x).sub_const j).sub_const (1/2)).mul hf).add
    (((((hasDerivAt_id x).sub_const j).mul ((hasDerivAt_const x (j+1)).sub (hasDerivAt_id x))).div_const 2).mul hd)).sub hF).sub
    (hH.div_const 8) using 1 <;> first | (ext y; simp <;> ring) | (simp <;> ring)

theorem potential_le {j a b : ℝ} {f df F H : ℝ → ℝ} {dd dh : ℝ → ℝ}
    (ja : j ≤ a) (ab : a ≤ b) (bj : b ≤ j+1)
    (hp : ∀ x ∈ Icc a b, HasDerivAt f (df x) x ∧ HasDerivAt df (dd x) x ∧
      HasDerivAt F (f x) x ∧ HasDerivAt H (dh x) x)
    (hc : ∀ x ∈ Icc a b, 0 ≤ dh x ∧ dd x ≤ dh x) :
    potential j f df F H b ≤ potential j f df F H a := by
  have der x (hx : x ∈ Icc a b) := potential_deriv (j:=j) (hp x hx).1
    (hp x hx).2.1 (hp x hx).2.2.1 (hp x hx).2.2.2
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => kernel j x * dd x - dh x/8)
    (convex_Icc a b) (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt) _ ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab
  intro x hx
  have hx' : x ∈ Icc a b := interior_subset hx
  obtain ⟨k0,k8⟩ := kernel_bounds (ja.trans hx'.1) (hx'.2.trans bj)
  obtain ⟨h0,h1⟩ := hc x hx'
  nlinarith [mul_nonneg k0 (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr k8) h0]

/-- A finite partition into smooth pieces may have an arbitrary real breakpoint.
The values at the join may jump downwards. -/
theorem join {a b c : ℝ} {p q : ℝ → ℝ} (ab : a ≤ b)
    (left : ∀ u v, a ≤ u → u ≤ v → v ≤ b → v ≤ c → p v ≤ p u)
    (right : ∀ u v, a ≤ u → u ≤ v → v ≤ b → c ≤ u → q v ≤ q u)
    (atCut : a ≤ c → c ≤ b → q c ≤ p c) :
    (if b ≤ c then p b else q b) ≤ (if a ≤ c then p a else q a) := by
  split_ifs with hb ha ha
  · exact left a b le_rfl ab le_rfl hb
  · exact (ha (ab.trans hb)).elim
  · exact (right c b ha (le_of_not_ge hb) le_rfl le_rfl).trans
      ((atCut ha (le_of_not_ge hb)).trans (left a c le_rfl ha (le_of_not_ge hb) le_rfl))
  · exact right a b le_rfl ab le_rfl (le_of_not_ge ha)

end
end ClosedCusp

