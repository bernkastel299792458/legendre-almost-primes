import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic

/-! S8 bad-square column.  Bound the linear logarithmic price on each of
the eight reduced residue classes modulo 30 by its decreasing integral. -/
namespace LegendreP2.Proofs.H27a
open Finset Real

private noncomputable def density (v x : ℝ) := (log x-v)/x^2
private noncomputable def tail (v x : ℝ) := (log x+1-v)/x

private theorem density_deriv {x : ℝ} (hx : 0 < x) (v : ℝ) :
    HasDerivAt (density v) ((1-2*(log x-v))/x^3) x := by
  convert! (((hasDerivAt_log hx.ne').sub_const v).div
    ((hasDerivAt_id x).pow 2) (by positivity : x^2 ≠ 0)) using 1 <;>
    simp only [Pi.pow_apply, id_eq] <;> field_simp <;> ring

private theorem tail_deriv {x : ℝ} (hx : 0 < x) (v : ℝ) :
    HasDerivAt (tail v) (-density v x) x := by
  convert! ((((hasDerivAt_log hx.ne').add_const 1).sub_const v).div
    (hasDerivAt_id x) hx.ne') using 1 <;>
    simp only [tail, density, id_eq] <;> field_simp <;> ring

private theorem one_class (v : ℝ) (S : Finset ℕ) (a : ℝ)
    (ha : 0 < a) (hv : v+1/2 ≤ log a)
    (hS : ∀ p ∈ S, a+30 ≤ (p : ℝ))
    (hgap : ∀ p ∈ S, ∀ q ∈ S, p < q → p+30 ≤ q) :
    30*(∑ p ∈ S, density v p) ≤ tail v a := by
  induction S using Finset.induction_on_min generalizing a with
  | empty =>
    simp only [sum_empty, mul_zero]
    exact div_nonneg (by linarith) ha.le
  | insert p S hmin ih =>
    have h₁ := hS p (mem_insert_self ..)
    have hap : a < (p : ℝ) := by linarith
    have hp := ha.trans hap
    have rest (q : ℕ) (hq : q ∈ S) : (p:ℝ)+30 ≤ q := by
      exact_mod_cast hgap p (mem_insert_self ..) q (mem_insert_of_mem hq) (hmin q hq)
    have hpair := ih (a := (p:ℝ)) (ha := hp) (hv := hv.trans (log_le_log ha hap.le))
      (hS := rest)
      (hgap := fun q hq r hr => hgap q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    obtain ⟨c, hc, hdrop⟩ := exists_hasDerivAt_eq_slope (tail v) (fun x => -density v x) hap
      (fun x hx => (tail_deriv (ha.trans_le hx.1) v).continuousAt.continuousWithinAt)
      (fun x hx => tail_deriv (ha.trans hx.1) v)
    have hd := (eq_div_iff (sub_ne_zero.mpr hap.ne')).mp hdrop
    have hc0 := ha.trans hc.1
    have hv' := hv.trans (log_le_log ha hc.1.le)
    have hanti : density v p ≤ density v c := by
      apply (antitoneOn_of_hasDerivWithinAt_nonpos (D := Set.Ici a) (f := density v)
        (f' := fun x => (1-2*(log x-v))/x^3) (convex_Ici a)
        (fun x hx => (density_deriv (ha.trans_le hx) v).continuousAt.continuousWithinAt)
        (fun x hx => (density_deriv (ha.trans_le (interior_subset hx)) v).hasDerivWithinAt)
        (fun x hx => div_nonpos_of_nonpos_of_nonneg (by
          have := hv.trans (log_le_log ha (interior_subset hx))
          linarith) (pow_nonneg (ha.trans_le (interior_subset hx)).le 3)))
        hc.1.le hap.le hc.2.le
    have hn : 0 ≤ density v c := div_nonneg (by linarith) (sq_nonneg _)
    rw [sum_insert (fun h => (hmin p h).false), mul_add]
    linarith only [hpair, hd, mul_le_mul_of_nonneg_left hanti (by norm_num : (0:ℝ) ≤ 30),
      mul_le_mul_of_nonneg_right (by linarith : (30:ℝ) ≤ (p:ℝ)-a) hn]

private def residues := (Finset.range 30).filter (·.Coprime 30)

/-- The prime tail carries a factor of eight residue classes, each of spacing thirty. -/
theorem bad_prime_tail (S : Finset ℕ) (A v : ℝ) (ha : 30 < A)
    (hv : v+1/2 ≤ log A) (hS : ∀ p ∈ S, A+30 ≤ (p:ℝ) ∧ p.Prime) :
    (∑ p ∈ S, (log p-v)/(p:ℝ)^2) ≤ (8/30)*((log A+1-v)/A) := by
  have hmap (p) (hp : p ∈ S) : p%30 ∈ residues := by
    have hgt : 30 < p := by exact_mod_cast (by linarith [(hS p hp).1] : (30:ℝ) < p)
    have cop := (hS p hp).2.coprime_iff_not_dvd.mpr
      (fun hd => Nat.not_le_of_lt hgt (Nat.le_of_dvd (by decide) hd))
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd (p%30) 30 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact cop
  have cls (j : ℕ) :
      30*(∑ p ∈ S.filter (fun p => p%30=j), density v p) ≤ tail v A := by
    apply one_class v _ A (by linarith) hv
    · intro p hp
      exact (hS p (mem_filter.mp hp).1).1
    · intro p hp q hq hpq
      have := (mem_filter.mp hp).2
      have := (mem_filter.mp hq).2
      omega
  have h := Finset.sum_le_sum (s := residues) (fun j _ => cls j)
  rw [← Finset.mul_sum, sum_fiberwise_of_maps_to hmap, sum_const, nsmul_eq_mul] at h
  have hn : residues.card = 8 := by decide
  rw [hn] at h
  change (∑ p ∈ S, density v p) ≤ (8/30)*tail v A
  norm_num at h
  linarith

end LegendreP2.Proofs.H27a
