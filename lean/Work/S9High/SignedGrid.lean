import LegendreP2.Primes.FiniteGridStart
import LegendreP2.Proofs.G25.Knots
import Mertens.Anchor

namespace S9Signed
open LegendreP2 LegendreP2.Primes LegendreP2.Primes.GridPoint

def boundsOK (lo hi : ℚ) : GridPoint → GridPoint → GridTree → Bool
  | a, b, .leaf => decide (lo ≤ a.hLo-b.dHi-261497232/1000000000 ∧
      b.hHi-a.dLo-261497200/1000000000 ≤ hi)
  | a, b, .split m l r => boundsOK lo hi a m l && boundsOK lo hi m b r

def enclosure (lo hi : ℚ) (a b : GridPoint) : Prop := a.State → b.State ∧
  ∀ x : ℝ, (a.x:ℝ) ≤ x → x ≤ b.x →
    (lo:ℝ) ≤ Hleft x - Real.log (Real.log x) - mertensConstant ∧
    Hleft x - Real.log (Real.log x) - mertensConstant ≤ (hi:ℝ)

theorem join {lo hi : ℚ} {a m b : GridPoint}
    (left : enclosure lo hi a m) (right : enclosure lo hi m b) : enclosure lo hi a b := by
  intro sa
  obtain ⟨sm,hl⟩ := left sa
  obtain ⟨sb,hr⟩ := right sm
  refine ⟨sb,fun x hx hy => ?_⟩
  by_cases hm : x ≤ m.x
  · exact hl x hx hm
  · exact hr x (le_of_not_ge hm) hy

theorem enclosure_sound (lo hi : ℚ) (a b : GridPoint) (t : GridTree)
    (check : t.check 10 a b = true) (side : boundsOK lo hi a b t = true) :
    enclosure lo hi a b := by
  induction t generalizing a b with
  | leaf =>
    intro sa
    have sb := (GridTree.sound .leaf a b 10 check sa).1
    refine ⟨sb,fun x hx hy => ?_⟩
    have ha : (1:ℝ) < a.x := by exact_mod_cast (show 1<a.x by have := sa.bounds.1; omega)
    have xp := (zero_lt_one.trans ha).trans_le hx
    have hl : Hleft (a.x:ℝ) ≤ Hleft x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hp,prime⟩ := (mem_primesLT_real (by positivity : 0 ≤ (a.x:ℝ))).mp hp
      exact (mem_primesLT_real xp.le).mpr ⟨hp.trans_le hx,prime⟩
    have hr : Hleft x ≤ primeH (b.x:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hp,prime⟩ := (mem_primesLT_real xp.le).mp hp
      exact (mem_primesLE_real (by positivity : 0 ≤ (b.x:ℝ))).mpr ⟨hp.le.trans hy,prime⟩
    have la := Real.log_le_log (Real.log_pos ha) (Real.log_le_log (zero_lt_one.trans ha) hx)
    have lb := Real.log_le_log (Real.log_pos (ha.trans_le hx)) (Real.log_le_log xp hy)
    obtain ⟨h1,h2⟩ := of_decide_eq_true side
    have l1 := (Rat.cast_le (K := ℝ)).mpr h1
    have l2 := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at l1 l2
    constructor
    · linarith only [l1,(h_bounds sa).1,hl,sb.logs.2.2.2,lb,DusartWork.mertensNumerical.2]
    · linarith only [l2,(h_bounds sb).2,hr,sa.logs.2.2.1,la,DusartWork.mertensNumerical.1]
  | split m l r il ir =>
    simp only [GridTree.check,Bool.and_eq_true] at check
    simp only [boundsOK,Bool.and_eq_true] at side
    exact join (il a m check.1 side.1) (ir m b check.2 side.2)

#print axioms enclosure_sound
end S9Signed
