import LegendreP2.Proofs.K3.GramK3
import LegendreP2.Interval.Exp

namespace K1Next.SmoothPrices.RealGram
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem full_mono {a b : ℝ} (h : a≤b) : gram (gramSupport a a)≤gram (gramSupport b b) := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  simp only [gramSupport,mem_filter,mem_range,Nat.lt_ceil] at hd ⊢
  exact ⟨hd.1.trans_le h,hd.2.1,hd.2.2.1,fun p pp => (hd.2.2.2 p pp).trans_le h⟩

def anchor (u v : ℕ) : Bool :=
  decide (0<u ∧ (v:ℚ)≤u*(expPoint 12 (K3.GramK3.bonus3 u-1.22)).lo)

theorem onAnchor {u v : ℕ} (check : anchor u v=true) {R : ℝ}
    (left : (u:ℝ)≤R) (right : R≤(v:ℝ)) : Real.log R+1.22≤gram (gramSupport R R) := by
  obtain ⟨up,cap⟩ := of_decide_eq_true check
  have positive : 0<(u:ℝ) := Nat.cast_pos.mpr up
  have x := (expPoint_sound 12 (K3.GramK3.bonus3 u-1.22)).1
  have c := (Rat.cast_le (K:=ℝ)).mpr cap
  push_cast at c x
  have ratio : R/u≤Real.exp ((K3.GramK3.bonus3 u:ℝ)-1.22) :=
    (div_le_iff₀ positive).mpr (by simpa only [mul_comm] using right.trans (c.trans (mul_le_mul_of_nonneg_left x positive.le)))
  have log := (Real.log_le_iff_le_exp (div_pos (positive.trans_le left) positive)).mpr ratio
  rw [Real.log_div (positive.trans_le left).ne' positive.ne'] at log
  exact (by linarith only [log] : Real.log R + 1.22≤Real.log u + (K3.GramK3.bonus3 u:ℝ)).trans
    ((K3.GramK3.gramBound3 u up).trans (full_mono left))

def chain (u : ℕ) : List ℕ→Bool
  | [] => decide (5000≤u)
  | v::vs => anchor u v && chain v vs

theorem chain_sound (u : ℕ) (vs : List ℕ) (ok : chain u vs=true) (R : ℝ) (left : (u:ℝ)≤R) :
    Real.log R+1.22≤gram (gramSupport R R) := by
  induction vs generalizing u with
  | nil =>
    have h : 5000≤u := of_decide_eq_true ok
    have g := K2.GramFloorA.five R ((by exact_mod_cast h : (5000:ℝ)≤u).trans left)
    linarith
  | cons v vs ih =>
    obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total R (v:ℝ) with h|h
    · exact onAnchor ha left h
    · exact ih v hc h

def anchors : List ℕ := [550,605,666,732,805,886,974,1072,1179,1297,1427,1569,1726,
  1899,2089,2297,2527,2780,3058,3364,3700,4070,4477,4925,5000]
theorem checked : chain 500 anchors=true := by decide +kernel
theorem floor500 (R : ℝ) (lo : 500≤R) : Real.log R+1.22≤gram (gramSupport R R) :=
  chain_sound 500 anchors checked R lo
#print axioms floor500
end
end K1Next.SmoothPrices.RealGram
