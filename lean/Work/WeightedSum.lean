import LinearTree
import LegendreP2.Proofs.G24.PrimePrefix

namespace LegendreP2.Proofs.S9Weighted
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval Finset
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Band where
  a : ℕ
  b : ℕ
  count : ℕ
  low : ℚ
  high : ℚ
  deriving Repr

def Band.check (v : Band) : Bool :=
  decide (2 ≤ v.a ∧ v.a < v.b ∧ (expPoint 16 v.low).hi ≤ (v.a:ℚ) ∧
    ((v.b-1:ℕ):ℚ) ≤ (expPoint 16 v.high).lo) &&
    G24.primePrefixStep v.a 0 v.b v.count

theorem Band.facts {v : Band} (h : v.check = true) :
    2 ≤ v.a ∧ v.a < v.b ∧ (v.low:ℝ) ≤ Real.log v.a ∧ Real.log (v.b-1:ℕ) ≤ (v.high:ℝ) ∧
    ((Nat.primesLE (v.b-1)).filter (v.a ≤ ·)).card ≤ v.count := by
  simp only [Band.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b,lo,hi⟩,step⟩ := h
  have down := (expPoint_sound 16 v.low).2.trans ((Rat.cast_le (K := ℝ)).mpr lo)
  have up := ((Rat.cast_le (K := ℝ)).mpr hi).trans (expPoint_sound 16 v.high).1
  push_cast only [Rat.cast_natCast] at down up
  have ap : 0 < v.b-1 := by omega
  refine ⟨a,b,by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) down,
    by simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr ap) up,?_⟩
  have sh : G24.primePrefixStep v.a (G24.primePrefix v.a) v.b (G24.primePrefix v.a+v.count) = true := by
    unfold G24.primePrefixStep at step ⊢
    obtain ⟨ba,span,cf⟩ := of_decide_eq_true step
    exact decide_eq_true ⟨ba,span,by simpa only [zero_add] using congrArg (G24.primePrefix v.a+·) cf⟩
  have delta := G24.primePrefixStep_sound rfl sh
  have bound := G24.primeBand_card_le v.a (v.b-1)
  rw [show v.b-1+1=v.b by omega] at bound
  omega

def chain (P : ℕ) : ℕ → List Band → Bool
  | first, [] => decide (first=P)
  | first, v::rest => decide (v.a=first) && chain P v.b rest

theorem sum_bands (bs : List Band) (P m : ℕ) (series : chain P m bs = true)
    (ok : ∀ v ∈ bs, v.check = true) (A : Finset ℕ) (f : ℕ → ℝ) (cost : Band → ℝ)
    (X : ℝ) (xp : 0 ≤ X) (pp : ∀ p ∈ A, p.Prime) (lower : ∀ p ∈ A, m ≤ p)
    (tail : ∀ p ∈ A, P ≤ p → f p = 0)
    (each : ∀ v ∈ bs, 0 ≤ cost v ∧ ∀ p ∈ A, v.a ≤ p → p < v.b → f p ≤ X*cost v) :
    ∑ p ∈ A, f p ≤ X*(bs.map (fun v => (v.count:ℝ)*cost v)).sum := by
  classical
  induction bs generalizing m A with
  | nil =>
    have me : m=P := of_decide_eq_true series
    subst m
    simpa using (show ∑ p ∈ A, f p ≤ 0 from le_of_eq (Finset.sum_eq_zero fun p hp => tail p hp (lower p hp)))
  | cons v vs ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at series
    obtain ⟨ma,rest⟩ := series
    obtain ⟨_,_,_,_,cap⟩ := v.facts (ok v List.mem_cons_self)
    let left := A.filter (· < v.b)
    let right := A.filter (fun p => ¬p < v.b)
    have sub : left ⊆ (Nat.primesLE (v.b-1)).filter (v.a ≤ ·) := by
      intro p hh
      obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pp p hm⟩,ma ▸ lower p hm⟩
    have count : left.card ≤ v.count := (Finset.card_le_card sub).trans cap
    obtain ⟨nonneg,bound⟩ := each v List.mem_cons_self
    have byLeft : ∑ p ∈ left, f p ≤ X*((v.count:ℝ)*cost v) := by
      calc
        _ ≤ ∑ _p ∈ left, X*cost v := Finset.sum_le_sum fun p hp => by
          obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hp
          exact bound p hm (ma ▸ lower p hm) hb
        _ = (left.card:ℝ)*(X*cost v) := by simp
        _ ≤ (v.count:ℝ)*(X*cost v) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (mul_nonneg xp nonneg)
        _ = _ := by ring
    have byRight := ih v.b rest (fun b h => ok b (List.mem_cons_of_mem _ h)) right
      (fun p hp => pp p (Finset.mem_filter.mp hp).1) (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp => tail p (Finset.mem_filter.mp hp).1)
      (fun b hb => ⟨(each b (List.mem_cons_of_mem _ hb)).1, fun p hp => (each b (List.mem_cons_of_mem _ hb)).2 p (Finset.mem_filter.mp hp).1⟩)
    rw [← Finset.sum_filter_add_sum_filter_not A (· < v.b)]
    exact (add_le_add byLeft byRight).trans_eq (by simp [mul_add])

#print axioms sum_bands
end LegendreP2.Proofs.S9Weighted
