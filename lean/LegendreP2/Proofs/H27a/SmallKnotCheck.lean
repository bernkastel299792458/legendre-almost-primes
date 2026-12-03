import LegendreP2.Primes.FiniteGrid
import LegendreP2.Proofs.G03.FiniteRecip
import LegendreP2.Proofs.G03.Bridge

/-! S8 marked Abel knots. Preserve the sign of the strict harmonic prefix
error on each closed interval, including jumps at the two ends. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Primes

private def scale (i : ℤ) : ℚ := (i:ℚ)/10^8

/-- Strict harmonic sum at the integral right boundary, rounded upwards. -/
private def strictUpper (b : GridPoint) : ℚ := ((b.h+b.x:ℕ):ℚ)/gridScale

private theorem strictUpper_sound (b : GridPoint) (h : b.State) :
    Hleft b.x ≤ (strictUpper b:ℝ) := by
  have hb := h.bounds
  have hc := (fixedBlock_primeH (q:=gridScale) (b:=1510) (n:=b.x-1)
    (by decide) (by omega)).2
  have hx : b.x-1+1=b.x := by omega
  have hp := h.prefix_eq
  unfold GridPoint.Prefix at hp
  rw [hx, bridgeMask_eq, hp] at hc
  have eqn : Hleft b.x = primeH (b.x-1:ℕ) := by
    unfold Hleft primeH
    congr 1
    ext p
    rw [mem_primesLT_real (by positivity), mem_primesLE_real (by positivity)]
    have eq : ((p:ℝ) < b.x) ↔ (p:ℝ) ≤ (b.x-1:ℕ) := by
      constructor <;> intro hh <;> norm_cast at hh ⊢ <;> omega
    rw [eq]
  rw [eqn]
  unfold strictUpper
  push_cast
  rw [le_div_iff₀ (by norm_num [gridScale])]
  simpa only [mul_comm] using hc

def KnotClaim (a b : ℕ) (l u : ℤ) : Prop := ∀ x : ℝ, (a:ℝ) ≤ x → x ≤ (b:ℝ) →
  (scale l:ℝ) ≤ LegendreInputs.Hleft x - LegendreInputs.center x ∧
  LegendreInputs.Hleft x - LegendreInputs.center x ≤ (scale u:ℝ)

private theorem edge_claim (a b : GridPoint) (sa : a.State) (sb : b.State) (l u : ℤ)
    (hlo : scale l ≤ a.hLo-b.dHi-gridMHi)
    (hhi : strictUpper b-a.dLo-gridMLo ≤ scale u) : KnotClaim a.x b.x l u := by
  intro x hl hr
  rw [G03.error_eq]
  have ha := sa.bounds.1
  have h₀ : (1:ℝ) < a.x := by exact_mod_cast (show 1 < a.x by omega)
  have hx := (zero_lt_one.trans h₀).trans_le hl
  have mono {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) : Hleft y ≤ Hleft z := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hlt,hp⟩ := (mem_primesLT_real hy).mp hp
      exact (mem_primesLT_real (hy.trans h)).mpr ⟨hlt.trans_le h, hp⟩
    · intros; positivity
  have lm := (GridPoint.h_bounds sa).1.trans (mono (by positivity) hl)
  have um := (mono hx.le hr).trans (strictUpper_sound b sb)
  have llog := sa.logs.2.2.1.trans
    (Real.log_le_log (Real.log_pos h₀) (Real.log_le_log (zero_lt_one.trans h₀) hl))
  have ulog := (Real.log_le_log (Real.log_pos (h₀.trans_le hl)) (Real.log_le_log hx hr)).trans
    sb.logs.2.2.2
  have hM₁ : (gridMLo:ℝ) ≤ mertensConstant := by simpa [gridMLo] using G03.mertens_bounds.1
  have hM₂ : mertensConstant ≤ (gridMHi:ℝ) := by simpa [gridMHi] using G03.mertens_bounds.2
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hlo
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hhi
  push_cast only [Rat.cast_sub] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,lm,um,llog,ulog,hM₁,hM₂]

inductive KnotTree where
  | leaf (lower upper : ℤ)
  | split (m : GridPoint) (left right : KnotTree)

def KnotTree.check (a b : GridPoint) : KnotTree → Bool
  | .leaf l u => edgeOK a b 10000 &&
      decide (scale l ≤ a.hLo-b.dHi-gridMHi ∧ strictUpper b-a.dLo-gridMLo ≤ scale u)
  | .split m left right => left.check a m && right.check m b

def KnotTree.lookup (a b : ℕ) : KnotTree → ℤ × ℤ
  | .leaf l u => (l,u)
  | .split m left right =>
      if b ≤ m.x then left.lookup a b else if m.x ≤ a then right.lookup a b
      else (min (left.lookup a b).1 (right.lookup a b).1,
            max (left.lookup a b).2 (right.lookup a b).2)

def KnotTree.logLookup (lo hi : ℚ) : KnotTree → ℤ × ℤ
  | .leaf l u => (l,u)
  | .split m left right =>
      if hi ≤ m.lLo then left.logLookup lo hi else if m.lHi ≤ lo then right.logLookup lo hi
      else (min (left.logLookup lo hi).1 (right.logLookup lo hi).1,
            max (left.logLookup lo hi).2 (right.logLookup lo hi).2)

def KnotTree.Sound (tree : KnotTree) (a b : GridPoint) : Prop :=
  a.State → b.State ∧ (∀ lo hi : ℕ, ∀ x : ℝ, (a.x:ℝ) ≤ x → x ≤ b.x →
    (lo:ℝ) ≤ x → x ≤ hi →
    (scale (tree.lookup lo hi).1:ℝ) ≤ LegendreInputs.Hleft x - LegendreInputs.center x ∧
    LegendreInputs.Hleft x - LegendreInputs.center x ≤ (scale (tree.lookup lo hi).2:ℝ)) ∧
    ∀ lo hi : ℚ, ∀ x : ℝ, (a.x:ℝ) ≤ x → x ≤ b.x →
    (lo:ℝ) ≤ Real.log x → Real.log x ≤ (hi:ℝ) →
    (scale (tree.logLookup lo hi).1:ℝ) ≤ LegendreInputs.Hleft x - LegendreInputs.center x ∧
    LegendreInputs.Hleft x - LegendreInputs.center x ≤ (scale (tree.logLookup lo hi).2:ℝ)

private theorem scale_mono {i j : ℤ} (h : i ≤ j) : (scale i:ℝ) ≤ (scale j:ℝ) := by
  unfold scale
  push_cast
  gcongr

theorem KnotTree.combine {a b m : GridPoint} {left right : KnotTree}
    (hl : left.Sound a m) (hr : right.Sound m b) : (.split m left right : KnotTree).Sound a b := by
  intro sa
  obtain ⟨sm,hs₁,hl₁⟩ := hl sa
  obtain ⟨sb,hs₂,hl₂⟩ := hr sm
  refine ⟨sb, ?_, ?_⟩
  · intro lo hi x hax hxb hlo hhi
    simp only [lookup]
    split_ifs with h₁ h₂
    · exact hs₁ lo hi x hax (hhi.trans (Nat.cast_le.mpr h₁)) hlo hhi
    · exact hs₂ lo hi x ((Nat.cast_le.mpr h₂).trans hlo) hxb hlo hhi
    · by_cases h : x ≤ (m.x:ℝ)
      · have hp := hs₁ lo hi x hax h hlo hhi
        exact ⟨(scale_mono (min_le_left ..)).trans hp.1, hp.2.trans (scale_mono (le_max_left ..))⟩
      · have hp := hs₂ lo hi x (le_of_not_ge h) hxb hlo hhi
        exact ⟨(scale_mono (min_le_right ..)).trans hp.1, hp.2.trans (scale_mono (le_max_right ..))⟩
  · intro lo hi x hax hxb hlo hhi
    have hx := (Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < a.x by have := sa.bounds.1; omega)).trans_le hax
    have hm := Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < m.x by have := sm.bounds.1; omega)
    simp only [logLookup]
    split_ifs with h₁ h₂
    · have cap := hhi.trans (((Rat.cast_le (K:=ℝ)).mpr h₁).trans sm.logs.1)
      exact hl₁ lo hi x hax ((Real.log_le_log_iff hx hm).mp cap) hlo hhi
    · have cap := sm.logs.2.1.trans (((Rat.cast_le (K:=ℝ)).mpr h₂).trans hlo)
      exact hl₂ lo hi x ((Real.log_le_log_iff hm hx).mp cap) hxb hlo hhi
    · by_cases h : x ≤ (m.x:ℝ)
      · have hp := hl₁ lo hi x hax h hlo hhi
        exact ⟨(scale_mono (min_le_left ..)).trans hp.1, hp.2.trans (scale_mono (le_max_left ..))⟩
      · have hp := hl₂ lo hi x (le_of_not_ge h) hxb hlo hhi
        exact ⟨(scale_mono (min_le_right ..)).trans hp.1, hp.2.trans (scale_mono (le_max_right ..))⟩

theorem KnotTree.sound (t : KnotTree) (a b : GridPoint)
    (h : t.check a b = true) : t.Sound a b := by
  induction t generalizing a b with
  | leaf l u =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro sa
    have sb := (edgeOK_sound h.1 sa).1
    exact ⟨sb, fun _ _ x hlo hhi _ _ => edge_claim a b sa sb l u h.2.1 h.2.2 x hlo hhi,
      fun _ _ x hlo hhi _ _ => edge_claim a b sa sb l u h.2.1 h.2.2 x hlo hhi⟩
  | split m l r il ir =>
    simp only [check, Bool.and_eq_true] at h
    exact combine (il _ _ h.1) (ir _ _ h.2)

def knotLower (tree : KnotTree) (a b : ℕ) : ℚ := scale (tree.lookup a b).1
def knotUpper (tree : KnotTree) (a b : ℕ) : ℚ := scale (tree.lookup a b).2
def knotLogLower (tree : KnotTree) (a b : ℚ) : ℚ := scale (tree.logLookup a b).1
def knotLogUpper (tree : KnotTree) (a b : ℚ) : ℚ := scale (tree.logLookup a b).2

end LegendreP2.Proofs.H27a
