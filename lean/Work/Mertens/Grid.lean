import Mertens.Anchor
import LegendreP2.Primes.FiniteCheckpoints

namespace DusartWork.Grid
open LegendreP2 LegendreP2.Primes
abbrev scale : ℕ := 1125899906842624

def State (B mask n s : ℕ) : Prop := fixedBlock scale B mask 0 n = s

theorem sameMask {b c a n : ℕ} (b₁ : 1 ≤ b) (c₁ : 1 ≤ c)
    (bd : a+n ≤ b^2+1) (cd : a+n ≤ c^2+1) :
    fixedBlock scale b (divisorMask b) a n = fixedBlock scale c (divisorMask c) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fixedBlock, fixedBlock, ih (by omega) (by omega)]
    have h := blockPrime_correct (n := a+n) b₁ (by omega)
    have h' := blockPrime_correct (n := a+n) c₁ (by omega)
    by_cases hp : (a+n).Prime
    · simp only [h.mpr hp, h'.mpr hp]
    · rw [ite_eq_right (fun e => hp (h.mp e)), ite_eq_right (fun e => hp (h'.mp e))]

theorem start {B mask : ℕ} (hB : 1 ≤ B) (hm : divisorMask B = mask) (big : 2278383 ≤ B^2+1) :
    State B mask 2278383 3316055052661415 := by
  have pre := (coversEleven (coversSeven state1000).1).1.prefix_eq
  change fixedBlock scale 1510 bridgeMask 0 2278383 = 3316055052661415 at pre
  change fixedBlock scale B mask 0 2278383 = _
  rw [← hm, sameMask hB (show 1 ≤ 1510 by decide) (by simpa using big) (by decide), bridgeMask_eq]
  exact pre

structure Span (B mask a b s t : ℕ) : Prop where
  extend : State B mask a s → State B mask b t
  cover : State B mask a s → ∀ x : ℝ, (a:ℝ) ≤ x → x < b →
    LegendreInputs.reciprocalBound (1/5) x

theorem join {B mask a m b s v t : ℕ} (l : Span B mask a m s v) (r : Span B mask m b v t) :
    Span B mask a b s t := by
  refine ⟨fun st => r.extend (l.extend st), ?_⟩
  intro st x ax xb
  by_cases mid : x < m
  · exact l.cover st x ax mid
  · exact r.cover (l.extend st) x (le_of_not_gt mid) xb

theorem before (B mask n s : ℕ) (hB : 1 ≤ B) (hm : divisorMask B = mask)
    (hn : 1 ≤ n) (size : n ≤ B^2+1) (st : State B mask n s) :
    (s:ℝ) ≤ scale * primeH ((n-1:ℕ):ℝ) ∧
    (scale:ℝ) * primeH ((n-1:ℕ):ℝ) ≤ (s+n:ℕ) := by
  have h := fixedBlock_primeH (q := scale) (b := B) (n := n-1) hB (by omega)
  unfold State at st
  simp only [Nat.sub_add_cancel hn, hm, st, Nat.cast_add] at h ⊢
  exact h

theorem primeBounds {a b : ℕ} (ha : 1 ≤ a) (x : ℝ) (ax : (a:ℝ) ≤ x) (xb : x < b) :
    primeH ((a-1:ℕ):ℝ) ≤ primeH x ∧ primeH x ≤ primeH ((b-1:ℕ):ℝ) := by
  have x0 := (Nat.cast_nonneg (α:=ℝ) a).trans ax
  constructor
  · unfold primeH
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    have h := (mem_primesLE_real (Nat.cast_nonneg _)).mp hp
    exact (mem_primesLE_real x0).mpr ⟨h.1.trans ((Nat.cast_le.mpr (Nat.sub_le a 1)).trans ax), h.2⟩
  · unfold primeH
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    have h := (mem_primesLE_real x0).mp hp
    have pp : p < b := by exact_mod_cast h.1.trans_lt xb
    exact (mem_primesLE_real (Nat.cast_nonneg _)).mpr ⟨by exact_mod_cast (show p ≤ b-1 by omega),h.2⟩

theorem edge {B mask a b s t : ℕ} (hB : 1 ≤ B) (hm : divisorMask B = mask)
    (legal : 2 ≤ a ∧ a ≤ b ∧ b ≤ B^2+1)
    (sum : s + fixedTree scale B mask 4 a (b-a) = t)
    (lo hi u : ℚ)
    (la : (lo:ℝ) ≤ Real.log (Real.log a)) (lb : Real.log (Real.log b) ≤ (hi:ℝ))
    (lu : Real.log b ≤ (u:ℝ))
    (chk : -(1/5:ℚ) ≤ ((s:ℚ)/scale-hi-261497232/1000000000)*u^3 ∧
      (((t+b:ℕ):ℚ)/scale-lo-261497200/1000000000)*u^3 ≤ 1/5) :
    Span B mask a b s t := by
  obtain ⟨ha, hab, hsize⟩ := legal
  have next : State B mask a s → State B mask b t := by
    intro st
    unfold State at st ⊢
    have hadd : a+(b-a)=b := by omega
    have block := fixedBlock_append scale B mask 0 a (b-a)
    rw [hadd, Nat.zero_add, st, ←fixedTree_eq scale B mask 4 a (b-a), sum] at block
    exact block
  refine ⟨next, ?_⟩
  intro st x ax xb
  apply (LegendreP2.Proofs.G03.reciprocalBound_iff _ _).mpr
  have a1 : 1 < (a:ℝ) := by exact_mod_cast ha
  have x1 := a1.trans_le ax
  have hll := la.trans (Real.log_le_log (Real.log_pos a1)
    (Real.log_le_log (by linarith) ax))
  have up := Real.log_le_log (by linarith : 0 < x) xb.le
  have hlh := (Real.log_le_log (Real.log_pos x1) up).trans lb
  have u0 := (Real.log_pos x1).trans_le (up.trans lu)
  have hs := (before _ _ _ _ hB hm (by omega) (hab.trans hsize) st).1
  have ht := (before _ _ _ _ hB hm (by omega) hsize (next st)).2
  have ps := primeBounds (by omega : 1 ≤ a) x ax xb
  have qs : (0:ℝ)<scale := by norm_num
  have hs' := ((div_le_iff₀ qs).mpr (by linarith only [hs] :
    (s:ℝ) ≤ primeH ((a-1:ℕ):ℝ)*scale)).trans ps.1
  have ht' := ps.2.trans ((le_div_iff₀ qs).mpr (by linarith only [ht] :
    primeH ((b-1:ℕ):ℝ)*scale ≤ (t+b:ℕ)))
  have cl := Rat.cast_le (K:=ℝ) |>.mpr chk.1
  have cu := Rat.cast_le (K:=ℝ) |>.mpr chk.2
  push_cast at cl cu ht'
  have e₁ := (div_le_iff₀ (pow_pos u0 3)).mpr cl
  have e₂ := (le_div_iff₀ (pow_pos u0 3)).mpr cu
  have enlarge : (1/5:ℝ)/(u:ℝ)^3 ≤ (1/5:ℝ)/(Real.log x)^3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (pow_pos (Real.log_pos x1) _)
    exact pow_le_pow_left₀ (Real.log_pos x1).le (up.trans lu) 3
  unfold LegendreP2.reciprocalBound
  apply abs_le.mpr
  rw [neg_div] at e₁
  constructor <;> linarith only [hs',ht',mertensNumerical.1,mertensNumerical.2,e₁,e₂,enlarge,hll,hlh]

#print axioms edge
end DusartWork.Grid

