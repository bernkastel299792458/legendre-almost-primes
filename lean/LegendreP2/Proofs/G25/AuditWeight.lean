import LegendreP2.Proofs.G25.RoughWheel

/-! S9 §5. Integer witness used in audit_small_row.py on [75/4,19] and
[21,22]. Clearing the trapezoid denominator gives an exact natural number.
Every z-rough quotient lies in the chosen finite wheel of coprime residues. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

def trapezoidNumerator (n m a b : ℕ) : ℕ :=
  min (a*(2*n)) (min (b*(m-n^2)) (b*(n^2+2*n-m)))

private theorem trapezoid_min {d h t : ℝ} (hd : 2*d ≤ h) :
    min d t - max 0 (t-(h-d)) = min d (min t (h-t)) := by
  by_cases h₁ : t ≤ d
  · rw [min_eq_right h₁, max_eq_left (by linarith), sub_zero,
      min_eq_left (by linarith : t ≤ h-t), min_eq_right h₁]
  by_cases h₂ : h-d ≤ t
  · rw [min_eq_left (by linarith : d ≤ t), max_eq_right (by linarith),
      min_eq_right (by linarith : h-t ≤ t), min_eq_right (by linarith : h-t ≤ d)]
    ring
  rw [min_eq_left (by linarith : d ≤ t),max_eq_left (by linarith),sub_zero,
    min_eq_left (le_min (by linarith) (by linarith))]

theorem windowWeight_numerator (n m a b : ℕ) (hn : 0 < n) (ha : 0 < a)
    (hab : 2*a ≤ b) (hw : m ∈ squareWindow n) :
    windowWeight n ((a:ℝ)/b) m =
      (trapezoidNumerator n m a b : ℝ) / ((a:ℝ)*(2*n)) := by
  have hb : 0 < b := by omega
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hhalf : 2*(a:ℝ)/b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hw
  have hu' : m ≤ n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring] at hu
    exact Nat.le_of_lt_succ hu
  let h : ℝ := 2*n
  let t : ℝ := m-(n:ℝ)^2
  let d : ℝ := ((a:ℝ)/b)*h
  have hh : 0<h := by dsimp [h]; positivity
  have hd : 0<d := mul_pos (div_pos ha' hb') hh
  have h2d : 2*d ≤ h := by
    calc
      2*d = (2*(a:ℝ)/b)*h := by dsimp [d]; ring
      _ ≤ 1*h := mul_le_mul_of_nonneg_right hhalf hh.le
      _ = h := one_mul _
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hl.le)
  have hht : 0 ≤ h-t := by
    have hle : (m:ℝ) ≤ (n:ℝ)^2+2*n := by exact_mod_cast hu'
    dsimp [h,t]; linarith only [hle]
  have hnum : (trapezoidNumerator n m a b : ℝ) = b * min d (min t (h-t)) := by
    unfold trapezoidNumerator
    simp only [Nat.cast_min,Nat.cast_mul,Nat.cast_sub hl.le,Nat.cast_sub hu',
      Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,mul_min_of_nonneg _ _ hb'.le]
    congr 1
    · dsimp [d,h]; field_simp
    · congr 1
      dsimp [h,t]; ring
  rw [windowWeight, ite_eq_left hw, ite_eq_right (div_pos ha' hb').ne', hnum]
  change max 0 ((min d t - max 0 (t-(1-(a:ℝ)/b)*h))/d) = _
  rw [show (1-(a:ℝ)/b)*h = h-d by dsimp [d]; ring,
    trapezoid_min h2d,max_eq_right (div_nonneg (le_min hd.le (le_min ht hht)) hd.le)]
  have hdb : (a:ℝ)*(2*n) = d*b := by dsimp [d,h]; field_simp
  rw [hdb,mul_comm (b:ℝ) (min d (min t (h-t))),mul_div_mul_right _ _ hb'.ne']

def wheelNumerator (n q a b M : ℕ) : ℕ :=
  ∑ v ∈ quotientWindow n q, if v.Coprime M then trapezoidNumerator n (v*q) a b else 0

theorem quotientMass_le_wheelNumerator (r : BandRow) (n q a b M : ℕ)
    (hn : 0 < n) (hq : 0 < q) (ha : 0 < a) (hab : 2*a ≤ b) (hM : 0 < M)
    (hδ : (r.delta:ℝ) = (a:ℝ)/b) (z : ℝ)
    (hcut : ∀ p ∈ M.primeFactors, (p:ℝ) < z) :
    quotientMass r n q (fun v => siftIndicator v z) ≤
      (wheelNumerator n q a b M : ℝ) / ((a:ℝ)*(2*n)) := by
  classical
  unfold quotientMass wheelNumerator
  rw [Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum
  intro v hv
  have hl := (mem_Ioc.mp hv).1
  have hw : v*q ∈ squareWindow n := (quotient_mem_iff n q v hq).mp hv
  by_cases rough : ∀ p ∈ v.primeFactors, z ≤ (p:ℝ)
  · have hcop : v.Coprime M := by
      by_contra hno
      obtain ⟨p,hp,hv',hM'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hno
      exact (hcut p (hp.mem_primeFactors hM' hM.ne')).not_ge
        (rough p (hp.mem_primeFactors hv' (Nat.zero_le _ |>.trans_lt hl).ne'))
    simp only [siftIndicator,ite_eq_left rough,ite_eq_left hcop,mul_one,hδ,
      windowWeight_numerator _ _ _ _ hn ha hab hw,le_refl]
  · simp only [siftIndicator,ite_eq_right rough,mul_zero]
    positivity

/-- Finite positive sieve in audit_small_row.py. The first flag retains
integers whose factors exceed the upper sieve top. The second flags every
actual rough bad square. Both indicators refer to this same integer m. -/
theorem pointwise_finite_credit (nonneg : type_of% greaves_nonneg) (k : Greaves)
    (hk : k.Valid) (m : ℕ) (root debit : Bool)
    (hroot : root = true → ∀ p ∈ m.primeFactors, k.Z ≤ (p:ℝ))
    (hdebit : (∀ p ∈ m.primeFactors, k.z ≤ (p:ℝ)) →
      (∃ p ∈ primeBand m k.z k.y, p^2 ∣ m) → debit = true) :
    (if root then k.W else 0) - (if debit then k.W else 0) ≤
      positiveAt k m - badCost k m := by
  have hW : 0 ≤ k.W := sub_nonneg.mpr hk.ordered.le
  have poscol : (if root then k.W else 0) ≤ k.W * siftIndicator m k.Z := by
    cases root
    · simp only [Bool.false_eq_true,ite_false,siftIndicator]
      split <;> simp [hW]
    · change k.W ≤ k.W * siftIndicator m k.Z
      rw [siftIndicator,ite_eq_left (hroot rfl),mul_one]
  have marked : 0 ≤ ∑ p ∈ primeBand m k.z k.Z, k.w p*siftIndicator (m/p) k.Z := by
    apply sum_nonneg
    intro p hp
    apply mul_nonneg (nonneg k hk p (mem_filter.mp hp).2.1)
    unfold siftIndicator
    split <;> norm_num
  apply sub_le_sub (poscol.trans ((le_add_of_nonneg_right marked) : _ ≤ positiveAt k m))
  unfold badCost siftIndicator
  by_cases hs : ∃ p ∈ primeBand m k.z k.y, p^2 ∣ m
  · rw [ite_eq_left hs]
    by_cases hr : ∀ p ∈ m.primeFactors, k.z ≤ (p:ℝ)
    · rw [ite_eq_left hr,one_mul,hdebit hr hs]
      change k.w m.minFac ≤ k.W
      exact min_le_left _ _
    · simp only [ite_eq_right hr,zero_mul]
      cases debit <;> simp [hW]
  · rw [ite_eq_right hs]
    cases debit <;> simp [hW]

end
end LegendreP2.Proofs.G25
