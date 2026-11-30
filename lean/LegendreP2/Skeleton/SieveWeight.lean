import LegendreP2.Skeleton.Core

/-! S1 WEIGHTS §§1–4, S9 PROOF §1. All three columns are unnormalised sums on
the same integer window. The degree slack and the S8 curvature multiplier are row data. -/
noncomputable section
open Finset
namespace LegendreP2.Skeleton

structure Greaves where
  D : ℝ
  g : ℝ
  U : ℝ
  V : ℝ
  z : ℝ
  Z : ℝ
  curve : ℝ

def Greaves.W (k : Greaves) := k.U - k.V
def Greaves.y (k : Greaves) := k.D ^ k.U
def Greaves.w (k : Greaves) (p : ℕ) : ℝ :=
  let t := Real.log p / Real.log k.D
  min k.W (min (t - k.V) (k.curve * 9 * (k.U - 1/3) * t ^ 2))

structure Greaves.Valid (k : Greaves) : Prop where
  base : 1 < k.D
  vpos : 0 < k.V
  ordered : k.V < k.U
  u_lt : k.U < 1
  u_third : 1 / 3 < k.U
  degree : k.g = 2 * k.U + k.V
  balance : 1 = k.U + 2 * k.V
  initial : k.D ^ k.V ≤ k.z
  split : k.z ≤ k.Z
  cube : k.Z ^ 3 < k.D
  terminal : k.Z ≤ k.y
  curvature : 0 ≤ k.curve

def siftIndicator (m : ℕ) (b : ℝ) : ℝ :=
  if ∀ p ∈ m.primeFactors, b ≤ (p : ℝ) then 1 else 0

def primeBand (m : ℕ) (b c : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun p => b ≤ (p : ℝ) ∧ (p : ℝ) < c

def Greaves.cut (k : Greaves) (q : ℕ) : ℝ := max k.z (min q (Real.sqrt (k.D / q)))

/-- Negative charge for one exterior prime, on the *quotient* b = m/q. -/
def markCharge (k : Greaves) (q b : ℕ) : ℝ :=
  (k.W - k.w q) * siftIndicator b (k.cut q) +
  ∑ p ∈ primeBand b k.z (k.cut q), k.w p * siftIndicator (b / p) q

def badCost (k : Greaves) (m : ℕ) : ℝ :=
  if ∃ p ∈ primeBand m k.z k.y, p ^ 2 ∣ m
  then siftIndicator m k.z * k.w m.minFac else 0

/-- S1 (3) after its first Buchstab expansion, with the minimum-prime correction. -/
def correctedWeight (k : Greaves) (m : ℕ) : ℝ :=
  k.W * siftIndicator m k.z - (∑ q ∈ primeBand m k.z k.y, markCharge k q (m / q))
    - badCost k m

def positiveAt (k : Greaves) (m : ℕ) : ℝ :=
  k.W * siftIndicator m k.Z +
  ∑ p ∈ primeBand m k.z k.Z, k.w p * siftIndicator (m / p) k.Z
def negativeAt (k : Greaves) (m : ℕ) : ℝ :=
  ∑ q ∈ primeBand m k.Z k.y, markCharge k q (m / q)
def lowerWeight (k : Greaves) (m : ℕ) := positiveAt k m - negativeAt k m - badCost k m

/-- S1 WEIGHTS §§2–3 (3),(5), minimum-prime correction. Dependencies: Mathlib
primeFactorsList and multiplicities. 1300–3200 lines, high. -/
theorem greaves_pointwise (k : Greaves) (hk : k.Valid) (m : ℕ)
    (hm : 0 < m) (hdeg : (m : ℝ) < k.D ^ k.g) :
    correctedWeight k m ≤ k.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) := by
  sorry

/-- S1 WEIGHTS §2 (4a), S5 MAIN_S5, two Buchstab expansions on one integer.
Dependencies: least-prime partition with strict cutoffs. 900–2200 lines, high. -/
theorem buchstab_diagonal (k : Greaves) (hk : k.Valid) (m : ℕ) (hm : 0 < m) :
    correctedWeight k m = lowerWeight k m +
      ∑ p ∈ (primeBand m k.z k.Z).filter (fun p => p ^ 2 ∣ m),
        k.w p * siftIndicator (m / p ^ 2) p := by
  sorry

/-- S1 WEIGHTS §1 and S8 CERT_S8, last section. Dependencies: rpow/log
monotonicity and the cell hypotheses. 40–90 lines, low. -/
theorem greaves_nonneg (k : Greaves) (hk : k.Valid) (p : ℕ)
    (hp : k.z ≤ (p : ℝ)) : 0 ≤ k.w p := by
  sorry

theorem lower_le_corrected (k : Greaves) (hk : k.Valid) (m : ℕ) (hm : 0 < m) :
    lowerWeight k m ≤ correctedWeight k m := by
  rw [buchstab_diagonal k hk m hm]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro p hp
  have hcut := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  apply mul_nonneg (greaves_nonneg k hk p hcut)
  unfold siftIndicator
  split <;> norm_num

def squareWindow (n : ℕ) : Finset ℕ := Finset.Ioo (n^2) ((n+1)^2)

/-- At δ = 0 use the hard window. For 0 < δ ≤ 1/2 take the length of the
intersection of the permitted shifts with [0,δh], divided by δh. -/
def windowWeight (n : ℕ) (δ : ℝ) (m : ℕ) : ℝ :=
  if m ∈ squareWindow n then
    if δ = 0 then 1 else
      let x : ℝ := (n : ℝ)^2
      let h : ℝ := 2*n
      max 0 ((min (δ*h) (m-x) - max 0 (m-x-(1-δ)*h)) / (δ*h))
  else 0

def weightedTotal (n : ℕ) (δ : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ m ∈ squareWindow n, windowWeight n δ m * v m
def positiveTotal (n : ℕ) (δ : ℝ) (k : Greaves) := weightedTotal n δ (positiveAt k)
def negativeTotal (n : ℕ) (δ : ℝ) (k : Greaves) := weightedTotal n δ (negativeAt k)
def badTotal (n : ℕ) (δ : ℝ) (k : Greaves) := weightedTotal n δ (badCost k)
def windowScore (n : ℕ) (δ : ℝ) (k : Greaves) :=
  positiveTotal n δ k - negativeTotal n δ k - badTotal n δ k

theorem score_eq_sum (n : ℕ) (δ : ℝ) (k : Greaves) :
    windowScore n δ k = weightedTotal n δ (lowerWeight k) := by
  simp only [windowScore, positiveTotal, negativeTotal, badTotal, weightedTotal, lowerWeight,
    mul_sub, Finset.sum_sub_distrib]

theorem witness_of_score (n : ℕ) (δ : ℝ) (k : Greaves) (hk : k.Valid)
    (hend : ((n^2 + 2*n : ℕ) : ℝ) < k.D ^ k.g) (hscore : 0 < windowScore n δ k) :
    Good n := by
  classical
  rw [score_eq_sum] at hscore
  by_contra h
  apply (not_le_of_gt hscore)
  apply Finset.sum_nonpos
  intro m hm
  have hmem := Finset.mem_Ioo.mp hm
  have hpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hmem.1
  have he : m ≤ n^2 + 2*n := (window_end n m).mp hmem.2
  have hno : ¬ ArithmeticFunction.cardFactors m ≤ 2 :=
    fun hc => h ⟨m, hmem.1, hmem.2, hc⟩
  have hbound := greaves_pointwise k hk m hpos (lt_of_le_of_lt (Nat.cast_le.mpr he) hend)
  simp [hno] at hbound
  apply mul_nonpos_of_nonneg_of_nonpos _ ((lower_le_corrected k hk m hpos).trans hbound)
  simp only [windowWeight, ite_eq_left hm]
  split <;> positivity

end LegendreP2.Skeleton
