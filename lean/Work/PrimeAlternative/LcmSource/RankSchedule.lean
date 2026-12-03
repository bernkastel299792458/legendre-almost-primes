import PrimeAlternative.LcmSource.RankinLocal
import LegendreP2.Proofs.H28.FreqGeometry

/-! S7 and S5 F-SQ. Incorporate the certified Euler product and wheel
mean into the actual signed Selberg axis at the dyadic factor cutoff. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def rankAxisMass (d : ℕ) (S J : Finset ℕ) : ℝ :=
  ∑ a ∈ J, lcmColors a (fun p => (p:ℝ)^(-(1/(d:ℝ))))*(selbergCoeff S a)^2

def rankMainTerm (cap : ℚ) (N : ℕ) : ℝ := (cap:ℝ)*N*(1+(8/35)*Real.log N)

def RankMarked (d m : ℕ) (cap : ℚ) : Prop := ∀ (R C : ℝ) (N : ℕ) (J : Finset ℕ), 1 < R → 0 < N →
  (∀ a ∈ J, a ∈ gramSupport R C ∧ R ≤ (a:ℝ)*m ∧ a ≤ N) →
  (gram (gramSupport R C))^2*rankAxisMass d (gramSupport R C) J ≤ rankMainTerm cap N

def RankPlain (d : ℕ) (cap : ℚ) : Prop := ∀ (R C : ℝ) (N : ℕ) (J : Finset ℕ), 0 < N →
  (∀ a ∈ J, a ∈ gramSupport R C ∧ a ≤ N) → (∀ a ∈ J, |selbergCoeff (gramSupport R C) a| ≤ 1) →
  rankAxisMass d (gramSupport R C) J ≤ rankMainTerm cap N

private theorem eulerLoc (N : ℕ) (p : ℕ) (hp : p ∈ largePrimes N) : p.Prime ∧ p.Coprime 210 ∧ 7 < p := by
  obtain ⟨_,pr,away⟩ := mem_filter.mp hp
  refine ⟨pr,pr.coprime_iff_not_dvd.mpr away,?_⟩
  by_contra! small; interval_cases p <;> norm_num at *

theorem applyRankEuler (d N : ℕ) (cap E : ℚ) (np : 0 < N) (cp : 0≤cap)
    (euler : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 7 < p) →
      (∏ p ∈ T, (1+rankExcess (1/(d:ℝ)) p/p)) ≤ (E:ℝ)) :
    (cap:ℝ)*N*(∏ p ∈ largePrimes N, (1+rankExcess (1/(d:ℝ)) p/p))*(1+(8/35)*Real.log N) ≤
      rankMainTerm (cap*E) N := by
  unfold rankMainTerm
  rw [Rat.cast_mul]
  have nonneg := Real.log_nonneg (by exact_mod_cast np : (1:ℝ)≤N)
  have cap0 : (0:ℝ) ≤ cap := by exact_mod_cast cp
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (euler _ (eulerLoc N))
    (mul_nonneg cap0 (Nat.cast_nonneg _))) (by positivity)).trans_eq
  ring

private theorem upperMass (cap : ℚ) (N : ℕ) (Z x : ℝ) (cp : 0≤cap) (np : 0 < N)
    (cut : (N:ℝ) ≤ Z) (top : Z ≤ Real.exp x) :
    rankMainTerm cap N ≤ Z*((cap:ℝ)*(1+(8/35)*x)) := by
  have logs := (Real.log_le_iff_le_exp (by exact_mod_cast np : (0:ℝ) < N)).mpr (cut.trans top)
  have nonneg := Real.log_nonneg (by exact_mod_cast np : (1:ℝ)≤N)
  have cap0 : (0:ℝ) ≤ cap := by exact_mod_cast cp
  unfold rankMainTerm
  apply (mul_le_mul (mul_le_mul_of_nonneg_left cut cap0)
    (by linarith only [logs] : 1+(8/35)*Real.log N ≤ 1+8/35*x)
    (by positivity) (mul_nonneg cap0 ((Nat.cast_nonneg N).trans cut))).trans_eq
  ring

theorem rankAxisBin (d j : ℕ) (R C : ℝ) (r : 1 < R) (unit : ∀ a ∈ gramSupport R C,
    |selbergCoeff (gramSupport R C) a| ≤ 1) (g x plain marked fee : ℚ)
    (gp : 0 < g) (gramBound : (g:ℝ) ≤ gram (gramSupport R C)) (top : R ≤ Real.exp x)
    (p0 : 0 ≤ plain) (m0 : 0 ≤ marked) (payUnit : RankPlain d plain)
    (payGram : j < 12 → RankMarked d (2^(j+1)) marked)
    (price : (if j < 12 then min (marked/g^2) plain else plain)*(1+(8/35)*x) ≤ fee)
    (xp : 0≤x) (fee0 : 0≤fee) :
    rankAxisMass d (gramSupport R C) ((gramSupport R C).filter (fun a : ℕ => oddBin R a=j)) ≤
      oddBoxTop R j*(fee:ℝ) := by
  let S := gramSupport R C
  let J := S.filter (fun a : ℕ => oddBin R a=j)
  let Z := oddBoxTop R j
  let N := ⌊Z⌋₊
  have z0 : 0≤Z := div_nonneg (by linarith) (by positivity)
  have nz : (N:ℝ) ≤ Z := Nat.floor_le z0
  have ze := (div_le_self (by linarith : 0≤R) (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j))).trans top
  have loc (a : ℕ) (ha : a ∈ J) : a ∈ S ∧ (0 < a ∧ a≤N) ∧ R ≤ (a:ℝ)*(2^(j+1):ℕ) := by
    obtain ⟨hs,bin⟩ := mem_filter.mp ha
    have dat := mem_filter.mp hs
    have b := oddBin_mem R a dat.2.1 (Nat.lt_ceil.mp (mem_range.mp dat.1)).le
    rw [bin] at b
    refine ⟨hs,⟨dat.2.1,Nat.le_floor b.2⟩,?_⟩
    have cut : R/(2:ℝ)^(j+1) < (a:ℝ) := by simpa only [oddBoxTop,pow_succ,div_div] using b.1
    simpa using ((div_lt_iff₀ (by positivity)).mp cut).le
  by_cases empty : J=∅
  · change rankAxisMass d S J ≤ Z*(fee:ℝ)
    rw [empty,rankAxisMass,sum_empty]
    exact mul_nonneg z0 (by exact_mod_cast fee0)
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  have np : 0 < N := (loc a ha).2.1.1.trans_le (loc a ha).2.1.2
  have hunit := (payUnit R C N J np (fun n hn => ⟨(loc n hn).1,(loc n hn).2.1.2⟩)
    (fun n hn => unit n (loc n hn).1)).trans (upperMass plain N Z x p0 np nz ze)
  have g0 : (0:ℝ) < g := by exact_mod_cast gp
  have x0 : (0:ℝ)≤x := by exact_mod_cast xp
  have rc := (Rat.cast_le (K:=ℝ)).mpr price
  by_cases short : j < 12
  · simp only [if_pos short,Rat.cast_mul,Rat.cast_min,Rat.cast_div,Rat.cast_pow,Rat.cast_add,
      Rat.cast_one,Rat.cast_ofNat] at rc
    have receipt := payGram short R C N J r np (fun n hn => ⟨(loc n hn).1,(loc n hn).2.2,(loc n hn).2.1.2⟩)
    have mass0 : 0≤rankAxisMass d S J := sum_nonneg fun n _ => mul_nonneg (prod_nonneg (fun p _ => by
      have := Real.rpow_nonneg (Nat.cast_nonneg p) (-(1/(d:ℝ))); linarith)) (sq_nonneg _)
    have paid := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ g0.le gramBound 2) mass0).trans
      (receipt.trans (upperMass marked N Z x m0 np nz ze))
    have markedBill : rankAxisMass d S J ≤ Z*(((marked:ℝ)/g^2)*(1+8/35*x)) := by
      calc
        _ ≤ (Z*((marked:ℝ)*(1+8/35*x)))/(g:ℝ)^2 :=
          (le_div_iff₀ (sq_pos_of_pos g0)).mpr ((mul_comm _ _).le.trans paid)
        _ = _ := by ring
    by_cases cheap : (marked:ℝ)/g^2 ≤ plain
    · rw [min_eq_left cheap] at rc
      exact markedBill.trans (mul_le_mul_of_nonneg_left rc z0)
    · rw [min_eq_right (le_of_not_ge cheap)] at rc
      exact hunit.trans (mul_le_mul_of_nonneg_left rc z0)
  · simp only [if_neg short,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] at rc
    exact hunit.trans (mul_le_mul_of_nonneg_left rc z0)

#print axioms applyRankEuler
#print axioms rankAxisBin
end
end LegendreP2.Proofs.H28
