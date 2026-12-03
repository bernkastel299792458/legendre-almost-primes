import LegendreP2.Proofs.H28.RankinEuler

/-! S7 §V. A finite table bounds the logarithm of the three Rankin
Euler products up to 997. Each root upper bound uses an integer power. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

abbrev rankScale : ℕ := 2^40
structure RankinPrime where
  root : ℚ
  fee : ℕ
  deriving Inhabited

def RankinPrime.check (w : RankinPrime) (d p : ℕ) : Prop :=
  0 ≤ w.root ∧ 1 ≤ p*w.root^d ∧
    ((2+w.root)*((p:ℚ)/(p-1))^2-2)/p ≤ w.fee/(rankScale:ℚ)

instance rankinPrimeCheckDecidable (w : RankinPrime) (d p : ℕ) : Decidable (w.check d p) := by
  unfold RankinPrime.check; infer_instance

def rankHeadFee (w : ℕ → RankinPrime) : ℕ :=
  ∑ p ∈ (range 998).filter (fun p => p.Prime ∧ 7<p), (w p).fee

theorem rankEulerPrice (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 7<p)
    (d : ℕ) (dp : 0<d) (w : ℕ → RankinPrime) (h top z : ℚ)
    (test : ∀ p : Fin 998, p.val.Prime → 7<p.val → (w p.val).check d p.val)
    (head : (rankHeadFee w:ℚ)/rankScale ≤ h)
    (zp : 0≤z) (root630 : 1≤(630:ℚ)*z^d)
    (budget : Real.exp ((h:ℝ)+(2*(1+1/840))*((48/210)*z/(1/(d:ℝ)))+10/997) ≤ top) :
    (∏ p ∈ T, (1+rankExcess (1/(d:ℝ)) p/p)) ≤ (top:ℝ) := by
  let t := 1/(d:ℝ)
  let H := T.filter (· ≤ 997)
  let B := T.filter (fun p => ¬p≤997)
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have time : 0 < t := by dsimp [t]; positivity
  have loc (p : ℕ) (hp : p ∈ H) : rankExcess t p/p ≤ (w p).fee/(rankScale:ℝ) := by
    obtain ⟨mem,small⟩ := mem_filter.mp hp
    obtain ⟨prime,_,big⟩ := pr p mem
    obtain ⟨nn,rad,charge⟩ := test ⟨p,by omega⟩ prime big
    have zbound := reciprocalPowerCap p d dp prime.pos _ nn rad
    have source := (Rat.cast_le (K:=ℝ)).mpr charge
    simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at source
    apply le_trans _ source
    unfold rankExcess primeRatio
    gcongr
  have inc : H ⊆ (range 998).filter (fun p => p.Prime ∧ 7<p) := by
    intro p hp
    obtain ⟨mem,bound⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(pr p mem).1,(pr p mem).2.2⟩
  have all : (∑ p ∈ H, rankExcess t p/p) ≤ (h:ℝ) := by
    have bound : (∑ p ∈ H, (w p).fee) ≤ rankHeadFee w :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
    apply (sum_le_sum loc).trans
    rw [← sum_div,← Nat.cast_sum]
    apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr bound) (Nat.cast_nonneg rankScale)).trans
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr head
  have hh : (∏ p ∈ H, (1+rankExcess t p/p)) ≤ Real.exp h := by
    apply le_trans _ (Real.exp_le_exp.mpr all)
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp
      have := rankExcess_nonneg (t:=t) (pr p (mem_filter.mp hp).1).1; positivity
    · intro p _; simpa only [add_comm] using Real.add_one_le_exp (rankExcess t p/p)
  have tail := rankTail B t time (fun p hp =>
    ⟨(pr p (mem_filter.mp hp).1).1,(pr p (mem_filter.mp hp).1).2.1,lt_of_not_ge (mem_filter.mp hp).2⟩)
  have root := reciprocalPowerCap 630 d dp (by decide) z zp root630
  change (630:ℝ)^(-t) ≤ z at root
  rw [← prod_filter_mul_prod_filter_not T (fun p => p≤997)]
  change (∏ p ∈ H, _)*(∏ p ∈ B, _) ≤ _
  apply (mul_le_mul hh tail (prod_nonneg (fun p hp => by
    have := rankExcess_nonneg (t:=t) (pr p (mem_filter.mp hp).1).1; positivity)) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply (Real.exp_le_exp.mpr ?_).trans budget
  unfold rankTailExponent
  rw [← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ)≤48/210)) time.le)
    (by norm_num : (0:ℝ)≤2*(1+1/840)))) le_rfl

#print axioms rankEulerPrice
end
end LegendreP2.Proofs.H28
