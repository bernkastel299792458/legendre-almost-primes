import LegendreP2.Proofs.H27a.RootFineSupport

/-! S8 SMOOTH_PROOF. Verify the logarithmic convolution with integer
numerators. The only exponential queries in the recursive branch are
the twenty universal cutoffs of the integral split. -/
namespace LegendreP2.Proofs.H27a
open Finset G27

def densityScale : ℕ := 10^10
def scaled (a : ℕ → ℕ) (i : ℕ) : ℚ := (a i:ℚ)/densityScale

def splitCosts : Array ℕ := #[10000000003, 6065306600, 3678794415, 2231301604, 1353352835,
  820849989, 497870686, 301973837, 183156391, 111089968, 67379472, 40867717,
  24787524, 15034394, 9118822, 5530846, 3354629, 2034686, 1234101, 748521, 454002]
def splitCost (k : ℕ) : ℕ := splitCosts[k]?.getD 0

private theorem splitCosts_good : ∀ k : Fin 21,
    0 < badExpLower (halfLog k) ∧ exCap (halfLog k) ≤ scaled splitCost k := by decide +kernel

def integerStep (J i code : ℕ) (W C : ℕ → ℕ) : Prop :=
  if code < 2 then SmoothStep J i code (scaled W) (scaled C) else
  let k := code-2
  let I := if k=0 then densityScale else C (i-k)+splitCost k
  k ≤ i ∧ k < 21 ∧
    2*(I*densityScale + ∑ j ∈ range J, W j * C (i-(j+1))) ≤ i*C i*densityScale

instance (J i code : ℕ) (W C : ℕ → ℕ) : Decidable (integerStep J i code W C) := by
  unfold integerStep
  infer_instance

private theorem conv_scaled (J i : ℕ) (W C : ℕ → ℕ) :
    ∑ j ∈ range J, scaled W j * scaled C (i-(j+1)) =
      ((∑ j ∈ range J, W j*C (i-(j+1)) : ℕ):ℚ)/(densityScale:ℚ)^2 := by
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_mul,scaled,scaled]
  ring

theorem integerStep_sound (J i code : ℕ) (W C : ℕ → ℕ) (h : integerStep J i code W C) :
    SmoothStep J i code (scaled W) (scaled C) := by
  unfold integerStep at h
  by_cases lt : code < 2
  · simpa only [if_pos lt] using h
  · rw [if_neg lt] at h
    let k := code-2
    have eq0 : code ≠ 0 := by omega
    have eq1 : code ≠ 1 := by omega
    unfold SmoothStep
    rw [if_neg eq0,if_neg eq1]
    dsimp only at h ⊢
    obtain ⟨hi,hk,hpay⟩ := h
    have expB := splitCosts_good ⟨k,hk⟩
    refine ⟨hi,Or.inr expB.1,?_⟩
    rw [conv_scaled]
    let I := if k=0 then densityScale else C (i-k)+splitCost k
    have hI : (if k=0 then 1 else scaled C (i-k) + exCap (halfLog k)) ≤ (I:ℚ)/densityScale := by
      dsimp only [I]
      split_ifs with hz
      · norm_num [densityScale]
      · have hlim := expB.2
        simp only [Fin.val_mk,scaled] at hlim
        rw [Nat.cast_add,add_div,scaled]
        exact add_le_add_right hlim _
    change 2*(I*densityScale+_) ≤ i*C i*densityScale at hpay
    have hr := Nat.cast_le (α:=ℚ) |>.mpr hpay
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hr
    apply (add_le_add_left hI _).trans
    dsimp only [halfLog,scaled]
    norm_num only [densityScale,Nat.cast_pow,Nat.cast_ofNat] at hr ⊢
    linarith only [hr]

end LegendreP2.Proofs.H27a
