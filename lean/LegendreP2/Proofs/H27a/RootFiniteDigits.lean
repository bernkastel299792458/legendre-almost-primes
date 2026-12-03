import LegendreP2.Proofs.H27a.RootBuckets

/-! S8 SMOOTH_PROOF. Verify upper binary exponents of the finite prime
list by one integer comparison rather than evaluating a large logarithm. -/
namespace LegendreP2.Proofs.H27a

def digitFee (p m : ℕ) : ℕ := (m*69315*10^5+256*p-1)/(256*p)
def digitOK (d : ℕ × ℕ) : Bool := decide (0 < d.1 ∧ d.1^256 < 2^d.2)

private theorem fee_le_digit {p m : ℕ} (hp : 0 < p) (he : p^256 < 2^m) :
    primeLogFee p ≤ digitFee p m := by
  have hb : (p^256).log2+1 ≤ m := (Nat.log2_lt (pow_ne_zero _ hp.ne')).mpr he
  unfold primeLogFee digitFee
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)) _) _)

private theorem digitTotal (ds : List (ℕ × ℕ)) (h : ds.all digitOK = true) :
    ((ds.map Prod.fst).map primeLogFee).sum ≤ (ds.map fun d => digitFee d.1 d.2).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have he := of_decide_eq_true (show decide (0 < d.1 ∧ d.1^256 < 2^d.2) = true from h₁)
    exact Nat.add_le_add (fee_le_digit he.1 he.2) (ih h₂)

theorem checkDigitBlock (ds : List (ℕ × ℕ)) (N : ℕ)
    (h : ds.all digitOK = true) (hs : (ds.map fun d => digitFee d.1 d.2).sum ≤ N) :
    ((ds.map Prod.fst).map primeLogFee).sum ≤ N := (digitTotal ds h).trans hs

end LegendreP2.Proofs.H27a
