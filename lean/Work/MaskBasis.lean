import LegendreP2.Proofs.H28.MeanEuler
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section
abbrev axisScale : ℚ := 34359738368
def scaleClass (w : ℕ → ℚ) (s : ℕ) := w s / axisScale
theorem scaleClass_prefix (w : ℕ → ℚ) (u : ℚ) (n : ℕ) (h : classPrefix w n ≤ u*n) :
    classPrefix (scaleClass w) n ≤ (u/axisScale)*n := by
  have eq : classPrefix (scaleClass w) n = classPrefix w n/axisScale := by
    unfold classPrefix scaleClass; rw [sum_div]; exact sum_congr rfl (fun _ _ => by ring)
  rw [eq]; exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by ring)
def AxisReceipt (d m : ℕ) (cap : ℚ) : Prop := ∀ (R C : ℝ) (k N : ℕ) (J : Finset ℕ),
  1 < R → k.gcd 210 = d →
  (∀ u ∈ J, k*u ∈ gramSupport R C ∧ R ≤ ((k*u:ℕ):ℝ)*m ∧ u ≤ N) →
  (gram (gramSupport R C))^2*(∑ u ∈ J, (selbergCoeff (gramSupport R C) (k*u))^2) ≤
    ((k:ℝ)/k.totient)^2*((cap:ℝ)*1.0715)*N
theorem axisReceiptOfClass (w : ℕ → ℚ) (cap : ℚ) (d m : ℕ) (cp : 0≤cap)
    (nn : ∀ s ∈ (210:ℕ).divisors, 0 ≤ w s) (hc : ∀ n : ℕ, classPrefix w n ≤ cap*n)
    (pay : ∀ s ∈ (210:ℕ).divisors, s.Coprime d →
      (((s:ℚ)/s.totient)*coprimePrefix m (d*s))^2 ≤ scaleClass w s) :
    AxisReceipt d m (cap/axisScale) := by
  intro R C k N J r hd axis
  have cp' : 0 ≤ cap/axisScale := div_nonneg cp (by norm_num)
  apply (selbergMeanAxis R C r k m N J (scaleClass w) (cap/axisScale) cp'
    (fun s hs => div_nonneg (nn s hs) (by norm_num))
    (fun n => scaleClass_prefix w cap n (hc n)) (by simpa only [hd] using pay) axis).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast cp')
  apply meanEulerBound
  intro p hp; obtain ⟨_,pp,away⟩ := mem_filter.mp hp
  refine ⟨pp,?_⟩; by_contra! small; interval_cases p <;> norm_num at *
#print axioms axisReceiptOfClass
end
end LegendreP2.Proofs.H28
