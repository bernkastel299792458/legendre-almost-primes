import Wheel.PeriodicQuotients

namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable
open LegendreP2.Skeleton FutureWheel37Sieve

/-- An interval survivor at the larger modulus is also a survivor at every divisor. -/
theorem count_of_divisor {a b : ℕ} (dv : a ∣ b) (s n : ℕ) :
    wheelCount b s n ≤ wheelCount a s n := by
  unfold wheelCount
  apply Finset.card_le_card
  intro i hi
  obtain ⟨inRange,coprime⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨inRange,coprime.of_dvd_right dv⟩

/-- A sound list of deductions stays sound after more primes are added to the target wheel. -/
theorem sound_of_divisor {u w a b : ℕ} {book : List Charge} (dv : a ∣ b)
    (sound : Sound u w a book) : Sound u w b book := by
  intro j upper paid s
  exact (count_of_divisor dv s (u*j)).trans (sound j upper paid s)

#print axioms count_of_divisor
#print axioms sound_of_divisor
end LegendreP2.Proofs.H25.WheelTables.QuotientTable
