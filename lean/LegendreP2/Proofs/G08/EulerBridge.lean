import LegendreP2.Skeleton.SieveRosser
import LegendreP2.Primes.Normalization

/-! G08, R1 `audit_hybrid` §1 and L0b §2C. Identify the strict products
in the sieve skeleton with the products certified by the F8 prime library. -/
namespace LegendreP2.Proofs.G08

open Finset Skeleton

theorem primesLT_eq (x : ℝ) : LegendreInputs.primesLT x = LegendreP2.primesLT x := by
  ext p
  simp only [LegendreInputs.primesLT, Nat.primesBelow, LegendreP2.primesLT,
    LegendreP2.primesLE, mem_filter, mem_range, Nat.lt_ceil, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨Nat.le_floor hlt.le, hp⟩, hlt⟩
  · rintro ⟨⟨_, hp⟩, hlt⟩
    exact ⟨hlt, hp⟩

theorem oddEuler_eq_oddV (x : ℝ) : oddEuler x = Primes.oddV x := by
  have hs : oddPrimes x = (LegendreP2.primesLT x).erase 2 := by
    rw [← primesLT_eq]
    ext p
    simp only [oddPrimes, LegendreInputs.primesLT, Nat.primesBelow, mem_filter,
      mem_erase, mem_range]
    constructor
    · rintro ⟨h, hp, ho⟩
      exact ⟨ho.ne', h, hp⟩
    · rintro ⟨hne, h, hp⟩
      exact ⟨h, hp, lt_of_le_of_ne hp.two_le (Ne.symm hne)⟩
  simp only [oddEuler, Primes.oddV, hs, one_div]

theorem oddEuler_eq_two_mul_V {x : ℝ} (hx : 2 < x) : oddEuler x = 2 * V x :=
  (oddEuler_eq_oddV x).trans (Primes.oddV_eq hx)

theorem oddEuler_pos (x : ℝ) : 0 < oddEuler x := by
  apply prod_pos
  intro p hp
  have hp' : (1 : ℝ) < p := by
    exact_mod_cast (mem_filter.mp hp).2.1.one_lt
  rw [one_div]
  exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).2 hp')

end LegendreP2.Proofs.G08
