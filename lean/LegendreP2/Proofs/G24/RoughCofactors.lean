import LegendreP2.Skeleton.Low

/-! S9 PROOF §6. Below the cube of the first permitted factor a rough
cofactor is a prime or a product of two primes. Grouping the second case
by its least factor reduces the quotient ledger to prime prefix counts. -/

namespace LegendreP2.Proofs.G24
open Finset

private theorem rough_div_prime (cut j : ℕ) (hj : 2 ≤ j) (hrough : cut < j.minFac)
    (hbound : j < (cut + 1)^3) (hnp : ¬ j.Prime) : (j / j.minFac).Prime := by
  let p := j.minFac
  let q := j / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hprod : p * q = j := Nat.mul_div_cancel_left' (Nat.minFac_dvd j)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hnp
  have hq : 2 ≤ q := hp.two_le.trans hpq
  have hd : q ∣ j := hprod ▸ dvd_mul_left _ _
  have hpf : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans hd)
  change q.Prime
  by_contra h
  have hs : p^2 ≤ q := (Nat.pow_le_pow_left hpf 2).trans
    (Nat.minFac_sq_le_self (by omega) h)
  have hc : p^3 ≤ j := calc
    p^3 = p*p^2 := by ring
    _ ≤ p*q := Nat.mul_le_mul_left p hs
    _ = j := hprod
  exact hbound.not_ge ((Nat.pow_le_pow_left hrough 3).trans hc)

theorem roughCofactor_sum_le (cut J : ℕ) (price : ℕ → ℚ) (hprice : ∀ p, 0 ≤ price p)
    (h : J < (cut+1)^3) :
    ∑ j ∈ (Icc 2 J).filter (fun j : ℕ => cut < j.minFac), price j.minFac ≤
      (∑ p ∈ (Nat.primesLE J).filter (cut < ·), price p) +
      ∑ p ∈ (Nat.primesLE (Nat.sqrt J)).filter (cut < ·),
        ((((Nat.primesLE (J/p)).filter (p ≤ ·)).card : ℕ) : ℚ) * price p := by
  classical
  let S := (Icc 2 J).filter fun j : ℕ => cut < j.minFac
  let A := S.filter fun j => ¬j.Prime
  let P := (Nat.primesLE (Nat.sqrt J)).filter (cut < ·)
  have primeSet : S.filter Nat.Prime = (Nat.primesLE J).filter (cut < ·) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hs, hp⟩ := mem_filter.mp hj
      obtain ⟨hi, hc⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hi).2, hp⟩,
        by simpa only [hp.minFac_eq] using hc⟩
    · intro hj
      obtain ⟨hi, hc⟩ := mem_filter.mp hj
      obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hle⟩,
        by simpa only [hp.minFac_eq] using hc⟩, hp⟩
  have maps : ∀ j ∈ A, j.minFac ∈ P := by
    intro j hj
    obtain ⟨hs, hnp⟩ := mem_filter.mp hj
    obtain ⟨hi, hc⟩ := mem_filter.mp hs
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hnp).trans hu),
        Nat.minFac_prime (by omega)⟩, hc⟩
  change (∑ j ∈ S, price j.minFac) ≤ _
  rw [← sum_filter_add_sum_filter_not S Nat.Prime (fun j => price j.minFac)]
  apply add_le_add
  · rw [← primeSet]
    apply sum_le_sum
    intro j hj
    rw [(mem_filter.mp hj).2.minFac_eq]
  · change (∑ j ∈ A, price j.minFac) ≤ ∑ p ∈ P, _
    rw [← sum_fiberwise_of_maps_to maps (fun j => price j.minFac)]
    apply sum_le_sum
    intro p _
    let F := A.filter fun j => j.minFac = p
    let Qs := (Nat.primesLE (J/p)).filter (p ≤ ·)
    have hcard : F.card ≤ Qs.card := by
      apply card_le_card_of_injOn (fun j => j/p)
      · intro j hj
        obtain ⟨ha, eq⟩ := mem_filter.mp hj
        obtain ⟨hs, hnp⟩ := mem_filter.mp ha
        obtain ⟨hi,hcut⟩ := mem_filter.mp hs
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        subst p
        exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨Nat.div_le_div_right hu, rough_div_prime cut j hl hcut (hu.trans_lt h) hnp⟩,
          Nat.minFac_le_div (by omega) hnp⟩
      · intro j hj k hk eq
        have dj : p ∣ j := (mem_filter.mp hj).2 ▸ Nat.minFac_dvd j
        have dk : p ∣ k := (mem_filter.mp hk).2 ▸ Nat.minFac_dvd k
        change j / p = k / p at eq
        calc
          j = p * (j / p) := (Nat.mul_div_cancel_left' dj).symm
          _ = p * (k / p) := congrArg (p * ·) eq
          _ = k := Nat.mul_div_cancel_left' dk
    calc
      ∑ j ∈ F, price j.minFac = ∑ _j ∈ F, price p := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
      _ = (F.card : ℚ) * price p := by simp
      _ ≤ (Qs.card : ℚ) * price p := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hprice p)

end LegendreP2.Proofs.G24
