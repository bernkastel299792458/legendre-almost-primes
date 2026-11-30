import LegendreP2.Primes.ProductGamma
import LegendreP2.Interval.Tactic

/-! I1, L0b §3. Enclose Euler's constant between the two defining
harmonic sequences at 2^20. Each integer certificate covers 32768 terms
of F8's fixed-point harmonic sum with denominator 2^60. -/
namespace LegendreP2.Proofs.G03
open Primes

-- F8's block error lemma is private to ProductGamma.
private theorem harmonicGrid_bounds (q a k : ℕ) :
    (harmonicGrid q a k : ℝ) ≤ (q : ℝ) * ((harmonic (a+2^k) : ℝ) - (harmonic a : ℝ)) ∧
    (q : ℝ) * ((harmonic (a+2^k) : ℝ) - (harmonic a : ℝ)) ≤ harmonicGrid q a k + (2:ℝ)^k := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, harmonicGrid, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, add_sub_cancel_left, ← div_eq_mul_inv]
    have hd : (0 : ℝ) < (a+1:ℕ) := by positivity
    constructor
    · apply (le_div_iff₀ hd).mpr
      exact_mod_cast Nat.div_mul_le_self q (a+1)
    · apply (div_le_iff₀ hd).mpr
      have hm := Nat.mod_lt q (by omega : 0 < a+1)
      have he := Nat.div_add_mod q (a+1)
      have hnat : q ≤ (q/(a+1) + 1)*(a+1) := by
        rw [add_mul, one_mul, Nat.mul_comm (q/(a+1))]
        omega
      exact_mod_cast hnat
  | succ k ih =>
    obtain ⟨hl₁,hu₁⟩ := ih a
    obtain ⟨hl₂,hu₂⟩ := ih (a+2^k)
    rw [show a + 2^(k+1) = (a+2^k)+2^k by rw [pow_succ]; omega]
    simp only [harmonicGrid, Nat.cast_add, pow_succ]
    constructor <;> linarith

private theorem joinBlocks {q a k u v : ℕ} (left : harmonicGrid q a k = u)
    (right : harmonicGrid q (a+2^k) k = v) : harmonicGrid q a (k+1) = u+v := by
  rw [harmonicGrid, left, right]

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem block0 : harmonicGrid 1152921504606846976 0 15 = 12652666299834956457 := by decide +kernel
private theorem block1 : harmonicGrid 1152921504606846976 32768 15 = 799135494299236359 := by decide +kernel
private theorem block2 : harmonicGrid 1152921504606846976 65536 15 = 467466510487046624 := by decide +kernel
private theorem block3 : harmonicGrid 1152921504606846976 98304 15 = 331673381808352869 := by decide +kernel
private theorem block4 : harmonicGrid 1152921504606846976 131072 15 = 257266119317188590 := by decide +kernel
private theorem block5 : harmonicGrid 1152921504606846976 163840 15 = 210201857176024609 := by decide +kernel
private theorem block6 : harmonicGrid 1152921504606846976 196608 15 = 177723214861681630 := by decide +kernel
private theorem block7 : harmonicGrid 1152921504606846976 229376 15 = 153950899951144513 := by decide +kernel
private theorem block8 : harmonicGrid 1152921504606846976 262144 15 = 135794350350479362 := by decide +kernel
private theorem block9 : harmonicGrid 1152921504606846976 294912 15 = 121472208769834063 := by decide +kernel
private theorem block10 : harmonicGrid 1152921504606846976 327680 15 = 109884995975526238 := by decide +kernel
private theorem block11 : harmonicGrid 1152921504606846976 360448 15 = 100317154402762562 := by decide +kernel
private theorem block12 : harmonicGrid 1152921504606846976 393216 15 = 92282846193431893 := by decide +kernel
private theorem block13 : harmonicGrid 1152921504606846976 425984 15 = 85440578098525051 := by decide +kernel
private theorem block14 : harmonicGrid 1152921504606846976 458752 15 = 79543281429610894 := by decide +kernel
private theorem block15 : harmonicGrid 1152921504606846976 491520 15 = 74407775594285945 := by decide +kernel
private theorem block16 : harmonicGrid 1152921504606846976 524288 15 = 69895365523694247 := by decide +kernel
private theorem block17 : harmonicGrid 1152921504606846976 557056 15 = 65899106994507338 := by decide +kernel
private theorem block18 : harmonicGrid 1152921504606846976 589824 15 = 62335210657709104 := by decide +kernel
private theorem block19 : harmonicGrid 1152921504606846976 622592 15 = 59137095846318074 := by decide +kernel
private theorem block20 : harmonicGrid 1152921504606846976 655360 15 = 56251187598083792 := by decide +kernel
private theorem block21 : harmonicGrid 1152921504606846976 688128 15 = 53633888341791631 := by decide +kernel
private theorem block22 : harmonicGrid 1152921504606846976 720896 15 = 51249358218425424 := by decide +kernel
private theorem block23 : harmonicGrid 1152921504606846976 753664 15 = 49067862821300647 := by decide +kernel
private theorem block24 : harmonicGrid 1152921504606846976 786432 15 = 47064526023030864 := by decide +kernel
private theorem block25 : harmonicGrid 1152921504606846976 819200 15 = 45218376555527566 := by decide +kernel
private theorem block26 : harmonicGrid 1152921504606846976 851968 15 = 43511610662239171 := by decide +kernel
private theorem block27 : harmonicGrid 1152921504606846976 884736 15 = 41929015766396288 := by decide +kernel
private theorem block28 : harmonicGrid 1152921504606846976 917504 15 = 40457515570187286 := by decide +kernel
private theorem block29 : harmonicGrid 1152921504606846976 950272 15 = 39085807745520483 := by decide +kernel
private theorem block30 : harmonicGrid 1152921504606846976 983040 15 = 37804072948535440 := by decide +kernel
private theorem block31 : harmonicGrid 1152921504606846976 1015808 15 = 36603739296085681 := by decide +kernel

private theorem harmonicTotal : harmonicGrid 1152921504606846976 0 20 = 16648370709119440695 := by
  have group0 := joinBlocks
    (joinBlocks (joinBlocks block0 block1) (joinBlocks block2 block3))
    (joinBlocks (joinBlocks block4 block5) (joinBlocks block6 block7))
  have group1 := joinBlocks
    (joinBlocks (joinBlocks block8 block9) (joinBlocks block10 block11))
    (joinBlocks (joinBlocks block12 block13) (joinBlocks block14 block15))
  have group2 := joinBlocks
    (joinBlocks (joinBlocks block16 block17) (joinBlocks block18 block19))
    (joinBlocks (joinBlocks block20 block21) (joinBlocks block22 block23))
  have group3 := joinBlocks
    (joinBlocks (joinBlocks block24 block25) (joinBlocks block26 block27))
    (joinBlocks (joinBlocks block28 block29) (joinBlocks block30 block31))
  exact joinBlocks (joinBlocks group0 group1) (joinBlocks group2 group3)

private theorem harmonic_enclosure :
    (16648370709119440695 : ℝ) ≤ 1152921504606846976 * (harmonic 1048576 : ℝ) ∧
    (1152921504606846976 : ℝ) * (harmonic 1048576 : ℝ) ≤ 16648370709120489271 := by
  have h := harmonicGrid_bounds 1152921504606846976 0 20
  rw [harmonicTotal] at h
  norm_num only [Nat.reducePow, Nat.zero_add, harmonic_zero, Rat.cast_zero, sub_zero,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub, Nat.cast_add] at h
  exact h

theorem gamma_lower : (577215 : ℝ)/1000000 ≤ Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 1048576
  change (harmonic 1048576 : ℝ) - Real.log (1048576 + 1) < Real.eulerMascheroniConstant at h
  rw [show (1048576 : ℝ) + 1 = 1048577 by norm_num] at h
  have logUpper : Real.log (1048577 : ℝ) < 1386294457/100000000 := by interval_cert 40 14
  linarith only [h, harmonic_enclosure.1, logUpper]

theorem gamma_upper : Real.eulerMascheroniConstant ≤ (577217 : ℝ)/1000000 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1048576
  change Real.eulerMascheroniConstant < (harmonic 1048576 : ℝ) - Real.log 1048576 at h
  have logLower : (1386294360 : ℝ)/100000000 < Real.log 1048576 := by interval_cert 40 14
  linarith only [h, harmonic_enclosure.2, logLower]

end LegendreP2.Proofs.G03
