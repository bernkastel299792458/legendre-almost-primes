import LegendreP2.Proofs.G06.W0
import LegendreP2.Greaves.Defs
import LegendreP2.Greaves.FactorMass

/-! S1 WEIGHTS §3, the eligible-pair argument from Greaves/Pointwise for W1. Once a single debit is
missing, the two least prime factors give distinct outer marks. Together
their debits pay the whole root weight, for the curvature of the given row. -/
namespace LegendreP2.Proofs.G06
open Skeleton Finset
noncomputable section

private theorem lt_cut_iff (k : Greaves) (hk : k.Valid) {p q : ℕ}
    (hp : k.z ≤ (p : ℝ)) (hq : 0 < q) :
    (p : ℝ) < k.cut q ↔ p < q ∧ (p : ℝ) ^ 2 * q < k.D := by
  let P : LegendreP2.Greaves.Params := ⟨k.D, k.g, k.U, k.V, k.z, k.Z⟩
  have hP : P.Admissible := ⟨hk.base, hk.vpos, hk.ordered, hk.u_third, hk.degree,
    (add_comm _ _).trans hk.balance.symm, hk.initial, hk.split, hk.terminal, hk.cube⟩
  exact P.lt_cut_iff hP hp hq

/-- The outer marks p and q pay W-w(p) and w(p) respectively. -/
theorem pair_debits (k : Greaves) (hk : k.Valid) {m : ℕ} (hm : 0 < m)
    (hs : LegendreP2.Greaves.Rough m k.z)
    (hb : ¬ ∃ p ∈ primeBand m k.z k.y, p ^ 2 ∣ m)
    {b : ℕ} (hbmem : b ∈ primeBand m k.z k.y)
    (hmiss : ¬ LegendreP2.Greaves.Rough (m / b) (k.cut b))
    (hnon : ∀ v q : ℕ, 0 ≤ markCharge k q v)
    (hmin : k.z ≤ (m.minFac : ℝ) →
      k.W - k.w m.minFac ≤ markCharge k m.minFac (m / m.minFac)) :
    k.W ≤ ∑ q ∈ primeBand m k.z k.y, markCharge k q (m / q) := by
  classical
  obtain ⟨hbf, _, hby⟩ := Finset.mem_filter.mp hbmem
  have hbp := Nat.prime_of_mem_primeFactors hbf
  have hbd := Nat.dvd_of_mem_primeFactors hbf
  unfold LegendreP2.Greaves.Rough at hmiss
  push Not at hmiss
  obtain ⟨a, ha, hacut⟩ := hmiss
  have ham : a ∈ m.primeFactors := (Nat.prime_of_mem_primeFactors ha).mem_primeFactors
    ((Nat.dvd_of_mem_primeFactors ha).trans (Nat.div_dvd_of_dvd hbd)) hm.ne'
  obtain ⟨hab, hc⟩ := (lt_cut_iff k hk (hs _ ham) hbp.pos).mp hacut
  let p := m.minFac
  let q := (m / p).minFac
  obtain ⟨(hpf : p ∈ m.primeFactors), (hqf : q ∈ (m / p).primeFactors), hpa, hqb⟩ :=
    LegendreP2.Greaves.first_two_factors ham hbf hab
  have hpd := Nat.dvd_of_mem_primeFactors hpf
  have hqdiv := Nat.dvd_of_mem_primeFactors hqf
  have hqp := Nat.prime_of_mem_primeFactors hqf
  have hqd : q ∣ m := hqdiv.trans (Nat.div_dvd_of_dvd hpd)
  have hqm := hqp.mem_primeFactors hqd hm.ne'
  have hpz := hs p hpf
  have hqz := hs q hqm
  have hpab : (p : ℝ) < b := by exact_mod_cast hpa.trans_lt hab
  have hqbr : (q : ℝ) ≤ b := by exact_mod_cast hqb
  have hpmark : p ∈ primeBand m k.z k.y :=
    Finset.mem_filter.mpr ⟨hpf, hpz, hpab.trans hby⟩
  have hqmark : q ∈ primeBand m k.z k.y :=
    Finset.mem_filter.mpr ⟨hqm, hqz, hqbr.trans_lt hby⟩
  have hprod := Nat.mul_dvd_of_dvd_div hpd hqdiv
  have hpq : p < q := by
    apply lt_of_le_of_ne (Nat.minFac_le_of_dvd hqp.two_le hqd)
    rintro heq
    exact hb ⟨p, hpmark, by simpa [pow_two, ← heq] using hprod⟩
  have hpqD : (p : ℝ) ^ 2 * q < k.D := by
    have hpar : (p : ℝ) ≤ a := by exact_mod_cast hpa
    calc
      (p : ℝ) ^ 2 * q ≤ (a : ℝ) ^ 2 * b := by gcongr
      _ < k.D := hc
  have hpquot : p ∣ m / q := Nat.dvd_div_of_mul_dvd (by simpa [Nat.mul_comm q p] using hprod)
  have hvpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hqd) hqp.pos
  have hpinner : p ∈ primeBand (m / q) k.z (k.cut q) := Finset.mem_filter.mpr
    ⟨(Nat.prime_of_mem_primeFactors hpf).mem_primeFactors hpquot hvpos.ne', hpz,
      (lt_cut_iff k hk hpz hqp.pos).mpr ⟨hpq, hpqD⟩⟩
  have hrinner : LegendreP2.Greaves.Rough ((m / q) / p) q := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm q p, ← Nat.div_div_eq_div_mul]
    intro r hr
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    exact_mod_cast Nat.minFac_le_of_dvd hrp.two_le (hrd.trans (Nat.div_dvd_of_dvd hqdiv))
  have hI : siftIndicator ((m / q) / p) q = 1 := if_pos hrinner
  have indicator_nonneg (v : ℕ) (u : ℝ) : 0 ≤ siftIndicator v u := by
    unfold siftIndicator
    split <;> norm_num
  have hpterm : k.w p ≤ ∑ r ∈ primeBand (m / q) k.z (k.cut q),
      k.w r * siftIndicator ((m / q) / r) q := by
    simpa only [hI, mul_one] using Finset.single_le_sum
      (s := primeBand (m / q) k.z (k.cut q)) (f := fun r => k.w r * siftIndicator ((m / q) / r) q)
      (fun r hr => mul_nonneg (LegendreP2.Proofs.G06.greaves_nonneg k hk r (Finset.mem_filter.mp hr).2.1)
        (indicator_nonneg _ _)) hpinner
  have hqcharge : k.w p ≤ markCharge k q (m / q) :=
    hpterm.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (indicator_nonneg _ _)))
  have hpcharge : k.W - k.w p ≤ markCharge k p (m / p) := hmin hpz
  have hrest := Finset.single_le_sum
    (s := (primeBand m k.z k.y).erase p) (f := fun r => markCharge k r (m / r))
    (fun r _ => hnon (m / r) r) (Finset.mem_erase.mpr ⟨hpq.ne', hqmark⟩)
  have heq := Finset.add_sum_erase (primeBand m k.z k.y) (fun r => markCharge k r (m / r)) hpmark
  linarith only [hpcharge, hqcharge, hrest, heq]

end
end LegendreP2.Proofs.G06
