import HardMoment
import LegendreP2.Proofs.G15.Period
namespace K1Next.Parity
open LegendreP2.Skeleton LegendreP2.Proofs Finset Real
noncomputable section
set_option maxHeartbeats 0

def parityWeight (n : ℕ) : ℝ := if n%4=0 then 0 else if n%4=2 then 3 else 1
theorem local_nonneg (n : ℕ) : 0≤parityWeight n := by unfold parityWeight; split_ifs <;> norm_num

theorem odd_mul {d k : ℕ} (hd : Odd d) : parityWeight (d*k)=parityWeight k := by
  have h1 := Nat.odd_iff.mp hd
  have d4 : d%4=1 ∨ d%4=3 := by omega
  have k4 : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  unfold parityWeight
  rw [Nat.mul_mod]
  rcases d4 with h|h <;> rcases k4 with a|a|a|a <;> rw [h,a] <;> norm_num

theorem prefixBound (N : ℕ) : G15.positivePrefix parityWeight N ≤ 5/4*(N:ℝ)+3/2 := by
  apply G15.periodic_prefix_bound parityWeight 4 (by decide) _ _ _ _ _ N
  · intro m; unfold parityWeight; simp [Nat.add_mod]
  · norm_num [G15.positivePrefix,Finset.sum_range_succ,parityWeight]
  · intro k hk; interval_cases k <;> norm_num [G15.positivePrefix,Finset.sum_range_succ,parityWeight]

theorem count (S : Finset ℕ) (R : ℝ) (hR : 0≤R) (d : ℕ) (odd : Odd d)
    (hyp : ∀m∈S, 0 < m ∧ (m:ℝ)≤R ∧ d∣m) :
    ∑ m ∈ S, parityWeight m ≤ (5/4)*(R/d) + (3/2)*Real.sqrt (R/d) := by
  have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; subst d; simpa using odd)
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  let N := ⌊R⌋₊/d
  have facts (m : ℕ) (hm : m∈S) : 0 < m/d ∧ m/d≤N ∧ m/d*d=m := by
    obtain ⟨mp,mb,md⟩ := hyp m hm
    exact ⟨Nat.div_pos (Nat.le_of_dvd mp md) dp, Nat.div_le_div_right (Nat.le_floor mb), Nat.div_mul_cancel md⟩
  have le : ∑ m ∈ S, parityWeight m ≤ G15.positivePrefix parityWeight N := by
    unfold G15.positivePrefix
    apply sum_le_sum_of_injOn (fun m : ℕ => m/d-1)
    · intro m hm n hn h
      obtain ⟨p,_,eq⟩ := facts m hm
      obtain ⟨p',_,eq'⟩ := facts n hn
      change m/d-1=n/d-1 at h
      have he : m/d=n/d := by omega
      rwa [←eq,←eq',he]
    · intro t ht; obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      obtain ⟨p,b,_⟩ := facts m hm
      exact mem_range.mpr (by omega)
    · intro m hm
      obtain ⟨p,_,e⟩ := facts m hm
      have he : m/d-1+1=m/d := by omega
      change parityWeight m ≤ parityWeight (m/d-1+1)
      rw [he,←odd_mul (k:=m/d) odd,Nat.mul_comm d,e]
    · intro k _ _
      exact local_nonneg _
  by_cases some : S.Nonempty
  · obtain ⟨m,hm⟩ := some
    have mx := hyp m hm
    have dd := ((Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd mx.1 mx.2.2)).trans mx.2.1
    have one : 1≤Real.sqrt (R/d) := by
      apply (Real.one_le_sqrt).mpr
      exact (one_le_div dr).mpr dd
    have NN : (N:ℝ)≤R/d := Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hR) dr.le)
    have aa := le.trans (prefixBound N)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp some,sum_empty]
    positivity

#print axioms count
end
end K1Next.Parity
