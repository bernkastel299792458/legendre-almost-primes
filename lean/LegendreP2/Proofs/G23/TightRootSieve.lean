import LegendreP2.Skeleton.Low

/-! S9 §§3–4, an alternative finite lower sieve for the slab [46,50].
The wheel is exact. The other primes use the first four Bonferroni sums.
Every lattice payment is made on the original square window. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton
noncomputable section

def divSiftOK (ps : List ℕ) (d m : ℕ) : Prop :=
  d ∣ m ∧ ∀ q ∈ ps, ¬ q ∣ m / d

open Classical in
def divSiftMass (n : ℕ) (δ : ℝ) (ps : List ℕ) (d : ℕ) : ℝ :=
  weightedTotal n δ (fun m => if divSiftOK ps d m then 1 else 0)

theorem ok_mul_iff (ps : List ℕ) (d p m : ℕ) (hd : 0 < d) (hp : 0 < p)
    (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    divSiftOK ps (d*p) m ↔ divSiftOK ps d m ∧ p ∣ m/d := by
  have hdiv : d*p ∣ m ↔ d ∣ m ∧ p ∣ m/d := by
    constructor
    · rintro ⟨k, rfl⟩
      simp [Nat.mul_assoc, hd]
    · rintro ⟨⟨k,rfl⟩, hk⟩
      rw [Nat.mul_div_cancel_left _ hd] at hk
      obtain ⟨t,rfl⟩ := hk
      exact ⟨t, (Nat.mul_assoc ..).symm⟩
  by_cases hm : d*p ∣ m
  · obtain ⟨k,rfl⟩ := hm
    have hpos := Nat.mul_pos hd hp
    have hrem : (∀ q ∈ ps, ¬ q ∣ k) ↔ (∀ q ∈ ps, ¬ q ∣ p*k) := by
      constructor
      · intro h q hq hdv
        exact h q hq ((hc q hq).dvd_mul_left.mp hdv)
      · intro h q hq hqk
        exact h q hq (dvd_mul_of_dvd_right hqk p)
    simp only [divSiftOK, Nat.mul_div_cancel_left _ hpos, dvd_mul_right, true_and]
    simp only [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd, dvd_mul_right, true_and, and_true]
    exact hrem
  · simp only [divSiftOK, hm, false_and, false_iff]
    exact fun h => hm (hdiv.mpr ⟨h.1.1,h.2⟩)

theorem divSiftMass_split (n : ℕ) (δ : ℝ) (ps : List ℕ) (d p : ℕ)
    (hd : 0 < d) (hp : 0 < p) (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    divSiftMass n δ (p :: ps) d =
      divSiftMass n δ ps d - divSiftMass n δ ps (d*p) := by
  classical
  unfold divSiftMass weightedTotal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  rw [← mul_sub, ok_mul_iff ps d p m hd hp hc]
  have cons : divSiftOK (p :: ps) d m ↔ divSiftOK ps d m ∧ ¬p ∣ m/d := by
    simp [divSiftOK, and_left_comm, and_comm]
  rw [cons]
  by_cases h1 : divSiftOK ps d m <;> by_cases h2 : p ∣ m/d <;> simp [h1,h2]

theorem windowWeight_nonnegative (n m : ℕ) (δ : ℝ) : 0 ≤ windowWeight n δ m := by
  unfold windowWeight
  split
  · split
    · norm_num
    · exact le_max_left .. 
  · norm_num

theorem divSiftMass_nonneg (n : ℕ) (δ : ℝ) (ps : List ℕ) (d : ℕ) :
    0 ≤ divSiftMass n δ ps d := by
  classical
  unfold divSiftMass weightedTotal
  exact Finset.sum_nonneg fun m _ => mul_nonneg (windowWeight_nonnegative n m δ)
    (by dsimp only; split <;> norm_num)

def wheelMain (ps : List ℕ) : ℚ := (ps.map fun (p : ℕ) => 1-1/(p:ℚ)).prod

structure BonLevels where
  zero : ℚ
  one : ℚ
  two : ℚ
  three : ℚ
  deriving DecidableEq, Repr

def bonLevels (v : ℚ) (step : ℕ → ℚ) : List ℕ → BonLevels
  | [] => ⟨v,v,v,v⟩
  | p :: ps =>
    let s := bonLevels v step ps
    ⟨s.zero, s.one + step p * s.zero, s.two + step p * s.one,
      s.three + step p * s.two⟩

def bonMain (a b : List ℕ) : BonLevels := bonLevels (wheelMain a) (fun p => -(1/(p:ℚ))) b
def bonError (a b : List ℕ) : BonLevels := bonLevels (2^a.length) (fun _ => 1) b

theorem divSiftMass_le_quotient (n : ℕ) (δ : ℝ) (ps : List ℕ) (d : ℕ) (Z : ℝ)
    (hcover : ∀ q : ℕ, q.Prime → (q:ℝ) < Z → q ∈ ps) :
    divSiftMass n δ ps d ≤
      weightedTotal n δ (fun m => if d ∣ m then siftIndicator (m/d) Z else 0) := by
  classical
  unfold divSiftMass weightedTotal
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (windowWeight_nonnegative n m δ)
  by_cases hm : divSiftOK ps d m
  · have hk : ∀ q ∈ (m/d).primeFactors, Z ≤ (q:ℝ) := by
      intro q hq
      by_contra! h
      exact hm.2 q (hcover q (Nat.prime_of_mem_primeFactors hq) h)
        (Nat.dvd_of_mem_primeFactors hq)
    simp only [if_pos hm, if_pos hm.1, siftIndicator, if_pos hk, le_refl]
  · simp only [if_neg hm, siftIndicator]
    split <;> first | positivity | split <;> norm_num

theorem divSiftMass_le_siftIndicator (n : ℕ) (δ : ℝ) (ps : List ℕ) (Z : ℝ)
    (hcover : ∀ q : ℕ, q.Prime → (q:ℝ) < Z → q ∈ ps) :
    divSiftMass n δ ps 1 ≤ weightedTotal n δ (fun m => siftIndicator m Z) := by
  simpa using divSiftMass_le_quotient n δ ps 1 Z hcover

private theorem primeSplit {p : ℕ} {ps : List ℕ}
    (hpr : ∀ q ∈ p :: ps, Nat.Prime q) (hnd : (p :: ps).Nodup) :
    (∀ q ∈ ps, Nat.Prime q) ∧ ps.Nodup ∧ Nat.Prime p ∧ ∀ q ∈ ps, Nat.Coprime q p := by
  have hp := hpr p List.mem_cons_self
  have hn := List.nodup_cons.mp hnd
  have ht : ∀ q ∈ ps, Nat.Prime q := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
  exact ⟨ht, hn.2, hp, fun q hq => (Nat.coprime_primes (ht q hq) hp).mpr
    (fun h => hn.1 (h ▸ hq))⟩

private theorem unit_mul (n d p : ℕ) (δ : ℝ) :
    (1-δ)*(2*n)/((d*p:ℕ):ℝ) = ((1-δ)*(2*n)/(d:ℝ)) / p := by
  push_cast
  ring

private theorem wheelBounds (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (n : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : 0 < δ ∧ δ ≤ 1/2) (A : List ℕ)
    (hpr : ∀ p ∈ A, Nat.Prime p) (hnd : A.Nodup) (d : ℕ) (hd : 0 < d) :
    |divSiftMass n δ A d - (1-δ)*(2*n)/d * (wheelMain A : ℝ)| ≤ (2:ℝ)^A.length := by
  classical
  induction A generalizing d with
  | nil =>
    have hr := residue n d 0 δ hn hd hd ⟨hδ.1.le,hδ.2⟩
    have hh : (0:ℝ) < 2*n := by positivity
    have he := (smooth ((n:ℝ)^2) (2*n) d 0 δ hh (Nat.cast_pos.mpr hd) hδ).trans
      (min_le_left ..)
    simpa [divSiftMass, divSiftOK, Nat.dvd_iff_mod_eq_zero, wheelMain, hr] using
      (show |latticeError ((n:ℝ)^2) (2*n) d 0 δ| ≤ 1 from he)
  | cons p ps ih =>
    obtain ⟨ht, hnt, hp, hc⟩ := primeSplit hpr hnd
    have h1 := abs_le.mp (ih ht hnt d hd)
    have h2 := abs_le.mp (ih ht hnt (d*p) (Nat.mul_pos hd hp.pos))
    rw [unit_mul] at h2
    rw [divSiftMass_split n δ ps d p hd hp.pos hc, abs_le]
    rw [show wheelMain (p::ps) = (1-1/(p:ℚ)) * wheelMain ps by rfl]
    simp only [Rat.cast_mul, Rat.cast_sub,
      Rat.cast_one, Rat.cast_div, Rat.cast_natCast, List.length_cons, pow_succ]
    constructor
    · linear_combination h1.1 + h2.2
    · linear_combination h1.2 + h2.1

theorem bonBounds (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (n : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : 0 < δ ∧ δ ≤ 1/2) (A B : List ℕ)
    (hpr : ∀ p ∈ B ++ A, Nat.Prime p) (hnd : (B ++ A).Nodup)
    (d : ℕ) (hd : 0 < d) :
    let u := (1-δ)*(2*n)/(d:ℝ)
    let m := divSiftMass n δ (B ++ A) d
    let t := bonMain A B
    let e := bonError A B
    m ≤ u*(t.zero:ℝ) + (e.zero:ℝ) ∧
    u*(t.one:ℝ) - (e.one:ℝ) ≤ m ∧
    m ≤ u*(t.two:ℝ) + (e.two:ℝ) ∧
    u*(t.three:ℝ) - (e.three:ℝ) ≤ m := by
  dsimp only
  induction B generalizing d with
  | nil =>
    simp only [List.nil_append] at hpr hnd ⊢
    have wh := abs_le.mp (wheelBounds residue smooth n δ hn hδ A hpr hnd d hd)
    simp only [bonMain, bonError, bonLevels, Rat.cast_pow, Rat.cast_ofNat]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [wh.1,wh.2]
  | cons p ps ih =>
    simp only [List.cons_append] at hpr hnd ⊢
    obtain ⟨ht,hnt,hp,hc⟩ := primeSplit hpr hnd
    obtain ⟨a0,a1,a2,a3⟩ := ih ht hnt d hd
    obtain ⟨b0,b1,b2,_⟩ := ih ht hnt (d*p) (Nat.mul_pos hd hp.pos)
    have bnn := divSiftMass_nonneg n δ (ps ++ A) (d*p)
    rw [unit_mul] at b0 b1 b2
    rw [divSiftMass_split n δ (ps ++ A) d p hd hp.pos hc]
    simp only [bonMain,bonError,bonLevels,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_mul]
    unfold bonMain bonError at a0 a1 a2 a3 b0 b1 b2
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination a0 + bnn
    · linear_combination a1 + b0
    · linear_combination a2 + b1
    · linear_combination a3 + b2

end
end LegendreP2.Proofs.G23
