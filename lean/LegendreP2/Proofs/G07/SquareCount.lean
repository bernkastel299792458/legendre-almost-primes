import LegendreP2.Skeleton.SieveWeight

/-! S1 WEIGHTS §3, equations (6) and (6a). We count the multiples of each
small square, and inject the integers carrying a large square into the set of
their possible quotients in the open window between consecutive squares. -/

namespace LegendreP2.Proofs.G07

open LegendreP2.Skeleton Finset

/-- The multiples of a fixed square in the window have spacing `p^2`. -/
theorem small_square_count (n p : ℕ) (hp : 0 < p) :
    (((squareWindow n).filter (fun m => p ^ 2 ∣ m)).card : ℝ) ≤
      2*(n:ℝ)/(p:ℝ)^2+1 := by
  let d := p ^ 2
  have hd : 0 < d := pow_pos hp _
  let a := n ^ 2
  let b := a + 2*n
  let S := (squareWindow n).filter (fun m => d ∣ m)
  have hcard : S.card ≤ (Ioc (a/d) (b/d)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m / d)
    · intro m hm
      obtain ⟨hwin, hdiv⟩ := mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hwin
      apply mem_Ioc.mpr
      constructor
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        rwa [Nat.div_mul_cancel hdiv]
      · exact Nat.div_le_div_right ((window_end n m).mp hhi)
    · intro x hx y hy hxy
      have hx' := Nat.div_mul_cancel (mem_filter.mp hx).2
      have hy' := Nat.div_mul_cancel (mem_filter.mp hy).2
      exact hx'.symm.trans ((congrArg (· * d) hxy).trans hy')
  rw [Nat.card_Ioc] at hcard
  have hdiv := Nat.add_div_le_div_add_div_add_one a (2*n) d
  have hn : S.card ≤ (2*n)/d + 1 := hcard.trans <| Nat.sub_le_iff_le_add'.mpr <| by
    simpa only [b, Nat.add_assoc] using hdiv
  have hr : (S.card : ℝ) ≤ ((2*n/d : ℕ) : ℝ)+1 := by exact_mod_cast hn
  refine hr.trans (add_le_add ?_ (le_refl 1))
  simpa [d] using (Nat.cast_div_le (m := 2*n) (n := d) (α := ℝ))

private theorem separation (n j p q : ℕ) (hj : 0 < j)
    (hlo : n^2 < j*p^2) (hpq : p < q) : (n+1)^2 ≤ j*q^2 := by
  have hjp : j*p^2 ≤ (j*p)^2 := by
    calc
      j*p^2 ≤ j*(j*p^2) := Nat.le_mul_of_pos_left _ hj
      _ = (j*p)^2 := by ring
  have hn : n ≤ j*p := by
    by_contra! h
    have he : (j*p)^2 ≤ n^2 := Nat.pow_le_pow_left h.le 2
    omega
  calc
    (n+1)^2 ≤ j*(p+1)^2 := by nlinarith
    _ ≤ j*q^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq 2)

/-- For each large square choose one divisor prime. Its positive quotient
determines the integer, since no two different squares times the same quotient
belong to the window. -/
theorem large_square_count (n : ℕ) (_hn : 0 < n) (T : ℝ) (hT : 0 < T) :
    (((squareWindow n).filter (fun m : ℕ => ∃ p ∈ m.primeFactors, T < (p:ℝ) ∧ p^2 ∣ m)).card : ℝ) ≤
      ((n:ℝ)^2+2*n)/T^2 := by
  classical
  let P (m : ℕ) := ∃ p ∈ m.primeFactors, T < (p : ℝ) ∧ p^2 ∣ m
  let S := (squareWindow n).filter P
  let f (m : ℕ) := if h : P m then h.choose else 0
  let j (m : ℕ) := m / (f m)^2
  let B : ℝ := ((n:ℝ)^2+2*n)/T^2
  have data {m : ℕ} (hm : m ∈ S) :
      n^2 < m ∧ m < (n+1)^2 ∧ T < (f m : ℝ) ∧ 0 < j m ∧ j m * (f m)^2 = m := by
    obtain ⟨hw, hP⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hw
    have hs : f m ∈ m.primeFactors ∧ T < (f m : ℝ) ∧ (f m)^2 ∣ m := by
      simpa [f, hP] using hP.choose_spec
    have hp := Nat.pos_of_mem_primeFactors hs.1
    have hpos : 0 < m := (Nat.zero_le _).trans_lt hlo
    exact ⟨hlo, hhi, hs.2.1, Nat.div_pos (Nat.le_of_dvd hpos hs.2.2) (pow_pos hp _),
      Nat.div_mul_cancel hs.2.2⟩
  have hcard : S.card ≤ (Ioc 0 ⌊B⌋₊).card := by
    apply Finset.card_le_card_of_injOn j
    · intro m hm
      obtain ⟨_, hhi, hTf, hj, he⟩ := data hm
      apply mem_Ioc.mpr
      refine ⟨hj, Nat.le_floor ((le_div_iff₀ (pow_pos hT 2)).mpr ?_)⟩
      calc
        (j m : ℝ)*T^2 ≤ (j m : ℝ)*(f m : ℝ)^2 := by gcongr <;> linarith
        _ = (m : ℝ) := by exact_mod_cast he
        _ ≤ (n:ℝ)^2+2*n := by exact_mod_cast (window_end n m).mp hhi
    · intro a ha b hb hab
      obtain ⟨ha₁, ha₂, _, hja, he₁⟩ := data ha
      obtain ⟨hb₁, hb₂, _, hjb, he₂⟩ := data hb
      rcases lt_trichotomy (f a) (f b) with h | h | h
      · rw [← he₁] at ha₁
        have h' := separation n (j a) (f a) (f b) hja ha₁ h
        rw [hab, he₂] at h'
        omega
      · rw [← he₁, ← he₂, hab, h]
      · rw [← he₂] at hb₁
        have h' := separation n (j b) (f b) (f a) hjb hb₁ h
        rw [← hab, he₁] at h'
        omega
  have hcount : S.card ≤ ⌊B⌋₊ := by simpa [Nat.card_Ioc] using hcard
  exact (Nat.cast_le.mpr hcount).trans (Nat.floor_le (by dsimp [B]; positivity))

end LegendreP2.Proofs.G07
