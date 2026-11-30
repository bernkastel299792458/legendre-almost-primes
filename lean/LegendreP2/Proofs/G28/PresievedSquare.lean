import LegendreP2.Proofs.G28.AnalyticWheel
import LegendreP2.Selberg.Quadratic

/-! S7 EXTENSION_PROOF §§I–II. The finite square used by the long wheel
cells has arbitrary normalized weights and includes a coprimality test
before its lcm expansion. Its discrepancy is charged on the quotient
interval for the same lcm. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

/-- The actual wheel survivors at multiples of a second modulus. -/
def presievedHits (M lo hi d : ℕ) : ℕ :=
  (((Finset.Ioc lo hi).filter fun k => k.Coprime M ∧ d ∣ k)).card

private theorem count_Ioc (M lo hi : ℕ) :
    ((Finset.Ioc lo hi).filter fun k => k.Coprime M).card =
      wheelCount M (lo+1) (hi-lo) := by
  apply card_bij (fun i _ => i-(lo+1))
  · intro i hi'
    obtain ⟨hb, hcop⟩ := mem_filter.mp hi'
    obtain ⟨hl, hh⟩ := mem_Ioc.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      by simpa only [show lo+1+(i-(lo+1)) = i by omega] using hcop⟩
  · intro i h j h' eq
    have := (mem_Ioc.mp (mem_filter.mp h).1).1
    have := (mem_Ioc.mp (mem_filter.mp h').1).1
    omega
  · intro i ih
    obtain ⟨hb, hcop⟩ := mem_filter.mp ih
    have := mem_range.mp hb
    exact ⟨lo+1+i, mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hcop⟩, by omega⟩

theorem presievedHits_eq (M lo hi d : ℕ) (hd : 0 < d) (hc : d.Coprime M) :
    presievedHits M lo hi d = wheelCount M (lo/d+1) (hi/d-lo/d) := by
  rw [← count_Ioc]
  apply card_bij (fun k _ => k/d)
  · intro k hk
    obtain ⟨hb, hm, dv⟩ := mem_filter.mp hk
    obtain ⟨hl, hh⟩ := mem_Ioc.mp hb
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_,
      Nat.div_le_div_right hh⟩, ?_⟩
    · rwa [Nat.div_mul_cancel dv]
    · have hmul : (k/d*d).Coprime M := by rwa [Nat.div_mul_cancel dv]
      exact (Nat.coprime_mul_iff_left.mp hmul).1
  · intro k hk j hj he
    have eq := congrArg (· * d) he
    simpa only [Nat.div_mul_cancel (mem_filter.mp hk).2.2,
      Nat.div_mul_cancel (mem_filter.mp hj).2.2] using eq
  · intro i hi'
    obtain ⟨hb, hcop⟩ := mem_filter.mp hi'
    obtain ⟨hl, hh⟩ := mem_Ioc.mp hb
    refine ⟨i*d, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,
      (Nat.le_div_iff_mul_le hd).mp hh⟩, Nat.coprime_mul_iff_left.mpr ⟨hcop,hc⟩,
      dvd_mul_left _ _⟩, Nat.mul_div_cancel _ hd⟩

private theorem sq_lcm (S : Finset ℕ) (w : ℕ → ℝ) (b : ℕ) :
    (divisorPoly S w b)^2 = ∑ d ∈ S, ∑ e ∈ S,
      if Nat.lcm d e ∣ b then w d*w e else 0 := by
  rw [divisorPoly, sq, sum_mul]
  simp_rw [mul_sum, sum_filter, ite_sum_zero, ← ite_and, Nat.lcm_dvd_iff]

/-- The long-wheel certificate can calculate this single sum instead of the
double lcm sum when checking its chosen inverse Möbius coordinates. -/
theorem presieved_square_diagonal (S : Finset ℕ) (w : ℕ → ℝ)
    (closed : ∀ d ∈ S, ∀ e, e ∣ d → e ∈ S) (pos : ∀ d ∈ S, d ≠ 0) :
    gramForm S w w = ∑ k ∈ S, (k.totient : ℝ) * (∑ d ∈ S with k ∣ d, w d / (d : ℝ)) ^ 2 :=
  LegendreP2.Selberg.quadratic_diagonal _ closed pos _

/-- Main and discrepancy terms for an arbitrary finite pre-sieved square.
The weight at one is the only normalization needed for the majorant. -/
theorem wheelCount_le_presieved_square (M P lo hi : ℕ) (S : Finset ℕ)
    (w : ℕ → ℝ) (h1 : 1 ∈ S) (hw : w 1 = 1) (hP : ∀ d ∈ S, d ∣ P)
    (x v err : ℝ)
    (hd : ∀ a ∈ S, ∀ b ∈ S,
      |(presievedHits M lo hi (Nat.lcm a b) : ℝ) - v*x/(Nat.lcm a b)| ≤ err) :
    (wheelCount (M*P) (lo+1) (hi-lo) : ℝ) ≤ v*x*gramForm S w w +
      err * (∑ a ∈ S, |w a|)^2 := by
  classical
  let I := (Finset.Ioc lo hi).filter fun b => b.Coprime M
  have point (b : ℕ) : (if b.Coprime P then (1 : ℝ) else 0) ≤ (divisorPoly S w b)^2 := by
    by_cases good : b.Coprime P
    · have filt : S.filter (· ∣ b) = {1} := by
        ext a
        simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨ha, hb⟩ => Nat.eq_one_of_dvd_coprimes good hb (hP a ha),
          fun h => h ▸ ⟨h1, one_dvd b⟩⟩
      rw [if_pos good]
      simp [divisorPoly, filt, hw]
    · simpa [good] using sq_nonneg (divisorPoly S w b)
  have eqC : wheelCount (M*P) (lo+1) (hi-lo) = (I.filter fun k => k.Coprime P).card := by
    rw [← count_Ioc]
    simp only [I, filter_filter, Nat.coprime_mul_iff_right]
  calc
    _ = ∑ b ∈ I, if b.Coprime P then 1 else 0 := by rw [eqC, sum_boole]
    _ ≤ ∑ b ∈ I, (divisorPoly S w b)^2 := sum_le_sum fun b _ => point b
    _ = ∑ a ∈ S, ∑ b ∈ S, w a*w b * presievedHits M lo hi (Nat.lcm a b) := by
      simp_rw [sq_lcm]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp only [← sum_filter, sum_const, nsmul_eq_mul, I, filter_filter, presievedHits]
      ring
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((v*x)*(w a*w b/(Nat.lcm a b)) + err*(|w a| * |w b|)) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      let D := (presievedHits M lo hi (Nat.lcm a b) : ℝ) - v*x/(Nat.lcm a b)
      have absBound : w a*w b*D ≤ |w a*w b| * err :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd _ ha _ hb) (abs_nonneg _))
      rw [abs_mul] at absBound
      calc
        _ = (v*x)*(w a*w b/(Nat.lcm a b)) + w a*w b*D := by dsimp [D]; ring
        _ ≤ _ := add_le_add (le_refl _) (by simpa only [mul_comm err] using absBound)
    _ = _ := by
      simp only [gramForm, sq, sum_add_distrib, mul_sum, sum_mul]
      congr 1
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring

/-- On a hard row, the real lcm intervals have common numerator endpoints
`n²,n²+2n` and denominator `q*lcm a b`. -/
theorem outerCharge_le_presieved_square (r : BandRow) (n q M P : ℕ)
    (hD : 1 < (r.kernel n).D) (hard : r.delta = 0) (hq : 0 < q) (hz : (r.kernel n).z ≤ q)
    (small : ∀ p : ℕ, p.Prime → p ∣ M*P → (p:ℝ) < (r.kernel n).z)
    (S : Finset ℕ) (w : ℕ → ℝ) (h1 : 1 ∈ S) (hw : w 1 = 1) (hP : ∀ d ∈ S, d ∣ P)
    (v err : ℝ) (lcms : ∀ a ∈ S, ∀ b ∈ S, 0 < Nat.lcm a b ∧ (Nat.lcm a b).Coprime M)
    (discrepancy : ∀ a ∈ S, ∀ b ∈ S, let d := q * Nat.lcm a b
      |(wheelCount M (n^2/d+1) ((n^2+2*n)/d-n^2/d) : ℝ) - v * (2*(n:ℝ)/q)/(Nat.lcm a b)| ≤ err) :
    outerCharge r n q ≤ ((r.kernel n).W-(r.kernel n).w q) *
      (v*(2*(n:ℝ)/q)*gramForm S w w + err*(∑ a ∈ S, |w a|)^2) := by
  apply (outerCharge_le_wheelCount r n q (M*P) hD hard hq hz small).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (min_le_left _ _))
  apply wheelCount_le_presieved_square _ _ _ _ _ _ h1 hw hP
  intro a ha b hb
  rcases lcms a ha b hb with ⟨pos, cop⟩
  rw [presievedHits_eq _ _ _ _ pos cop]
  simpa only [Nat.div_div_eq_div_mul] using discrepancy a ha b hb

#print axioms presievedHits_eq
#print axioms presieved_square_diagonal
#print axioms wheelCount_le_presieved_square
#print axioms outerCharge_le_presieved_square
end
end LegendreP2.Proofs.G28
