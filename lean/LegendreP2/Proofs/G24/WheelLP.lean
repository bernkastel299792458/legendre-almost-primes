import LegendreP2.Skeleton.Wheel

/-! F1b, S8/FINITE8.md §有限上筛的原问题与对偶.
In an arbitrary window, divide the multiples of each support divisor by that
divisor. Two injections compare the surviving quotients to wheel windows of
the rounded-down and rounded-up lengths. Sum the pointwise mask inequality
and use the appropriate count bound for each coefficient's sign. -/
namespace LegendreP2.Proofs.G24

open LegendreP2.Skeleton

private theorem wheelCount_period (W q B : ℕ) :
    wheelCount W (q % W) B = wheelCount W q B := by
  unfold wheelCount
  congr 1
  ext j
  have eq : (q % W + j).gcd W = (q + j).gcd W := by
    rw [Nat.gcd_comm _ W, Nat.gcd_rec W, Nat.mod_add_mod,
      ← Nat.gcd_rec W, Nat.gcd_comm]
  simp [Nat.Coprime, eq]

private def positions (W start B : ℕ) : Finset ℕ :=
  (Finset.range B).filter fun i => (start+i).Coprime W

private theorem quotient_bounds (W start B d : ℕ) (hd : 0 < d) (hc : d.Coprime W) :
    let q := (start + d - 1) / d
    let hits := ((positions W start B).filter fun i => d ∣ start+i).card
    wheelCount W q (B / d) ≤ hits ∧ hits ≤ wheelCount W q ((B+d-1)/d) := by
  dsimp only
  let q := (start + d - 1) / d
  let c := (B + d - 1) / d
  have hq : start ≤ d * q := (ceilDiv_le_iff_le_mul hd).mp (by rfl : start ⌈/⌉ d ≤ q)
  have hq' : d * q < start + d := by
    dsimp [q]
    have := Nat.div_mul_le_self (start+d-1) d
    rw [Nat.mul_comm d]
    omega
  have hceil : B ≤ d * c := (ceilDiv_le_iff_le_mul hd).mp (by rfl : B ⌈/⌉ d ≤ c)
  have hstart (j : ℕ) : start ≤ d * (q+j) :=
    hq.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have offset (j : ℕ) : start + (d * (q+j) - start) = d * (q+j) := by
    have := hstart j
    omega
  change wheelCount W q (B/d) ≤ _ ∧ _ ≤ wheelCount W q c
  constructor
  · apply Finset.card_le_card_of_injOn (fun j => d * (q+j) - start)
    · intro j hj
      obtain ⟨hj, hjc⟩ := Finset.mem_filter.mp hj
      have hjB := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      have fit : d * (q+j) < start+B := by
        rw [Nat.mul_add]
        rw [Nat.succ_mul, Nat.mul_comm j d] at hjB
        omega
      simp only [Finset.mem_coe, positions, Finset.mem_filter, Finset.mem_range, offset]
      have hmin := hstart j
      exact ⟨⟨by omega, Nat.coprime_mul_iff_left.mpr ⟨hc, hjc⟩⟩, dvd_mul_right _ _⟩
    · intro j _ k _ he
      dsimp at he
      have eq := congrArg (start + ·) he
      simpa only [offset, Nat.mul_right_inj hd.ne', Nat.add_left_cancel_iff] using eq
  · apply Finset.card_le_card_of_injOn (fun i => (start+i)/d - q)
    · intro i hi
      obtain ⟨⟨hi, hc'⟩, hdiv⟩ : (i < B ∧ (start+i).Coprime W) ∧ d ∣ start+i := by
        simpa [positions] using hi
      have prod := Nat.mul_div_cancel_left' hdiv
      have lo : q ≤ (start+i)/d := (ceilDiv_le_iff_le_mul hd).mpr (by omega)
      have hiq : (start+i)/d < q+c := by
        apply Nat.lt_of_mul_lt_mul_left (a := d)
        rw [prod, Nat.mul_add]
        omega
      have hcop : ((start+i)/d).Coprime W := by
        rw [← prod] at hc'
        exact (Nat.coprime_mul_iff_left.mp hc').2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rwa [show q + ((start+i)/d-q) = (start+i)/d by omega]⟩
    · intro i hi j hj eq
      have pi := Nat.mul_div_cancel_left' (Finset.mem_filter.mp hi).2
      have pj := Nat.mul_div_cancel_left' (Finset.mem_filter.mp hj).2
      have il : q ≤ (start+i)/d := (ceilDiv_le_iff_le_mul hd).mpr (by omega)
      have jl : q ≤ (start+j)/d := (ceilDiv_le_iff_le_mul hd).mpr (by omega)
      dsimp at eq
      have p : (start+i)/d = (start+j)/d := by omega
      rw [p, pj] at pi
      omega

private theorem sum_signed (S : Finset ℕ) (start : ℕ) (terms : List WheelTerm)
    (g : WheelTerm → ℚ)
    (bound : ∀ t ∈ terms, t.coeff * (((S.filter fun i => t.divisor ∣ start+i).card : ℕ) : ℚ)
      ≤ g t) :
    ∑ i ∈ S, (terms.map fun t => if t.divisor ∣ start+i then t.coeff else 0).sum ≤
      (terms.map g).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    apply add_le_add _ (ih fun u hu => bound u (List.mem_cons_of_mem _ hu))
    simpa only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm] using bound t List.mem_cons_self

/-- F1b, the signed rational wheel certificate bounds the survivor count on every block. -/
theorem wheelLP_bound (hm : type_of% wheelMask_bound) (r : WheelLP)
    (h : r.primalOK = true) (hb : r.boundsOK = true) (start : ℕ) :
    wheelCount (r.W * ∏ p ∈ r.extra, p) start r.width ≤ ⌊r.cap⌋₊ := by
  let S := positions r.W start r.width
  let E := ∏ p ∈ r.extra, p
  have hcard : wheelCount (r.W * E) start r.width =
      (S.filter fun i => (start+i).Coprime E).card := by
    unfold wheelCount
    congr 1
    ext i
    simp [S, positions, Nat.coprime_mul_iff_right, and_assoc]
  apply Nat.le_floor
  change (wheelCount (r.W * E) start r.width : ℚ) ≤ r.cap
  rw [hcard, Finset.natCast_card_filter]
  refine (Finset.sum_le_sum fun i _ => hm r h (start+i)).trans ?_
  unfold WheelLP.cap
  apply sum_signed
  intro t ht
  simp only [WheelLP.primalOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  simp only [WheelLP.boundsOK, List.all_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hd, hb'⟩ := hb t ht
  have hcop : t.divisor.Coprime r.W := Nat.coprime_prod_left_iff.mpr
    (fun p hp => (h.1.1.2 p (h.1.2 t ht hp)).2)
  let q := (start + t.divisor - 1)/t.divisor
  have F := quotient_bounds r.W start r.width t.divisor hd hcop
  obtain ⟨L, U⟩ := hb' (q % r.W) (Finset.mem_range.mpr (Nat.mod_lt q h.1.1.1))
  rw [wheelCount_period] at L U
  by_cases pos : 0 ≤ t.coeff
  · rw [ite_eq_left pos]
    apply mul_le_mul_of_nonneg_left _ pos
    exact_mod_cast F.2.trans U
  · rw [ite_eq_right pos]
    apply mul_le_mul_of_nonpos_left _ (le_of_not_ge pos)
    exact_mod_cast L.trans F.1

end LegendreP2.Proofs.G24
