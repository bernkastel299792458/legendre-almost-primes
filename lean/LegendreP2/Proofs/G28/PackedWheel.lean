import LegendreP2.Proofs.G28.WheelMasks

/-! S7 EXTENSION_PROOF §V. Each survivor occupies the low bit of a
sixteen-bit digit. Digit sums below 65535 equal the residue modulo 65535. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

private def lowDigit (x : ℕ) := x % 2^16
private def tailDigits (x : ℕ) := x >>> 16

private def digitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => lowDigit x + digitSum k (tailDigits x)

def sparseDigits : ℕ → ℕ → Bool
  | 0, x => decide (x = 0)
  | k+1, x => decide (lowDigit x ≤ 1) && sparseDigits k (tailDigits x)

private theorem sparse_and (k x m : ℕ) (h : sparseDigits k x = true) :
    sparseDigits k (x &&& m) = true := by
  induction k generalizing x m with
  | zero =>
    simp only [sparseDigits, decide_eq_true_eq] at h ⊢
    simp [h]
  | succ k ih =>
    simp only [sparseDigits, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨?_, ?_⟩
    · unfold lowDigit at *
      rw [Nat.and_mod_two_pow]
      exact Nat.and_le_left.trans h.1
    · simpa only [tailDigits, Nat.shiftRight_and_distrib] using
        ih (tailDigits x) (tailDigits m) h.2

private theorem digitSum_le (k x : ℕ) (h : sparseDigits k x = true) : digitSum k x ≤ k := by
  induction k generalizing x with
  | zero => simp [digitSum]
  | succ k ih =>
    simp only [sparseDigits, Bool.and_eq_true] at h
    obtain ⟨hd, ht⟩ := h
    have := ih _ ht
    have := of_decide_eq_true hd
    simp only [digitSum]
    omega

private theorem digitSum_mod (k x : ℕ) (h : sparseDigits k x = true) (hk : k < 65535) :
    digitSum k x = x % 65535 := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := of_decide_eq_true h
    simp [this, digitSum]
  | succ k ih =>
    have hsum := digitSum_le (k+1) x h
    simp only [sparseDigits, Bool.and_eq_true] at h
    obtain ⟨_, ht⟩ := h
    simp only [digitSum] at hsum ⊢
    rw [ih _ ht (by omega)] at hsum ⊢
    simp only [lowDigit, tailDigits, Nat.shiftRight_eq_div_pow,
      show (2:ℕ)^16 = 65536 by decide] at hsum ⊢
    omega

private theorem covered_le (M start w x : ℕ) (hs : sparseDigits w x = true)
    (h : ∀ i < w, (start+i).Coprime M → x.testBit (16*i) = true) :
    wheelCount M start w ≤ digitSum w x := by
  have aux : ∑ i ∈ Finset.range w, (decide ((start+i).Coprime M)).toNat ≤ digitSum w x := by
    induction w generalizing start x with
    | zero => simp [digitSum]
    | succ k ih =>
      simp only [sparseDigits, Bool.and_eq_true] at hs
      obtain ⟨_, ht⟩ := hs
      have rest := ih (start+1) (tailDigits x) ht (by
        intro i hi hg
        have bi := h (i+1) (by omega) (by simpa only [show start+(i+1) = start+1+i by omega] using hg)
        simpa only [tailDigits, Nat.testBit_shiftRight, show 16+16*i = 16*(i+1) by omega] using bi)
      have hd : (decide (start.Coprime M)).toNat ≤ lowDigit x := by
        by_cases hg : start.Coprime M
        · have hb := h 0 (by omega) (by simpa using hg)
          simp only [Nat.mul_zero, ← Nat.mod_two_eq_one_iff_testBit_zero] at hb
          unfold lowDigit
          rw [decide_eq_true hg]
          change 1 ≤ x % 65536
          omega
        · simp [hg]
      rw [Finset.sum_range_succ', digitSum]
      simp only [Nat.add_zero]
      rw [Nat.add_comm (lowDigit x)]
      apply Nat.add_le_add _ hd
      apply le_trans _ rest
      apply Finset.sum_le_sum
      intro i _
      rw [show start+(i+1) = start+1+i by omega]
  have key (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
    by_cases hp : p <;> simp [hp]
  simpa only [wheelCount, Finset.card_filter, key] using aux

/-- A phase mask keeps every possible survivor of its corresponding prime. -/
def packedPhaseOK (m : PrimeMasks) (M span : ℕ) : Prop :=
  1 < m.prime ∧ m.prime ∣ M ∧ m.phases.length = m.prime ∧
  ∀ r : Fin m.phases.length, ∀ i : Fin span,
    ¬ m.prime ∣ (r.val+i.val) → m.phases[r].testBit (16*i.val) = true

instance (m : PrimeMasks) (M span : ℕ) : Decidable (packedPhaseOK m M span) := by
  unfold packedPhaseOK; infer_instance

def packedWheelCheck (cap : ℕ) : List PrimeMasks → ℕ → Bool
  | [], bits => decide (bits % 65535 ≤ cap)
  | m::ms, bits => decide (bits % 65535 ≤ cap) ||
      (m.phases.drop 1).all (fun p => packedWheelCheck cap ms (bits &&& p))

private theorem bound_of_coprime_start (M width cap : ℕ)
    (h : ∀ start, start.Coprime M → wheelCount M start width ≤ cap) :
    ∀ start, wheelCount M start width ≤ cap := by
  intro a
  let S := (Finset.range width).filter fun i => (a+i).Coprime M
  change S.card ≤ cap
  by_cases he : S.Nonempty
  · let d := S.min' he
    have hd := (Finset.mem_filter.mp (S.min'_mem he)).2
    apply le_trans _ (h (a+d) hd)
    apply Finset.card_le_card_of_injOn (fun i => i-d)
    · intro i hi
      have hd' : d ≤ i := S.min'_le i hi
      obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr ((Nat.sub_le i d).trans_lt (Finset.mem_range.mp hw)),
        by simpa only [show a+d+(i-d) = a+i by omega] using hc⟩
    · intro i hi j hj eq
      have := S.min'_le i hi
      have := S.min'_le j hj
      change i-d = j-d at eq
      dsimp only [d] at eq
      omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem packedWheel_bound (M span width cap root : ℕ) (levels : List PrimeMasks)
    (valid : ∀ m ∈ levels, packedPhaseOK m M span) (hs : width ≤ span) (hw : width < 65535)
    (sparse : sparseDigits width root = true)
    (full : ∀ i : Fin width, root.testBit (16*i.val) = true)
    (pass : packedWheelCheck cap levels root = true) :
    ∀ start, wheelCount M start width ≤ cap := by
  apply bound_of_coprime_start
  intro start hstart
  have initial : ∀ i < width, (start+i).Coprime M → root.testBit (16*i) = true :=
    fun i hi _ => full ⟨i, hi⟩
  clear full
  induction levels generalizing root with
  | nil =>
    exact (covered_le M start width root sparse initial).trans
      ((digitSum_mod _ _ sparse hw).le.trans (of_decide_eq_true pass))
  | cons m ms ih =>
    rcases Bool.or_eq_true_iff.mp pass with done | rest
    · exact (covered_le M start width root sparse initial).trans
        ((digitSum_mod _ _ sparse hw).le.trans (of_decide_eq_true done))
    · obtain ⟨hp, hd, hlen, phases⟩ := valid m List.mem_cons_self
      let r : Fin m.phases.length := ⟨start % m.prime, hlen ▸ Nat.mod_lt _ (by omega)⟩
      let mask := m.phases[r]
      have hr : r.val ≠ 0 := by
        intro eq
        have div := Nat.dvd_of_mod_eq_zero (show start % m.prime = 0 from eq)
        have one : m.prime ∣ 1 := hstart ▸ Nat.dvd_gcd div hd
        exact (by omega : m.prime ≠ 1) (Nat.dvd_one.mp one)
      have hphase : mask ∈ m.phases.drop 1 := by
        apply List.mem_drop_iff_getElem.mpr
        refine ⟨r.val-1, by omega, ?_⟩
        simp only [show 1+(r.val-1) = r.val by omega, mask]
        rfl
      apply ih (root &&& mask) (fun a ha => valid a (List.mem_cons_of_mem _ ha))
        (sparse_and _ _ _ sparse) (List.all_eq_true.mp rest mask hphase)
      intro i hi good
      rw [Nat.testBit_and, initial _ hi good, Bool.true_and]
      apply phases r ⟨i, hi.trans_le hs⟩
      intro bad
      have dvd : m.prime ∣ start+i := by
        change m.prime ∣ start % m.prime + i at bad
        simpa only [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod] using bad
      have one : m.prime ∣ 1 := by
        simpa [Nat.Coprime] using (good ▸ Nat.dvd_gcd dvd hd : m.prime ∣ 1)
      exact (by omega : m.prime ≠ 1) (Nat.dvd_one.mp one)

#print axioms packedWheel_bound
end LegendreP2.Proofs.G28
