import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V: count all possible locations of the short hard
quotient interval. Each prime removes one residue class. Once the surviving
positions fit the cap, no further residue choices have to be considered. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

structure PrimeMasks where
  prime : ℕ
  phases : List ℕ

def PrimeMasks.Valid (m : PrimeMasks) (M span : ℕ) : Prop :=
  1 < m.prime ∧ m.prime ∣ M ∧ m.phases.length = m.prime ∧
  ∀ r : Fin m.phases.length, ∀ i : Fin span,
    ¬ m.prime ∣ (r.val+i.val) → m.phases[r].testBit i = true

instance (m : PrimeMasks) (M span : ℕ) : Decidable (m.Valid M span) := by
  unfold PrimeMasks.Valid; infer_instance

private def byteOnes (bits : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
    >>> (4 * (bits % 256))) % 16

private theorem byteOnes_eq (bits : ℕ) :
    byteOnes bits = ∑ i ∈ Finset.range 8, (bits.testBit i).toNat := by
  have tbl : ∀ n : Fin 256, byteOnes n.val =
      ∑ i ∈ Finset.range 8, (n.val.testBit i).toNat := by decide +kernel
  have hb := tbl ⟨bits % 256, Nat.mod_lt _ (by decide)⟩
  simp only [byteOnes, Nat.mod_mod] at hb ⊢
  rw [hb]
  apply Finset.sum_congr rfl
  intro i hi
  change ((bits % 2^8).testBit i).toNat = _
  rw [Nat.testBit_mod_two_pow bits 8 i, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]

private def byteSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, bits => byteOnes bits + byteSum k (bits >>> 8)

private theorem byteSum_eq (k bits : ℕ) :
    byteSum k bits = ∑ i ∈ Finset.range (8*k), (bits.testBit i).toNat := by
  induction k generalizing bits with
  | zero => simp [byteSum]
  | succ k ih =>
    rw [byteSum, byteOnes_eq, ih, show 8*(k+1) = 8 + 8*k by omega, Finset.sum_range_add]
    simp only [Nat.testBit_shiftRight]

private def Covered (M start w bits : ℕ) : Prop :=
  ∀ i < w, (start+i).Coprime M → bits.testBit i = true

private theorem covered_card {M start w bits k : ℕ}
    (hc : Covered M start w bits) (hw : w ≤ 8*k) :
    wheelCount M start w ≤ byteSum k bits := by
  rw [wheelCount, Finset.card_filter, byteSum_eq]
  calc
    _ ≤ ∑ i ∈ Finset.range w, (bits.testBit i).toNat := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hp
      · simp [hc i (Finset.mem_range.mp hi) hp]
      · omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono hw)

private theorem covered_phase {m : PrimeMasks} {M start w span : ℕ}
    (h : m.Valid M span) (hw : w ≤ span) :
    ∃ mask ∈ m.phases, Covered M start w mask := by
  obtain ⟨hp, hd, hlen, phases⟩ := h
  let r : Fin m.phases.length := ⟨start % m.prime, hlen ▸ Nat.mod_lt _ (by omega)⟩
  refine ⟨m.phases[r], List.getElem_mem _, ?_⟩
  intro i hi hcop
  apply phases r ⟨i, hi.trans_le hw⟩
  intro hbad
  have div : m.prime ∣ start+i := by
    change m.prime ∣ start % m.prime + i at hbad
    simpa only [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod] using hbad
  have h1 : m.prime ∣ 1 := by
    simpa [Nat.Coprime] using (hcop ▸ Nat.dvd_gcd div hd : m.prime ∣ 1)
  exact (by omega : m.prime ≠ 1) (Nat.dvd_one.mp h1)

/-- A failed cap at one level branches over every phase of the next prime. -/
def masksCheck (bytes cap : ℕ) : List PrimeMasks → ℕ → Bool
  | [], bits => decide (byteSum bytes bits ≤ cap)
  | m::ms, bits => decide (byteSum bytes bits ≤ cap) ||
      m.phases.all (fun phase => masksCheck bytes cap ms (bits &&& phase))

private theorem masksCheck_bound {M start w span k cap : ℕ}
    (levels : List PrimeMasks) (bits : ℕ)
    (valid : ∀ m ∈ levels, m.Valid M span)
    (hs : w ≤ span) (hw : w ≤ 8*k) (hc : Covered M start w bits)
    (pass : masksCheck k cap levels bits = true) : wheelCount M start w ≤ cap := by
  induction levels generalizing bits with
  | nil => exact (covered_card hc hw).trans (of_decide_eq_true pass)
  | cons m ms ih =>
    rcases Bool.or_eq_true_iff.mp pass with done | rest
    · exact (covered_card hc hw).trans (of_decide_eq_true done)
    · obtain ⟨phase, hmem, filtered⟩ := covered_phase (start:=start)
        (valid m List.mem_cons_self) hs
      apply ih (bits &&& phase) (fun a ha => valid a (List.mem_cons_of_mem _ ha))
        _ (List.all_eq_true.mp rest phase hmem)
      intro i hi good
      simp [Nat.testBit_and, hc i hi good, filtered i hi good]

def ShortCert.maskChecks (a : ShortCert) (levels : List PrimeMasks) : Prop :=
  ∀ i : Fin a.caps.length, let w := a.first+i.val
    masksCheck ((w+7)/8) a.caps[i] levels (2^w-1) = true

instance (a : ShortCert) (levels : List PrimeMasks) : Decidable (a.maskChecks levels) := by
  unfold ShortCert.maskChecks; infer_instance

theorem ShortCert.counts_of_masks (a : ShortCert) (span : ℕ) (levels : List PrimeMasks)
    (valid : ∀ m ∈ levels, m.Valid a.modulus span)
    (bounds : a.first + a.caps.length ≤ span + 1) (pass : a.maskChecks levels) :
    a.Counts := by
  intro i j
  apply masksCheck_bound levels (2^(a.first+i.val)-1) valid (by omega) (by omega) _ (pass i)
  intro k hk _
  simp [Nat.testBit_two_pow_sub_one, hk]

#print axioms ShortCert.counts_of_masks

/-- Widths that end at the same permitted survivor count share a single
calculation at the largest such width. -/
theorem maskWidth_bound (M span width cap : ℕ) (levels : List PrimeMasks)
    (valid : ∀ m ∈ levels, m.Valid M span) (hs : width ≤ span)
    (pass : masksCheck ((width+7)/8) cap levels (2^width-1) = true) :
    ∀ start, wheelCount M start width ≤ cap := by
  intro start
  apply masksCheck_bound levels (2^width-1) valid hs (by omega) _ pass
  intro k hk _
  simp [Nat.testBit_two_pow_sub_one, hk]

def ShortCert.limitsFit (a : ShortCert) (limits : List (ℕ × ℕ)) : Prop :=
  ∀ i : Fin a.caps.length, limits.any
    (fun p => decide (a.first+i.val ≤ p.1 ∧ p.2 ≤ a.caps[i])) = true

instance (a : ShortCert) (limits : List (ℕ × ℕ)) : Decidable (a.limitsFit limits) := by
  unfold ShortCert.limitsFit; infer_instance

theorem ShortCert.counts_of_limits (a : ShortCert) (limits : List (ℕ × ℕ))
    (proved : ∀ p ∈ limits, ∀ start, wheelCount a.modulus start p.1 ≤ p.2)
    (fit : a.limitsFit limits) : a.Counts := by
  intro i j
  obtain ⟨p, hp, hw⟩ := List.any_eq_true.mp (fit i)
  obtain ⟨hwidth, hcap⟩ := of_decide_eq_true hw
  refine le_trans ?_ ((proved p hp j).trans hcap)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le hwidth), hc⟩

#print axioms maskWidth_bound
#print axioms ShortCert.counts_of_limits
end LegendreP2.Proofs.G28
