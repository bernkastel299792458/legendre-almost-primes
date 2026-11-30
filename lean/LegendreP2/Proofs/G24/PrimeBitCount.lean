import Mathlib.Data.Nat.Count

/-! S9 §6. Count candidates in an interval of a sieve bitmap. Four-bit
entries in a single integer give all 256 byte weights. The count of an
arbitrary interval splits into complete bytes and at most seven final bits. -/

namespace LegendreP2.Proofs.G24

private def byteWeightTable : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

private def byteWeight (w : ℕ) : ℕ :=
  (byteWeightTable >>> (4 * (w % 256))) % 16

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem byteWeight_table : ∀ b : Fin 256,
    byteWeight b = Nat.count (fun j => b.val.testBit j = true) 8 := by
  decide +kernel

private theorem byteWeight_eq (w : ℕ) :
    byteWeight w = Nat.count (fun j => w.testBit j = true) 8 := by
  have h := byteWeight_table ⟨w % 256, Nat.mod_lt _ (by decide)⟩
  change byteWeight (w % 256) = Nat.count (fun j => (w % 256).testBit j = true) 8 at h
  rw [show byteWeight (w % 256) = byteWeight w by simp [byteWeight]] at h
  refine h.trans ?_
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  have hlt : i < 8 := Finset.mem_range.mp hi
  have bit := Nat.testBit_mod_two_pow w 8 i
  simp only [decide_eq_true hlt, Bool.true_and] at bit
  exact (congrArg (fun b : Bool => b = true) bit).to_iff

private def byteCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, w => byteWeight w + byteCount n (w >>> 8)

private theorem byteCount_eq (n w : ℕ) :
    byteCount n w = Nat.count (fun j => w.testBit j = true) (8*n) := by
  induction n generalizing w with
  | zero => simp [byteCount]
  | succ n ih =>
    rw [byteCount, byteWeight_eq, ih, show 8 * (n+1) = 8 + 8*n by omega,
      Nat.count_add]
    simp only [Nat.testBit_shiftRight]

private def byteTree : ℕ → ℕ → ℕ → ℕ
  | 0, w, n => byteCount n w
  | level + 1, w, n =>
    if n ≤ 8 then byteCount n w
    else
      let left := n / 2
      byteTree level w left + byteTree level (w >>> (8*left)) (n-left)

private theorem byteTree_eq (level w n : ℕ) :
    byteTree level w n = Nat.count (fun j => w.testBit j = true) (8*n) := by
  induction level generalizing w n with
  | zero => exact byteCount_eq n w
  | succ level ih =>
    unfold byteTree
    split
    · exact byteCount_eq n w
    · dsimp only
      rw [ih, ih]
      simpa only [Nat.testBit_shiftRight, show 8*(n/2) + 8*(n-n/2) = 8*n by omega]
        using (Nat.count_add (fun j => w.testBit j = true) (8*(n/2)) (8*(n-n/2))).symm

/-- Population count of the half-open bit interval starting at `start`. -/
def bitRangeCount (word start length : ℕ) : ℕ :=
  let w := word >>> start
  let bytes := length / 8
  byteTree 10 w bytes +
    Nat.count (fun j => (w >>> (8*bytes)).testBit j = true) (length % 8)

theorem bitRangeCount_eq (w a n : ℕ) :
    bitRangeCount w a n = Nat.count (fun j => w.testBit (a+j) = true) n := by
  unfold bitRangeCount
  dsimp only
  rw [byteTree_eq]
  simpa only [Nat.testBit_shiftRight, Nat.add_assoc,
    show 8*(n/8) + n%8 = n by omega]
    using (Nat.count_add (fun j => (w >>> a).testBit j = true) (8*(n/8)) (n%8)).symm

end LegendreP2.Proofs.G24
