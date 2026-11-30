import LegendreP2.Proofs.G27.S5Data

/-! U1a and U1b, S5 MAIN_S5 and ASSEMBLY §2. Partition the actual two
window sums. Charge each B+ error on its whole block; keep the main and
absolute-error sums global so that shared Abel jumps can cancel. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton
noncomputable section

def rootPrefix (r : BandRow) (n : ℕ) (t : ℚ) : ℝ :=
  let k := r.kernel n
  weightedTotal n r.delta fun m => k.W * siftIndicator m (k.D ^ (t : ℝ))

def markedPrefix (r : BandRow) (n : ℕ) (t : ℚ) : ℝ :=
  let k := r.kernel n
  weightedTotal n r.delta fun m =>
    ∑ p ∈ primeBand m k.z (k.D ^ (t : ℝ)), k.w p * siftIndicator (m/p) k.Z

theorem markedPrefix_start (r : BandRow) (n : ℕ) : markedPrefix r n r.a = 0 := by
  classical
  have empty (m : ℕ) (z : ℝ) : primeBand m z z = ∅ := by
    ext p
    simp only [primeBand, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, hl, hu⟩
    exact hu.not_ge hl
  simp only [markedPrefix, show (r.kernel n).D ^ (r.a : ℝ) = (r.kernel n).z from rfl,
    empty, Finset.sum_empty, weightedTotal, mul_zero, Finset.sum_const_zero]

theorem markedPrefix_stop (r : BandRow) (n : ℕ) :
    markedPrefix r n r.b = positiveTotal n r.delta (r.kernel n) - rootTotal r n := by
  unfold markedPrefix positiveTotal rootTotal weightedTotal
  simp only [show (r.kernel n).D ^ (r.b : ℝ) = (r.kernel n).Z from rfl,
    positiveAt, mul_add, Finset.sum_add_distrib, add_sub_cancel_left]

private theorem cell_sum_le (cs : List S5Cell) (f g e : S5Cell → ℝ)
    (h : ∀ c ∈ cs, f c ≤ g c + e c) :
    (cs.map f).sum ≤ (cs.map g).sum + (cs.map e).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    have hs := ih (fun d hd => h d (by simp [hd]))
    simp only [List.map_cons, List.sum_cons]
    linarith

structure S5FrozenOK (i : S5Index) : Prop where
  cuts : S5Chain (s5Grid i).cut (s5Grid i).deduct (s5Row i).b = true
  marks : S5Chain (s5Row i).a (s5Grid i).marked (s5Row i).b = true
  root : (s5Positive (s5Row i)).root ≤
    (s5Caps i).rootMain - (s5Caps i).baseError - (s5Caps i).deductError
  marked : (s5Positive (s5Row i)).marked ≤
    (s5Caps i).markedMain - (s5Caps i).markedAbs - (s5Caps i).markedB
  hard : (s5Row i).delta = 0
  tau : 0 < (s5Row i).tau
  lo : 0 < (s5Row i).lo

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem s5Frozen : ∀ i : S5Index, S5FrozenOK i := by
  intro i
  constructor <;> revert i <;> decide +kernel

theorem s5Mass_nonneg (i : S5Index) (n : ℕ) (hc : (s5Row i).Contains (logX n)) :
    0 ≤ (s5Row i).unitMass n := by
  have ht : (0:ℝ) < (s5Row i).tau := by exact_mod_cast (s5Frozen i).tau
  have hl : (0:ℝ) < (s5Row i).lo := by exact_mod_cast (s5Frozen i).lo
  have hL := hl.trans_le hc.1
  unfold BandRow.unitMass
  rw [(s5Frozen i).hard]
  push_cast
  positivity

/-- All values are unnormalised. A single model feeds every job on a row. -/
structure S5Model where
  base : ℕ → ℝ
  main : ℕ → S5Cell → ℝ
  error : ℕ → S5Cell → ℝ

def S5RootBase (i : S5Index) (v : S5Model) := OnRow (s5Row i) fun n =>
  v.base n - (s5Row i).unitMass n * (s5Caps i).baseError ≤
    rootPrefix (s5Row i) n (s5Grid i).cut

def S5RootCell (i : S5Index) (v : S5Model) (c : S5Cell) := OnRow (s5Row i) fun n =>
  rootPrefix (s5Row i) n c.lo - rootPrefix (s5Row i) n c.hi ≤ v.main n c + v.error n c

def S5RootMain (i : S5Index) (v : S5Model) := OnRow (s5Row i) fun n =>
  (s5Row i).unitMass n * (s5Caps i).rootMain ≤
    v.base n - ((s5Grid i).deduct.map (v.main n)).sum

def S5RootError (i : S5Index) (v : S5Model) := OnRow (s5Row i) fun n =>
  ((s5Grid i).deduct.map (v.error n)).sum ≤ (s5Row i).unitMass n * (s5Caps i).deductError

def S5MarkedCell (i : S5Index) (v : S5Model) (c : S5Cell) := OnRow (s5Row i) fun n =>
  v.main n c ≤ (markedPrefix (s5Row i) n c.hi - markedPrefix (s5Row i) n c.lo) + v.error n c

def S5MarkedMain (i : S5Index) (v : S5Model) := OnRow (s5Row i) fun n =>
  (s5Row i).unitMass n * (s5Caps i).markedMain ≤ ((s5Grid i).marked.map (v.main n)).sum

def S5Method.isAbsolute : S5Method → Bool
  | .absolute => true
  | .bilinear .. => false

def S5MarkedError (i : S5Index) (v : S5Model) (absolute : Bool) := OnRow (s5Row i) fun n =>
  ((s5Grid i).marked.map fun c => if c.method.isAbsolute = absolute then v.error n c else 0).sum ≤
    (s5Row i).unitMass n * (if absolute then (s5Caps i).markedAbs else (s5Caps i).markedB)

theorem s5RootRow (i : S5Index) (v : S5Model) (hb : S5RootBase i v)
    (hp : ∀ c ∈ (s5Grid i).deduct, S5RootCell i v c)
    (hm : S5RootMain i v) (he : S5RootError i v) :
    RootJob (s5Row i) (s5Positive (s5Row i)) := by
  intro n hn hc
  let F := rootPrefix (s5Row i) n
  have sum := cell_sum_le _ (fun c => F c.lo - F c.hi) _ _ (fun c hc' => hp c hc' n hn hc)
  have tel := s5Chain_sum (fun t => -F t) (s5Frozen i).cuts
  simp only [neg_sub_neg] at tel
  rw [tel] at sum
  have budget : ((s5Positive (s5Row i)).root : ℝ) ≤
      (s5Caps i).rootMain - (s5Caps i).baseError - (s5Caps i).deductError := by
    exact_mod_cast (s5Frozen i).root
  change _ ≤ F (s5Row i).b
  change F _ - F _ ≤ _ at sum
  have base := hb n hn hc
  change _ ≤ F _ at base
  linarith [hm n hn hc, he n hn hc,
    mul_le_mul_of_nonneg_left budget (s5Mass_nonneg i n hc)]

private theorem splitMethod (cs : List S5Cell) (e : S5Cell → ℝ) :
    (cs.map e).sum =
    (cs.map fun c => if c.method.isAbsolute = true then e c else 0).sum +
    (cs.map fun c => if c.method.isAbsolute = false then e c else 0).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    cases c.method.isAbsolute <;> simp [ih] <;> ring

theorem s5MarkedRow (i : S5Index) (v : S5Model)
    (hp : ∀ c ∈ (s5Grid i).marked, S5MarkedCell i v c)
    (hm : S5MarkedMain i v) (he : ∀ b, S5MarkedError i v b) :
    MarkedJob (s5Row i) (s5Positive (s5Row i)) := by
  intro n hn hc
  let F := markedPrefix (s5Row i) n
  have sum := cell_sum_le _ (v.main n) (fun c => F c.hi - F c.lo) (v.error n)
    (fun c hc' => hp c hc' n hn hc)
  rw [s5Chain_sum F (s5Frozen i).marks, splitMethod _ (v.error n)] at sum
  dsimp only [F] at sum
  rw [markedPrefix_start, markedPrefix_stop] at sum
  have budget : ((s5Positive (s5Row i)).marked : ℝ) ≤
      (s5Caps i).markedMain - (s5Caps i).markedAbs - (s5Caps i).markedB := by
    exact_mod_cast (s5Frozen i).marked
  have eA := he true n hn hc
  have eB := he false n hn hc
  simp only [ite_true, Bool.false_eq_true, ite_false] at eA eB
  linarith [hm n hn hc, mul_le_mul_of_nonneg_left budget (s5Mass_nonneg i n hc)]

def S5RootReplay (i : S5Index) : Prop := ∃ v : S5Model,
  S5RootBase i v ∧ (∀ c ∈ (s5Grid i).deduct, S5RootCell i v c) ∧ S5RootMain i v ∧ S5RootError i v

def S5MarkedReplay (i : S5Index) : Prop := ∃ v : S5Model,
  (∀ c ∈ (s5Grid i).marked, S5MarkedCell i v c) ∧ S5MarkedMain i v ∧ ∀ b, S5MarkedError i v b

theorem s5RootPrices
    (rows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5RootReplay i)
    (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : RootJob r (s5Positive r) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  let i : S5Index := ⟨j, hj⟩
  obtain ⟨v, hb, hp, hm, he⟩ := rows i h rs f tail
  exact s5RootRow i v hb hp hm he

theorem s5MarkedPrices
    (rows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5MarkedReplay i)
    (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : MarkedJob r (s5Positive r) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  let i : S5Index := ⟨j, hj⟩
  obtain ⟨v, hp, hm, he⟩ := rows i h rs f tail
  exact s5MarkedRow i v hp hm he

end
end LegendreP2.Proofs.G27
