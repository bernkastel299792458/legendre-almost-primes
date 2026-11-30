import LegendreP2.Proofs.G27.S5Columns
import LegendreP2.Proofs.G27.RosserHardShells
import LegendreP2.Greaves.Buchstab

/-! S5 MAIN_S5, root Buchstab subtraction. Identify each actual half-open
prime band, and bound its signed lattice sum with one common upper tree.
The number of occupied prime shells can grow along the infinite row. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

theorem axis_mem {lo hi : ℝ} {p : ℕ} :
    p ∈ axisPrimes lo hi ↔ p.Prime ∧ lo ≤ (p:ℝ) ∧ (p:ℝ) < hi := by
  simp only [axisPrimes, LegendreInputs.primesLT, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

theorem axis_mass {lo hi : ℝ} (hle : lo ≤ hi) :
    ∑ p ∈ axisPrimes lo hi, (p:ℝ)⁻¹ =
      LegendreInputs.Hleft hi - LegendreInputs.Hleft lo := by
  classical
  have mem (t : ℝ) (p : ℕ) : p ∈ LegendreInputs.primesLT t ↔ p.Prime ∧ (p:ℝ) < t := by
    simp [LegendreInputs.primesLT, Nat.mem_primesBelow, Nat.lt_ceil, and_comm]
  have eq : LegendreInputs.primesLT lo ∪ axisPrimes lo hi = LegendreInputs.primesLT hi := by
    ext p
    simp only [mem_union, mem, axis_mem]
    grind
  have dis : Disjoint (LegendreInputs.primesLT lo) (axisPrimes lo hi) :=
    disjoint_left.mpr fun p hp h => (not_lt_of_ge (axis_mem.mp h).2.1) ((mem lo p).mp hp).2
  unfold LegendreInputs.Hleft
  rw [← eq, sum_union dis]
  ring

theorem root_prefix_sub (r : BandRow) (n : ℕ) (u v : ℚ)
    (h : r.cut n u ≤ r.cut n v) :
    rootPrefix r n u - rootPrefix r n v =
      markedAxis n r.delta (r.cut n u) (r.cut n v) (fun _ => (r.kernel n).W) (fun p => p) := by
  classical
  rw [markedAxis_eq]
  unfold rootPrefix weightedTotal
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have hm' : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1
  have ind (d : ℕ) (x : ℝ) : siftIndicator d x = LegendreP2.Greaves.I d x := by
    by_cases h : ∀ p ∈ d.primeFactors, x ≤ (p:ℝ) <;>
      simp [siftIndicator, LegendreP2.Greaves.I, LegendreP2.Greaves.Rough, h]
  have band : primeBand m (r.cut n u) (r.cut n v) =
      LegendreP2.Greaves.factorsBetween m (r.cut n u) (r.cut n v) := by rfl
  change _ * (_ * siftIndicator m (r.cut n u)) - _ * (_ * siftIndicator m (r.cut n v)) = _
  simp_rw [ind, band]
  rw [LegendreP2.Greaves.buchstab hm' h, ← mul_sum]
  ring

theorem hardQuotient_mono (n p : ℕ) {a b : ℝ} (hab : a ≤ b) :
    quotientSift n 0 p b ≤ quotientSift n 0 p a := by
  unfold quotientSift weightedTotal
  apply sum_le_sum
  intro m hm
  simp only [show windowWeight n 0 m = 1 by simp [windowWeight,hm], one_mul]
  by_cases hd : p ∣ m
  · simp only [hd, ite_true, siftIndicator]
    split_ifs with hb ha ha
    · rfl
    · exact (ha (fun q hq => hab.trans (hb q hq))).elim
    · norm_num
    · rfl
  · simp [hd]

def bandShellPrice (P : Finset ℕ) (cap V : ℝ) (n K : ℕ) : ℝ :=
  ∑ j ∈ P.image (denShell V), treeShellPrice cap (denTop V j) (denSlice P V j).card n K

theorem bandShell_sound (f : FourierAPI) (side : TreeSide) (z : ℝ) (tags : ℕ → ℝ)
    (Y cap V : ℝ) (P : Finset ℕ) (n K : ℕ) (hn : 0 < n) (hK : 1 ≤ K)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p:ℝ) ≤ V) (hc : ModulusCap side tags z Y cap) :
    (∑ p ∈ P, treeLatticeError side n 0 p z tags Y) ≤ bandShellPrice P cap V n K := by
  classical
  let E (p : ℕ) := treeLatticeError side n 0 p z tags Y
  have partition : (∑ j ∈ P.image (denShell V), ∑ p ∈ denSlice P V j, E p) = ∑ p ∈ P, E p :=
    sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (denShell V)) _
  change (∑ p ∈ P, E p) ≤ _
  rw [← partition]
  apply sum_le_sum
  intro j hj
  have loc p (h : p ∈ denSlice P V j) :
      2 ≤ denTop V j ∧ p ∈ oddAxis (denTop V j) := by
    obtain ⟨hm, he⟩ := mem_filter.mp h
    obtain ⟨hpr, hg, hv⟩ := hp p hm
    have hl := denShell_spec hpr.pos hv
    change denTop V (denShell V p)/2 < (p:ℝ) ∧ (p:ℝ) ≤ denTop V (denShell V p) at hl
    rw [he] at hl
    have h2 := (show (2:ℝ) ≤ p by exact_mod_cast hpr.two_le).trans hl.2
    exact ⟨h2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hl.1,
        Nat.le_floor hl.2⟩, hpr.odd_of_ne_two (by omega)⟩⟩
  obtain ⟨p, hp', he⟩ := mem_image.mp hj
  exact (le_abs_self _).trans (treeShell_abs_bound f side z tags Y cap (denTop V j) _ n K hn hK
    (loc p (mem_filter.mpr ⟨hp', he⟩)).1 (fun q hq => (loc q hq).2) hc)

end LegendreP2.Proofs.H27b
