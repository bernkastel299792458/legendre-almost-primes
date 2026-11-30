import LegendreP2.Proofs.G28.OddSupport

/-! S2 PRIME, S7 odd Fourier boxes. Assign each positive q and each
retained d to its unique right-closed dyadic box. The exterior primes
still belong to the original left-closed, right-open prime block. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

def oddBin (U : ℝ) (q : ℕ) : ℕ := ⌊Real.log (U/q) / Real.log 2⌋₊
def oddBoxTop (U : ℝ) (j : ℕ) := U/2^j
def oddFiber (S : Finset ℕ) (U : ℝ) (j : ℕ) := S.filter (fun d => oddBin U d = j)

theorem oddBin_mem (U : ℝ) (q : ℕ) (hp : 0 < q) (hu : (q:ℝ) ≤ U) :
    oddBoxTop U (oddBin U q)/2 < q ∧ (q:ℝ) ≤ oddBoxTop U (oddBin U q) := by
  let j := oddBin U q
  have hq : 0 < (q:ℝ) := by exact_mod_cast hp
  have Upos := hq.trans_le hu
  have lt2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ll : 0 ≤ Real.log (U/q)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hq).mpr hu)) lt2.le
  have lo : (j:ℝ)*Real.log 2 ≤ Real.log (U/q) := (le_div_iff₀ lt2).mp (Nat.floor_le ll)
  have hi : Real.log (U/q) < ((j:ℝ)+1)*Real.log 2 :=
    (div_lt_iff₀ lt2).mp (Nat.lt_floor_add_one _)
  have el := Real.exp_le_exp.mpr lo
  have eh := Real.exp_lt_exp.mpr hi
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log (div_pos Upos hq)] at el
  rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2),
    Real.exp_log (div_pos Upos hq)] at eh
  change U/2^j/2 < q ∧ (q:ℝ) ≤ U/2^j
  rw [div_div, div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨(div_lt_iff₀ hq).mp eh |>.trans_eq (mul_comm ..), (mul_comm ..).trans_le ((le_div_iff₀ hq).mp el)⟩

private theorem splitSum (S : Finset ℕ) (U : ℝ) (f : ℕ → ℝ) :
    (∑ j ∈ S.image (oddBin U), ∑ q ∈ oddFiber S U j, f q) = ∑ q ∈ S, f q :=
  sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem _ hq) _

theorem oddDyadic_partition (Q : Finset ℕ) (U z Y : ℝ) (F : ℕ → ℕ → ℝ)
    (hz : ∀ q d, oddAxisCoeff 463181 z Y d = 0 → F q d = 0) :
    let V := 0.10331*Y
    let M := (oddModuli z).filter (fun d => 128 ≤ d ∧ oddAxisCoeff 463181 z Y d ≠ 0)
    (∑ q ∈ Q, ∑ d ∈ (oddModuli z).filter (128 ≤ ·), F q d) =
      ∑ ij ∈ (Q.image (oddBin U)) ×ˢ (M.image (oddBin V)),
        ∑ q ∈ oddFiber Q U ij.1, ∑ d ∈ oddFiber M V ij.2, F q d := by
  classical
  intro V M
  have reduce (q : ℕ) : (∑ d ∈ (oddModuli z).filter (128 ≤ ·), F q d) = ∑ d ∈ M, F q d := by
    symm
    apply sum_subset
    · intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
    · intro d hd hnot
      apply hz
      by_contra ne
      exact hnot (mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2, ne⟩)
  simp_rw [reduce]
  rw [sum_product, ← splitSum Q U (fun q => ∑ d ∈ M, F q d)]
  apply sum_congr rfl
  intro j _
  change (∑ q ∈ oddFiber Q U j, ∑ d ∈ M, F q d) =
    ∑ k ∈ M.image (oddBin V), ∑ q ∈ oddFiber Q U j, ∑ d ∈ oddFiber M V k, F q d
  rw [sum_comm (s := M.image (oddBin V)) (t := oddFiber Q U j)]
  exact sum_congr rfl (fun q _ => (splitSum M V (F q)).symm)

/-- Both spatial axes used by the nonzero-frequency estimate are odd.
The q prime 2 is excluded by the exterior lower endpoint. -/
theorem oddDyadic_axes (rs : RosserAPI) (U z Y : ℝ) (hY : 100 ≤ Y) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, Odd q ∧ (q:ℝ) ≤ U) (j k : ℕ) :
    let V := 0.10331*Y
    let M := (oddModuli z).filter (fun d => 128 ≤ d ∧ oddAxisCoeff 463181 z Y d ≠ 0)
    oddFiber Q U j ⊆ oddAxis (oddBoxTop U j) ∧ oddFiber M V k ⊆ oddAxis (oddBoxTop V k) := by
  intro V M
  have axis (P : Finset ℕ) (T : ℝ) (b : ℕ) (h : ∀ d ∈ P, Odd d ∧ (d:ℝ) ≤ T) :
      oddFiber P T b ⊆ oddAxis (oddBoxTop T b) := by
    intro d hd
    obtain ⟨mem, bin⟩ := mem_filter.mp hd
    obtain ⟨odd, upper⟩ := h d mem
    have hp : 0 < d := Nat.pos_of_ne_zero (by intro e; subst d; simpa using odd)
    have location := oddBin_mem T d hp upper
    rw [bin] at location
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt' hp.ne').mpr location.1,
      Nat.le_floor location.2⟩, odd⟩
  refine ⟨axis Q U j hq, axis M V k ?_⟩
  intro d hd
  obtain ⟨mem,_,ne⟩ := mem_filter.mp hd
  exact ⟨oddModuli_odd mem, le_of_lt (lt_of_not_ge (fun large =>
    ne (oddAxis_support rs z Y hY d mem large)))⟩

end
end LegendreP2.Proofs.G28
