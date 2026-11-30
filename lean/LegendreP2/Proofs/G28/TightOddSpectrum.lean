import LegendreP2.Proofs.G28.OddDCPrices
import LegendreP2.Proofs.G28.OddFrequency
import LegendreP2.Proofs.G28.TightRow

/-! S7-00. Only the separated nonzero-frequency estimates and their finite
sum are outstanding for the odd-tree oscillation. The two axis directions,
truncations and three fees are those of the selected original blocks. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

theorem frequencyMajorant_swap {I J : Finset ℕ} {A B : ℕ → ℝ} {X H : ℝ} {fee : ℕ → ℝ}
    (h : FrequencyMajorant J I B A X H fee) : FrequencyMajorant I J A B X H fee := by
  intro k hk y hy a b ha hb
  have eq : singleSum I J a b (k*y) = singleSum J I b a (k*y) := by
    unfold singleSum
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    rw [mul_comm (a i) (b j), mul_comm (i:ℝ) (j:ℝ)]
  rw [eq]
  exact h k hk y hy b a hb ha

/-- A finite list of spatial boxes for a single actual n. Cells outside the
nonzero support can be omitted. Each majorant must allow both weightings. -/
def OddACJob (r : BandRow) (j : OuterBlock) (lev cut : ℚ) (v : OddSpectrum) : Prop :=
  OnRow r fun n =>
    let z := r.cut n cut
    let b := oddAxisCoeff 463181 z (r.cut n lev)
    let w := fun q => (r.kernel n).W-(r.kernel n).w q
    ∃ (N : ℕ) (box : Fin N → FourierBox) (fee : Fin N → ℕ → ℝ),
      (∀ F : ℕ → ℕ → ℝ, (∀ q d, b d = 0 → F q d = 0) →
        (∑ q ∈ blockPrimes r n j, ∑ d ∈ (oddModuli z).filter (128 ≤ ·), F q d) =
        ∑ i : Fin N, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d) ∧
      (∀ i, if v.primeOuter then
        FrequencyMajorant (box i).left (box i).right (fun q => |w q|) (fun d => |b d|)
          ((n:ℝ)^2/2) n (fee i) else
        FrequencyMajorant (box i).right (box i).left (fun d => |b d|) (fun q => |w q|)
          ((n:ℝ)^2/2) n (fee i)) ∧
      (∑ i : Fin N, 2*∑ k ∈ Icc 1 v.order, fee i k * hardPrice v.order k n
        ((box i).u₀*(box i).v₀)) ≤ r.unitMass n*v.ac

def TightOddAC : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (lev cut : ℚ) (v : OddSpectrum),
    tightPlan.jobs[i].model = .oddTree lev cut 463181 → oddSpectrum i.val = some v →
    OddACJob tightRow tightPlan.jobs[i].block lev cut v

private def correctB (j : BlockJob) : Bool :=
  match j.model with
  | .oddTree _ _ b => decide (b = 463181)
  | _ => true

set_option maxRecDepth 32768 in
private theorem cutoffs_checked : tightPlan.jobs.all correctB = true := by decide +kernel

theorem tightTreeOsc_of_ac (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (f : FourierAPI) (n2 : type_of% expBox_sound) (geometry : type_of% band_geometry)
    (ac : TightOddAC) : TreeOscillations tightRow tightPlan := by
  intro i lev cut B model
  have test : correctB tightPlan.jobs[i] = true :=
    List.all_eq_true.mp cutoffs_checked _ (List.getElem_mem i.isLt)
  have eqB : B = 463181 := by simpa only [correctB, model, decide_eq_true_eq] using test
  subst B
  obtain ⟨v, spec, hK, _, _, cap⟩ := oddSpectrum_exists i lev cut 463181 model
  intro n hn hc
  let Q := blockPrimes tightRow n tightPlan.jobs[i].block
  let z := tightRow.cut n cut
  let b := oddAxisCoeff 463181 z (tightRow.cut n lev)
  let w := fun q => (tightRow.kernel n).W-(tightRow.kernel n).w q
  let red := (oddModuli z).filter (128 ≤ ·)
  obtain ⟨N, box, fee, part, major, acBound⟩ := ac i lev cut v model spec n hn hc
  have valid := (geometry tightRow n hn hc (by decide +kernel) tightDegree).1
  have sc := tightOddSmallFee h i lev cut _ model v spec n hn hc valid
  have dc := tightOddDCFee h rs n2 i lev cut model v spec n hn hc valid
  have dsum : (∑ d ∈ red, |b d|) ≤ ∑ d ∈ oddModuli z, |b d| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => abs_nonneg _)
  have prod (P M : Finset ℕ) : (∑ q ∈ P, |w q|)*(∑ d ∈ M, |b d|) =
      ∑ q ∈ P, ∑ d ∈ M, |w q| * |b d| := by
    rw [sum_mul]
    simp only [mul_sum]
  have eq : (∑ i : Fin N, (∑ q ∈ (box i).left, |w q|)*(∑ d ∈ (box i).right, |b d|)) =
      (∑ q ∈ Q, |w q|)*(∑ d ∈ red, |b d|) := by
    simpa only [prod] using
      (part (fun q d => |w q| * |b d|) (fun q d hb => by change b d = 0 at hb; simp [hb])).symm
  have dcBound : (∑ i : Fin N, (∑ q ∈ (box i).left, |w q|)*(∑ d ∈ (box i).right, |b d|) /
      (v.order+1:ℝ)) ≤ tightRow.unitMass n*v.dc := by
    rw [← sum_div, eq]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dsum (sum_nonneg (fun _ _ => abs_nonneg _)))
      (by positivity)).trans dc
  rw [model]
  apply oddTree_block_of_boxes f _ _ _ _ _ _ _ hK (by decide +kernel) univ box fee part
  · intro i _
    specialize major i
    split at major
    · exact major
    · exact frequencyMajorant_swap major
  · rw [sum_add_distrib]
    apply (add_le_add sc (add_le_add dcBound acBound)).trans_eq
    rw [← cap, Rat.cast_add, Rat.cast_add]
    ring

end
end LegendreP2.Proofs.G28
