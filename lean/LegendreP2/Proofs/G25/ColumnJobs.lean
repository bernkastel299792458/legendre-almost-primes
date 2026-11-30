import LegendreP2.Proofs.G25.Positive
import LegendreP2.Proofs.G25.PositiveTree

/-! L7, S9 smooth9_proof §§1–2. Fix the whole polynomial family before
assigning its pointwise, signed main term and absolute lattice fee jobs.
A fixed root Rosser tree produces such a pointwise witness on the odd lattice. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

def ColumnPointwise (i : Fin 7) (c : PositiveColumn) (F : ℕ → OddPolynomial) : Prop :=
  let r := (hybridRow i).band
  ∀ n, 1 ≤ n → r.Contains (logX n) → ∀ m ∈ squareWindow n,
    (F n).value m ≤ c.part (r.kernel n) m

def ColumnMain (i : Fin 7) (c : PositiveColumn) (F : ℕ → OddPolynomial) : Prop :=
  let r := (hybridRow i).band
  ∀ n, 1 ≤ n → r.Contains (logX n) →
    r.unitMass n * c.main (hybridPrices i) ≤ (F n).main n r.delta

def ColumnFee (i : Fin 7) (c : PositiveColumn) (F : ℕ → OddPolynomial) : Prop :=
  let r := (hybridRow i).band
  ∀ n, 1 ≤ n → r.Contains (logX n) →
    (F n).fee n r.delta ≤ r.unitMass n * c.fee (hybridPrices i)

theorem columnJob_iff_family (i : Fin 7) (c : PositiveColumn) :
    ColumnJob i c ↔ ∃ F : ℕ → OddPolynomial,
      ColumnPointwise i c F ∧ ColumnMain i c F ∧ ColumnFee i c F := by
  classical
  constructor
  · intro job
    let F (n : ℕ) : OddPolynomial :=
      if h : 1 ≤ n ∧ (hybridRow i).band.Contains (logX n) then
        (job n h.1 h.2).choose
      else ⟨∅,fun _ => 0,by simp⟩
    have spec (n : ℕ) (hn : 1 ≤ n) (hc : (hybridRow i).band.Contains (logX n)) :=
      (job n hn hc).choose_spec
    have eqn (n : ℕ) (hn : 1 ≤ n) (hc : (hybridRow i).band.Contains (logX n)) :
        F n = (job n hn hc).choose := dite_eq_left ⟨hn,hc⟩
    exact ⟨F,fun n hn hc => (eqn n hn hc).symm ▸ (spec n hn hc).1,
      fun n hn hc => (eqn n hn hc).symm ▸ (spec n hn hc).2.1,
      fun n hn hc => (eqn n hn hc).symm ▸ (spec n hn hc).2.2⟩
  · rintro ⟨F,point,main,fee⟩ n hn hc
    exact ⟨F n,point n hn hc,main n hn hc,fee n hn hc⟩

def subsetModulus (s : Finset ℕ) := ∏ p ∈ s, p

theorem subsetModulus_pos (z : ℝ) {s : Finset ℕ} (hs : s ∈ (oddPrimes z).powerset) :
    0 < subsetModulus s :=
  prod_pos fun _ hp => ((mem_filter.mp (mem_powerset.mp hs hp)).2.1).pos

theorem subsetModulus_odd (z : ℝ) {s : Finset ℕ} (hs : s ∈ (oddPrimes z).powerset) :
    Odd (subsetModulus s) := by
  apply prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) (by decide)
  intro p hp
  obtain ⟨hprime,hh⟩ := (mem_filter.mp (mem_powerset.mp hs hp)).2
  exact hprime.odd_of_ne_two (by omega)

/-- Aggregate all subset coefficients at the product d before pricing any
main term or lattice error. The support includes the empty product 1. -/
def rootPolynomial (k : Greaves) (tag : ℕ → ℝ) (Y : ℝ) : OddPolynomial where
  support := (oddPrimes k.Z).powerset.image subsetModulus
  coeff d := k.W * ∑ s ∈ (oddPrimes k.Z).powerset.filter (subsetModulus · = d),
    subsetCoeff .lower tag Y s
  pos d hd := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact subsetModulus_pos _ hs

theorem rootPolynomial_value (k : Greaves) (tag : ℕ → ℝ) (Y : ℝ) (m : ℕ) :
    (rootPolynomial k tag Y).value m =
      k.W * (if Odd m then fixedLower (oddPrimes k.Z) tag Y m else 0) := by
  classical
  let S := (oddPrimes k.Z).powerset
  let c := subsetCoeff .lower tag Y
  change (∑ d ∈ S.image subsetModulus, (k.W * ∑ s ∈ S.filter (subsetModulus · = d), c s) *
    oddClass d m) = _
  simp_rw [mul_assoc,Finset.sum_mul]
  rw [← mul_sum]
  apply congrArg (k.W * ·)
  calc
    _ = ∑ d ∈ S.image subsetModulus, ∑ s ∈ S.filter (subsetModulus · = d), c s * oddClass (subsetModulus s) m := by
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro s hs
      rw [(mem_filter.mp hs).2]
    _ = ∑ s ∈ S, c s * oddClass (subsetModulus s) m :=
      sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem subsetModulus) _
    _ = _ := by
      by_cases ho : Odd m
      · rw [ite_eq_left ho]
        apply sum_congr rfl
        intro s hs
        have eqn := oddClass_product 1 (subsetModulus s) m Nat.one_pos (subsetModulus_pos _ hs)
          (one_dvd _) (by simpa only [Nat.div_one] using ho)
        simp only [one_mul,Nat.div_one] at eqn
        rw [eqn]
        split <;> simp_all [subsetModulus,c]
      · rw [ite_eq_right ho]
        apply sum_eq_zero
        intro s hs
        have hz : oddClass (subsetModulus s) m = 0 := by
          by_contra hn
          have h1 : oddClass (subsetModulus s) m = 1 := by
            unfold oddClass at *
            split <;> simp_all
          obtain ⟨t,ht⟩ := (oddClass_eq_one_iff _ _ (subsetModulus_pos _ hs)).mp h1
          apply ho
          rw [ht]
          exact (show Odd (2*t+1) from ⟨t,rfl⟩).mul (subsetModulus_odd _ hs)
        rw [hz,mul_zero]

/-- A root lower tree alone discharges every pointwise comparison in its
column; the remaining two jobs can inspect this same polynomial explicitly. -/
theorem rootPolynomial_pointwise (rs : RosserAPI) (k : Greaves) (tag : ℕ → ℝ)
    (Y : ℝ) (m : ℕ) (hW : 0 ≤ k.W) :
    (rootPolynomial k tag Y).value m ≤ rootPart k m := by
  rw [rootPolynomial_value,rootPart]
  apply mul_le_mul_of_nonneg_left _ hW
  simpa only [one_dvd,true_and,Nat.div_one,ite_true] using
    oddQuotient_tree_lower rs k.Z 1 m tag Y

theorem rootFamily_pointwise (table : type_of% lowTableChecks) (rs : RosserAPI) (i : Fin 7)
    (tags : ℕ → ℕ → ℝ) (Y : ℕ → ℝ) :
    ColumnPointwise i .root (fun n =>
      rootPolynomial ((hybridRow i).band.kernel n) (tags n) (Y n)) := by
  intro n _ _ m _
  apply rootPolynomial_pointwise rs
  have hs : hybridRow i ∈ lowRows := List.getElem_mem ..
  obtain ⟨_,_,_,_,_,_,_,hva,hab,hb,hu,_⟩ := (table _ hs).1
  apply sub_nonneg.mpr
  change ((hybridRow i).band.V : ℝ) ≤ ((hybridRow i).band.U : ℝ)
  exact_mod_cast ((hva.trans_le hab).trans (hb.trans hu)).le

theorem rootColumn_of_prices (table : type_of% lowTableChecks) (rs : RosserAPI) (i : Fin 7)
    (tags : ℕ → ℕ → ℝ) (Y : ℕ → ℝ)
    (main : ColumnMain i .root (fun n =>
      rootPolynomial ((hybridRow i).band.kernel n) (tags n) (Y n)))
    (fee : ColumnFee i .root (fun n =>
      rootPolynomial ((hybridRow i).band.kernel n) (tags n) (Y n))) :
    ColumnJob i .root :=
  (columnJob_iff_family i .root).mpr ⟨_,rootFamily_pointwise table rs i tags Y,main,fee⟩

end
end LegendreP2.Proofs.G25
