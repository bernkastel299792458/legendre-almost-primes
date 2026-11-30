import LegendreP2.Proofs.G25.ColumnJobs

/-! L7, S9 smooth9_proof §2. Use a separate lower Rosser tree for each
marked prime. All (p,S) with product p*prod(S)=d contribute to one signed
coefficient at d. ColumnFee therefore charges its absolute value only once. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

def markedPrimes (k : Greaves) : Finset ℕ :=
  (range ⌈k.Z⌉₊).filter fun p : ℕ => p.Prime ∧ k.z ≤ (p:ℝ)

private def pairModulus (x : ℕ × Finset ℕ) := x.1 * subsetModulus x.2

private def pairSet (k : Greaves) := markedPrimes k ×ˢ (oddPrimes k.Z).powerset

def markedPolynomial (k : Greaves) (tags : ℕ → ℕ → ℝ) (Y : ℕ → ℝ) : OddPolynomial where
  support := (pairSet k).image pairModulus
  coeff d := ∑ x ∈ (pairSet k).filter (pairModulus · = d),
    k.w x.1 * subsetCoeff .lower (tags x.1) (Y x.1) x.2
  pos d hd := by
    obtain ⟨⟨p,s⟩,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hp,hs⟩ := mem_product.mp hm
    exact Nat.mul_pos (mem_filter.mp hp).2.1.pos (subsetModulus_pos _ hs)

private theorem class_zero (p d m : ℕ) (hp : 0<p) (hd : 0<d) (ho : Odd d)
    (hbad : ¬(p∣m ∧ Odd (m/p))) : oddClass (p*d) m = 0 := by
  by_contra hn
  have h1 : oddClass (p*d) m = 1 := by
    unfold oddClass at *
    split <;> simp_all
  obtain ⟨t,ht⟩ := (oddClass_eq_one_iff _ _ (Nat.mul_pos hp hd)).mp h1
  have hm : m = ((2*t+1)*d)*p := ht.trans (by ring)
  apply hbad
  rw [hm,Nat.mul_div_cancel _ hp]
  exact ⟨dvd_mul_left _ _, (show Odd (2*t+1) from ⟨t,rfl⟩).mul ho⟩

theorem markedPolynomial_value (k : Greaves) (tags : ℕ → ℕ → ℝ) (Y : ℕ → ℝ) (m : ℕ) :
    (markedPolynomial k tags Y).value m = ∑ p ∈ markedPrimes k, k.w p *
      (if p∣m ∧ Odd (m/p) then fixedLower (oddPrimes k.Z) (tags p) (Y p) (m/p) else 0) := by
  classical
  let c (x : ℕ × Finset ℕ) := k.w x.1 * subsetCoeff .lower (tags x.1) (Y x.1) x.2
  change (∑ d ∈ (pairSet k).image pairModulus, (∑ x ∈ (pairSet k).filter (pairModulus · = d),
    c x)*oddClass d m) = _
  simp_rw [sum_mul]
  calc
    _ = ∑ d ∈ (pairSet k).image pairModulus, ∑ x ∈ (pairSet k).filter (pairModulus · = d),
        c x * oddClass (pairModulus x) m := by
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = ∑ x ∈ pairSet k, c x * oddClass (pairModulus x) m :=
      sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem pairModulus) _
    _ = _ := by
      rw [pairSet,sum_product]
      apply sum_congr rfl
      intro p hp
      have hp0 : 0<p := (show p.Prime from (mem_filter.mp hp).2.1).pos
      by_cases hm : p∣m ∧ Odd (m/p)
      · rw [ite_eq_left hm]
        change _ = k.w p * ∑ s ∈ (oddPrimes k.Z).powerset,
          if subsetModulus s ∣ m/p then subsetCoeff .lower (tags p) (Y p) s else 0
        rw [mul_sum]
        apply sum_congr rfl
        intro s hs
        have hh := oddClass_product p (subsetModulus s) m hp0 (subsetModulus_pos _ hs) hm.1 hm.2
        simp only [c,pairModulus,hh,mul_ite,mul_zero,mul_one]
      · rw [ite_eq_right hm,mul_zero]
        apply sum_eq_zero
        intro s hs
        rw [show pairModulus (p,s) = p*subsetModulus s from rfl,
          class_zero p _ m hp0 (subsetModulus_pos _ hs) (subsetModulus_odd _ hs) hm,mul_zero]

private theorem markedPrimes_dvd (k : Greaves) (m : ℕ) (hm : 0 < m) :
    (markedPrimes k).filter (· ∣ m) = primeBand m k.z k.Z := by
  ext p
  simp only [markedPrimes,primeBand,mem_filter,mem_range,Nat.lt_ceil,Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨hu,hp,hl⟩,hd⟩ => ⟨⟨hp,hd,hm.ne'⟩,hl,hu⟩,
    fun ⟨⟨hp,hd,_⟩,hl,hu⟩ => ⟨⟨hu,hp,hl⟩,hd⟩⟩

theorem markedPolynomial_pointwise (rs : RosserAPI) (nonneg : type_of% greaves_nonneg)
    (k : Greaves) (hk : k.Valid) (tags : ℕ → ℕ → ℝ) (Y : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    (markedPolynomial k tags Y).value m ≤ markedPart k m := by
  rw [markedPolynomial_value]
  calc
    _ ≤ ∑ p ∈ markedPrimes k, k.w p * (if p ∣ m then siftIndicator (m/p) k.Z else 0) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (oddQuotient_tree_lower rs _ p m (tags p) (Y p))
        (nonneg _ hk p (mem_filter.mp hp).2.2)
    _ = _ := by
      simp_rw [mul_ite,mul_zero]
      rw [← sum_filter,markedPrimes_dvd k m hm]
      rfl

theorem markedFamily_pointwise (table : type_of% lowTableChecks) (geom : type_of% band_geometry)
    (degree : type_of% degreeOK_of_test) (rs : RosserAPI) (nonneg : type_of% greaves_nonneg)
    (i : Fin 7) (tags : ℕ → ℕ → ℕ → ℝ) (Y : ℕ → ℕ → ℝ) :
    ColumnPointwise i .marked (fun n => markedPolynomial ((hybridRow i).band.kernel n)
      (tags n) (Y n)) := by
  intro n hn hc m hm
  have ht := table (hybridRow i) (List.getElem_mem ..)
  have hk := (geom _ n hn hc ht.1 (degree _ _ ht.2.1)).1
  exact markedPolynomial_pointwise rs nonneg _ hk _ _ m ((Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1)

theorem markedColumn_of_prices (table : type_of% lowTableChecks) (geom : type_of% band_geometry)
    (degree : type_of% degreeOK_of_test) (rs : RosserAPI) (nonneg : type_of% greaves_nonneg)
    (i : Fin 7) (tags : ℕ → ℕ → ℕ → ℝ) (Y : ℕ → ℕ → ℝ)
    (main : ColumnMain i .marked (fun n =>
      markedPolynomial ((hybridRow i).band.kernel n) (tags n) (Y n)))
    (fee : ColumnFee i .marked (fun n =>
      markedPolynomial ((hybridRow i).band.kernel n) (tags n) (Y n))) :
    ColumnJob i .marked :=
  (columnJob_iff_family i .marked).mpr
    ⟨_,markedFamily_pointwise table geom degree rs nonneg i tags Y,main,fee⟩

end
end LegendreP2.Proofs.G25
