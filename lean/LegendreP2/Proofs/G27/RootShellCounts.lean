import LegendreP2.Proofs.G27.TightRootFourier

/-! S7 FOURIER_PROOF §§2,4. The denominator axis of an occupied large
shell has density at most 33/128. The actual prime cell cardinality is
bounded using both strict reciprocal prefixes at its endpoints. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

theorem oddAxis_density {U : ℝ} (hu : 128 ≤ U) :
    ((oddAxis U).card : ℝ) ≤ (33/128)*U := by
  let a := (U/2-1)/2
  let b := (U-1)/2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono (by dsimp [a,b]; linarith)
  have halves (d : ℕ) (hd : d ∈ oddAxis U) :
      Odd d ∧ d/2 ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    obtain ⟨hh,ho⟩ := mem_filter.mp hd
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hh
    have hl' := (Nat.floor_lt (show 0 ≤ U/2 by linarith)).mp hl
    have hr' := (Nat.le_floor_iff (show 0 ≤ U by linarith)).mp hr
    obtain ⟨k,hk⟩ := ho
    have he : (d:ℝ) = 2*(k:ℝ)+1 := by exact_mod_cast hk
    have he' : d/2=k := by omega
    rw [he']
    exact ⟨⟨k,hk⟩,mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr (by dsimp [a]; linarith),
      Nat.le_floor (by dsimp [b]; linarith)⟩⟩
  have hc := card_le_card_of_injOn (s:=oddAxis U) (t:=Ioc ⌊a⌋₊ ⌊b⌋₊) (fun d => d/2)
    (fun d hd => (halves d hd).2) (by
      intro x hx y hy he
      obtain ⟨i,hi⟩ := (halves x hx).1
      obtain ⟨j,hj⟩ := (halves y hy).1
      dsimp only at he
      omega)
  have hcc : ((oddAxis U).card : ℝ) ≤ ((Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) := by exact_mod_cast hc
  rw [Nat.card_Ioc,Nat.cast_sub hab] at hcc
  have hfa := Nat.lt_floor_add_one a
  have hfb := Nat.floor_le hb
  dsimp only [a,b] at hfa hfb hcc
  linarith only [hfa,hfb,hcc,hu]

theorem primeSubset_card {lo hi : ℝ} (hh : 0 < hi) (hlh : lo ≤ hi) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ lo ≤ (p:ℝ) ∧ (p:ℝ) < hi) :
    (P.card:ℝ)/hi ≤ LegendreInputs.Hleft hi - LegendreInputs.Hleft lo := by
  classical
  let A := LegendreInputs.primesLT lo
  let B := LegendreInputs.primesLT hi
  have memP (z : ℝ) (p : ℕ) : p ∈ LegendreInputs.primesLT z ↔ p.Prime ∧ (p:ℝ)<z := by
    simp only [LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil,and_comm]
  have hd : Disjoint P A := by
    exact disjoint_left.mpr fun p hP hA => (not_lt.mpr (hp _ hP).2.1) ((memP lo p).mp hA).2
  have hs : P ∪ A ⊆ B := by
    intro p h
    apply (memP hi p).mpr
    obtain h | h := mem_union.mp h
    · exact ⟨(hp p h).1,(hp p h).2.2⟩
    · obtain ⟨h1,h2⟩ := (memP lo p).mp h
      exact ⟨h1,h2.trans_le hlh⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)⁻¹) hs
    (fun p _ _ => by positivity)
  rw [sum_union hd] at hsum
  have hcard : (P.card:ℝ)/hi ≤ ∑ p ∈ P,(p:ℝ)⁻¹ := by
    calc
      _ = ∑ _p ∈ P, hi⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun p hP => inv_anti₀ (by exact_mod_cast (hp p hP).1.pos)
        (hp p hP).2.2.le
  change (P.card:ℝ)/hi ≤ (∑ p ∈ B,(p:ℝ)⁻¹) - ∑ p ∈ A,(p:ℝ)⁻¹
  linarith only [hsum,hcard]

def rootRecipCap (i : Fin 34) : ℝ :=
  Real.log (rootBlockHi i : ℝ) - Real.log (rootBlockLo i : ℝ) +
    (tightKnotErr (rootBlockLo i) : ℝ) + (tightKnotErr (rootBlockHi i) : ℝ)

def rootCountRate (i : Fin 34) : ℚ :=
  rootBlockHi i/rootBlockLo i - 1 + tightKnotErr (rootBlockLo i) + tightKnotErr (rootBlockHi i)

theorem rootRecipCap_le (i : Fin 34) : rootRecipCap i ≤ (rootCountRate i : ℝ) := by
  have hl : (0:ℚ) < rootBlockLo i := by unfold rootBlockLo; positivity
  have hh : (0:ℚ) < rootBlockHi i := by unfold rootBlockHi; positivity
  have hl' := (Rat.cast_pos (K:=ℝ)).mpr hl
  have hh' := (Rat.cast_pos (K:=ℝ)).mpr hh
  have h := Real.log_le_sub_one_of_pos (div_pos hh' hl')
  rw [Real.log_div hh'.ne' hl'.ne'] at h
  unfold rootRecipCap rootCountRate
  push_cast
  linarith only [h]

theorem rootPrime_density (pe : LegendreInputs.PrimeEstimates) (i : Fin 34)
    (n : ℕ) (hc : tightRow.Contains (logX n)) :
    ((rootBlockPrimes i n).card:ℝ)/rootPrimeTop i n ≤ rootRecipCap i := by
  have hCut (a : ℚ) : 0 < tightRow.cut n a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hr : (7/100:ℚ) ≤ rootBlockLo i ∧ rootBlockLo i ≤ rootBlockHi i := by
    unfold rootBlockLo rootBlockHi
    constructor <;> linarith only [Nat.cast_nonneg (α:=ℚ) i.val]
  have h1 := abs_le.mp (tightKnot_sound pe n hc (rootBlockLo i) hr.1)
  have h2 := abs_le.mp (tightKnot_sound pe n hc (rootBlockHi i) (hr.1.trans hr.2))
  have hD : 1 ≤ (tightRow.kernel n).D := by
    have hL := hc.1
    rw [show tightRow.lo=339 by rfl,Rat.cast_ofNat] at hL
    change 1 ≤ Real.exp ((tightRow.tau:ℝ)*logX n)
    rw [Real.one_le_exp_iff,show tightRow.tau=13/25 by rfl]
    push_cast
    linarith
  have h := primeSubset_card (hCut (rootBlockHi i))
    (Real.rpow_le_rpow_of_exponent_le hD (Rat.cast_le.mpr hr.2))
    (rootBlockPrimes i n) (fun p hp => by
      obtain ⟨h1,h2,h3,_⟩ := rootBlock_mem hp
      exact ⟨h1,h2,h3⟩)
  apply h.trans
  change tightPrefix n (rootBlockHi i) - tightPrefix n (rootBlockLo i) ≤ _
  unfold rootRecipCap
  linarith only [h1.1,h2.2]

end LegendreP2.Proofs.G27
