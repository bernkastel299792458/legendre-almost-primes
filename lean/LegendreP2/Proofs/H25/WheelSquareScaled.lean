import LegendreP2.Proofs.H25.WheelSquareSupport

/-! S9 §5. A common denominator turns all support sums into integer sums.
The vector is validated once on [0,R). Per prime the checker scans integer
entries only, with zero weights outside the Selberg support. -/
namespace LegendreP2.Proofs.H25
open Finset

/-- The first word gives each field's bit width. The remaining words contain
32 independently addressable nonnegative integers, least significant first. -/
def scaledPhi (v : Array ℕ) (j : ℕ) : ℕ :=
  let bits := v[0]?.getD 0
  let word := v[j/32+1]?.getD 0
  (word >>> (bits*(j%32))) % 2^bits

def fastPhi (j : ℕ) : ℕ :=
  (j / ∏ p ∈ j.primeFactors, p) * ∏ p ∈ j.primeFactors, (p-1)

def scaledPhiCheck (d : SquareData) (D : ℕ) (v : Array ℕ) : Bool :=
  decide (0 < D ∧ ∀ j ∈ range d.R,
    if 0 < j ∧ Squarefree j ∧ ∀ p ∈ j.primeFactors, p < d.C then D = scaledPhi v j * fastPhi j else scaledPhi v j = 0)

def intPrimeMass (R : ℕ) (v : Array ℕ) (p : ℕ) : ℕ :=
  if p=0 then ∑ j ∈ range R, if p ∣ j then scaledPhi v j else 0
  else ∑ k ∈ range (R/p+1), if k*p<R then scaledPhi v (k*p) else 0

private theorem intPrimeMass_eq (R : ℕ) (v : Array ℕ) (p : ℕ) :
    intPrimeMass R v p = ∑ j ∈ range R, if p ∣ j then scaledPhi v j else 0 := by
  unfold intPrimeMass
  split_ifs with hp
  · rfl
  have hp' := Nat.pos_of_ne_zero hp
  rw [← sum_filter, ← sum_filter]
  apply sum_bij' (fun k _ => k*p) (fun j _ => j/p)
  · intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hk).2, dvd_mul_left p k⟩
  · intro j hj
    obtain ⟨hr,hdiv⟩ := mem_filter.mp hj
    have h := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le)),
      by rwa [Nat.div_mul_cancel hdiv]⟩
  · intro k _
    exact Nat.mul_div_cancel k hp'
  · intro j hj
    exact Nat.div_mul_cancel (mem_filter.mp hj).2
  · intro k _
    rfl

def scaledSupportCheck (d : SquareData) (D : ℕ) (v : Array ℕ) : Bool :=
  let S := squareSupport d.R d.C
  decide (1 < d.R ∧ 0 < d.C ∧ 0 < d.gramMin ∧ 0 ≤ d.K ∧ 0 < d.ellMin ∧
    d.gramMin ≤ (intPrimeMass d.R v 1 : ℚ)/D ∧ (∑ j ∈ S, j) ≤ d.momentMax ∧
    ∀ p ∈ S.filter (fun p => d.zMin ≤ p ∧ p.Prime),
      let cap := ((p*intPrimeMass d.R v p : ℕ):ℚ)/(D*d.gramMin)
      cap ≤ 1 ∧ squareLogCap p/d.ellMin-d.vMin ≤ d.K*(1-cap)^2)

theorem scaledMass_eq (d : SquareData) (D : ℕ) (v : Array ℕ)
    (hphi : scaledPhiCheck d D v = true) (p : ℕ) :
    (intPrimeMass d.R v p : ℚ)/D = ∑ i ∈ (squareSupport d.R d.C).filter (p ∣ ·), squareInvPhi i := by
  simp only [scaledPhiCheck,decide_eq_true_eq] at hphi
  have hD : (D:ℚ) ≠ 0 := by exact_mod_cast hphi.1.ne'
  let S := squareSupport d.R d.C
  rw [intPrimeMass_eq,Nat.cast_sum,Finset.sum_div,sum_filter]
  change _ = ∑ i ∈ (range d.R).filter _, _
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  change ((if p ∣ j then scaledPhi v j else 0 : ℕ):ℚ)/D =
    (if (0 < j ∧ Squarefree j ∧ ∀ u ∈ j.primeFactors, u < d.C)
     then (if p ∣ j then squareInvPhi j else 0) else 0)
  by_cases hm : j ∈ S
  · have hs := hphi.2 j hj
    rw [if_pos (mem_filter.mp hm).2] at hs
    have hsf := (mem_filter.mp hm).2
    have hph : 0 < fastPhi j := by
      rw [fastPhi,← Nat.totient_eq_div_primeFactors_mul]
      exact Nat.totient_pos.mpr hsf.1
    have hf : (fastPhi j:ℚ) ≠ 0 := by exact_mod_cast hph.ne'
    have eq : (scaledPhi v j:ℚ) / D = squareInvPhi j := by
      change _ = (fastPhi j:ℚ)⁻¹
      have hh : (D:ℚ) = (scaledPhi v j:ℚ)*fastPhi j := by exact_mod_cast hs
      field_simp
      first | exact hh.symm | nlinarith only [hh]
    rw [if_pos hsf]
    by_cases hd : p ∣ j
    · simpa only [if_pos hd] using eq
    · simp only [if_neg hd,Nat.cast_zero,zero_div]
  · have hs := hphi.2 j hj
    have hsf : ¬ (0 < j ∧ Squarefree j ∧ (∀ p ∈ j.primeFactors, p < d.C)) :=
      fun h => hm (mem_filter.mpr ⟨hj,h⟩)
    rw [if_neg hsf] at hs
    rw [if_neg hsf,hs]
    simp only [ite_self,Nat.cast_zero,zero_div]

theorem scaledSupport_sound (d : SquareData) (D : ℕ) (v : Array ℕ)
    (hphi : scaledPhiCheck d D v = true) (ok : scaledSupportCheck d D v = true) :
    d.check = true := by
  let S := squareSupport d.R d.C
  have mass := scaledMass_eq d D v hphi
  simp only [scaledSupportCheck,decide_eq_true_eq] at ok
  simp only [SquareData.check,decide_eq_true_eq]
  obtain ⟨hr,hc,hg,hK,hl,hG,hM,hP⟩ := ok
  refine ⟨hr,hc,hg,hK,hl,?_,hM,?_⟩
  · simpa only [mass,one_dvd,filter_true] using hG
  · intro p hp
    have h := hP p hp
    have hc' : squareCoeffCap S d.gramMin p = ((p*intPrimeMass d.R v p:ℕ):ℚ)/(D*d.gramMin) := by
      unfold squareCoeffCap
      rw [← mass]
      push_cast
      ring
    change squareCoeffCap S d.gramMin p ≤ 1 ∧ _ ≤ d.K*(1-squareCoeffCap S d.gramMin p)^2
    rw [hc']
    exact h

end LegendreP2.Proofs.H25