import S9High.WideTable
import LegendreP2.Proofs.G13.G2b
import LegendreP2.Proofs.G13.FullGram

namespace LegendreP2.Proofs.S9Restricted
open LegendreP2.Skeleton LegendreP2.Proofs.S9Weighted LegendreP2.Proofs.S9Wide Finset

/-- The full Gram price for the loss of one forbidden prime in this bin. -/
def unitLoss (R C : ℕ) (logHi : ℚ) (b : Band) : ℚ :=
  if b.b ≤ C ∨ R ≤ b.a then 0 else max 0 ((logHi-b.low+37/25)/((b.a:ℚ)-1))

def loss (R C m : ℕ) (logHi : ℚ) : ℚ :=
  ((cells m).map fun b => (b.count:ℚ)*unitLoss R C logHi b).sum

theorem paid (R C m : ℕ) (logHi full : ℚ) (mOK : m ∈ starts)
    (Cmin : m ≤ C) (Cp : 1 < C) (CR : C ≤ R) (Rmax : R ≤ 524288)
    (Rlog : Real.log R ≤ (logHi:ℝ))
    (base : (full:ℝ) ≤ gram (gramSupport (R:ℝ) R)) :
    ((full-loss R C m logHi : ℚ):ℝ) ≤ gram (gramSupport (R:ℝ) C) := by
  classical
  let A := (range R).filter fun p : ℕ => p.Prime ∧ C ≤ p
  let f := fun p : ℕ => gram (gramSupport ((R:ℝ)/p) ((R:ℝ)/p)) / (p-1:ℝ)
  have mem {p : ℕ} (h : p ∈ A) : p < R ∧ p.Prime ∧ C ≤ p :=
    ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  obtain ⟨chain,checks⟩ := wideMesh m mOK
  have rates (b : Band) (hb : b ∈ cells m) : 0 ≤ (unitLoss R C logHi b:ℝ) ∧
      ∀ p ∈ A, b.a ≤ p → p < b.b → f p ≤ 1*(unitLoss R C logHi b:ℝ) := by
    by_cases off : b.b ≤ C ∨ R ≤ b.a
    · rw [unitLoss,ite_eq_left off,Rat.cast_zero]
      refine ⟨le_rfl,fun p h a z => ?_⟩
      obtain ⟨u,_,v⟩ := mem h
      omega
    · rw [unitLoss,ite_eq_right off]
      refine ⟨Rat.cast_nonneg.mpr (le_max_left _ _),fun p hp ap pb => ?_⟩
      obtain ⟨pr,prime,_⟩ := mem hp
      obtain ⟨ba,_,bl,_,_⟩ := Band.facts (checks b hb)
      have p0 : 0 < (p:ℝ) := Nat.cast_pos.mpr prime.pos
      have a1 : (1:ℝ)<b.a := by exact_mod_cast (show 1<b.a by omega)
      have ar : (b.a:ℝ) ≤ p := by exact_mod_cast ap
      have p1 := a1.trans_le ar
      have rpos : 0 < (R:ℝ) := by exact_mod_cast (show 0<R by omega)
      have q1 : 1 ≤ (R:ℝ)/p := (one_le_div p0).mpr (by exact_mod_cast pr.le)
      have up := (G13.full_gram _ q1).2.1
      have logp := bl.trans (Real.log_le_log (zero_lt_one.trans a1) ar)
      rw [Real.log_div rpos.ne' p0.ne'] at up
      have upper : gram (gramSupport ((R:ℝ)/p) ((R:ℝ)/p)) ≤
          (logHi:ℝ)-b.low+37/25 := by linarith
      have num : 0 ≤ (logHi:ℝ)-b.low+37/25 := by
        have non := Real.log_nonneg q1
        rw [Real.log_div rpos.ne' p0.ne'] at non
        linarith
      rw [one_mul]
      apply le_trans _ (Rat.cast_le (K:=ℝ) |>.mpr (le_max_right (0:ℚ) _))
      push_cast
      exact (div_le_div_of_nonneg_right upper (sub_nonneg.mpr p1.le)).trans
        (div_le_div_of_nonneg_left num (sub_pos.mpr a1) (sub_le_sub_right ar 1))
  have total := sum_bands _ _ _ chain checks A f (fun b => (unitLoss R C logHi b:ℝ)) 1
    (by norm_num) (fun p h => (mem h).2.1) (fun p h => Cmin.trans (mem h).2.2)
    (fun p hp h => False.elim ((not_lt_of_ge (Rmax.trans h)) (mem hp).1)) rates
  have lost : ∑ p ∈ A, f p ≤ (loss R C m logHi:ℝ) := by
    simpa [loss,Function.comp_def] using total
  have bound := G13.restricted_gram (R:ℝ) C (by exact_mod_cast Cp) (by exact_mod_cast CR)
  have form : gram (gramSupport (R:ℝ) R) - ∑ p ∈ A, f p ≤ gram (gramSupport (R:ℝ) C) := by
    simpa [A,f] using bound
  rw [Rat.cast_sub]
  linarith only [base,lost,form]

#print axioms paid
end LegendreP2.Proofs.S9Restricted
