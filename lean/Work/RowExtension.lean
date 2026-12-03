import LegendreP2.Final.Main
import Repriced

namespace Extension
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

/-- Additional verified frozen-price cells. The original already checked cells are always reused. -/
def registered (i : Fin 38) (extra : H25.PaidBatch i) := Final.s9PaidIndices i ∪ extra.indices

theorem registeredPrice (i : Fin 38) (extra : H25.PaidBatch i) (j : ℕ)
    (hj : j ∈ registered i extra) : H25.PaidIndex i j := by
  rcases Finset.mem_union.mp hj with hj | hj
  · exact Final.s9Paid i j hj
  · exact extra.paid j hj

abbrev RowGoal (i : Fin 38) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) → Good n

theorem frozenRowGoal (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hi : 23 ≤ i.val)
    (extra : H25.PaidBatch i)
    (rest : ∀ j < (packedRow i).codes.length, j ∉ registered i extra → H25.PaidIndex i j) :
    RowGoal i := by
  let receipt := H25.rowReceipt_of_partition pe i (· ∈ registered i extra)
    (registeredPrice i extra) rest
  intro n hn hc
  have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  apply Assembly.bandWitness _ n hn hc tab.1 (H25.verifiedDegree _ _ tab.2.1)
  refine ⟨?_, H25.rowNegative_of_receipt i receipt n hn hc⟩
  by_cases short : i.val < 31
  · exact Assembly.allTagGrant ⟨i.val,short⟩ (show 16 ≤ i.val by omega) n hn hc
  · exact Q2.s9LowGrant i (by omega) n hn hc

def canReuse (i : Fin 38) (hs : List ℚ) (extra : H25.PaidBatch i) (j : ℕ) : Prop :=
  j ∈ registered i extra ∧ (rowStep i ((packedRow i).codes[j]!)).height ≤ hs[j]!

theorem fillRevised (i : Fin 38) (hs : List ℚ) (extra : H25.PaidBatch i)
    (localPaid : List ℕ) (hlocal : ∀ j ∈ localPaid, Repriced.WindowPrice i hs j)
    (rest : ∀ j < (packedRow i).codes.length, j ∉ localPaid →
      ¬ canReuse i hs extra j → Repriced.WindowPrice i hs j) :
    ∀ j < (packedRow i).codes.length, Repriced.WindowPrice i hs j := by
  classical
  intro j hj
  by_cases hl : j ∈ localPaid
  · exact hlocal j hl
  by_cases hc : canReuse i hs extra j
  · exact Repriced.oldPrice i hs j hj hc.2 (registeredPrice i extra j hc.1)
  exact rest j hj hl hc

theorem mainOfRows (h : LegendreInputs.Dusart56) (s8 : Final.S8Neg) (k1 : Final.Pending)
    (rows : LegendreInputs.PrimeEstimates → ∀ i : Fin 38, 23 ≤ i.val → RowGoal i) :
    LegendreAlmostPrime := by
  have pe := Assembly.derive h
  refine Final.main_of_windows66 23 214643579785917 Final.finite66 Final.seam66 ?_
    (Final.upper66 pe s8 k1)
  intro n hn hl hu
  obtain ⟨r, hr, hc⟩ := chainCovers (Assembly.lowChainFrom 23) (logX n) hl (by
    intro t ht
    simp at ht
    subst t
    exact_mod_cast hu)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact rows pe i (of_decide_eq_true (List.mem_filter.mp hi).2) n hn hc

#print axioms mainOfRows
end Extension


