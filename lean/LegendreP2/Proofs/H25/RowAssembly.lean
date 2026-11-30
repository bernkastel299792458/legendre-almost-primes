import LegendreP2.Proofs.H25.Geometry
import LegendreP2.Proofs.G25.Negative
import LegendreP2.Proofs.G25.DataAllChecks
import LegendreP2.Proofs.G22.T1a
import LegendreP2.Proofs.G22.T2b
import LegendreP2.Proofs.G22.L8

/-! S9 §5 and §7, L9. Independent batches prove indices of the same frozen
receipt. Union and complement are taken at those indices, before choosing n.
Both the original L9 statement for a row and its Abel inequality follow. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def PaidIndex (i : Fin 38) (j : ℕ) : Prop :=
  ∀ c, (packedRow i).codes[j]? = some c → ∀ n : ℕ, 1 ≤ n →
    (frozenRow i).band.Contains (logX n) → singletonPaid (frozenRow i).band n (rowStep i c)

theorem paidIndex_intro {i : Fin 38} {j : ℕ}
    (h : ∃ a, (packedRow i).codes[j]? = some a ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow i).band.Contains (logX n) → singletonPaid (frozenRow i).band n (rowStep i a)) :
    PaidIndex i j := by
  obtain ⟨a,ha,hp⟩ := h
  intro c hc
  obtain rfl := Option.some.inj (hc.symm.trans ha)
  exact hp

def FrozenRowReceipt (i : Fin 38) : Prop :=
  let s := frozenRow i
  let p := frozenReceipt i
  p.check s.band = true ∧ ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
    p.Knots s.band n ∧ ∀ b ∈ p.blocks,
      (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
      stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e

/-- Only the complementary in-range indices are requested from other workers. -/
theorem rowReceipt_of_partition (pe : LegendreInputs.PrimeEstimates) (i : Fin 38)
    (registered : ℕ → Prop)
    (closed : ∀ j, registered j → PaidIndex i j)
    (rest : ∀ j, j < (packedRow i).codes.length → ¬ registered j → PaidIndex i j) :
    FrozenRowReceipt i := by
  refine ⟨frozen_check i, ?_⟩
  intro n hn hc
  refine ⟨frozen_knots lowTableChecks pe i (frozen_check i) n hc, ?_⟩
  intro b hb
  obtain ⟨hm,hz,hf⟩ := frozen_structure i (frozen_check i) b hb
  refine ⟨hm,hz,hf,?_⟩
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  intro e he
  obtain rfl := List.mem_singleton.mp he
  by_cases reg : registered j
  · exact closed j reg c hj n hn hc
  · obtain ⟨hjlen,_⟩ := List.getElem?_eq_some_iff.mp hj
    exact rest j hjlen reg c hj n hn hc

theorem rowNegative_of_receipt (i : Fin 38) (h : FrozenRowReceipt i) (n : ℕ)
    (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n)) :
    let r := (frozenRow i).band
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  let r := (frozenRow i).band
  let p := frozenReceipt i
  obtain ⟨ck,hp⟩ := h
  obtain ⟨knots,blocks⟩ := hp n hn hc
  have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  obtain ⟨hk,_,hm⟩ := G21.band_geometry r n hn hc tab.1 (verifiedDegree _ _ tab.2.1)
  have hb : ∀ b ∈ p.blocks, b.Sound r n := by
    intro b hB
    obtain ⟨_,hz,hf,steps⟩ := blocks b hB
    exact G22.block_of_singletons r n b hk.base hm.le hf (by rw [hz]) steps
  change p.check r = true at ck
  simp only [NegativeReceipt.check, Bool.and_eq_true, decide_eq_true_eq] at ck
  have ab := G22.freezeAbel p r n hk.base ck.1 ck.2.1 knots
  have hd : (p.amount : ℝ) ≤ (r.cost : ℝ) := by exact_mod_cast ck.2.2
  apply (G22.combineOuter p r n hk.base ck.1 hb).trans
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [NegativeReceipt.amount, Rat.cast_add] at hd
  linarith only [ab, hd]

end LegendreP2.Proofs.H25
