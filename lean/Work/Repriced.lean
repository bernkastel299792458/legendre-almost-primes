import LegendreP2.Assembly.Low
import LegendreP2.Proofs.Q2.S9Positive
import LegendreP2.Proofs.H25.RowAssembly

namespace Repriced
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

def step (i : Fin 38) (ch : ℕ × ℚ) : AbelStep :=
  { rowStep i ch.1 with height := ch.2 }

def pairs (i : Fin 38) (hs : List ℚ) := (packedRow i).codes.zip hs

def block (i : Fin 38) (hs : List ℚ) : OuterBlock :=
  let r := (frozenRow i).band
  ⟨r.b, r.U, .phaseSquare, (pairs i hs).map (step i), 0⟩

def receipt (i : Fin 38) (hs : List ℚ) : NegativeReceipt :=
  ⟨[block i hs], (frozenReceipt i).lastError⟩

/-- The grid, first and last endpoints, and all jump charges participate in this check. -/
def budgetOK (i : Fin 38) (hs : List ℚ) (debit : ℚ) : Bool :=
  let r := (frozenRow i).band
  let p := receipt i hs
  decide (hs.length = (packedRow i).codes.length ∧ debit < r.grant) &&
    p.check { r with cost := debit }

theorem knots (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hs : List ℚ)
    (n : ℕ) (hc : (frozenRow i).band.Contains (logX n)) :
    (receipt i hs).Knots (frozenRow i).band n := by
  have orig := frozen_knots lowTableChecks pe i (frozen_check i) n hc
  refine ⟨?_, orig.2⟩
  intro s hm
  change s ∈ [block i hs].flatMap OuterBlock.steps at hm
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm
  obtain ⟨⟨c,h⟩, hin, rfl⟩ := List.mem_map.mp hm
  have hcode : c ∈ (packedRow i).codes := List.of_mem_zip hin |>.1
  have old : rowStep i c ∈ (frozenReceipt i).blocks.flatMap OuterBlock.steps := by
    apply List.mem_flatMap.mpr
    refine ⟨blockOfCode (frozenRow i).band (packedRow i).grid c, List.mem_map_of_mem hcode, ?_⟩
    exact List.mem_singleton_self _
  exact orig.1 (rowStep i c) old

def WindowPrice (i : Fin 38) (hs : List ℚ) (j : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
    singletonPaid (frozenRow i).band n (step i ((packedRow i).codes[j]!,hs[j]!))

theorem monoPrice (i : Fin 38) (j : ℕ) (a b : ℚ) (hab : a ≤ b)
    (n : ℕ) (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n))
    (p : singletonPaid (frozenRow i).band n (step i ((packedRow i).codes[j]!,a))) :
    singletonPaid (frozenRow i).band n (step i ((packedRow i).codes[j]!,b)) := by
  have t := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  have mass := (G21.band_geometry _ n hn hc t.1 (H25.verifiedDegree _ _ t.2.1)).2.2.le
  intro q hq hcut
  exact (p q hq hcut).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Rat.cast_le.mpr hab) mass) (Nat.cast_nonneg _))

theorem oldPrice (i : Fin 38) (hs : List ℚ) (j : ℕ) (hj : j < (packedRow i).codes.length)
    (weak : (rowStep i ((packedRow i).codes[j]!)).height ≤ hs[j]!)
    (p : H25.PaidIndex i j) : WindowPrice i hs j := by
  intro n hn hc
  apply monoPrice i j _ _ weak n hn hc
  apply p _ _ n hn hc
  simp [hj]

theorem good (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hs : List ℚ) (debit : ℚ)
    (ok : budgetOK i hs debit = true) (low : Assembly.LowGrant i)
    (paid : ∀ j < (packedRow i).codes.length, WindowPrice i hs j)
    (n : ℕ) (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n)) : Good n := by
  let r := (frozenRow i).band
  let p := receipt i hs
  change decide (_ ∧ _) && p.check { r with cost := debit } = true at ok
  obtain ⟨⟨hlen,hlt⟩,ck⟩ := (Bool.and_eq_true_iff.mp ok).imp_left of_decide_eq_true
  let rr := { r with cost := debit }
  have t := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  obtain ⟨hk,he,hm⟩ := G21.band_geometry _ n hn hc t.1 (H25.verifiedDegree _ _ t.2.1)
  have sound : ∀ b ∈ p.blocks, b.Sound rr n := by
    intro b hb
    change b ∈ [block i hs] at hb
    obtain rfl := List.mem_singleton.mp hb
    have fit := (Bool.and_eq_true_iff.mp ck).1
    change blocksFit r.b [block i hs] r.U = true at fit
    simp only [blocksFit, Bool.and_eq_true] at fit
    apply G22.block_of_singletons rr n _ hk.base hm.le fit.1.2 (by rfl)
    intro s hmem
    obtain ⟨⟨c,h⟩,hp,rfl⟩ := List.mem_map.mp hmem
    obtain ⟨j,hj,hpair⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < (packedRow i).codes.length ∧ j < hs.length := by
      simpa [pairs, List.length_zip, lt_min_iff] using hj
    have eh : ((packedRow i).codes[j]!,hs[j]!) = (c,h) := by
      simpa [pairs, List.getElem_zip, getElem!_pos, hj'.1, hj'.2] using hpair
    have pay := paid j hj'.1 n hn hc
    change singletonPaid r n (step i ((packedRow i).codes[j]!,hs[j]!)) at pay
    rwa [eh] at pay
  have neg := Assembly.negativeReceiptBound p rr n ck (knots pe i hs n hc) sound hk.base hm.le
  have pos := low n hn hc
  apply Assembly.witness_of_score n r.delta (r.kernel n) hk he
  have gap := mul_lt_mul_of_pos_left (Rat.cast_lt.mpr hlt : (debit : ℝ) < r.grant) hm
  change negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * (debit : ℝ) at neg
  change r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n) at pos
  unfold windowScore
  linarith only [pos, neg, gap]

theorem withGrant (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hi : 16 ≤ i.val)
    (hs : List ℚ) (debit : ℚ) (ok : budgetOK i hs debit = true)
    (paid : ∀ j < (packedRow i).codes.length, WindowPrice i hs j)
    (n : ℕ) (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n)) : Good n := by
  apply good pe i hs debit ok _ paid n hn hc
  by_cases tag : i.val < 31
  · exact Assembly.allTagGrant ⟨i.val,tag⟩ hi
  · exact Q2.s9LowGrant i (by omega)

#print axioms withGrant
end Repriced


