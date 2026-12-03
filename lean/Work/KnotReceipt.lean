import RowExtension

namespace KnotReceipt
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

def step (i : Fin 38) (first : ℚ) (ch : ℕ × ℚ) : AbelStep :=
  let s := Repriced.step i ch
  {s with errLo := if s.lo = (frozenRow i).band.b then first else s.errLo}

def block (i : Fin 38) (hs : List ℚ) (first : ℚ) : OuterBlock :=
  let r := (frozenRow i).band
  ⟨r.b, r.U, .phaseSquare, (Repriced.pairs i hs).map (step i first), 0⟩

def receipt (i : Fin 38) (hs : List ℚ) (first : ℚ) : NegativeReceipt :=
  ⟨[block i hs first], (frozenReceipt i).lastError⟩

def budgetOK (i : Fin 38) (hs : List ℚ) (first debit : ℚ) : Bool :=
  let r := (frozenRow i).band
  decide (hs.length = (packedRow i).codes.length ∧ debit < r.grant) &&
    (receipt i hs first).check { r with cost := debit }

theorem knots (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hs : List ℚ)
    (first : ℚ) (n : ℕ) (hc : (frozenRow i).band.Contains (logX n))
    (hfirst : knotOK ((frozenRow i).band.cut n (frozenRow i).band.b) first) :
    (receipt i hs first).Knots (frozenRow i).band n := by
  have orig := frozen_knots lowTableChecks pe i (frozen_check i) n hc
  refine ⟨?_, orig.2⟩
  intro s hm
  change s ∈ [block i hs first].flatMap OuterBlock.steps at hm
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm
  obtain ⟨⟨c,h⟩, hin, rfl⟩ := List.mem_map.mp hm
  have hcode : c ∈ (packedRow i).codes := List.of_mem_zip hin |>.1
  have old : rowStep i c ∈ (frozenReceipt i).blocks.flatMap OuterBlock.steps := by
    apply List.mem_flatMap.mpr
    refine ⟨blockOfCode (frozenRow i).band (packedRow i).grid c, List.mem_map_of_mem hcode, ?_⟩
    exact List.mem_singleton_self _
  obtain ⟨ko,lg⟩ := orig.1 _ old
  refine ⟨?_,lg⟩
  change knotOK ((frozenRow i).band.cut n (rowStep i c).lo)
    (if (rowStep i c).lo = (frozenRow i).band.b then first else (rowStep i c).errLo)
  split_ifs with eq
  · rwa [eq]
  · exact ko

/-- Only the error paid at the left endpoint changes; all cell prices have the original meaning. -/
theorem good (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hi : 16 ≤ i.val)
    (hs : List ℚ) (first debit : ℚ) (ok : budgetOK i hs first debit = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n))
    (hfirst : knotOK ((frozenRow i).band.cut n (frozenRow i).band.b) first)
    (paid : ∀ j < (packedRow i).codes.length,
      singletonPaid (frozenRow i).band n (Repriced.step i ((packedRow i).codes[j]!,hs[j]!))) : Good n := by
  let r := (frozenRow i).band
  let p := receipt i hs first
  change decide (_ ∧ _) && p.check { r with cost := debit } = true at ok
  obtain ⟨⟨hlen,hlt⟩,ck⟩ := (Bool.and_eq_true_iff.mp ok).imp_left of_decide_eq_true
  let rr := { r with cost := debit }
  have t := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  obtain ⟨hk,he,hm⟩ := G21.band_geometry _ n hn hc t.1 (H25.verifiedDegree _ _ t.2.1)
  have sound : ∀ b ∈ p.blocks, b.Sound rr n := by
    intro b hb
    change b ∈ [block i hs first] at hb
    obtain rfl := List.mem_singleton.mp hb
    have fit := (Bool.and_eq_true_iff.mp ck).1
    change blocksFit r.b [block i hs first] r.U = true at fit
    simp only [blocksFit, Bool.and_eq_true] at fit
    apply G22.block_of_singletons rr n _ hk.base hm.le fit.1.2 (by rfl)
    intro s hmem
    obtain ⟨⟨c,h⟩,hp,rfl⟩ := List.mem_map.mp hmem
    obtain ⟨j,hj,hpair⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < (packedRow i).codes.length ∧ j < hs.length := by
      simpa [Repriced.pairs, List.length_zip, lt_min_iff] using hj
    have eh : ((packedRow i).codes[j]!,hs[j]!) = (c,h) := by
      simpa [Repriced.pairs, List.getElem_zip, getElem!_pos, hj'.1, hj'.2] using hpair
    have pay := paid j hj'.1
    rw [eh] at pay
    exact pay
  have neg := Assembly.negativeReceiptBound p rr n ck (knots pe i hs first n hc hfirst) sound hk.base hm.le
  have low : Assembly.LowGrant i := by
    by_cases tag : i.val < 31
    · exact Assembly.allTagGrant ⟨i.val,tag⟩ hi
    · exact Q2.s9LowGrant i (by omega)
  have pos := low n hn hc
  apply Assembly.witness_of_score n r.delta (r.kernel n) hk he
  have gap := mul_lt_mul_of_pos_left (Rat.cast_lt.mpr hlt : (debit : ℝ) < r.grant) hm
  change negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * (debit : ℝ) at neg
  change r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n) at pos
  unfold windowScore
  linarith only [pos, neg, gap]

#print axioms good
end KnotReceipt
