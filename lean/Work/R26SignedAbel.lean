import RowExtension

namespace SignedFirst
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open private stepsFit_flat prefixError prefix_diff boundSteps from LegendreP2.Proofs.G22.T2b

def credit (ss : List AbelStep) (lower : ℚ) : ℚ :=
  match ss with
  | [] => 0
  | s :: _ => s.height*(s.errLo+lower)

theorem signedSteps (r : BandRow) (n : ℕ) (hbase : 1 < (r.kernel n).D)
    (ss : List AbelStep) (a b last lower : ℚ)
    (fit : stepsFit a ss b = true)
    (knots : ∀ s ∈ ss, knotOK (r.cut n s.lo) s.errLo ∧
      Real.log ((s.hi:ℝ)/s.lo) ≤ s.logUpper)
    (hend : knotOK (r.cut n b) last)
    (front : (lower:ℝ) ≤ prefixError r n a) :
    (ss.map (stepCost r n)).sum ≤ ((abelCharge last 0 ss-credit ss lower:ℚ):ℝ) := by
  cases ss with
  | nil => simp [credit,abelCharge]
  | cons s tail =>
    simp only [stepsFit,Bool.and_eq_true,decide_eq_true_eq] at fit
    obtain ⟨⟨rfl,ha,hab,hh,_⟩,fit⟩ := fit
    obtain ⟨_,hlog⟩ := knots s (by simp)
    have ht := boundSteps r n hbase tail s.hi b s.height last fit
      (fun t h => knots t (List.mem_cons_of_mem _ h)) hend
    have hs : (0:ℝ) ≤ s.height := by exact_mod_cast hh
    have hcost := mul_le_mul_of_nonneg_left hlog hs
    have hstart := mul_le_mul_of_nonneg_left front hs
    simp only [List.map_cons,List.sum_cons,stepCost,credit,abelCharge,sub_zero,abs_of_nonneg hh,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_add,prefix_diff r n hbase ha (ha.trans hab)]
    linarith only [hcost,hstart,ht]

theorem negative (p : NegativeReceipt) (r : BandRow) (n : ℕ) (lower : ℚ)
    (hf : blocksFit r.b p.blocks r.U = true)
    (hk : p.Knots r n) (hb : ∀ s ∈ p.blocks, s.Sound r n)
    (hbase : 1 < (r.kernel n).D) (hm : 0 ≤ r.unitMass n)
    (front : (lower:ℝ) ≤ LegendreInputs.Hleft (r.cut n r.b) -
      Real.log (Real.log (r.cut n r.b)) - LegendreInputs.mertensConstant)
    (cost : p.amount-credit (p.blocks.flatMap OuterBlock.steps) lower ≤ r.cost) :
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  have tab := signedSteps r n hbase _ r.b r.U p.lastError lower (stepsFit_flat hf) hk.1 hk.2 front
  have hd : (p.amount:ℝ)-(credit (p.blocks.flatMap OuterBlock.steps) lower:ℝ) ≤ (r.cost:ℝ) := by
    exact_mod_cast cost
  apply (G22.combineOuter p r n hbase hf hb).trans
  apply mul_le_mul_of_nonneg_left _ hm
  simp only [NegativeReceipt.amount,Rat.cast_add] at hd
  rw [Rat.cast_sub] at tab
  linarith only [tab,hd]

def budgetOK (i : Fin 38) (hs : List ℚ) (lower debit : ℚ) : Bool :=
  let r := (frozenRow i).band
  let p := Repriced.receipt i hs
  decide (hs.length=(packedRow i).codes.length ∧ debit<r.grant ∧
    p.amount-credit (p.blocks.flatMap OuterBlock.steps) lower ≤ debit) &&
    blocksFit r.b p.blocks r.U

theorem good (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hi : 16 ≤ i.val)
    (hs : List ℚ) (lower debit : ℚ) (ok : budgetOK i hs lower debit = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n))
    (front : (lower:ℝ) ≤ LegendreInputs.Hleft ((frozenRow i).band.cut n (frozenRow i).band.b) -
      Real.log (Real.log ((frozenRow i).band.cut n (frozenRow i).band.b)) - LegendreInputs.mertensConstant)
    (paid : ∀ j < (packedRow i).codes.length,
      singletonPaid (frozenRow i).band n (Repriced.step i ((packedRow i).codes[j]!,hs[j]!))) : Good n := by
  let r := (frozenRow i).band
  let p := Repriced.receipt i hs
  obtain ⟨⟨_,hlt,cost⟩,fit⟩ := (Bool.and_eq_true_iff.mp ok).imp_left of_decide_eq_true
  let rr := {r with cost := debit}
  have t := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  obtain ⟨hk,he,hm⟩ := G21.band_geometry _ n hn hc t.1 (H25.verifiedDegree _ _ t.2.1)
  have sound : ∀ b ∈ p.blocks, b.Sound rr n := by
    intro b hb
    change b ∈ [Repriced.block i hs] at hb
    obtain rfl := List.mem_singleton.mp hb
    have hf := fit
    change blocksFit r.b [Repriced.block i hs] r.U = true at hf
    simp only [blocksFit,Bool.and_eq_true] at hf
    apply G22.block_of_singletons rr n _ hk.base hm.le hf.1.2 (by rfl)
    intro s member
    obtain ⟨⟨c,h⟩,hp,rfl⟩ := List.mem_map.mp member
    obtain ⟨j,hj,hpair⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < (packedRow i).codes.length ∧ j < hs.length := by
      simpa [Repriced.pairs,List.length_zip,lt_min_iff] using hj
    have eq : ((packedRow i).codes[j]!,hs[j]!) = (c,h) := by
      simpa [Repriced.pairs,List.getElem_zip,getElem!_pos,hj'.1,hj'.2] using hpair
    have pay := paid j hj'.1
    rwa [eq] at pay
  have neg := negative p rr n lower fit (Repriced.knots pe i hs n hc) sound hk.base hm.le front cost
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
end SignedFirst
