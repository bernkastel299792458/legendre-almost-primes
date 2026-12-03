import WideFront
namespace K1Next.Wide.Local
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
open Certified OddFees Physical Physical.All Front
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
structure Receipts where
  finite : Fin 2 → ℕ → Prop
  ray : ℕ → Prop
  finitePays : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob),
    (OddFinal.frozen i).jobs[j]?=some b → finite i j → OscillationJob (finiteRow i) b
  rayPays : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob),
    Ray.terminalPlan.jobs[j]?=some b → ray j → OscillationJob Ray.r b

structure Remaining (receipts : Receipts) : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → s∈b.block.steps → j<Flex.headCut i → ¬ FullSquares.finiteCovered i b s → ¬ fresh i b s → ¬ finiteDone i b → PrimeHeightJob (finiteRow i) b s
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<87 → ¬ FullSquares.cover950 b s → ¬ covered950 b s → ¬ done950 b → PrimeHeightJob Ray.r b s
  finiteNonzero : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ), j<Flex.headCut i → ∀ (b : BlockJob), (OddFinal.frozen i).jobs[j]?=some b → ¬ receipts.finite i j → residual i b
  rayNonzero : LegendreInputs.PrimeEstimates → ∀ j<87, ∀ b : BlockJob, Ray.terminalPlan.jobs[j]?=some b → ¬ receipts.ray j → rayFront b

private theorem multi_head_eq (i : Fin 6) : Q4.k1Row i.val = k1S8Rows[i.val]'i.isLt := by
  fin_cases i <;> rfl

theorem firstSix (receipts : Receipts) (rest : Remaining receipts) (pe : LegendreInputs.PrimeEstimates) (r : BandRow)
    (high : r∈k1S8Rows) : ∃ p : OuterPlan, NegativeRegistration r p := by
  obtain ⟨a,ha,heq⟩ := List.getElem_of_mem high
  let i : Fin 6 := ⟨a,ha⟩
  have er : Q4.k1Row i.val = r := (multi_head_eq i).trans heq
  rw [← er]
  refine ⟨multiPlan i, multi_checks i, ?_, ?_⟩
  · intro b hb e he
    obtain ⟨j, hbj⟩ := List.mem_iff_getElem?.mp hb
    by_cases done : j ∈ slots i
    · obtain ⟨z,hz,hp,_⟩ := multi_points done
      have eq : z = b := Option.some.inj (hz.symm.trans hbj)
      subst b
      exact hp e he
    · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp he
      by_cases more : extra i j k
      · exact multi_extra more hbj hk
      · by_cases sq : multiSquareSlot i j
        · exact multi_square pe sq hbj e he
        · exact rest.price pe i j k b e hbj hk done more sq
  · intro b hb hm
    obtain ⟨j,hbj⟩ := List.mem_iff_getElem?.mp hb
    by_cases done : j ∈ slots i
    · obtain ⟨z,hz,_,ho⟩ := multi_points done
      exact (Option.some.inj (hz.symm.trans hbj) : z = b) ▸ ho
    · by_cases osc : multiOscSlot i j
      · exact multi_osc pe osc hbj
      · exact rest.osc pe i j b hbj done hm osc

theorem finitePricePaid (receipts : Receipts) (h : Remaining receipts) (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) :
    ∀ j<Flex.headCut i, ∀ b : BlockJob, (OddFinal.frozen i).jobs[j]?=some b →
    ∀ s∈b.block.steps, PrimeHeightJob (finiteRow i) b s := by
  intro j small b idx s hs
  by_cases prev : FullSquares.finiteCovered i b s
  · exact FullSquares.finitePaid i prev
  · by_cases now : Certified.fresh i b s
    · exact Certified.finitePay pe i now
    · by_cases odd : finiteDone i b
      · exact finitePayment pe i b odd s hs
      · exact h.finitePrice pe i j b s idx hs small prev now odd

theorem finiteOscPaid (receipts : Receipts) (h : Remaining receipts) (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) :
    ∀ j<Flex.headCut i, ∀ b : BlockJob, (OddFinal.frozen i).jobs[j]?=some b →
    b.model≠.pointwise → OscillationJob (finiteRow i) b := by
  intro j small b idx model
  by_cases ready : receipts.finite i j
  · exact receipts.finitePays pe i j b idx ready
  have bound : Flex.headCut i ≤ OddFinal.finiteCut i := by fin_cases i <;> decide +kernel
  have here := CompleteDC.listedIndex i j b idx (small.trans_le bound)
  exact CompleteDC.osc pe i here (Physical.All.toFinite pe i b (h.finiteNonzero pe i j small b idx ready))

theorem Remaining.good {receipts : Receipts} (h : Remaining receipts) (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hn : 1≤n) (hl : 339≤logX n) : Good n := by
  obtain ⟨r,hr,hc⟩ := chainCovers k1Coverage (logX n) (by exact_mod_cast hl) (by simp)
  obtain ⟨adm,deg⟩ := rowsGeometry k1RowsChecked r hr
  have pos := k1Positive pe (Q3.k1Pos pe) r hr
  rcases List.mem_append.mp hr with head | tail
  · exact rowBand pe r adm deg pos (firstSix receipts h pe r head) n hn hc
  · simp only [k1S5Rows,List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl | rfl | rfl
    · exact Broad565.good pe (finitePricePaid receipts h pe 0) (finiteOscPaid receipts h pe 0) n hn hc
    · exact Broad625.good pe (finitePricePaid receipts h pe 1) (finiteOscPaid receipts h pe 1) n hn hc
    · apply Broad950.good pe _ _ n hn hc
      · intro j lt b hj s hs
        by_cases prev : FullSquares.cover950 b s
        · exact FullSquares.paid950 prev
        · by_cases now : Certified.covered950 b s
          · exact Certified.pay950 pe now
          · by_cases odd : done950 b
            · exact Front.pay950 pe b odd s hs
            · exact h.rayPrice pe j b s hj hs lt prev now odd
      · intro j lt b hj model
        by_cases ready : receipts.ray j
        · exact receipts.rayPays pe j b hj ready
        · exact CompleteDC.osc950 pe (CompleteDC.listedOf950 j b hj (by omega))
            (Front.toRay pe b (h.rayNonzero pe j lt b hj ready))

#print axioms Remaining.good
end
end K1Next.Wide.Local
