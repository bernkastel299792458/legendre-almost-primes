import Remaining
import MultiLedger
namespace K1Assembly
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open K1Repriced
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

def multiPlan (i : Fin 6) : OuterPlan := if i=0 then K1Multi.plan else plan i
def multiSquareSlot (i : Fin 6) (j : ℕ) : Prop := i=0 ∧ j∈squareJobs
def multiOscSlot (i : Fin 6) (j : ℕ) : Prop := i=0 ∧ j∈K1Multi.paidOsc

theorem multi_checks (i : Fin 6) : (multiPlan i).check (Q4.k1Row i.val) = true := by
  by_cases hi : i=0
  · subst i; exact K1Multi.ledger
  · simpa only [multiPlan,ite_eq_right hi] using plan_checks i

theorem multi_points {i : Fin 6} {j : ℕ} (h : j ∈ slots i) :
    ∃ b, (multiPlan i).jobs[j]? = some b ∧
      (∀ e ∈ b.block.steps, PrimeHeightJob (Q4.k1Row i.val) b e) ∧ OscillationJob (Q4.k1Row i.val) b := by
  by_cases hi : i=0
  · subst i
    obtain ⟨b,hb,c⟩ := K1Multi.old_points j h
    exact ⟨b,hb,c.price,c.oscillation⟩
  · simpa only [multiPlan,ite_eq_right hi] using paid_blocks i j h

theorem multi_extra {i : Fin 6} {j k : ℕ} {b : BlockJob} {e : AbelStep}
    (h : extra i j k) (hb : (multiPlan i).jobs[j]? = some b) (he : b.block.steps[k]? = some e) :
    PrimeHeightJob (Q4.k1Row i.val) b e := by
  have hi : i ≠ 0 := by rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  exact extra_price (by simpa only [multiPlan,ite_eq_right hi] using hb) he h

theorem multi_square (pe : LegendreInputs.PrimeEstimates) {i : Fin 6} {j : ℕ} {b : BlockJob}
    (h : multiSquareSlot i j) (hb : (multiPlan i).jobs[j]? = some b) :
    ∀ e∈b.block.steps, PrimeHeightJob (Q4.k1Row i.val) b e := by
  obtain ⟨rfl,hj⟩ := h
  obtain ⟨b',hb',hp⟩ := K1Multi.prices pe j hj
  exact (Option.some.inj (hb'.symm.trans hb) : b' = b) ▸ hp

theorem multi_osc (pe : LegendreInputs.PrimeEstimates) {i : Fin 6} {j : ℕ} {b : BlockJob}
    (h : multiOscSlot i j) (hb : (multiPlan i).jobs[j]? = some b) : OscillationJob (Q4.k1Row i.val) b := by
  obtain ⟨rfl,hj⟩ := h
  obtain ⟨b',hb',hc⟩ := K1Multi.funded pe j hj
  exact (Option.some.inj (hb'.symm.trans hb) : b' = b) ▸ hc.oscillation

structure MultiRemaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
      OscillationJob (Q4.k1Row i.val) b
  tail : LegendreInputs.PrimeEstimates → ∀ r ∈ k1S5Rows, ∃ p : OuterPlan, NegativeRegistration r p

private theorem multi_head_eq (i : Fin 6) : Q4.k1Row i.val = k1S8Rows[i.val]'i.isLt := by
  fin_cases i <;> rfl

theorem multi_to_pending (rest : MultiRemaining) : LegendreP2.Final.Pending := by
  constructor
  intro pe r hr
  rcases List.mem_append.mp hr with high | tail
  · obtain ⟨a,ha,heq⟩ := List.getElem_of_mem high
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
  · exact rest.tail pe r tail

#print axioms multi_to_pending
end
end K1Assembly
