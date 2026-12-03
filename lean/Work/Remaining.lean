import AllK1
import LegendreP2.Final.Main

namespace K1Assembly
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def extra (i : Fin 6) (j k : ℕ) : Prop :=
    (i = 3 ∧ j = 137 ∧ k = 0) ∨ (i = 5 ∧ j = 143 ∧ k = 1) ∨ (i = 5 ∧ j = 145 ∧ k = 1)

theorem extra_price {i : Fin 6} {j k : ℕ} {b : BlockJob} {e : AbelStep}
    (hb : (plan i).jobs[j]? = some b) (he : b.block.steps[k]? = some e)
    (hx : extra i j k) : PrimeHeightJob (Q4.k1Row i.val) b e := by
  rcases hx with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have x : Q4.job03_137 = b := Option.some.inj (by exact hb)
    subst b
    have y : K1More.Row03.cell137_0 = e := Option.some.inj (by exact he)
    exact y ▸ K1More.Row03.cell137_0Paid
  · have x : Q4.job05_143 = b := Option.some.inj (by exact hb)
    subst b
    have y : K1More.Row05.cell143_1 = e := Option.some.inj (by exact he)
    exact y ▸ K1More.Row05.cell143_1Paid
  · have x : Q4.job05_145 = b := Option.some.inj (by exact hb)
    subst b
    have y : K1More.Row05.cell145_1 = e := Option.some.inj (by exact he)
    exact y ▸ K1More.Row05.cell145_1Paid

structure Remaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (plan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (plan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → OscillationJob (Q4.k1Row i.val) b
  tail : LegendreInputs.PrimeEstimates → ∀ r ∈ k1S5Rows, ∃ p : OuterPlan, NegativeRegistration r p

private theorem head_eq (i : Fin 6) : Q4.k1Row i.val = k1S8Rows[i.val]'i.isLt := by
  fin_cases i <;> rfl

theorem remaining_to_pending (rest : Remaining) : LegendreP2.Final.Pending := by
  constructor
  intro pe r hr
  rcases List.mem_append.mp hr with high | tail
  · obtain ⟨a,ha,heq⟩ := List.getElem_of_mem high
    let i : Fin 6 := ⟨a,ha⟩
    have er : Q4.k1Row i.val = r := (head_eq i).trans heq
    rw [← er]
    refine ⟨plan i, plan_checks i, ?_, ?_⟩
    · intro b hb e he
      obtain ⟨j, hbj⟩ := List.mem_iff_getElem?.mp hb
      by_cases done : j ∈ slots i
      · obtain ⟨z,hz,hp,_⟩ := paid_blocks i j done
        have eq : z = b := Option.some.inj (hz.symm.trans hbj)
        subst b
        exact hp e he
      · obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp he
        by_cases more : extra i j k
        · exact extra_price hbj hk more
        · exact rest.price pe i j k b e hbj hk done more
    · intro b hb hm
      obtain ⟨j,hbj⟩ := List.mem_iff_getElem?.mp hb
      by_cases done : j ∈ slots i
      · obtain ⟨z,hz,_,ho⟩ := paid_blocks i j done
        exact (Option.some.inj (hz.symm.trans hbj) : z = b) ▸ ho
      · exact rest.osc pe i j b hbj done hm
  · exact rest.tail pe r tail
#print axioms remaining_to_pending
end K1Assembly
