import MoreBlocks
namespace K1Assembly
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
def plan (i : Fin 6) : OuterPlan :=
  match i with
  | ⟨0, _⟩ => Q4.plan00
  | ⟨1, _⟩ => Q4.plan01
  | ⟨2, _⟩ => Q4.plan02
  | ⟨3, _⟩ => Q4.plan03
  | ⟨4, _⟩ => Q4.plan04
  | _ => Q4.plan05
def slots (i : Fin 6) : List ℕ :=
  match i with
  | ⟨0, _⟩ => K1Frozen.selected
  | ⟨1, _⟩ => K1More.Row01.selected
  | ⟨2, _⟩ => K1More.Row02.selected
  | ⟨3, _⟩ => K1More.Row03.selected
  | ⟨4, _⟩ => K1More.Row04.selected
  | _ => K1More.Row05.selected
theorem plan_checks (i : Fin 6) : (plan i).check (Q4.k1Row i.val) = true := by
  fin_cases i
  · exact Q4.plan00_check
  · exact Q4.plan01_check
  · exact Q4.plan02_check
  · exact Q4.plan03_check
  · exact Q4.plan04_check
  · exact Q4.plan05_check
theorem paid_blocks (i : Fin 6) (j : ℕ) (hj : j ∈ slots i) :
    ∃ b, (plan i).jobs[j]? = some b ∧
      (∀ e ∈ b.block.steps, PrimeHeightJob (Q4.k1Row i.val) b e) ∧
      OscillationJob (Q4.k1Row i.val) b := by
  fin_cases i
  · obtain ⟨b, hb, h⟩ := K1Frozen.frozenBlock j hj
    exact ⟨b, hb, h.price, h.oscillation⟩
  · obtain ⟨b, hb, h⟩ := K1More.Row01.frozenBlock j hj
    exact ⟨b, hb, h.price, h.oscillation⟩
  · obtain ⟨b, hb, h⟩ := K1More.Row02.frozenBlock j hj
    exact ⟨b, hb, h.price, h.oscillation⟩
  · obtain ⟨b, hb, h⟩ := K1More.Row03.frozenBlock j hj
    exact ⟨b, hb, h.price, h.oscillation⟩
  · obtain ⟨b, hb, h⟩ := K1More.Row04.frozenBlock j hj
    exact ⟨b, hb, h.price, h.oscillation⟩
  · obtain ⟨b, hb, h⟩ := K1More.Row05.frozenBlock j hj
    exact ⟨b, hb, h.price, h.oscillation⟩
theorem covered_count : (slots 0).length + (slots 1).length + (slots 2).length + (slots 3).length + (slots 4).length + (slots 5).length = 190 := by decide +kernel
theorem distinct (i : Fin 6) : (slots i).Nodup := by
  fin_cases i
  · exact K1Frozen.selected_count.2
  · exact K1More.Row01.selected_count.2
  · exact K1More.Row02.selected_count.2
  · exact K1More.Row03.selected_count.2
  · exact K1More.Row04.selected_count.2
  · exact K1More.Row05.selected_count.2
#print axioms paid_blocks
#print axioms plan_checks
#print axioms covered_count
end
end K1Assembly
