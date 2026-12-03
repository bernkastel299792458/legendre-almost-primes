import LegendreP2.Proofs.G28.Priority950
import LegendreP2.Proofs.G28.Ray
import LegendreP2.Proofs.G26.TailPower

/-! S5 ASSEMBLY §3–4. Bind the four zero-gap designs to the actual
52 frozen cells. Each cell inherits a uniform comparison at L=950. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28

def rayJob (i : Fin 4) : BlockJob := plan950.jobs[114+i.val]'(by
  have : plan950.jobs.length = 118 := by decide
  omega)

set_option maxRecDepth 10000 in
private theorem rayContracts : ∀ i : Fin 4,
    (rayJob i).model = .pointwise ∧ (rayJob i).block.method = .absoluteSquare ∧
    (rayJob i).block.hi = (rayAbsoluteGeometry i).1 ∧
    (rayJob i).block.steps.length = (if i.val = 3 then 7 else 15) ∧
    (rayJob i).block.steps.all (fun s => decide (s.hi ≤ (rayAbsoluteGeometry i).1)) = true := by
  decide +kernel

theorem rayCellFee (i : Fin 4) (s : AbelStep) (hs : s ∈ (rayJob i).block.steps)
    (g d K L : ℝ) (hg : 0 < g) (hd : 0 ≤ d) (hL : 950 ≤ L) :
    absoluteFee rayRow.tau (rayAbsoluteLevel i) (rayJob i).block.hi s.hi g d K 950 L ≤
    absoluteFee rayRow.tau (rayAbsoluteLevel i) (rayJob i).block.hi s.hi g d K 950 950 := by
  obtain ⟨_, _, hi, _, bounds⟩ := rayContracts i
  have h : s.hi ≤ (rayAbsoluteGeometry i).1 :=
    of_decide_eq_true (List.all_eq_true.mp bounds s hs)
  rw [hi]
  exact rayAbsoluteFee_le i _ _ _ _ _ (by exact_mod_cast h) hg hd hL

#print axioms rayCellFee
end LegendreP2.Proofs.H28
