import WideTariff
import OddFinal
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset
noncomputable section

def partSteps (b : BlockJob) (sel : Option (List ℕ)) : List AbelStep :=
  match sel with
  | none => b.block.steps
  | some ks => ks.filterMap fun i => b.block.steps[i]?

def jobCheck (r : BandRow) (j : BlockJob) (sel : Option (List ℕ)) (rad gain : ℚ) : Bool :=
  decide (j.model = .square rad rad 1) &&
    (partSteps j sel).all (fun s => squareCellOK r s rad rad && tariffOK r s rad gain)

theorem jobFees (r : BandRow) (ha : r.Admissible) (degree : r.DegreeOK)
    (j : BlockJob) (sel : Option (List ℕ)) (rad gain : ℚ) (slope : GramSlope r rad gain)
    (ck : jobCheck r j sel rad gain = true) :
    ∀ s ∈ partSteps j sel, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨hm,fees⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨geo,price⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fees s hs)
  apply squareCell_price H25.squareAPI r j s rad rad (of_decide_eq_true hm) geo
    (fun n hn hc => (G21.band_geometry r n hn hc ha degree).1)
  · have d := (Rat.cast_le (K:=ℝ)).mpr ha.2.2.2.2.1
    push_cast at d
    exact ⟨Rat.cast_nonneg.mpr ha.2.2.2.1, d⟩
  · exact squareTariff r ha degree s rad gain slope price

#print axioms jobFees
end
end K1Next.Wide
