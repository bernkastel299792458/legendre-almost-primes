import LegendreP2.Proofs.G27.MarkedLayerPrices
import LegendreP2.Proofs.G27.MarkedBlocks

/-! S7 EXTENSION_PROOF §4. Pass the certified lower-tree witness to the
36 absolute cells or to one entire marked Fourier block. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

theorem markedAbs_of_layers (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (e : MarkedInterval) (he : e ∈ markedEntries) (habs : e.2.group.val < 3)
    (layers : TightMarkedLayerPrice e) : MarkedAbsFine e := by
  intro n hn hc
  obtain ⟨t, hcap, hm⟩ := markedWitnessEntry pe rs n hc e he
  have hy : Real.exp ((markedExponent e:ℝ)*logX n) = markedLevel n (317/678) e.2.hi := by
    simp [markedExponent,markedBlockTotal,habs,markedLevel,show tightRow.tau=13/25 by rfl]
  exact ⟨t,hy ▸ hcap,hy ▸ hm e he rfl layers⟩

private theorem markedBlockGeometry (i : Fin 15) :
    let d := markedBlockTotal i - (13/25)*markedBlockHi i
    2 ≤ d/((13/25)*(37/200)) ∧ 100 ≤ d*339 := by
  exact (of_decide_eq_true (by decide +kernel : decide (∀ k : Fin 15,
    let d := markedBlockTotal k - (13/25)*markedBlockHi k
    2 ≤ d/((13/25)*(37/200)) ∧ 100 ≤ d*339) = true)) i

theorem markedFourierDensity_of_layers (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (i : Fin 15) (hi : 3 ≤ i.val)
    (layers : ∀ e ∈ markedEntries, e.2.group = i → TightMarkedLayerPrice e) :
    MarkedFourierDensity i := by
  intro n hn hc
  let d := markedBlockTotal i - (13/25)*markedBlockHi i
  obtain ⟨h2,h100⟩ := markedBlockGeometry i
  obtain ⟨t, hcap, hm⟩ := markedWitnessAt pe rs n hc d h2 h100
  have hy : Real.exp ((d:ℝ)*logX n) = markedCommonLevel i n := by
    simp [d,markedLevel,markedCommonLevel,show tightRow.tau=13/25 by rfl]
  refine ⟨t,hy ▸ hcap,?_⟩
  intro e he hgroup
  have hd : markedExponent e = d := by simp [markedExponent,hgroup,not_lt.mpr hi,d]
  exact hy ▸ hm e he hd (layers e he hgroup)

end LegendreP2.Proofs.G27
