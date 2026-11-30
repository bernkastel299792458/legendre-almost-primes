import LegendreP2.Proofs.G27.TightQueryParts

/-! S7 EXTENSION_PROOF §4, all Rosser density jobs on [339,340].
The layout freezes one root-base query, 34 debit queries, and the 193
marked lower heights on the actual fine grid. -/
noncomputable section
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem tightBase_layers (rs : RosserAPI) : TightBaseLayerPrice := by
  intro j
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    RosserPrice.price_sound rs .lower (3170000/577317) (96/100000)
      (by norm_num) (by decide +kernel) j

theorem tightUpper_layers (rs : RosserAPI) (i : Fin 34) : TightUpperLayerPrice i := by
  obtain ⟨h2,hcap⟩ := rootQueryChecked i
  exact RosserPrice.price_sound rs .upper (rootLayerRatio i) (rootLayerAllowance i) h2 hcap

theorem tightMarked_layers (rs : RosserAPI) (e : MarkedInterval) (he : e ∈ markedEntries) :
    TightMarkedLayerPrice e := by
  obtain ⟨h2,hcap⟩ := markedQueryChecked e he
  exact RosserPrice.price_sound rs .lower (markedLayerRatio e) (markedLayerAllowance e) h2 hcap

theorem tightBaseDensity (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    TightBaseDensity := tightBase_of_layers pe rs (tightBase_layers rs)

theorem tightRootBlockDensity (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (i : Fin 34) : TightRootBlockDensity i :=
  tightRootBlock_of_layers pe rs i (tightUpper_layers rs i)

theorem tightMarkedAbsFine (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (e : MarkedInterval) (he : e ∈ markedEntries) (hi : e.2.group.val < 3) :
    MarkedAbsFine e := markedAbs_of_layers pe rs e he hi (tightMarked_layers rs e he)

theorem tightMarkedFourierDensity (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (i : Fin 15) (hi : 3 ≤ i.val) : MarkedFourierDensity i :=
  markedFourierDensity_of_layers pe rs i hi (fun e he _ => tightMarked_layers rs e he)

end LegendreP2.Proofs.G27
