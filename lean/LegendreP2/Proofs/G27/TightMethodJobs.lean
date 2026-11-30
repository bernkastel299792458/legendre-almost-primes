import LegendreP2.Proofs.G27.UpperMiddle
import LegendreP2.Proofs.G27.TightBlockFromLayers
import LegendreP2.Proofs.G27.MarkedFromLayers
import LegendreP2.Proofs.G27.TightRootFourier
import LegendreP2.Proofs.G27.MarkedFourier

/-! S7 EXTENSION_PROOF §4 and FOURIER_PROOF §4 on [339,340].
Pass row-specific layer bounds and shell prices through the actual sieve
trees to the three components of the same positive receipt. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

theorem tightSieve_of_methodJobs
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI) (f : FourierAPI)
    (base : TightBaseLayerPrice)
    (upper : ∀ i, TightUpperLayerPrice i)
    (lower : ∀ e ∈ markedEntries, TightMarkedLayerPrice e)
    (rootFees : ∀ i, TightRootShellBudget i)
    (markedFees : ∀ i : Fin 15, 3 ≤ i.val → MarkedShellBudget i) :
    TightSieveRemaining := by
  refine ⟨tightBase_of_layers pe rs base, ?_, ?_⟩
  · intro i
    exact tightRootBlock_paid rs sq.residue i (tightRootBlock_of_layers pe rs i (upper i))
      (tightRootFourier_of_shellBudget f i (rootFees i))
  · apply markedRemaining_of_sieve rs sq.residue
    exact ⟨fun e he hi => markedAbs_of_layers pe rs e he hi (lower e he),
      fun i hi => markedFourierDensity_of_layers pe rs i hi (fun e he _ => lower e he),
      fun i hi => markedFourier_of_shellBudget f i (markedFees i hi)⟩

#print axioms tightSieve_of_methodJobs

end LegendreP2.Proofs.G27
