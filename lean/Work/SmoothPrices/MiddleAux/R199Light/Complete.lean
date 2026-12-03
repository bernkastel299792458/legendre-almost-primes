import SmoothPrices.MiddleAux.R199Light.Physical441
import SmoothPrices.MiddleAux.R199Light.Physical513
import SmoothPrices.MiddleAux.R199Light.Physical585
import SmoothPrices.MiddleAux.R199Light.Physical0
import SmoothPrices.MiddleAux.R199Light.Physical216
import SmoothPrices.MiddleAux.R199Light.Physical432
namespace ClosedCusp.Aux199LightFunding
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
open Aux199Light
theorem paid (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈steps) : PrimeHeightJob row job s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  have size : steps.length=651 := by decide +kernel
  have gate : PrimeHeightJob row job (steps[i]?.getD ⟨0,0,0,0,0⟩) := by
    by_cases h0 : i < 18
    · exact block0 pe i (by omega) h0
    by_cases h18 : i < 36
    · exact block18 pe i (by omega) h18
    by_cases h36 : i < 54
    · exact block36 pe i (by omega) h36
    by_cases h54 : i < 72
    · exact block54 pe i (by omega) h54
    by_cases h72 : i < 90
    · exact block72 pe i (by omega) h72
    by_cases h90 : i < 108
    · exact block90 pe i (by omega) h90
    by_cases h108 : i < 126
    · exact block108 pe i (by omega) h108
    by_cases h126 : i < 144
    · exact block126 pe i (by omega) h126
    by_cases h144 : i < 162
    · exact block144 pe i (by omega) h144
    by_cases h162 : i < 180
    · exact block162 pe i (by omega) h162
    by_cases h180 : i < 198
    · exact block180 pe i (by omega) h180
    by_cases h198 : i < 216
    · exact block198 pe i (by omega) h198
    by_cases h216 : i < 234
    · exact block216 pe i (by omega) h216
    by_cases h234 : i < 252
    · exact block234 pe i (by omega) h234
    by_cases h252 : i < 270
    · exact block252 pe i (by omega) h252
    by_cases h270 : i < 288
    · exact block270 pe i (by omega) h270
    by_cases h288 : i < 306
    · exact block288 pe i (by omega) h288
    by_cases h306 : i < 324
    · exact block306 pe i (by omega) h306
    by_cases h324 : i < 342
    · exact block324 pe i (by omega) h324
    by_cases h342 : i < 360
    · exact block342 pe i (by omega) h342
    by_cases h360 : i < 378
    · exact block360 pe i (by omega) h360
    by_cases h378 : i < 396
    · exact block378 pe i (by omega) h378
    by_cases h396 : i < 414
    · exact block396 pe i (by omega) h396
    by_cases h414 : i < 432
    · exact block414 pe i (by omega) h414
    by_cases h432 : i < 441
    · exact block432 pe i (by omega) h432
    by_cases h441 : i < 459
    · exact block441 i (by omega) h441
    by_cases h459 : i < 477
    · exact block459 i (by omega) h459
    by_cases h477 : i < 495
    · exact block477 i (by omega) h477
    by_cases h495 : i < 513
    · exact block495 i (by omega) h495
    by_cases h513 : i < 531
    · exact block513 i (by omega) h513
    by_cases h531 : i < 549
    · exact block531 i (by omega) h531
    by_cases h549 : i < 567
    · exact block549 i (by omega) h549
    by_cases h567 : i < 585
    · exact block567 i (by omega) h567
    by_cases h585 : i < 603
    · exact block585 i (by omega) h585
    by_cases h603 : i < 621
    · exact block603 i (by omega) h603
    by_cases h621 : i < 639
    · exact block621 i (by omega) h621
    exact block639 i (by omega) (by omega)
  simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using gate
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (on : row.Contains (logX n)) : Good n := by
  apply LocalFunds.onWindow pe (Curve199Strong.credit pe) (by decide +kernel) Curve199Strong.degree (by decide +kernel) ?_ (Aux199Light.debit (paid pe)) n hn on
  intro t ht; change t ∈ some (200:ℚ) at ht
  have e : 200=t := by simpa using ht
  rw [← e] <;> decide +kernel

#print axioms good
end ClosedCusp.Aux199LightFunding
