import LegendreP2.Proofs.G25.KnotsSmallRays
import LegendreP2.Proofs.G25.Data
import LegendreP2.Skeleton.Low

/-! S9 audit9 §2. Match each packed budget with its certified small-cutoff
ray, or pay by a prime-estimate tier from 7 onward. The check depends only
on the left exponent and the recorded small fee, including the final knot. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

def codeKnotCheck (r : BandRow) (e : ℚ) (k : ℕ) : Bool :=
  let t := r.lo*r.tau*e
  decide (7 ≤ t) || smallRayCheck t ((k:ℚ)/ledgerScale)

def frozenSmallCheck (i : Fin 38) : Bool :=
  let p := packedRow i
  let r := (frozenRow i).band
  if 7 ≤ r.lo*r.tau*r.b then true else
    codeKnotCheck r r.U p.smallLast &&
    p.codes.all fun c => codeKnotCheck r (cellLo p.grid c) (smallFee c)

theorem frozen_smallFees_of_check (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (i : Fin 38)
    (fit : (frozenReceipt i).check (frozenRow i).band = true)
    (small : frozenSmallCheck i = true) : (packedRow i).smallFees (frozenRow i).band := by
  let r := (frozenRow i).band
  let p := packedRow i
  have hmem : frozenRow i ∈ lowRows := List.getElem_mem ..
  have ha : r.Admissible := (table _ hmem).1
  have hgeom := ha
  unfold BandRow.Admissible at hgeom
  obtain ⟨hlo, htau, _, _, _, _, hV, hva, hab, _⟩ := hgeom
  have hf : blocksFit r.b (p.receipt r).blocks r.U = true :=
    (Bool.and_eq_true_iff.mp fit).1
  change (if 7 ≤ r.lo*r.tau*r.b then true else _) = true at small
  by_cases high : 7 ≤ r.lo*r.tau*r.b
  · exact p.smallFees_of_high r high (mul_nonneg hlo.le htau.le) hf
  simp only [if_neg high,Bool.and_eq_true,List.all_eq_true] at small
  have pay (e : ℚ) (k : ℕ) (he : codeKnotCheck r e k = true)
      (hl : r.lo*r.tau*e < 7) : SmallCutFee (r.lo*r.tau*e) ((k:ℚ)/ledgerScale) := by
    apply smallRayCheck_sound pe
    simpa only [codeKnotCheck, decide_eq_false (not_le.mpr hl), Bool.false_or] using he
  exact ⟨fun c h => pay _ _ (small.2 c h), pay _ _ small.1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
theorem frozen_smallChecks : ∀ i : Fin 38, frozenSmallCheck i = true := by decide +kernel

theorem frozen_smallFees (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (i : Fin 38)
    (fit : (frozenReceipt i).check (frozenRow i).band = true) :
    (packedRow i).smallFees (frozenRow i).band :=
  frozen_smallFees_of_check table pe i fit (frozen_smallChecks i)

end LegendreP2.Proofs.G25
