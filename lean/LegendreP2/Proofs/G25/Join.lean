import LegendreP2.Proofs.G25.Negative
import LegendreP2.Proofs.G25.Positive
import LegendreP2.Proofs.G25.Positive46
import LegendreP2.Proofs.G25.AllBad
import LegendreP2.Proofs.G25.PriorityProfile

/-! S9 §7. Run both priority rows down to the original real Bounds
statement, with the still-open per-row prices made explicit. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

theorem rowNegativeBound (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (block : type_of% block_of_singletons) (abel : type_of% NegativeReceipt.bound)
    (i : Fin 38) (ck : RowCheck i) (w : RowWheelJob i) (ph : RowSquareJob i)
    (n : ℕ) (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n)) :
    let r := (frozenRow i).band
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  let r := (frozenRow i).band
  have tab := table (frozenRow i) (List.getElem_mem ..)
  obtain ⟨hk,_,hm⟩ := geom r n hn hc tab.1 (degree _ _ tab.2.1)
  obtain ⟨hck,run⟩ := rowReceipt table pe sq geom degree i ck w ph
  obtain ⟨knots, hsteps⟩ := run n hn hc
  apply abel (frozenReceipt i) r n hck knots _ hk.base hm.le
  intro b hb
  obtain ⟨_,hz,hfit,hp⟩ := hsteps b hb
  exact block r n b hk.base hm.le hfit (by rw [hz]) hp

theorem bounds46_50 (parts : type_of% positiveParts) (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (rs : RosserAPI) (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (block : type_of% block_of_singletons) (abel : type_of% NegativeReceipt.bound)
    (dom : type_of% finiteTagDomain) (ratio : type_of% continuousTagRatio)
    (split : type_of% squareSplit_sound)
    (columns : type_of% allTagColumns) (bad : type_of% allTagBadCap)
    (w : RowWheelJob 18) (ph : RowSquareJob 18) (n : ℕ) (hn : 1 ≤ n)
    (hc : (frozenRow 18).band.Contains (logX n)) : (frozenRow 18).band.Bounds n := by
  refine ⟨?_, rowNegativeBound table pe sq geom degree block abel 18 frozen_check19 w ph n hn hc⟩
  have hlow := hc.1
  have hhigh := hc.2 50 (by decide +kernel)
  change allTags46.band.lo ≤ logX n at hlow
  rw [prices46.1] at hlow
  exact positive46 parts columns bad pe rs dom ratio sq.smooth split n hn
    (by exact_mod_cast hlow) (by exact_mod_cast hhigh)

theorem bounds105_108 (parts : type_of% positiveParts) (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (block : type_of% block_of_singletons) (abel : type_of% NegativeReceipt.bound)
    (split : type_of% squareSplit_sound) (wheel : type_of% wheelCap_sound)
    (root : ColumnJob 0 .root) (marked : ColumnJob 0 .marked)
    (w : RemainingWheelJobs 31) (ph : RowSquareJob 31) (n : ℕ) (hn : 1 ≤ n)
    (hc : (frozenRow 31).band.Contains (logX n)) : (frozenRow 31).band.Bounds n :=
  ⟨hybridRowGrant parts sq.residue sq.smooth 0 root marked
    (hybridBad_all table split wheel geom degree 0) n hn hc,
    rowNegativeBound table pe sq geom degree block abel 31 frozen_check32
      (rowWheelJob_of_remaining 31 w) ph n hn hc⟩

end LegendreP2.Proofs.G25
