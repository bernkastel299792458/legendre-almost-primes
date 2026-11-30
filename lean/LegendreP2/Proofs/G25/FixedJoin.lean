import LegendreP2.Proofs.G25.FixedSquare
import LegendreP2.Proofs.G25.PriorityProfile
import LegendreP2.Proofs.G25.Positive46

/-! S9 §5–7. Join the alternative fixed square, periodic wheels and
short-window estimates on [46,50] to the original Abel ledger and Bounds.
Only the outstanding cells of each method remain as row arguments. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton
noncomputable section

def RemainingSquare46 : Prop :=
  ∀ j c, (packedRow 18).codes[j]? = some c → ¬ (21 ≤ j ∧ j ≤ 36) →
    recipeNumber c ≠ 0 → ¬ ShortCell fixed46Row (rowStep 18 c) →
    ∀ a cut, (packedRow 18).squareRadii c = some (a,cut) →
      PhaseCellJob fixed46Row (rowStep 18 c) a cut

private theorem paid46_of_remaining (table : type_of% lowTableChecks)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test) (sq : SelbergAPI)
    (wheels : RemainingWheelJobs 18) (squares : RemainingSquare46)
    (n : ℕ) (hn : 1 ≤ n) (hc : fixed46Row.Contains (logX n)) (hk : (fixed46Row.kernel n).Valid)
    (c : ℕ) (hm : c ∈ (packedRow 18).codes) : singletonPaid fixed46Row n (rowStep 18 c) := by
  classical
  obtain ⟨j,hj,hc'⟩ := List.mem_iff_getElem.mp hm
  have idx : (packedRow 18).codes[j]? = some c := by simp [List.getElem?_eq_getElem hj,hc']
  by_cases hfix : 21 ≤ j ∧ j ≤ 36
  · exact fixed46Square_paid table geom degree sq hfix idx n hn hc
  by_cases hs : ShortCell fixed46Row (rowStep 18 c)
  · obtain ⟨hi,hhi,ht⟩ := hs
    exact shortCheck_paid _ hi _ hhi ht n hn hc
  have domain (q : ℕ) (hq : InCell fixed46Row n (rowStep 18 c) q) :
      (fixed46Row.kernel n).z ≤ q ∧ (q:ℝ) < (fixed46Row.kernel n).y :=
    cell_outer_domain _ _ n q c frozen_check19 hm hk hq.1 hq.2
  by_cases hw : recipeNumber c = 0
  · exact wheelCount_paid (rowWheelJob_of_remaining 18 wheels c hm hw hs) n hn hc hk domain
  · obtain ⟨a,cut,hfit,hrange⟩ := radius_of_check (frozen_radius_check 18) c hm hw
    exact phaseCell_paid sq (squares j c idx hfix hw hs a cut hfit) n hn hc hk domain
      (fun q h => cell_square_domain _ _ n q c a cut hk h.1 h.2 hrange)

/-- Row 19 registration on the frozen block list. The receipt is fixed
before choosing n, exactly as required by L9. -/
theorem rowReceipt46_of_remaining (table : type_of% lowTableChecks)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (wheels : RemainingWheelJobs 18) (squares : RemainingSquare46) :
    let s := frozenRow 18
    let p := frozenReceipt 18
    p.check s.band = true ∧ ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
      p.Knots s.band n ∧ ∀ b ∈ p.blocks,
        (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
        stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e := by
  refine ⟨frozen_check19, ?_⟩
  intro n hn hc
  have tab := table (frozenRow 18) (List.getElem_mem ..)
  obtain ⟨hk,_,_⟩ := geom fixed46Row n hn hc tab.1 (degree _ _ tab.2.1)
  refine ⟨frozen_knots table pe 18 frozen_check19 n hc, ?_⟩
  intro b hb
  obtain ⟨hm,hzero,hfit⟩ := frozen_structure 18 frozen_check19 b hb
  refine ⟨hm,hzero,hfit,?_⟩
  obtain ⟨c,hmem,rfl⟩ := List.mem_map.mp hb
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact paid46_of_remaining table geom degree sq wheels squares n hn hc hk c hmem

/-- An alternative square may pay a cell at its frozen height. The endpoint
and variation charges in this row use precisely the same receipt. -/
theorem negativeBound_of_paid (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (block : type_of% block_of_singletons) (abel : type_of% NegativeReceipt.bound)
    (i : Fin 38) (check : RowCheck i) (n : ℕ) (hn : 1 ≤ n)
    (hc : (frozenRow i).band.Contains (logX n))
    (paid : ∀ c ∈ (packedRow i).codes, singletonPaid (frozenRow i).band n (rowStep i c)) :
    let r := (frozenRow i).band
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  let r := (frozenRow i).band
  have tab := table (frozenRow i) (List.getElem_mem ..)
  obtain ⟨hk,_,hm⟩ := geom r n hn hc tab.1 (degree _ _ tab.2.1)
  apply abel (frozenReceipt i) r n check (frozen_knots table pe i check n hc) _ hk.base hm.le
  intro b hb
  obtain ⟨_,hz,hfit⟩ := frozen_structure i check b hb
  apply block r n b hk.base hm.le hfit (by rw [hz])
  obtain ⟨c,hmem,rfl⟩ := List.mem_map.mp hb
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact paid c hmem

theorem bounds46_50_of_remaining (parts : type_of% positiveParts) (table : type_of% lowTableChecks)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI) (rs : RosserAPI)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (block : type_of% block_of_singletons) (abel : type_of% NegativeReceipt.bound)
    (dom : type_of% finiteTagDomain) (ratio : type_of% continuousTagRatio)
    (split : type_of% squareSplit_sound)
    (columns : type_of% allTagColumns) (bad : type_of% allTagBadCap)
    (wheels : RemainingWheelJobs 18) (squares : RemainingSquare46)
    (n : ℕ) (hn : 1 ≤ n) (hc : fixed46Row.Contains (logX n)) : fixed46Row.Bounds n := by
  have tab := table (frozenRow 18) (List.getElem_mem ..)
  obtain ⟨hk,_,_⟩ := geom fixed46Row n hn hc tab.1 (degree _ _ tab.2.1)
  refine ⟨?_, negativeBound_of_paid table pe geom degree block abel 18 frozen_check19 n hn hc
    (paid46_of_remaining table geom degree sq wheels squares n hn hc hk)⟩
  have hlow := hc.1
  have hhigh := hc.2 50 (by decide +kernel)
  change allTags46.band.lo ≤ logX n at hlow
  rw [prices46.1] at hlow
  exact positive46 parts columns bad pe rs dom ratio sq.smooth split n hn
    (by exact_mod_cast hlow) (by exact_mod_cast hhigh)

end
end LegendreP2.Proofs.G25
