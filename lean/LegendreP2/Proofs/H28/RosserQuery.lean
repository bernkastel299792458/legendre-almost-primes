import LegendreP2.Proofs.H28.RosserSegments
import LegendreP2.Proofs.H28.RosserProfiles
import LegendreP2.Proofs.H28.Interfaces
import LegendreP2.Proofs.G01.N1
import LegendreP2.Proofs.G21.Band
import LegendreP2.Proofs.G28.TightRemaining

/-! S7 §4. Certify the 28 frozen odd-tree primary rates, then discharge
the real prime height whenever the original design has no residual pair. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 G11 RosserTable
noncomputable section

abbrev Profile339 := FrontCheck g W (100027/100000) (profile height)

def frontQueryOK (lev cut cap : ℚ) : Bool :=
  let s := lev/cut
  let j := ⌊g*s⌋₊
  decide (g ≤ j ∧ gridPoint g j ≤ s ∧ s < gridPoint g (j+1) ∧ profile height true j ≤ cap)

theorem frontQuery_soundFor (stationary : Profile339) (lev cut cap : ℚ) (h : frontQueryOK lev cut cap = true) :
    OddFrontSample lev cut cap := by
  let s := lev/cut
  let j := ⌊g*s⌋₊
  have ck : g ≤ j ∧ gridPoint g j ≤ s ∧ s < gridPoint g (j+1) ∧
      profile height true j ≤ cap := of_decide_eq_true h
  have edge (i : ℕ) : (gridPoint g i : ℝ) = ((gridPoint g i : ℚ):ℝ) := by
    unfold gridPoint; push_cast; rfl
  have a := front_sound g W (100027/100000) _ (by decide) (by decide) (by norm_num)
    stationary j (s:ℝ) ck.1 (by rw [edge]; exact_mod_cast ck.2.1)
    (by rw [edge]; exact_mod_cast ck.2.2.1)
  apply (show layerSum .upper (100027/100000) ((lev/cut:ℚ):ℝ) 64 ≤
    (profile height true j:ℝ) by simpa only [Rat.cast_div, Rat.cast_ofNat, s] using a).trans
  exact_mod_cast ck.2.2.2

private def jobQuery (i : ℕ) (j : BlockJob) : Bool :=
  match j.model, tightOddLayer180 i with
  | .oddTree lev cut _, some cap => decide (j.block.method = .fourierRosser) && frontQueryOK lev cut cap
  | .oddTree .., none => false
  | _, _ => true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem queries : ∀ i : Fin tightPlan.jobs.length, jobQuery i tightPlan.jobs[i] = true := by
  decide +kernel

theorem front339For (stationary : Profile339) (i : Fin tightPlan.jobs.length) (lev cut cap : ℚ)
    (hm : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (hh : tightOddLayer180 i = some cap) : OddFrontSample lev cut cap := by
  have both := queries i
  simp only [jobQuery, hm, hh, Bool.and_eq_true] at both
  exact frontQuery_soundFor stationary _ _ _ both.2

theorem frontThreeFor (stationary : Profile339) : OddFrontSample 3 1 tightOddLayerThree :=
  frontQuery_soundFor stationary _ _ _ (by decide +kernel)

private theorem valid339 : OnRow tightRow fun n => (tightRow.kernel n).Valid :=
  fun n hn hc => (G21.band_geometry _ n hn hc (by decide +kernel) tightDegree).1

theorem oddPrice339For (stationary : Profile339) (pe : LegendreInputs.PrimeEstimates)
    (i : Fin tightPlan.jobs.length) (lev cut cap J P : ℚ)
    (hm : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (hh : tightOddLayer180 i = some cap) (rates : tightOddRates i = some (J,P))
    (pairFee : OddPairRate tightRow tightPlan.jobs[i] lev cut P)
    (s : AbelStep) (hs : s ∈ tightPlan.jobs[i].block.steps) : PrimeHeightJob tightRow tightPlan.jobs[i] s := by
  apply oddCell_price rosser selberg _ _ _ _ _ hm _ valid339 _ _
  · have meth : tightPlan.jobs[i].block.method = .fourierRosser := by
      have both := queries i
      simp only [jobQuery, hm, hh, Bool.and_eq_true, decide_eq_true_eq] at both
      exact both.1
    obtain ⟨l,c,eqm,ok⟩ := tightTreeDomain _ (List.getElem_mem i.isLt) meth
    change tightPlan.jobs[i].model = .oddTree l c 463181 at eqm
    rw [hm] at eqm
    cases eqm
    exact ok s hs
  · rw [show tightRow.delta = 0 by decide]; norm_num
  · exact tightOddTariff_of_rates i lev cut J P hm rates s hs valid339
      (tightOddMain_of_frontSample pe rosser G01.expLowerSum_sound oddNorm i lev cut cap J P
        hm hh rates (front339For stationary i lev cut cap hm hh)) pairFee

private def noPairsCheck (i : ℕ) (j : BlockJob) : Bool :=
  match j.model, tightOddRates i, tightOddLayer180 i with
  | .oddTree _ _ first, some (_,P), some _ => decide (first = 463181 ∧ P = 0)
  | _, _, _ => false

set_option maxRecDepth 32768 in
private theorem zeroSelected : ∀ i : Fin tightPlan.jobs.length, 119 ≤ i.val → i.val ≤ 121 →
    noPairsCheck i tightPlan.jobs[i] = true := by decide +kernel

theorem zeroPairPrices339For (stationary : Profile339) (pe : LegendreInputs.PrimeEstimates)
    (i : Fin tightPlan.jobs.length) (hi : 119 ≤ i.val ∧ i.val ≤ 121)
    (s : AbelStep) (hs : s ∈ tightPlan.jobs[i].block.steps) :
    PrimeHeightJob tightRow tightPlan.jobs[i] s := by
  have ck := zeroSelected i hi.1 hi.2
  cases hm : tightPlan.jobs[i.val].model with
  | pointwise => simp [noPairsCheck, hm] at ck
  | square a b c => simp [noPairsCheck, hm] at ck
  | oddTree lev cut first =>
    cases hh : tightOddLayer180 i with
    | none => simp [noPairsCheck,hm,hh] at ck
    | some cap =>
      cases hr : tightOddRates i with
      | none => simp [noPairsCheck,hm,hh,hr] at ck
      | some jp =>
        obtain ⟨J,P⟩ := jp
        obtain ⟨rfl,rfl⟩ := (show first = 463181 ∧ P = 0 by simpa [noPairsCheck,hm,hr,hh] using ck)
        exact oddPrice339For stationary pe i _ _ _ _ _ hm hh hr
          (tightOddZeroPairRate i hi _ _ hm valid339) s hs

#print axioms frontQuery_soundFor
#print axioms front339For
#print axioms frontThreeFor
#print axioms oddPrice339For
#print axioms zeroPairPrices339For
end
end LegendreP2.Proofs.H28
