import LegendreP2.Assembly.Analytic
import LegendreP2.Assembly.LowRemaining
import LegendreP2.Proofs.H23.Columns40
import LegendreP2.Proofs.G24.TagBadCap
import LegendreP2.Proofs.G24.SquareSplit
import LegendreP2.Proofs.G24.WheelCap
import LegendreP2.Proofs.G24.WheelMask
import LegendreP2.Proofs.G24.WheelLP
import LegendreP2.Proofs.G22.L8

/-! S9 §§1–7. Reassemble the positive columns, square debit and negative
receipt on the very same row of the suffix selected by the finite seam. -/
namespace LegendreP2.Assembly
open LegendreP2.Skeleton LegendreP2.Proofs

set_option maxRecDepth 8000 in
private theorem tagMethod : ∀ i : G23.TagIndex, (G23.tagRow i).method ≠ .hybrid := by
  decide +kernel

/-- H23 pays the two actual columns of this row. G24 pays its square debit. -/
theorem allTagGrant (i : G23.TagIndex) (hi : 16 ≤ i.val) (n : ℕ) (hn : 1 ≤ n)
    (hc : (G23.tagRow i).band.Contains (logX n)) :
    let r := (G23.tagRow i).band
    r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) -
      badTotal n r.delta (r.kernel n) := by
  dsimp only
  cases hf : (G23.tagRow i).method with
  | hybrid => exact (tagMethod i hf).elim
  | allTags sm x y b =>
    obtain ⟨root, marked⟩ := H23.columns_from_40 i hi
    have hx := root n hn hc
    have hy := marked n hn hc
    simp only [G23.rootQuote, hf] at hx
    simp only [G23.markedQuote, hf] at hy
    have hs := G23.tagRow_mem i
    have hb := G24.allTagBadCap G24.squareSplit_sound _ hs sm x y b hf n hn hc
    have hfit := (lowTableChecks _ hs).2.2
    simp only [LowRow.pricesFit, hf, decide_eq_true_eq] at hfit
    rw [positiveParts, hfit]
    push_cast
    linarith only [hx, hy, hb]

/-- The positive bound on each actual integer window of a frozen row. -/
abbrev LowGrant (i : Fin 38) : Prop :=
  let r := (G25.frozenRow i).band
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) →
    r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n)

/-- The common output of G25.remainingRow and H25's per-row receipt theorems. -/
abbrev LowReceipt (i : Fin 38) : Prop :=
  let s := G25.frozenRow i
  let p := G25.frozenReceipt i
  p.check s.band = true ∧ ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
    p.Knots s.band n ∧ ∀ b ∈ p.blocks,
      (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
      stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e

structure LowReceipts (first : Fin 38) : Prop where
  hybrid : ∀ i : Fin 38, first.val ≤ i.val → 31 ≤ i.val → LowGrant i
  negative : ∀ i : Fin 38, first.val ≤ i.val → LowReceipt i

set_option maxRecDepth 8000 in
private theorem hybridMethod : ∀ i : Fin 38, 31 ≤ i.val → (G25.frozenRow i).method = .hybrid := by
  decide +kernel

/-- For example, H25's direct net column bounds give the original L7 here. -/
theorem hybridGrantsOfL7 (h : type_of% Skeleton.hybridLowGrant)
    (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hh : 31 ≤ i.val) : LowGrant i :=
  fun n hn hc => h pe Assembly.rosserAPI G16.lattice_smooth (G25.frozenRow i)
    (List.getElem_mem ..) (hybridMethod i hh) n hn hc

private theorem hybridGrant (first : Fin 38) (rest : LowRemaining first)
    (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hi : first.val ≤ i.val)
    (hh : 31 ≤ i.val) (n : ℕ) (hn : 1 ≤ n)
    (hc : (G25.frozenRow i).band.Contains (logX n)) :
    let r := (G25.frozenRow i).band
    r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) -
      badTotal n r.delta (r.kernel n) := by
  let j : Fin 7 := ⟨i.val - 31, by have := i.isLt; omega⟩
  let k : Fin (7 - (first.val - 31)) :=
    ⟨j.val - (first.val - 31), by dsimp [j]; have := i.isLt; omega⟩
  have hj : hybridIndex first k = j := Fin.ext (by dsimp [hybridIndex, k, j]; omega)
  have he : (⟨31 + j.val, by have := j.isLt; omega⟩ : Fin 38) = i :=
    Fin.ext (by dsimp [j]; omega)
  have row : G25.hybridRow j = G25.frozenRow i := congrArg G25.frozenRow he
  have hroot := rest.root k pe Assembly.rosserAPI
  have hmarked := rest.marked k pe Assembly.rosserAPI
  rw [hj] at hroot hmarked
  rw [← row] at hc ⊢
  exact G25.hybridRowGrant positiveParts G16.residue_mass G16.lattice_smooth
    j hroot hmarked (G25.hybridBad_all lowTableChecks G24.squareSplit_sound
      G24.wheelCap_sound G21.band_geometry Assembly.degreeOK_of_test j) n hn hc

/-- Apply G25's four original families on the retained rows. -/
theorem lowReceiptsOfJobs (first : Fin 38) (pe : LegendreInputs.PrimeEstimates)
    (rest : LowRemaining first) : LowReceipts first where
  hybrid := hybridGrant first rest pe
  negative i hi := G25.remainingRow lowTableChecks pe Assembly.selbergAPI
    G21.band_geometry Assembly.degreeOK_of_test i
    (rest.wheels i hi G24.wheelMask_bound G24.wheelLP_bound G24.wheelCap_sound)
    (rest.squares i hi pe Assembly.selbergAPI)

theorem lowBounds (first : Fin 38) (hfirst : 16 ≤ first.val) (paid : LowReceipts first)
    (i : Fin 38) (hi : first.val ≤ i.val)
    (n : ℕ) (hn : 1 ≤ n) (hc : (G25.frozenRow i).band.Contains (logX n)) :
    (G25.frozenRow i).band.Bounds n := by
  constructor
  · by_cases ht : i.val < 31
    · exact allTagGrant ⟨i.val, ht⟩ (hfirst.trans hi) n hn hc
    · exact paid.hybrid i hi (by omega) n hn hc
  · have checks := lowTableChecks (G25.frozenRow i) (List.getElem_mem ..)
    obtain ⟨hk, _, hm⟩ := G21.band_geometry _ n hn hc checks.1
      (Assembly.degreeOK_of_test _ _ checks.2.1)
    obtain ⟨hcheck, hrow⟩ := paid.negative i hi
    obtain ⟨hknots, hblocks⟩ := hrow n hn hc
    apply negativeReceiptBound (G25.frozenReceipt i) _ n hcheck hknots _ hk.base hm.le
    intro b hb
    obtain ⟨_, hzero, hfit, hpaid⟩ := hblocks b hb
    exact G22.block_of_singletons _ n b hk.base hm.le hfit (by rw [hzero]) hpaid

private def rowIndicesFrom (first : Fin 38) : List (Fin 38) :=
  (List.finRange 38).filter (fun i => decide (first.val ≤ i.val))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem lowChainFrom : ∀ first : Fin 38,
    chainCheck ((rowIndicesFrom first).map (fun i => (G25.frozenRow i).band))
      (G25.frozenRow first).band.lo (some 130) = true := by decide +kernel

/-- The seam can be raised to the left endpoint of any later S9 row. -/
theorem s9FromReceipts (first : Fin 38) (hfirst : 16 ≤ first.val)
    (paid : LowReceipts first) (n : ℕ) (hn : 1 ≤ n)
    (hl : ((G25.frozenRow first).band.lo : ℝ) ≤ logX n) (hu : logX n ≤ 130) : Good n := by
  obtain ⟨r, hr, hc⟩ := chainCovers (lowChainFrom first) (logX n) hl (by
    intro t ht
    simp at ht
    subst t
    exact_mod_cast hu)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hrow := of_decide_eq_true (List.mem_filter.mp hi).2
  have checks := lowTableChecks (G25.frozenRow i) (List.getElem_mem ..)
  exact Assembly.bandWitness _ n hn hc checks.1 (Assembly.degreeOK_of_test _ _ checks.2.1)
    (Assembly.lowBounds first hfirst paid i hrow n hn hc)

theorem s9From (first : Fin 38) (hfirst : 16 ≤ first.val)
    (pe : LegendreInputs.PrimeEstimates) (rest : LowRemaining first) (n : ℕ) (hn : 1 ≤ n)
    (hl : ((G25.frozenRow first).band.lo : ℝ) ≤ logX n) (hu : logX n ≤ 130) : Good n :=
  s9FromReceipts first hfirst (lowReceiptsOfJobs first pe rest) n hn hl hu

theorem s9 (pe : LegendreInputs.PrimeEstimates) (rest : LowRemaining 16) (n : ℕ) (hn : 1 ≤ n)
    (hl : 40 ≤ logX n) (hu : logX n ≤ 130) : Good n :=
  s9From 16 (by decide) pe rest n hn (by
    change ((40 : ℚ) : ℝ) ≤ logX n
    exact_mod_cast hl) hu

end LegendreP2.Assembly
