import LegendreP2.Proofs.G25.KnotsPriority
import LegendreP2.Proofs.G25.DataRadiusChecks
import LegendreP2.Proofs.G25.RoughWheel
import LegendreP2.Proofs.G25.ShortWheel
import LegendreP2.Skeleton.Wheel

/-! L9, S9 PROOF §5. Dispatch the fixed row to its small prime-prefix fees,
weighted wheel counts and phase-square bounds. Indices identify the same
frozen cell for the pointwise charge and the Abel budget. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton
noncomputable section

def ShortCell (r : BandRow) (e : AbelStep) : Prop :=
  ∃ hi, r.hi = some hi ∧ shortCheck r hi e = true

def InCell (r : BandRow) (n : ℕ) (e : AbelStep) (q : ℕ) : Prop :=
  q ∈ LegendreInputs.primesLT (r.cut n e.hi) ∧ r.cut n e.lo ≤ (q : ℝ)

def WheelCountJob (r : BandRow) (e : AbelStep) : Prop :=
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q : ℕ, InCell r n e q →
    let k := r.kernel n
    (k.W - k.w q) * quotientMass r n q (fun v => siftIndicator v k.z) ≤
      r.unitMass n * e.height / q

/-- Use exactly the stored square-radius and support exponents. A and B
price the whole square (including its phase error) and its residual pairs. -/
def PhaseCellJob (r : BandRow) (e : AbelStep) (rad cut : ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → ∀ q : ℕ, InCell r n e q →
    let k := r.kernel n
    let R := r.cut n rad
    let C := r.cut n cut
    ∃ K A B : ℝ, k.W - k.w q ≤ K ∧
        quotientMass r n q (squarePart R C K) ≤ A ∧
        quotientMass r n q (residualPairs k q R C K) ≤ B ∧
        A + B ≤ r.unitMass n * e.height / q

theorem wheelCount_paid {r : BandRow} {e : AbelStep} (job : WheelCountJob r e)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  intro q hq hcut
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hq)
  obtain ⟨hz,hy⟩ := domain q ⟨hq,hcut⟩
  exact (wheel_amplitude_bound r n q hp.pos hk hz hy).trans (job n hn hc q ⟨hq,hcut⟩)

theorem phaseCell_paid (sq : SelbergAPI) {r : BandRow} {e : AbelStep} {rad cut : ℚ}
    (job : PhaseCellJob r e rad cut) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y)
    (support : ∀ q, InCell r n e q → 1 < r.cut n rad ∧
      (0 < r.cut n cut ∧ r.cut n cut ≤ (r.kernel n).cut q)) : singletonPaid r n e := by
  intro q hq hcut
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hq)
  obtain ⟨hz,hy⟩ := domain q ⟨hq,hcut⟩
  obtain ⟨hr,hc'⟩ := support q ⟨hq,hcut⟩
  obtain ⟨K,A,B,hK,hA,hB,hbudget⟩ := job n hn hc q ⟨hq,hcut⟩
  exact (charge_le_square_and_pairs sq r n q hk ⟨hp,hz,hy⟩
    _ _ K hr hc' hK).trans ((add_le_add hA hB).trans hbudget)

def rowStep (i : Fin 38) (code : ℕ) : AbelStep :=
  stepOfCode (frozenRow i).band (packedRow i).grid code

def RowWheelJob (i : Fin 38) : Prop :=
  ∀ c ∈ (packedRow i).codes, recipeNumber c = 0 →
    ¬ ShortCell (frozenRow i).band (rowStep i c) →
    WheelCountJob (frozenRow i).band (rowStep i c)

def RowSquareJob (i : Fin 38) : Prop :=
  ∀ c ∈ (packedRow i).codes, recipeNumber c ≠ 0 →
    ¬ ShortCell (frozenRow i).band (rowStep i c) →
    ∀ rad cut, (packedRow i).squareRadii c = some (rad,cut) →
      PhaseCellJob (frozenRow i).band (rowStep i c) rad cut

theorem rowPaid (sq : SelbergAPI) (i : Fin 38)
    (ck : (frozenReceipt i).check (frozenRow i).band = true) (w : RowWheelJob i) (ph : RowSquareJob i)
    (n : ℕ) (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n))
    (hk : ((frozenRow i).band.kernel n).Valid) (c : ℕ) (hm : c ∈ (packedRow i).codes) :
    singletonPaid (frozenRow i).band n (rowStep i c) := by
  classical
  by_cases hs : ShortCell (frozenRow i).band (rowStep i c)
  · obtain ⟨hi,hhi,hfast⟩ := hs
    exact shortCheck_paid _ hi _ hhi hfast n hn hc
  let r := (frozenRow i).band
  have domain (q : ℕ) (hq : InCell r n (rowStep i c) q) :
      (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y :=
    cell_outer_domain _ _ n q c ck hm hk hq.1 hq.2
  by_cases hw : recipeNumber c = 0
  · exact wheelCount_paid (w c hm hw hs) n hn hc hk domain
  · obtain ⟨rad,cut,he,hfit⟩ := radius_of_check (frozen_radius_check i) c hm hw
    exact phaseCell_paid sq (ph c hm hw hs rad cut he) n hn hc hk domain
      (fun q h => cell_square_domain _ _ n q c rad cut hk h.1 h.2 hfit)

def RowCheck (i : Fin 38) : Prop := (frozenReceipt i).check (frozenRow i).band = true

theorem rowReceipt (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (i : Fin 38) (ck : RowCheck i)
    (w : RowWheelJob i) (ph : RowSquareJob i) :
    let s := frozenRow i
    let p := frozenReceipt i
    p.check s.band = true ∧ ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
      p.Knots s.band n ∧ ∀ b ∈ p.blocks,
        (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
        stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e := by
  refine ⟨ck, ?_⟩
  intro n hn hc
  have tab := table (frozenRow i) (List.getElem_mem ..)
  obtain ⟨hk,_,_⟩ := geom _ n hn hc tab.1 (degree _ _ tab.2.1)
  refine ⟨frozen_knots table pe i ck n hc, ?_⟩
  intro b hb
  obtain ⟨hm,hzero,hfit⟩ := frozen_structure i ck b hb
  refine ⟨hm,hzero,hfit,?_⟩
  obtain ⟨c,hmem,rfl⟩ := List.mem_map.mp hb
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact rowPaid sq i ck w ph n hn hc hk c hmem

theorem lowOuterReceipts_of_checks (table : type_of% lowTableChecks)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (mask : type_of% wheelMask_bound) (lp : type_of% wheelLP_bound)
    (checks : ∀ i, RowCheck i)
    (wheels : ∀ i, (type_of% wheelMask_bound) → (type_of% wheelLP_bound) →
      (type_of% wheelCap_sound) → RowWheelJob i)
    (squares : ∀ i, LegendreInputs.PrimeEstimates → SelbergAPI → RowSquareJob i)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (wheel : type_of% wheelCap_sound) (s : LowRow) (hs : s ∈ lowRows) :
    ∃ p : NegativeReceipt, p.check s.band = true ∧
      ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
        p.Knots s.band n ∧ ∀ b ∈ p.blocks,
          (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
          stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  let i : Fin 38 := ⟨j,hj⟩
  exact ⟨frozenReceipt i, rowReceipt table pe sq geom degree i (checks i)
    (wheels i mask lp wheel) (squares i pe sq)⟩

end
end LegendreP2.Proofs.G25
