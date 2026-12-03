import S8.Medium293.R234Heads
import S8.Medium293.R234Ledger
import S8.Medium293.R234Point00
import S8.Medium293.R234Point01
import S8.Medium293.R234Point02
import S8.Medium293.R234Point04
import WindowUnion

namespace ClosedCusp.Medium293Row234
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def squares : List ℕ := [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]
def odds : List ℕ := [0, 64, 65, 66, 67, 68]
def Squares : Prop := ∀ j∈squares, ∀ b : BlockJob, plan.jobs[j]?=some b → OscillationJob r b
private theorem oddPaid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (listed : j∈odds)
    (b : BlockJob) (atJob : plan.jobs[j]?=some b) : OscillationJob r b := by
  unfold odds at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd234.paid pe 0 (by decide +kernel) PackedActualS8Row234.job0 rfl)
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd234.paid pe 64 (by decide +kernel) PackedActualS8Row234.job64 rfl)
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd234.paid pe 65 (by decide +kernel) PackedActualS8Row234.job65 rfl)
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd234.paid pe 66 (by decide +kernel) PackedActualS8Row234.job66 rfl)
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd234.paid pe 67 (by decide +kernel) PackedActualS8Row234.job67 rfl)
  subst j
  have e : job68=b := Option.some.inj atJob
  exact e ▸ (PackedS8Odd234.paid pe 68 (by decide +kernel) PackedActualS8Row234.job68 rfl)
private def accounted (j : ℕ) : Bool := match plan.jobs[j]? with
  | none => false
  | some b => squares.contains j || odds.contains j || decide (b.model=.pointwise)
private theorem coverage : (List.range plan.jobs.length).all accounted=true := by decide +kernel
theorem allOsc (pe : LegendreInputs.PrimeEstimates) (square : Squares) (b : BlockJob) (h : b∈plan.jobs)
    (m : b.model ≠ .pointwise) : OscillationJob r b := by
  obtain ⟨j,atJob⟩ := List.mem_iff_getElem?.mp h
  by_cases sq : j∈squares
  · exact square j sq b atJob
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atJob
  have yes := List.all_eq_true.mp coverage j (List.mem_range.mpr bound)
  exact oddPaid pe j (by simpa [accounted,atJob,sq,m] using yes) b atJob
#print axioms allOsc
end
end ClosedCusp.Medium293Row234

namespace ClosedCusp.Medium293Row234
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def banks : List (Ledger.Prices r plan) := [Head0Bank,Head8Bank,Head16Bank,Head24Bank,Point0Bank,Point8Bank,Point16Bank,Point24Bank,Point32Bank,Point40Bank,Point48Bank,Point56Bank,Point64Bank,Point72Bank,Point80Bank,Point88Bank]
theorem heights (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : b∈plan.jobs) :
    ∀s∈b.block.steps,PrimeHeightJob r b s := Ledger.assemble (families:=banks) (by decide +kernel) pe b h
theorem rowGoal (pe : LegendreInputs.PrimeEstimates) (square : Squares) : GrantRows.RowGoal r :=
  ⟨budget, affordable.1, plan, GrantRows.register r budget plan affordable.2 (heights pe) (allOsc pe square)⟩
#print axioms heights
#print axioms rowGoal
end
end ClosedCusp.Medium293Row234

open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
noncomputable section
namespace ClosedCusp.Medium293Row234.Closed
theorem paidSquare (pe : LegendreInputs.PrimeEstimates) : Squares := by
  intro j member b h
  unfold squares at member
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : job17=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job17.block.oscillation:ℝ)
    rw [show job17.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J17.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J17.full pe n hn hc
  · have eq : job18=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job18.block.oscillation:ℝ)
    rw [show job18.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J18.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J18.full pe n hn hc
  · have eq : job19=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job19.block.oscillation:ℝ)
    rw [show job19.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J19.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J19.full pe n hn hc
  · have eq : job20=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job20.block.oscillation:ℝ)
    rw [show job20.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J20.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J20.full pe n hn hc
  · have eq : job21=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job21.block.oscillation:ℝ)
    rw [show job21.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J21.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J21.full pe n hn hc
  · have eq : job22=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job22.block.oscillation:ℝ)
    rw [show job22.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J22.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J22.full pe n hn hc
  · have eq : job23=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job23.block.oscillation:ℝ)
    rw [show job23.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J23.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J23.full pe n hn hc
  · have eq : job24=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job24.block.oscillation:ℝ)
    rw [show job24.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J24.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J24.full pe n hn hc
  · have eq : job25=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job25.block.oscillation:ℝ)
    rw [show job25.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J25.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J25.full pe n hn hc
  · have eq : job26=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job26.block.oscillation:ℝ)
    rw [show job26.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J26.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J26.full pe n hn hc
  · have eq : job27=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job27.block.oscillation:ℝ)
    rw [show job27.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J27.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J27.full pe n hn hc
  · have eq : job28=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job28.block.oscillation:ℝ)
    rw [show job28.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J28.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J28.full pe n hn hc
  · have eq : job29=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job29.block.oscillation:ℝ)
    rw [show job29.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J29.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J29.full pe n hn hc
  · have eq : job30=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job30.block.oscillation:ℝ)
    rw [show job30.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J30.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J30.full pe n hn hc
  · have eq : job31=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job31.block.oscillation:ℝ)
    rw [show job31.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J31.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J31.full pe n hn hc
  · have eq : job32=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job32.block.oscillation:ℝ)
    rw [show job32.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J32.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J32.full pe n hn hc
  · have eq : job33=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job33.block.oscillation:ℝ)
    rw [show job33.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J33.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J33.full pe n hn hc
  · have eq : job34=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job34.block.oscillation:ℝ)
    rw [show job34.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J34.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J34.full pe n hn hc
  · have eq : job35=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job35.block.oscillation:ℝ)
    rw [show job35.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J35.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J35.full pe n hn hc
  · have eq : job36=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job36.block.oscillation:ℝ)
    rw [show job36.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J36.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J36.full pe n hn hc
  · have eq : job37=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job37.block.oscillation:ℝ)
    rw [show job37.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J37.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J37.full pe n hn hc
  · have eq : job38=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job38.block.oscillation:ℝ)
    rw [show job38.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J38.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J38.full pe n hn hc
  · have eq : job39=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job39.block.oscillation:ℝ)
    rw [show job39.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J39.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J39.full pe n hn hc
  · have eq : job40=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job40.block.oscillation:ℝ)
    rw [show job40.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J40.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J40.full pe n hn hc
  · have eq : job41=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job41.block.oscillation:ℝ)
    rw [show job41.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J41.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow234.J41.full pe n hn hc
theorem filled (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := rowGoal pe (paidSquare pe)
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 234 236 :=
  ConsecutiveSquares.WindowUnion.ofBand (r:=r) rfl rfl (GrantRows.good pe r (S8RowBasis.mem 38) (filled pe))
#print axioms interval
end ClosedCusp.Medium293Row234.Closed
end

namespace LegendreP2.Row234ClosureAudit
open Lean Elab Command in
elab "#audit234closure" : command => do
  let env ← getEnv
  let bad := #["New.", "SchoenfeldRH", "PrimeNumberTheoremAnd", "TernaryGoldbach", "MertensTail",
               "PrimeInputsClosed", "RSBounds", "Finite70", "PrimeAlternative.RH", "zeta_zeros", "grh",
               "riemannHypothesis", "RiemannHypothesis", "compactRiemann"]
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[``ClosedCusp.Medium293Row234.Closed.interval]
  let mut hits : Array Name := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if bad.any (fun b => (s.splitOn b).length > 1) then hits := hits.push n
    match env.find? n with
    | some ci =>
      let f := fun (c : Name) (acc : Array Name) => if seen.contains c then acc else acc.push c
      todo := ci.type.foldConsts todo f
      if let some v := ci.value? (allowOpaque := true) then todo := v.foldConsts todo f
    | none => pure ()
  logInfo m!"closure constants: {seen.size}; forbidden hits: {hits.size} {hits.toList.take 20}"

#audit234closure

end LegendreP2.Row234ClosureAudit
