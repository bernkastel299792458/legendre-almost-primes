import S8.RealRows.Funded265
import S8.RealRows.S8Odd265
namespace ClosedCusp.Funded265
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def squares : List ℕ := [54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 96, 97, 98, 99]
def odds : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 100, 101, 102, 103, 104]
def Squares : Prop := ∀ j∈squares, ∀ b : BlockJob, plan.jobs[j]?=some b → OscillationJob r b
private theorem oddPaid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (listed : j∈odds)
    (b : BlockJob) (atJob : plan.jobs[j]?=some b) : OscillationJob r b := by
  unfold odds at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 0 (by decide +kernel) ActualS8Row265.job0 rfl)
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 1 (by decide +kernel) ActualS8Row265.job1 rfl)
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 2 (by decide +kernel) ActualS8Row265.job2 rfl)
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 3 (by decide +kernel) ActualS8Row265.job3 rfl)
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 4 (by decide +kernel) ActualS8Row265.job4 rfl)
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 5 (by decide +kernel) ActualS8Row265.job5 rfl)
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 6 (by decide +kernel) ActualS8Row265.job6 rfl)
  rcases listed with rfl | listed
  · have e : job7=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 7 (by decide +kernel) ActualS8Row265.job7 rfl)
  rcases listed with rfl | listed
  · have e : job8=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 8 (by decide +kernel) ActualS8Row265.job8 rfl)
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 9 (by decide +kernel) ActualS8Row265.job9 rfl)
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 10 (by decide +kernel) ActualS8Row265.job10 rfl)
  rcases listed with rfl | listed
  · have e : job11=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 11 (by decide +kernel) ActualS8Row265.job11 rfl)
  rcases listed with rfl | listed
  · have e : job100=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 100 (by decide +kernel) ActualS8Row265.job100 rfl)
  rcases listed with rfl | listed
  · have e : job101=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 101 (by decide +kernel) ActualS8Row265.job101 rfl)
  rcases listed with rfl | listed
  · have e : job102=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 102 (by decide +kernel) ActualS8Row265.job102 rfl)
  rcases listed with rfl | listed
  · have e : job103=b := Option.some.inj atJob
    exact e ▸ (S8Odd265.paid pe 103 (by decide +kernel) ActualS8Row265.job103 rfl)
  subst j
  have e : job104=b := Option.some.inj atJob
  exact e ▸ (S8Odd265.paid pe 104 (by decide +kernel) ActualS8Row265.job104 rfl)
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
end ClosedCusp.Funded265
