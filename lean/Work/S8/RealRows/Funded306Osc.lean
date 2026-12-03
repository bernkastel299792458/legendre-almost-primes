import S8.RealRows.Funded306
import S8.RealRows.S8Odd306
namespace ClosedCusp.Funded306
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def squares : List ℕ := [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105]
def odds : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 106, 107, 108, 109, 110, 111, 112, 113]
def Squares : Prop := ∀ j∈squares, ∀ b : BlockJob, plan.jobs[j]?=some b → OscillationJob r b
private theorem oddPaid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (listed : j∈odds)
    (b : BlockJob) (atJob : plan.jobs[j]?=some b) : OscillationJob r b := by
  unfold odds at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 0 (by decide +kernel) ActualS8Row306.job0 rfl)
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 1 (by decide +kernel) ActualS8Row306.job1 rfl)
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 2 (by decide +kernel) ActualS8Row306.job2 rfl)
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 3 (by decide +kernel) ActualS8Row306.job3 rfl)
  rcases listed with rfl | listed
  · have e : job4=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 4 (by decide +kernel) ActualS8Row306.job4 rfl)
  rcases listed with rfl | listed
  · have e : job5=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 5 (by decide +kernel) ActualS8Row306.job5 rfl)
  rcases listed with rfl | listed
  · have e : job6=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 6 (by decide +kernel) ActualS8Row306.job6 rfl)
  rcases listed with rfl | listed
  · have e : job7=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 7 (by decide +kernel) ActualS8Row306.job7 rfl)
  rcases listed with rfl | listed
  · have e : job8=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 8 (by decide +kernel) ActualS8Row306.job8 rfl)
  rcases listed with rfl | listed
  · have e : job9=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 9 (by decide +kernel) ActualS8Row306.job9 rfl)
  rcases listed with rfl | listed
  · have e : job10=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 10 (by decide +kernel) ActualS8Row306.job10 rfl)
  rcases listed with rfl | listed
  · have e : job11=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 11 (by decide +kernel) ActualS8Row306.job11 rfl)
  rcases listed with rfl | listed
  · have e : job12=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 12 (by decide +kernel) ActualS8Row306.job12 rfl)
  rcases listed with rfl | listed
  · have e : job106=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 106 (by decide +kernel) ActualS8Row306.job106 rfl)
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 107 (by decide +kernel) ActualS8Row306.job107 rfl)
  rcases listed with rfl | listed
  · have e : job108=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 108 (by decide +kernel) ActualS8Row306.job108 rfl)
  rcases listed with rfl | listed
  · have e : job109=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 109 (by decide +kernel) ActualS8Row306.job109 rfl)
  rcases listed with rfl | listed
  · have e : job110=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 110 (by decide +kernel) ActualS8Row306.job110 rfl)
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 111 (by decide +kernel) ActualS8Row306.job111 rfl)
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ (S8Odd306.paid pe 112 (by decide +kernel) ActualS8Row306.job112 rfl)
  subst j
  have e : job113=b := Option.some.inj atJob
  exact e ▸ (S8Odd306.paid pe 113 (by decide +kernel) ActualS8Row306.job113 rfl)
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
end ClosedCusp.Funded306
