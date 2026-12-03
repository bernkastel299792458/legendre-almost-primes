import S8.RealRows.Funded244
import S8.RealRows.S8Odd244
namespace ClosedCusp.Funded244
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def squares : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
def odds : List ℕ := [0, 1, 2, 3, 64, 65, 66, 67, 68, 69]
def Squares : Prop := ∀ j∈squares, ∀ b : BlockJob, plan.jobs[j]?=some b → OscillationJob r b
private theorem oddPaid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (listed : j∈odds)
    (b : BlockJob) (atJob : plan.jobs[j]?=some b) : OscillationJob r b := by
  unfold odds at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 0 (by decide +kernel) ActualS8Row244.job0 rfl)
  rcases listed with rfl | listed
  · have e : job1=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 1 (by decide +kernel) ActualS8Row244.job1 rfl)
  rcases listed with rfl | listed
  · have e : job2=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 2 (by decide +kernel) ActualS8Row244.job2 rfl)
  rcases listed with rfl | listed
  · have e : job3=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 3 (by decide +kernel) ActualS8Row244.job3 rfl)
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 64 (by decide +kernel) ActualS8Row244.job64 rfl)
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 65 (by decide +kernel) ActualS8Row244.job65 rfl)
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 66 (by decide +kernel) ActualS8Row244.job66 rfl)
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 67 (by decide +kernel) ActualS8Row244.job67 rfl)
  rcases listed with rfl | listed
  · have e : job68=b := Option.some.inj atJob
    exact e ▸ (S8Odd244.paid pe 68 (by decide +kernel) ActualS8Row244.job68 rfl)
  subst j
  have e : job69=b := Option.some.inj atJob
  exact e ▸ (S8Odd244.paid pe 69 (by decide +kernel) ActualS8Row244.job69 rfl)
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
end ClosedCusp.Funded244
