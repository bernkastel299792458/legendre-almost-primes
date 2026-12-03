import ModOdd
import WideFlex
import PrimeAlternative.K1RayCore
namespace K1Next.Wide.Physical.All
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
open Certified
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem squareBudget565 : budget r565.lo (425/1000) := by decide +kernel
theorem oddBudget565 : oddBudget r565.lo (452/1000) := by decide +kernel
theorem shape_DC565_0 : DC565_0.rows.all (fun v=>decide (shape r565 (DC565_0.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_DC565_16 : DC565_16.rows.all (fun v=>decide (shape r565 (DC565_16.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_DC565_32 : DC565_32.rows.all (fun v=>decide (shape r565 (DC565_32.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_DC565_48 : DC565_48.rows.all (fun v=>decide (shape r565 (DC565_48.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_DC565_64 : DC565_64.rows.all (fun v=>decide (shape r565 (DC565_64.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC565_0 : ResDC565_0.rows.all (fun v=>decide (shape r565 (ResDC565_0.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC565_16 : ResDC565_16.rows.all (fun v=>decide (shape r565 (ResDC565_16.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC565_32 : ResDC565_32.rows.all (fun v=>decide (shape r565 (ResDC565_32.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_OddDC565_0 : OddDC565_0.rows.all (fun v=>decide (oddShape r565 (OddDC565_0.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC565_18 : OddDC565_18.rows.all (fun v=>decide (oddShape r565 (OddDC565_18.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC565_36 : OddDC565_36.rows.all (fun v=>decide (oddShape r565 (OddDC565_36.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC565_54 : OddDC565_54.rows.all (fun v=>decide (oddShape r565 (OddDC565_54.job v.idx).block v.kappa))=true := by decide +kernel
def residual565 (b : BlockJob) : Prop :=
  (∀ v∈DC565_0.rows, DC565_0.job v.idx=b → Upper v.layout r565 b.block v.rad v.rad v.kappa (425/1000) (DC565_0.cap v)) ∧
  (∀ v∈DC565_16.rows, DC565_16.job v.idx=b → Upper v.layout r565 b.block v.rad v.rad v.kappa (425/1000) (DC565_16.cap v)) ∧
  (∀ v∈DC565_32.rows, DC565_32.job v.idx=b → Upper v.layout r565 b.block v.rad v.rad v.kappa (425/1000) (DC565_32.cap v)) ∧
  (∀ v∈DC565_48.rows, DC565_48.job v.idx=b → Upper v.layout r565 b.block v.rad v.rad v.kappa (425/1000) (DC565_48.cap v)) ∧
  (∀ v∈DC565_64.rows, DC565_64.job v.idx=b → Upper v.layout r565 b.block v.rad v.rad v.kappa (425/1000) (DC565_64.cap v)) ∧
  (∀ v∈ResDC565_0.rows, ResDC565_0.job v.idx=b → Upper v.layout r565 b.block v.rad v.cut v.kappa (425/1000) (ResDC565_0.cap v)) ∧
  (∀ v∈ResDC565_16.rows, ResDC565_16.job v.idx=b → Upper v.layout r565 b.block v.rad v.cut v.kappa (425/1000) (ResDC565_16.cap v)) ∧
  (∀ v∈ResDC565_32.rows, ResDC565_32.job v.idx=b → Upper v.layout r565 b.block v.rad v.cut v.kappa (425/1000) (ResDC565_32.cap v)) ∧
  (∀ v∈OddDC565_0.rows, OddDC565_0.job v.idx=b → OddUpper r565 b.block v.lev v.cut v.kappa (452/1000) (OddDC565_0.cap v)) ∧
  (∀ v∈OddDC565_18.rows, OddDC565_18.job v.idx=b → OddUpper r565 b.block v.lev v.cut v.kappa (452/1000) (OddDC565_18.cap v)) ∧
  (∀ v∈OddDC565_36.rows, OddDC565_36.job v.idx=b → OddUpper r565 b.block v.lev v.cut v.kappa (452/1000) (OddDC565_36.cap v)) ∧
  (∀ v∈OddDC565_54.rows, OddDC565_54.job v.idx=b → OddUpper r565 b.block v.lev v.cut v.kappa (452/1000) (OddDC565_54.cap v))
theorem to565 (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : residual565 b) : CompleteDC.nonzero565 b := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC565_0 v hv)
    have prev := h.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.rad v.kappa (425/1000) (DC565_0.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC565_16 v hv)
    have prev := h.2.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.rad v.kappa (425/1000) (DC565_16.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC565_32 v hv)
    have prev := h.2.2.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.rad v.kappa (425/1000) (DC565_32.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC565_48 v hv)
    have prev := h.2.2.2.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.rad v.kappa (425/1000) (DC565_48.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC565_64 v hv)
    have prev := h.2.2.2.2.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.rad v.kappa (425/1000) (DC565_64.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC565_0 v hv)
    have prev := h.2.2.2.2.2.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.cut v.kappa (425/1000) (ResDC565_0.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC565_16 v hv)
    have prev := h.2.2.2.2.2.2.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.cut v.kappa (425/1000) (ResDC565_16.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC565_32 v hv)
    have prev := h.2.2.2.2.2.2.2.1 v hv rfl
    exact fromUpper pe r565 (by decide +kernel) degree565 _ v.rad v.cut v.kappa (425/1000) (ResDC565_32.cap v) v.layout ok squareBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC565_0 v hv)
    have prev := h.2.2.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe r565 (by decide +kernel) degree565 _ v.lev v.cut v.kappa (452/1000) (OddDC565_0.cap v) ok oddBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC565_18 v hv)
    have prev := h.2.2.2.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe r565 (by decide +kernel) degree565 _ v.lev v.cut v.kappa (452/1000) (OddDC565_18.cap v) ok oddBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC565_36 v hv)
    have prev := h.2.2.2.2.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe r565 (by decide +kernel) degree565 _ v.lev v.cut v.kappa (452/1000) (OddDC565_36.cap v) ok oddBudget565 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC565_54 v hv)
    have prev := h.2.2.2.2.2.2.2.2.2.2.2 v hv rfl
    exact oddFromUpper pe r565 (by decide +kernel) degree565 _ v.lev v.cut v.kappa (452/1000) (OddDC565_54.cap v) ok oddBudget565 prev
theorem squareBudget625 : budget r625.lo (433/1000) := by decide +kernel
theorem oddBudget625 : oddBudget r625.lo (456/1000) := by decide +kernel
theorem shape_DC625_0 : DC625_0.rows.all (fun v=>decide (shape r625 (DC625_0.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_DC625_16 : DC625_16.rows.all (fun v=>decide (shape r625 (DC625_16.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_DC625_32 : DC625_32.rows.all (fun v=>decide (shape r625 (DC625_32.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC625_0 : ResDC625_0.rows.all (fun v=>decide (shape r625 (ResDC625_0.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC625_16 : ResDC625_16.rows.all (fun v=>decide (shape r625 (ResDC625_16.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC625_32 : ResDC625_32.rows.all (fun v=>decide (shape r625 (ResDC625_32.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC625_48 : ResDC625_48.rows.all (fun v=>decide (shape r625 (ResDC625_48.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC625_64 : ResDC625_64.rows.all (fun v=>decide (shape r625 (ResDC625_64.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_OddDC625_0 : OddDC625_0.rows.all (fun v=>decide (oddShape r625 (OddDC625_0.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC625_18 : OddDC625_18.rows.all (fun v=>decide (oddShape r625 (OddDC625_18.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC625_36 : OddDC625_36.rows.all (fun v=>decide (oddShape r625 (OddDC625_36.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC625_54 : OddDC625_54.rows.all (fun v=>decide (oddShape r625 (OddDC625_54.job v.idx).block v.kappa))=true := by decide +kernel
def residual625 (b : BlockJob) : Prop :=
  (∀ v∈DC625_0.rows, DC625_0.job v.idx=b → Upper v.layout r625 b.block v.rad v.rad v.kappa (433/1000) (DC625_0.cap v)) ∧
  (∀ v∈DC625_16.rows, DC625_16.job v.idx=b → Upper v.layout r625 b.block v.rad v.rad v.kappa (433/1000) (DC625_16.cap v)) ∧
  (∀ v∈DC625_32.rows, DC625_32.job v.idx=b → Upper v.layout r625 b.block v.rad v.rad v.kappa (433/1000) (DC625_32.cap v)) ∧
  (∀ v∈ResDC625_0.rows, ResDC625_0.job v.idx=b → Upper v.layout r625 b.block v.rad v.cut v.kappa (433/1000) (ResDC625_0.cap v)) ∧
  (∀ v∈ResDC625_16.rows, ResDC625_16.job v.idx=b → Upper v.layout r625 b.block v.rad v.cut v.kappa (433/1000) (ResDC625_16.cap v)) ∧
  (∀ v∈ResDC625_32.rows, ResDC625_32.job v.idx=b → Upper v.layout r625 b.block v.rad v.cut v.kappa (433/1000) (ResDC625_32.cap v)) ∧
  (∀ v∈ResDC625_48.rows, ResDC625_48.job v.idx=b → Upper v.layout r625 b.block v.rad v.cut v.kappa (433/1000) (ResDC625_48.cap v)) ∧
  (∀ v∈ResDC625_64.rows, ResDC625_64.job v.idx=b → Upper v.layout r625 b.block v.rad v.cut v.kappa (433/1000) (ResDC625_64.cap v)) ∧
  (∀ v∈OddDC625_0.rows, OddDC625_0.job v.idx=b → OddUpper r625 b.block v.lev v.cut v.kappa (456/1000) (OddDC625_0.cap v)) ∧
  (∀ v∈OddDC625_18.rows, OddDC625_18.job v.idx=b → OddUpper r625 b.block v.lev v.cut v.kappa (456/1000) (OddDC625_18.cap v)) ∧
  (∀ v∈OddDC625_36.rows, OddDC625_36.job v.idx=b → OddUpper r625 b.block v.lev v.cut v.kappa (456/1000) (OddDC625_36.cap v)) ∧
  (∀ v∈OddDC625_54.rows, OddDC625_54.job v.idx=b → OddUpper r625 b.block v.lev v.cut v.kappa (456/1000) (OddDC625_54.cap v))
theorem to625 (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : residual625 b) : CompleteDC.nonzero625 b := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC625_0 v hv)
    have prev := h.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.rad v.kappa (433/1000) (DC625_0.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC625_16 v hv)
    have prev := h.2.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.rad v.kappa (433/1000) (DC625_16.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC625_32 v hv)
    have prev := h.2.2.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.rad v.kappa (433/1000) (DC625_32.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC625_0 v hv)
    have prev := h.2.2.2.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.cut v.kappa (433/1000) (ResDC625_0.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC625_16 v hv)
    have prev := h.2.2.2.2.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.cut v.kappa (433/1000) (ResDC625_16.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC625_32 v hv)
    have prev := h.2.2.2.2.2.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.cut v.kappa (433/1000) (ResDC625_32.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC625_48 v hv)
    have prev := h.2.2.2.2.2.2.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.cut v.kappa (433/1000) (ResDC625_48.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC625_64 v hv)
    have prev := h.2.2.2.2.2.2.2.1 v hv rfl
    exact fromUpper pe r625 (by decide +kernel) degree625 _ v.rad v.cut v.kappa (433/1000) (ResDC625_64.cap v) v.layout ok squareBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC625_0 v hv)
    have prev := h.2.2.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe r625 (by decide +kernel) degree625 _ v.lev v.cut v.kappa (456/1000) (OddDC625_0.cap v) ok oddBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC625_18 v hv)
    have prev := h.2.2.2.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe r625 (by decide +kernel) degree625 _ v.lev v.cut v.kappa (456/1000) (OddDC625_18.cap v) ok oddBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC625_36 v hv)
    have prev := h.2.2.2.2.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe r625 (by decide +kernel) degree625 _ v.lev v.cut v.kappa (456/1000) (OddDC625_36.cap v) ok oddBudget625 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC625_54 v hv)
    have prev := h.2.2.2.2.2.2.2.2.2.2.2 v hv rfl
    exact oddFromUpper pe r625 (by decide +kernel) degree625 _ v.lev v.cut v.kappa (456/1000) (OddDC625_54.cap v) ok oddBudget625 prev
theorem squareBudget950 : budget Ray.r.lo (453/1000) := by decide +kernel
theorem oddBudget950 : oddBudget Ray.r.lo (470/1000) := by decide +kernel
theorem shape_DC950_0 : DC950_0.rows.all (fun v=>decide (shape Ray.r (DC950_0.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC950_0 : ResDC950_0.rows.all (fun v=>decide (shape Ray.r (ResDC950_0.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC950_16 : ResDC950_16.rows.all (fun v=>decide (shape Ray.r (ResDC950_16.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC950_32 : ResDC950_32.rows.all (fun v=>decide (shape Ray.r (ResDC950_32.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_ResDC950_48 : ResDC950_48.rows.all (fun v=>decide (shape Ray.r (ResDC950_48.job v.idx).block v.rad v.kappa))=true := by decide +kernel
theorem shape_OddDC950_0 : OddDC950_0.rows.all (fun v=>decide (oddShape Ray.r (OddDC950_0.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC950_18 : OddDC950_18.rows.all (fun v=>decide (oddShape Ray.r (OddDC950_18.job v.idx).block v.kappa))=true := by decide +kernel
theorem shape_OddDC950_36 : OddDC950_36.rows.all (fun v=>decide (oddShape Ray.r (OddDC950_36.job v.idx).block v.kappa))=true := by decide +kernel
def residual950 (b : BlockJob) : Prop :=
  (∀ v∈DC950_0.rows, DC950_0.job v.idx=b → if v.layout=.ge then (OnRow Ray.r fun n=> PrimeAlternative.K1Ray.remainingAC v n ≤ Ray.r.unitMass n*(b.block.oscillation-DC950_0.cap v-1/1000000:ℚ)) else Upper v.layout Ray.r b.block v.rad v.rad v.kappa (453/1000) (DC950_0.cap v)) ∧
  (∀ v∈ResDC950_0.rows, ResDC950_0.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_0.cap v)) ∧
  (∀ v∈ResDC950_16.rows, ResDC950_16.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_16.cap v)) ∧
  (∀ v∈ResDC950_32.rows, ResDC950_32.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_32.cap v)) ∧
  (∀ v∈ResDC950_48.rows, ResDC950_48.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_48.cap v)) ∧
  (∀ v∈OddDC950_0.rows, OddDC950_0.job v.idx=b → OddUpper Ray.r b.block v.lev v.cut v.kappa (470/1000) (OddDC950_0.cap v)) ∧
  (∀ v∈OddDC950_18.rows, OddDC950_18.job v.idx=b → OddUpper Ray.r b.block v.lev v.cut v.kappa (470/1000) (OddDC950_18.cap v)) ∧
  (∀ v∈OddDC950_36.rows, OddDC950_36.job v.idx=b → OddUpper Ray.r b.block v.lev v.cut v.kappa (470/1000) (OddDC950_36.cap v))
theorem to950 (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : residual950 b) : CompleteDC.nonzero950 b := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC950_0 v hv)
    have prev := h.1 v hv rfl
    by_cases ly : v.layout=.ge
    · rw [if_pos ly] at prev
      exact PrimeAlternative.K1Ray.nonzero_of_high_of_pe pe v hv ly (by simpa only [Rat.cast_sub] using prev)
    · rw [if_neg ly] at prev
      exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.rad v.kappa (453/1000) (DC950_0.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_0 v hv)
    have prev := h.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_0.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_16 v hv)
    have prev := h.2.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_16.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_32 v hv)
    have prev := h.2.2.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_32.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_48 v hv)
    have prev := h.2.2.2.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_48.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC950_0 v hv)
    have prev := h.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.lev v.cut v.kappa (470/1000) (OddDC950_0.cap v) ok oddBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC950_18 v hv)
    have prev := h.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.lev v.cut v.kappa (470/1000) (OddDC950_18.cap v) ok oddBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC950_36 v hv)
    have prev := h.2.2.2.2.2.2.2 v hv rfl
    exact oddFromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.lev v.cut v.kappa (470/1000) (OddDC950_36.cap v) ok oddBudget950 prev
def residual (i : Fin 2) (b : BlockJob) := if i=0 then residual565 b else residual625 b
theorem toFinite (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) (b : BlockJob) (h : residual i b) : CompleteDC.nonzero i b := by
  fin_cases i
  · exact to565 pe b h
  · exact to625 pe b h
structure Remaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → s∈b.block.steps → j<Flex.headCut i → ¬ FullSquares.finiteCovered i b s → ¬ fresh i b s → PrimeHeightJob (finiteRow i) b s
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<87 → ¬ FullSquares.cover950 b s → ¬ covered950 b s → PrimeHeightJob Ray.r b s
  finiteNonzero : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ), j<Flex.headCut i → ∀ (b : BlockJob), (OddFinal.frozen i).jobs[j]?=some b → residual i b
  rayNonzero : LegendreInputs.PrimeEstimates → ∀ j<87, ∀ b : BlockJob, Ray.terminalPlan.jobs[j]?=some b → residual950 b



theorem assemble (h : Remaining) : Flex.Remaining :=
  ⟨h.price,h.osc,h.finitePrice,h.rayPrice,
   fun pe i j lt b idx => toFinite pe i b (h.finiteNonzero pe i j lt b idx),
   fun pe j lt b idx => to950 pe b (h.rayNonzero pe j lt b idx)⟩

theorem Remaining.good (h : Remaining) (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hn : 1≤n) (hl : 339≤logX n) : Good n := (assemble h).good pe n hn hl
#print axioms Remaining.good
end
end K1Next.Wide.Physical.All
