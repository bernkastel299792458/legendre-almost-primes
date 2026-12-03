import SmoothPrices.Uniform
namespace K1Next.SmoothPrices.Uniform
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxHeartbeats 0
noncomputable def bonus (b : BlockJob) : ℚ := if square b then step else 0
theorem pieces (b : BlockJob) :
    (job b).block.lo=b.block.lo ∧ (job b).block.hi=b.block.hi ∧
    (job b).block.steps=b.block.steps ∧ (job b).block.method=b.block.method ∧
    (job b).block.oscillation=b.block.oscillation+bonus b ∧ 0≤bonus b := by
  cases e : square b <;> simp [job,bonus,e,step]

theorem flat (bs : List BlockJob) :
    ((bs.map job).map BlockJob.block).flatMap OuterBlock.steps =
      (bs.map BlockJob.block).flatMap OuterBlock.steps := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,List.flatMap_cons,(pieces b).2.2.1,ih]

theorem sumChange (bs : List BlockJob) :
    (((bs.map job).map BlockJob.block).map OuterBlock.oscillation).sum =
      ((bs.map BlockJob.block).map OuterBlock.oscillation).sum+(bs.map bonus).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,(pieces b).2.2.2.2.1,ih]
    ring

theorem amount (p : OuterPlan) : (plan p).receipt.amount = p.receipt.amount+(p.jobs.map bonus).sum := by
  unfold NegativeReceipt.amount OuterPlan.receipt plan
  dsimp only
  rw [flat p.jobs,sumChange p.jobs]
  ring

theorem fit (bs : List BlockJob) (a z : ℚ)
    (old : blocksFit a (bs.map BlockJob.block) z=true) :
    blocksFit a ((bs.map job).map BlockJob.block) z=true := by
  induction bs generalizing a with
  | nil => exact old
  | cons b bs ih =>
    have ⟨lo,hi,steps,method,cost,pos⟩:=pieces b
    simp only [List.map_cons,blocksFit,Bool.and_eq_true,decide_eq_true_eq] at old ⊢
    rw [lo,hi,steps,cost]
    exact ⟨⟨⟨old.1.1.1,old.1.1.2.1,add_nonneg old.1.1.2.2 pos⟩,old.1.2⟩,ih _ old.2⟩

theorem funded (p : OuterPlan) (r : BandRow) (a z : ℚ) (old : p.check {r with cost:=a}=true)
    (upper : a+(p.jobs.map bonus).sum≤z) : (plan p).check {r with cost:=z}=true := by
  obtain ⟨left,knots⟩ := Bool.and_eq_true_iff.mp old
  obtain ⟨neg,structs⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨shape,num⟩ := Bool.and_eq_true_iff.mp neg
  obtain ⟨positive,cap⟩ := of_decide_eq_true num
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨fit p.jobs r.b r.U shape,decide_eq_true ?_⟩
      exact ⟨positive,(amount p).le.trans ((add_le_add cap le_rfl).trans upper)⟩
    · apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨b0,h0,rfl⟩:=List.mem_map.mp hb
      obtain ⟨left,price⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp structs b0 h0)
      have ⟨lo,hi,steps,method,cost,pos⟩:=pieces b0
      apply Bool.and_eq_true_iff.mpr
      constructor
      · simpa only [lo,hi,steps,method,priceModel] using left
      · rw [cost]
        exact decide_eq_true (add_nonneg (of_decide_eq_true price) pos)
  · change (highEndpointCheck r r.U p.lastError && _)=true at knots
    change (highEndpointCheck r r.U p.lastError && (((p.jobs.map job).map BlockJob.block).flatMap OuterBlock.steps).all
      (highStepCheck r p.logOrder))=true
    rw [flat]
    exact knots
#print axioms funded
end K1Next.SmoothPrices.Uniform
