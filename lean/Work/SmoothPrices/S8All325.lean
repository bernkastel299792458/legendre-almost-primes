import SmoothPrices.Restore
import S8.RealRows.S8Odd325
import SmoothPrices.S8Head325_0
import SmoothPrices.S8Head325_24
import SmoothPrices.S8Head325_48
import SmoothPrices.S8Head325_72
import SmoothPrices.S8Head325_96
import SmoothPrices.S8Point325_0
import SmoothPrices.S8Point325_14
import SmoothPrices.S8Point325_28
import SmoothPrices.S8Point325_42
namespace K1Next.SmoothPrices.S8Row325
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem atId {j : ℕ} {b : BlockJob} (eq : base.jobs[j]?=some b) : job j=b := by unfold job;rw [eq];rfl
def bundle (mem : List ℕ) (paid : ∀pe:LegendreInputs.PrimeEstimates,∀j∈mem,∀s∈(job j).block.steps,PrimeHeightJob r (job j) s) : Ledger.Prices r base :=
  ⟨mem,fun pe j h b eq=> atId eq ▸ paid pe j h⟩
def banks : List (Ledger.Prices r base) := [bundle Head0.slots Head0.paid,bundle Head24.slots Head24.paid,bundle Head48.slots Head48.paid,bundle Head72.slots Head72.paid,bundle Head96.slots Head96.paid,bundle Point0.slots Point0.paid,bundle Point14.slots Point14.paid,bundle Point28.slots Point28.paid,bundle Point42.slots Point42.paid]
theorem fullPrice (pe : LegendreInputs.PrimeEstimates) : ∀b∈base.jobs,∀s∈b.block.steps,PrimeHeightJob r b s :=
  Ledger.assemble (families:=banks) (by decide +kernel) pe
def Squares := ∀(j:ℕ) (b:BlockJob), original.jobs[j]?=some b → Uniform.square b=true → S8Credit.SquareOsc r fee b
private def accounted (j:ℕ) : Bool := match original.jobs[j]? with | none=>false | some b=> Uniform.square b || decide (b.model=OuterKernel.pointwise) || ClosedCusp.S8Odd325.indices.contains j
private theorem allAcc : (List.range original.jobs.length).all accounted=true := by decide +kernel
theorem rowGoal (pe : LegendreInputs.PrimeEstimates) (squares : Squares) : ClosedCusp.GrantRows.RowGoal r := by
  refine ⟨debit,checked.2,funded,ClosedCusp.GrantRows.register r debit funded checked.1 (S8Credit.heights (fullPrice pe)) ?_⟩
  apply S8Credit.restore
  intro j b atJ nonpoint
  unfold S8Credit.lift
  split
  · rename_i sq;exact squares j b atJ sq
  · rename_i notSq
    have sq : Uniform.square b=false := Bool.eq_false_iff.mpr notSq
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atJ
    have hz := List.all_eq_true.mp allAcc j (List.mem_range.mpr bound)
    have odd : j∈ClosedCusp.S8Odd325.indices := by simpa [accounted,atJ,sq,nonpoint] using hz
    exact ClosedCusp.S8Odd325.paid pe j odd b atJ
#print axioms fullPrice
#print axioms rowGoal
end
end K1Next.SmoothPrices.S8Row325
