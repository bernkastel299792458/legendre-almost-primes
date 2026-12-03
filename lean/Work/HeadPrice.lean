import LegendreP2.Proofs.H28.PriceOddMesh
import LegendreP2.Proofs.H28.OddRows
import LegendreP2.Proofs.H28.Interfaces
import LegendreP2.Proofs.H28.FreqCover
import OddPricing
import OddFinal
namespace K1Next.Wide.HeadMarks
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def slab (r : BandRow) (a b : ℚ) := {r with lo:=a,hi:=some b}
theorem pairs {T : Type} (r : BandRow) (j : BlockJob) (lev cut fee top : ℚ) (rh : r.hi=some top)
    (tiles : List T) (a b : T→ℚ) (cover : coversSlabs a b r.lo top tiles=true)
    (paid : ∀ t∈tiles, OddPairRate (slab r (a t) (b t)) j lev cut fee) : OddPairRate r j lev cut fee := by
  intro n hn hc
  obtain ⟨t,mem,lo,hi⟩ := coversSlabs_sound a b r.lo top tiles cover _ hc.1 (hc.2 top (by rw [rh];simp))
  have window : (slab r (a t) (b t)).Contains (logX n) := ⟨lo,by
    intro h hh
    have eq : b t=h := by simpa [slab] using hh
    exact eq ▸ hi⟩
  exact paid t mem n hn window

theorem priced (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (j : BlockJob) (lev cut coeff fee : ℚ)
    (adm : r.Admissible) (deg : r.DegreeOK) (hard : r.delta=0)
    (model : j.model=.oddTree lev cut 463181) (positive : 0<cut) (above : 28 ≤ r.tau*r.lo*cut)
    (primary : OddFees.query (lev/cut) coeff) (pair : OddPairRate r j lev cut fee)
    (steps : j.block.steps.all (fun s=>oddCellOK r s lev cut && decide (j.block.lo ≤ s.lo ∧ s.hi ≤ j.block.hi ∧
      0 ≤ s.lo ∧ 0 ≤ OddFees.mainPrice lev cut coeff ∧ oddAmplitude r s.lo*OddFees.mainPrice lev cut coeff+fee ≤ s.height))=true) :
    ∀ s∈j.block.steps, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨l,h,zero,mc,cap⟩ := of_decide_eq_true more
  have valid : OnRow r fun n=>(r.kernel n).Valid := fun n hn hc=>(G21.band_geometry r n hn hc adm deg).1
  apply oddCell_price rosser selberg r j s lev cut model ok valid (by rw [hard];norm_num)
  exact oddRowTariff r j s lev cut _ fee hard adm.2.1 adm.1 l h zero mc cap valid
    (OddFees.mainRate pe r adm lev cut coeff positive above primary) pair
#print axioms pairs
#print axioms priced
end
end K1Next.Wide.HeadMarks
