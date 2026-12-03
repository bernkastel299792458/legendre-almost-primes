import RestrictedPlan
import OddFinal
namespace K1Next.Wide.ResFee565_0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r565
def job (j : ℕ) := plan565.jobs[j]?.getD job565_0
theorem adm : r.Admissible := by decide +kernel
structure Entry where
  idx : ℕ
  pick : Option (List ℕ)
  rad : ℚ
  cut : ℚ
  gain : ℚ
  alpha : ℚ
  w : GramWitness
def entries : List Entry := [
  ⟨42,none,(9797/29904:ℚ),(33/112:ℚ),(21761565000951456847/12500000000000000000000:ℚ),(966620651577/1000000000000:ℚ),⟨(1060752754781/10000000000000:ℚ),(1107061/33600:ℚ),(4906361121/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨43,none,(2777/8544:ℚ),(17/56:ℚ),(294750384758085488709/100000000000000000000000:ℚ),(122415219031/125000000000:ℚ),⟨(682802727859/10000000000000:ℚ),(313801/9600:ℚ),(3183640027/500000000000000000000000:ℚ),42/100⟩⟩,
  ⟨44,none,(1607/4984:ℚ),(5/16:ℚ),(369608411557001333181/100000000000000000000000:ℚ),(197440363469/200000000000:ℚ),⟨(312871150761/10000000000000:ℚ),(181591/5600:ℚ),(165264051/20000000000000000000000:ℚ),42/100⟩⟩,
  ⟨56,none,(2143/7476:ℚ),(2/7:ℚ),(198748325200805819391/50000000000000000000000:ℚ),(990141187873/1000000000000:ℚ),⟨(2044872121/625000000000:ℚ),(242159/8400:ℚ),(301968895571/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨57,none,(2419/8544:ℚ),(9/32:ℚ),(98883950303280799211/25000000000000000000000:ℚ),(989935154059/1000000000000:ℚ),⟨(66362748737/10000000000000:ℚ),(273347/9600:ℚ),(215289446031/500000000000000000000000:ℚ),42/100⟩⟩,
  ⟨58,none,(8389/29904:ℚ),(31/112:ℚ),(195308832281063274461/50000000000000000000000:ℚ),(989417728267/1000000000000:ℚ),⟨(13440739961/1000000000000:ℚ),(947957/33600:ℚ),(55878816303/100000000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (restrictedSlabOK c.rad c.cut lo (r.tau*625) c.gain c.w) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm degree565 _ _ _ _ _ _ _ fees
  exact slopeFromSlab pe r adm v.rad v.cut v.gain 625 v.w (by decide +kernel) (of_decide_eq_true g)
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=132 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.ResFee565_0
