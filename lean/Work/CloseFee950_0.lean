import TightGram
import OddFinal
namespace K1Next.Wide.CloseFee950_0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Ray.r
def job (j : ℕ) := Ray.terminalPlan.jobs[j]?.getD job565_0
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
  ⟨53,none,(21919/85440:ℚ),(77/320:ℚ),(-1030494407577018752511424089268434751/2000000000000000000000000000000000000000:ℚ),(481909527767/500000000000:ℚ),⟨(640550393294184242124120434039/10000000000000000000000000000000:ℚ),(416461/9600:ℚ),(2909/20000000000000000000000:ℚ),42/100⟩⟩,
  ⟨54,none,(5393/21360:ℚ),(19/80:ℚ),(-2314363904773430025675678966024238013/5000000000000000000000000000000000000000:ℚ),(241092698189/250000000000:ℚ),⟨(3058472888526851227812198807219/50000000000000000000000000000000:ℚ),(102467/2400:ℚ),(4501/15625000000000000000000:ℚ),42/100⟩⟩,
  ⟨55,none,(1415/5696:ℚ),(15/64:ℚ),(-515828765523610680786865226812344409/1250000000000000000000000000000000000000:ℚ),(60306234009/62500000000:ℚ),⟨(2909911962149404746646318460139/50000000000000000000000000000000:ℚ),(5377/128:ℚ),(285739/500000000000000000000000:ℚ),42/100⟩⟩,
  ⟨56,none,(10439/42720:ℚ),(37/160:ℚ),(-1823561795078336970848213798062379269/5000000000000000000000000000000000000000:ℚ),(241351228843/250000000000:ℚ),⟨(2756875018191221756319171417259/50000000000000000000000000000000:ℚ),(198341/4800:ℚ),(70919/62500000000000000000000:ℚ),42/100⟩⟩,
  ⟨57,none,(20531/85440:ℚ),(73/320:ℚ),(-638241746628683340988400292127083703/2000000000000000000000000000000000000000:ℚ),(965885253257/1000000000000:ℚ),⟨(1039662369682473648769395470819/20000000000000000000000000000000:ℚ),(390089/9600:ℚ),(563499/250000000000000000000000:ℚ),42/100⟩⟩,
  ⟨58,none,(841/3560:ℚ),(9/40:ℚ),(-2759946207481916844488288051070925393/10000000000000000000000000000000000000000:ℚ),(483169820659/500000000000:ℚ),⟨(2436535645229441662911902510447/50000000000000000000000000000000:ℚ),(15979/400:ℚ),(279897/62500000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (TightGram.slabOK c.rad c.cut lo lo c.gain c.w ∧ TightGram.slopeRate c.rad c.cut lo c.gain c.w ≤ 0) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm Ray.degree _ _ _ _ _ _ _ fees
  obtain ⟨ok,sg⟩ := of_decide_eq_true g
  exact TightGram.ray pe r adm v.rad v.cut v.gain v.w ok sg
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=90 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.CloseFee950_0
