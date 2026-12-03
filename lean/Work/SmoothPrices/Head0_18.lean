import SmoothPrices.PairBank108
import SmoothPrices.Ctx0
import SmoothPrices.VerifiedQuotes
namespace K1Next.SmoothPrices.Row0.Head18
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28 PairBank
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem p110 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 110).block.steps,PrimeHeightJob r (job 110) s :=
  oddGroup pe ctx (job 110) PairBank.p112 (59721902333333333333333442211/240622720000000000000000416000) (655/8814) (9267177/100000000) PairBank.p112_check rfl (by decide +kernel) rfl (by rw [show ((59721902333333333333333442211/240622720000000000000000416000):ℚ)/(655/8814)=(6748574963666666666666678969843/2020613866666666666666670160000) by decide +kernel];exact Quotes.q8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 111).block.steps,PrimeHeightJob r (job 111) s :=
  oddGroup pe ctx (job 111) PairBank.p113 (27384890333333333333333383543/120311360000000000000000208000) (655/8814) (20720921/125000000) PairBank.p113_check rfl (by decide +kernel) rfl (by rw [show ((27384890333333333333333383543/120311360000000000000000208000):ℚ)/(655/8814)=(3094492607666666666666672340359/1010306933333333333333335080000) by decide +kernel];exact Quotes.q4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p112 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 112).block.steps,PrimeHeightJob r (job 112) s :=
  oddGroup pe ctx (job 112) PairBank.p114 (16760131666666666666666697587/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) (189227283/1000000000) PairBank.p114_check rfl (by decide +kernel) rfl (by rw [show ((16760131666666666666666697587/80207573333333333333333472000):ℚ)/(15217678333333333333333361587/160415146666666666666666944000)=(33520263333333333333333395174/15217678333333333333333361587) by decide +kernel];exact Quotes.q2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p113 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 113).block.steps,PrimeHeightJob r (job 113) s :=
  oddGroup pe ctx (job 113) PairBank.p115 (11794804333333333333333355209/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) (189227283/1000000000) PairBank.p115_check rfl (by decide +kernel) rfl (by rw [show ((11794804333333333333333355209/60155680000000000000000104000):ℚ)/(10753648333333333333333353409/120311360000000000000000208000)=(23589608666666666666666710418/10753648333333333333333353409) by decide +kernel];exact Quotes.q1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p114 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 114).block.steps,PrimeHeightJob r (job 114) s :=
  oddFree pe ctx (job 114) (6520986333333333333333345631/40103786666666666666666736000) (6289618333333333333333345231/80207573333333333333333472000) (189227283/1000000000) (by decide +kernel) rfl (by rw [show ((6520986333333333333333345631/40103786666666666666666736000):ℚ)/(6289618333333333333333345231/80207573333333333333333472000)=(13041972666666666666666691262/6289618333333333333333345231) by decide +kernel];exact Quotes.q0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def slots : List ℕ := [110, 111, 112, 113, 114]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact p110 pe
  · exact p111 pe
  · exact p112 pe
  · exact p113 pe
  · exact p114 pe
#print axioms paid
end
end K1Next.SmoothPrices.Row0.Head18
