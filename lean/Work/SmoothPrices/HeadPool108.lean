import SmoothPrices.PairBank108
import SmoothPrices.Ctx1
import SmoothPrices.VerifiedQuotes
import SmoothPrices.CtxPool
namespace K1Next.SmoothPrices.Row1.Head108
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28 PairBank
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem p110 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 110).block.steps,PrimeHeightJob r (job 110) s :=
  oddGroup pe ctx (job 110) PairBank.p116 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) (2014121/20000000) PairBank.p116_check rfl (by decide +kernel) rfl (by rw [show ((59721902333333333333333442211/240622720000000000000000416000):ℚ)/(131/1742)=(4001367456333333333333340628137/1212368320000000000000002096000) by decide +kernel];exact Quotes.q7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 111).block.steps,PrimeHeightJob r (job 111) s :=
  oddGroup pe ctx (job 111) PairBank.p117 (27384890333333333333333383543/120311360000000000000000208000) (655/9672) (22158501/250000000) PairBank.p117_check rfl (by decide +kernel) rfl (by rw [show ((27384890333333333333333383543/120311360000000000000000208000):ℚ)/(655/9672)=(848931600333333333333334889833/252576733333333333333333770000) by decide +kernel];exact Quotes.q9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p112 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 112).block.steps,PrimeHeightJob r (job 112) s :=
  oddGroup pe ctx (job 112) PairBank.p118 (16760131666666666666666697587/80207573333333333333333472000) (655/9672) (19760263/125000000) PairBank.p118_check rfl (by decide +kernel) rfl (by rw [show ((16760131666666666666666697587/80207573333333333333333472000):ℚ)/(655/9672)=(519564081666666666666667625197/168384488888888888888889180000) by decide +kernel];exact Quotes.q5) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
end K1Next.SmoothPrices.Row1.Head108

namespace K1Next.SmoothPrices.Row2.Head108
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28 PairBank
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem p110 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 110).block.steps,PrimeHeightJob r (job 110) s :=
  oddGroup pe ctx (job 110) PairBank.p116 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) (2014121/20000000) PairBank.p116_check rfl (by decide +kernel) rfl (by rw [show ((59721902333333333333333442211/240622720000000000000000416000):ℚ)/(131/1742)=(4001367456333333333333340628137/1212368320000000000000002096000) by decide +kernel];exact Quotes.q7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 111).block.steps,PrimeHeightJob r (job 111) s :=
  oddFree pe ctx (job 111) (27384890333333333333333383543/120311360000000000000000208000) (13/200) (13152157/200000000) (by decide +kernel) rfl (by rw [show ((27384890333333333333333383543/120311360000000000000000208000):ℚ)/(13/200)=(27384890333333333333333383543/7820238400000000000000013520) by decide +kernel];exact Quotes.q10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p112 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 112).block.steps,PrimeHeightJob r (job 112) s :=
  oddFree pe ctx (job 112) (16760131666666666666666697587/80207573333333333333333472000) (13/200) (30137517/250000000) (by decide +kernel) rfl (by rw [show ((16760131666666666666666697587/80207573333333333333333472000):ℚ)/(13/200)=(16760131666666666666666697587/5213492266666666666666675680) by decide +kernel];exact Quotes.q6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p113 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 113).block.steps,PrimeHeightJob r (job 113) s :=
  oddFree pe ctx (job 113) (11794804333333333333333355209/60155680000000000000000104000) (13/200) (91395429/500000000) (by decide +kernel) rfl (by rw [show ((11794804333333333333333355209/60155680000000000000000104000):ℚ)/(13/200)=(11794804333333333333333355209/3910119200000000000000006760) by decide +kernel];exact Quotes.q3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
end K1Next.SmoothPrices.Row2.Head108

namespace K1Next.SmoothPrices.Row3.Head108
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28 PairBank
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem p110 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 110).block.steps,PrimeHeightJob r (job 110) s :=
  oddGroup pe ctx (job 110) PairBank.p116 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) (2014121/20000000) PairBank.p116_check rfl (by decide +kernel) rfl (by rw [show ((59721902333333333333333442211/240622720000000000000000416000):ℚ)/(131/1742)=(4001367456333333333333340628137/1212368320000000000000002096000) by decide +kernel];exact Quotes.q7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 111).block.steps,PrimeHeightJob r (job 111) s :=
  oddFree pe ctx (job 111) (27384890333333333333333383543/120311360000000000000000208000) (13/200) (13152157/200000000) (by decide +kernel) rfl (by rw [show ((27384890333333333333333383543/120311360000000000000000208000):ℚ)/(13/200)=(27384890333333333333333383543/7820238400000000000000013520) by decide +kernel];exact Quotes.q10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p112 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 112).block.steps,PrimeHeightJob r (job 112) s :=
  oddFree pe ctx (job 112) (16760131666666666666666697587/80207573333333333333333472000) (13/200) (30137517/250000000) (by decide +kernel) rfl (by rw [show ((16760131666666666666666697587/80207573333333333333333472000):ℚ)/(13/200)=(16760131666666666666666697587/5213492266666666666666675680) by decide +kernel];exact Quotes.q6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p113 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 113).block.steps,PrimeHeightJob r (job 113) s :=
  oddFree pe ctx (job 113) (11794804333333333333333355209/60155680000000000000000104000) (13/200) (91395429/500000000) (by decide +kernel) rfl (by rw [show ((11794804333333333333333355209/60155680000000000000000104000):ℚ)/(13/200)=(11794804333333333333333355209/3910119200000000000000006760) by decide +kernel];exact Quotes.q3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
end K1Next.SmoothPrices.Row3.Head108

namespace K1Next.SmoothPrices.Row4.Head108
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28 PairBank
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem p110 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 110).block.steps,PrimeHeightJob r (job 110) s :=
  oddGroup pe ctx (job 110) PairBank.p116 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) (2014121/20000000) PairBank.p116_check rfl (by decide +kernel) rfl (by rw [show ((59721902333333333333333442211/240622720000000000000000416000):ℚ)/(131/1742)=(4001367456333333333333340628137/1212368320000000000000002096000) by decide +kernel];exact Quotes.q7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 111).block.steps,PrimeHeightJob r (job 111) s :=
  oddFree pe ctx (job 111) (27384890333333333333333383543/120311360000000000000000208000) (13/200) (13152157/200000000) (by decide +kernel) rfl (by rw [show ((27384890333333333333333383543/120311360000000000000000208000):ℚ)/(13/200)=(27384890333333333333333383543/7820238400000000000000013520) by decide +kernel];exact Quotes.q10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p112 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 112).block.steps,PrimeHeightJob r (job 112) s :=
  oddFree pe ctx (job 112) (16760131666666666666666697587/80207573333333333333333472000) (13/200) (30137517/250000000) (by decide +kernel) rfl (by rw [show ((16760131666666666666666697587/80207573333333333333333472000):ℚ)/(13/200)=(16760131666666666666666697587/5213492266666666666666675680) by decide +kernel];exact Quotes.q6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p113 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 113).block.steps,PrimeHeightJob r (job 113) s :=
  oddFree pe ctx (job 113) (11794804333333333333333355209/60155680000000000000000104000) (13/200) (91395429/500000000) (by decide +kernel) rfl (by rw [show ((11794804333333333333333355209/60155680000000000000000104000):ℚ)/(13/200)=(11794804333333333333333355209/3910119200000000000000006760) by decide +kernel];exact Quotes.q3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
end K1Next.SmoothPrices.Row4.Head108

namespace K1Next.SmoothPrices.Row5.Head108
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28 PairBank
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
theorem p110 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 110).block.steps,PrimeHeightJob r (job 110) s :=
  oddGroup pe ctx (job 110) PairBank.p116 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) (2014121/20000000) PairBank.p116_check rfl (by decide +kernel) rfl (by rw [show ((59721902333333333333333442211/240622720000000000000000416000):ℚ)/(131/1742)=(4001367456333333333333340628137/1212368320000000000000002096000) by decide +kernel];exact Quotes.q7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p111 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 111).block.steps,PrimeHeightJob r (job 111) s :=
  oddFree pe ctx (job 111) (27384890333333333333333383543/120311360000000000000000208000) (13/200) (13152157/200000000) (by decide +kernel) rfl (by rw [show ((27384890333333333333333383543/120311360000000000000000208000):ℚ)/(13/200)=(27384890333333333333333383543/7820238400000000000000013520) by decide +kernel];exact Quotes.q10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p112 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 112).block.steps,PrimeHeightJob r (job 112) s :=
  oddFree pe ctx (job 112) (16760131666666666666666697587/80207573333333333333333472000) (13/200) (30137517/250000000) (by decide +kernel) rfl (by rw [show ((16760131666666666666666697587/80207573333333333333333472000):ℚ)/(13/200)=(16760131666666666666666697587/5213492266666666666666675680) by decide +kernel];exact Quotes.q6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p113 (pe : LegendreInputs.PrimeEstimates) : ∀s∈(job 113).block.steps,PrimeHeightJob r (job 113) s :=
  oddFree pe ctx (job 113) (11794804333333333333333355209/60155680000000000000000104000) (13/200) (91395429/500000000) (by decide +kernel) rfl (by rw [show ((11794804333333333333333355209/60155680000000000000000104000):ℚ)/(13/200)=(11794804333333333333333355209/3910119200000000000000006760) by decide +kernel];exact Quotes.q3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
end K1Next.SmoothPrices.Row5.Head108
