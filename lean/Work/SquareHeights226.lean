import SmoothFullFee
import PrimeUnits
namespace ClosedCusp.SquareHeights
open LegendreP2.Skeleton LegendreP2.Proofs G28 SmoothFee
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
private theorem valid : OnRow Block16.row (fun n => (Block16.row.kernel n).Valid) :=
  fun n hn h => (G21.band_geometry Block16.row n hn h (by decide +kernel) Block16.row_degree).1
private def witness16 : FullFee := ⟨(3346574833333333333333339139/12031136000000000000000020800), (11232943/1000000000), (1089643/100000), (34202/3125)⟩
private theorem check16 : witness16.check Block16.row 228 job226_16.block.steps = true := by decide +kernel
theorem block16 (s : AbelStep) (hs : s ∈ job226_16.block.steps) : PrimeHeightJob Block16.row job226_16 s :=
  fullFee_sound _ _ _ witness16 rfl check16 valid s hs
private def witness17 : FullFee := ⟨(4335027433333333333333340857/16041514666666666666666694400), (11232261/1000000000), (264653/25000), (33228/3125)⟩
private theorem check17 : witness17.check Block16.row 228 job226_17.block.steps = true := by decide +kernel
theorem block17 (s : AbelStep) (hs : s ∈ job226_17.block.steps) : PrimeHeightJob Block16.row job226_17 s :=
  fullFee_sound _ _ _ witness17 rfl check17 valid s hs
private def witness18 : FullFee := ⟨(6288795833333333333333344253/24062272000000000000000041600), (11231197/1000000000), (511907/50000), (128543/12500)⟩
private theorem check18 : witness18.check Block16.row 228 job226_18.block.steps = true := by decide +kernel
theorem block18 (s : AbelStep) (hs : s ∈ job226_18.block.steps) : PrimeHeightJob Block16.row job226_18 s :=
  fullFee_sound _ _ _ witness18 rfl check18 valid s hs
private def witness19 : FullFee := ⟨(304137598765432098765432627/1188260345679012345679014400), (11230343/1000000000), (1002649/100000), (201417/20000)⟩
private theorem check19 : witness19.check Block16.row 228 job226_19.block.steps = true := by decide +kernel
theorem block19 (s : AbelStep) (hs : s ∈ job226_19.block.steps) : PrimeHeightJob Block16.row job226_19 s :=
  fullFee_sound _ _ _ witness19 rfl check19 valid s hs
private def witness20 : FullFee := ⟨(12057553833333333333333354281/48124544000000000000000083200), (1403661/125000000), (981483/100000), (492913/50000)⟩
private theorem check20 : witness20.check Block16.row 228 job226_20.block.steps = true := by decide +kernel
theorem block20 (s : AbelStep) (hs : s ∈ job226_20.block.steps) : PrimeHeightJob Block16.row job226_20 s :=
  fullFee_sound _ _ _ witness20 rfl check20 valid s hs
private def witness21 : FullFee := ⟨(187200445166666666666666992021/769992704000000000000001331200), (561371/50000000), (952381/100000), (191319/20000)⟩
private theorem check21 : witness21.check Block16.row 228 job226_21.block.steps = true := by decide +kernel
theorem block21 (s : AbelStep) (hs : s ∈ job226_21.block.steps) : PrimeHeightJob Block16.row job226_21 s :=
  fullFee_sound _ _ _ witness21 rfl check21 valid s hs
private def witness22 : FullFee := ⟨(6779264537037037037037048823/28518248296296296296296345600), (11225677/1000000000), (186243/20000), (116917/12500)⟩
private theorem check22 : witness22.check Block16.row 228 job226_22.block.steps = true := by decide +kernel
theorem block22 (s : AbelStep) (hs : s ∈ job226_22.block.steps) : PrimeHeightJob Block16.row job226_22 s :=
  fullFee_sound _ _ _ witness22 rfl check22 valid s hs
private def witness23 : FullFee := ⟨(178879839833333333333333644421/769992704000000000000001331200), (5611761/500000000), (18201/2000), (228519/25000)⟩
private theorem check23 : witness23.check Block16.row 228 job226_23.block.steps = true := by decide +kernel
theorem block23 (s : AbelStep) (hs : s ∈ job226_23.block.steps) : PrimeHeightJob Block16.row job226_23 s :=
  fullFee_sound _ _ _ witness23 rfl check23 valid s hs
private def witness24 : FullFee := ⟨(56958889233333333333333432427/256664234666666666666667110400), (2243569/200000000), (434667/50000), (43659/5000)⟩
private theorem check24 : witness24.check Block16.row 228 job226_24.block.steps = true := by decide +kernel
theorem block24 (s : AbelStep) (hs : s ∈ job226_24.block.steps) : PrimeHeightJob Block16.row job226_24 s :=
  fullFee_sound _ _ _ witness24 rfl check24 valid s hs
private def witness25 : FullFee := ⟨(168796516366666666666666960381/769992704000000000000001331200), (224319/20000000), (858751/100000), (862551/100000)⟩
private theorem check25 : witness25.check Block16.row 228 job226_25.block.steps = true := by decide +kernel
theorem block25 (s : AbelStep) (hs : s ∈ job226_25.block.steps) : PrimeHeightJob Block16.row job226_25 s :=
  fullFee_sound _ _ _ witness25 rfl check25 valid s hs
private def witness26 : FullFee := ⟨(166716365033333333333333623481/769992704000000000000001331200), (2803461/250000000), (106021/12500), (851921/100000)⟩
private theorem check26 : witness26.check Block16.row 228 job226_26.block.steps = true := by decide +kernel
theorem block26 (s : AbelStep) (hs : s ∈ job226_26.block.steps) : PrimeHeightJob Block16.row job226_26 s :=
  fullFee_sound _ _ _ witness26 rfl check26 valid s hs
private def witness27 : FullFee := ⟨(54878737900000000000000095527/256664234666666666666667110400), (5605751/500000000), (167517/20000), (841291/100000)⟩
private theorem check27 : witness27.check Block16.row 228 job226_27.block.steps = true := by decide +kernel
theorem block27 (s : AbelStep) (hs : s ∈ job226_27.block.steps) : PrimeHeightJob Block16.row job226_27 s :=
  fullFee_sound _ _ _ witness27 rfl check27 valid s hs
private def witness28 : FullFee := ⟨(162556062366666666666666949681/769992704000000000000001331200), (112089/10000000), (827003/100000), (415331/50000)⟩
private theorem check28 : witness28.check Block16.row 228 job226_28.block.steps = true := by decide +kernel
theorem block28 (s : AbelStep) (hs : s ∈ job226_28.block.steps) : PrimeHeightJob Block16.row job226_28 s :=
  fullFee_sound _ _ _ witness28 rfl check28 valid s hs
private def witness30 : FullFee := ⟨(153512814566666666666666934091/769992704000000000000001331200), (5596879/500000000), (156199/20000), (784451/100000)⟩
private theorem check30 : witness30.check Block16.row 228 job226_30.block.steps = true := by decide +kernel
theorem block30 (s : AbelStep) (hs : s ∈ job226_30.block.steps) : PrimeHeightJob Block16.row job226_30 s :=
  fullFee_sound _ _ _ witness30 rfl check30 valid s hs
def covered : List BlockJob := [job226_16, job226_17, job226_18, job226_19, job226_20, job226_21, job226_22, job226_23, job226_24, job226_25, job226_26, job226_27, job226_28, job226_30]
theorem actual (j : BlockJob) (hj : j ∈ covered) (s : AbelStep) (hs : s ∈ j.block.steps) : PrimeHeightJob Block16.row j s := by
  simp only [covered,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block16 s hs
  · exact block17 s hs
  · exact block18 s hs
  · exact block19 s hs
  · exact block20 s hs
  · exact block21 s hs
  · exact block22 s hs
  · exact block23 s hs
  · exact block24 s hs
  · exact block25 s hs
  · exact block26 s hs
  · exact block27 s hs
  · exact block28 s hs
  · exact block30 s hs
theorem count : (covered.map (fun j => j.block.steps.length)).sum = 503 := rfl
#print axioms actual
#print axioms count
end ClosedCusp.SquareHeights
