import SmoothPrices.S8All325
import SmoothPrices.S8Osc325Swap15
import SmoothPrices.S8Osc325Swap27
import SmoothPrices.S8Osc325Swap39
import SmoothPrices.S8Osc325Ge52
import SmoothPrices.S8Osc325Ge67
import SmoothPrices.S8Osc325Ge82
import SmoothPrices.S8Osc325Ge97
import SmoothPrices.S8Osc325Straight100
namespace K1Next.SmoothPrices.S8Row325
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def squareSlots : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106]
private theorem covers : ∀ k:Fin original.jobs.length,Uniform.square original.jobs[k.val]=true → k.val∈squareSlots := by decide +kernel
private theorem slot (pe : LegendreInputs.PrimeEstimates) (j:ℕ) (mem:j∈squareSlots) (b:BlockJob) (hb:original.jobs[j]?=some b) : S8Credit.SquareOsc r fee b := by
  simp only [squareSlots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have same : ClosedCusp.ActualS8Row325.job15=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J15.paid pe
  · have same : ClosedCusp.ActualS8Row325.job16=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J16.paid pe
  · have same : ClosedCusp.ActualS8Row325.job17=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J17.paid pe
  · have same : ClosedCusp.ActualS8Row325.job18=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J18.paid pe
  · have same : ClosedCusp.ActualS8Row325.job19=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J19.paid pe
  · have same : ClosedCusp.ActualS8Row325.job20=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J20.paid pe
  · have same : ClosedCusp.ActualS8Row325.job21=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J21.paid pe
  · have same : ClosedCusp.ActualS8Row325.job22=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J22.paid pe
  · have same : ClosedCusp.ActualS8Row325.job23=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J23.paid pe
  · have same : ClosedCusp.ActualS8Row325.job24=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J24.paid pe
  · have same : ClosedCusp.ActualS8Row325.job25=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J25.paid pe
  · have same : ClosedCusp.ActualS8Row325.job26=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J26.paid pe
  · have same : ClosedCusp.ActualS8Row325.job27=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J27.paid pe
  · have same : ClosedCusp.ActualS8Row325.job28=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J28.paid pe
  · have same : ClosedCusp.ActualS8Row325.job29=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J29.paid pe
  · have same : ClosedCusp.ActualS8Row325.job30=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J30.paid pe
  · have same : ClosedCusp.ActualS8Row325.job31=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J31.paid pe
  · have same : ClosedCusp.ActualS8Row325.job32=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J32.paid pe
  · have same : ClosedCusp.ActualS8Row325.job33=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J33.paid pe
  · have same : ClosedCusp.ActualS8Row325.job34=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J34.paid pe
  · have same : ClosedCusp.ActualS8Row325.job35=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J35.paid pe
  · have same : ClosedCusp.ActualS8Row325.job36=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J36.paid pe
  · have same : ClosedCusp.ActualS8Row325.job37=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J37.paid pe
  · have same : ClosedCusp.ActualS8Row325.job38=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J38.paid pe
  · have same : ClosedCusp.ActualS8Row325.job39=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J39.paid pe
  · have same : ClosedCusp.ActualS8Row325.job40=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J40.paid pe
  · have same : ClosedCusp.ActualS8Row325.job41=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J41.paid pe
  · have same : ClosedCusp.ActualS8Row325.job42=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J42.paid pe
  · have same : ClosedCusp.ActualS8Row325.job43=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J43.paid pe
  · have same : ClosedCusp.ActualS8Row325.job44=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J44.paid pe
  · have same : ClosedCusp.ActualS8Row325.job45=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J45.paid pe
  · have same : ClosedCusp.ActualS8Row325.job46=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J46.paid pe
  · have same : ClosedCusp.ActualS8Row325.job47=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J47.paid pe
  · have same : ClosedCusp.ActualS8Row325.job48=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J48.paid pe
  · have same : ClosedCusp.ActualS8Row325.job49=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J49.paid pe
  · have same : ClosedCusp.ActualS8Row325.job52=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J52.paid pe
  · have same : ClosedCusp.ActualS8Row325.job53=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J53.paid pe
  · have same : ClosedCusp.ActualS8Row325.job54=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J54.paid pe
  · have same : ClosedCusp.ActualS8Row325.job55=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J55.paid pe
  · have same : ClosedCusp.ActualS8Row325.job56=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J56.paid pe
  · have same : ClosedCusp.ActualS8Row325.job57=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J57.paid pe
  · have same : ClosedCusp.ActualS8Row325.job58=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J58.paid pe
  · have same : ClosedCusp.ActualS8Row325.job59=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J59.paid pe
  · have same : ClosedCusp.ActualS8Row325.job60=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J60.paid pe
  · have same : ClosedCusp.ActualS8Row325.job61=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J61.paid pe
  · have same : ClosedCusp.ActualS8Row325.job62=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J62.paid pe
  · have same : ClosedCusp.ActualS8Row325.job63=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J63.paid pe
  · have same : ClosedCusp.ActualS8Row325.job64=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J64.paid pe
  · have same : ClosedCusp.ActualS8Row325.job65=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J65.paid pe
  · have same : ClosedCusp.ActualS8Row325.job66=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J66.paid pe
  · have same : ClosedCusp.ActualS8Row325.job67=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J67.paid pe
  · have same : ClosedCusp.ActualS8Row325.job68=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J68.paid pe
  · have same : ClosedCusp.ActualS8Row325.job69=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J69.paid pe
  · have same : ClosedCusp.ActualS8Row325.job70=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J70.paid pe
  · have same : ClosedCusp.ActualS8Row325.job71=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J71.paid pe
  · have same : ClosedCusp.ActualS8Row325.job72=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J72.paid pe
  · have same : ClosedCusp.ActualS8Row325.job73=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J73.paid pe
  · have same : ClosedCusp.ActualS8Row325.job74=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J74.paid pe
  · have same : ClosedCusp.ActualS8Row325.job75=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J75.paid pe
  · have same : ClosedCusp.ActualS8Row325.job76=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J76.paid pe
  · have same : ClosedCusp.ActualS8Row325.job77=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J77.paid pe
  · have same : ClosedCusp.ActualS8Row325.job78=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J78.paid pe
  · have same : ClosedCusp.ActualS8Row325.job79=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J79.paid pe
  · have same : ClosedCusp.ActualS8Row325.job80=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J80.paid pe
  · have same : ClosedCusp.ActualS8Row325.job81=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J81.paid pe
  · have same : ClosedCusp.ActualS8Row325.job82=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J82.paid pe
  · have same : ClosedCusp.ActualS8Row325.job83=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J83.paid pe
  · have same : ClosedCusp.ActualS8Row325.job84=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J84.paid pe
  · have same : ClosedCusp.ActualS8Row325.job85=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J85.paid pe
  · have same : ClosedCusp.ActualS8Row325.job86=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J86.paid pe
  · have same : ClosedCusp.ActualS8Row325.job87=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J87.paid pe
  · have same : ClosedCusp.ActualS8Row325.job88=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J88.paid pe
  · have same : ClosedCusp.ActualS8Row325.job89=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J89.paid pe
  · have same : ClosedCusp.ActualS8Row325.job90=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J90.paid pe
  · have same : ClosedCusp.ActualS8Row325.job91=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J91.paid pe
  · have same : ClosedCusp.ActualS8Row325.job92=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J92.paid pe
  · have same : ClosedCusp.ActualS8Row325.job93=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J93.paid pe
  · have same : ClosedCusp.ActualS8Row325.job94=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J94.paid pe
  · have same : ClosedCusp.ActualS8Row325.job95=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J95.paid pe
  · have same : ClosedCusp.ActualS8Row325.job96=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J96.paid pe
  · have same : ClosedCusp.ActualS8Row325.job97=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J97.paid pe
  · have same : ClosedCusp.ActualS8Row325.job98=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J98.paid pe
  · have same : ClosedCusp.ActualS8Row325.job99=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J99.paid pe
  · have same : ClosedCusp.ActualS8Row325.job100=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J100.paid pe
  · have same : ClosedCusp.ActualS8Row325.job101=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J101.paid pe
  · have same : ClosedCusp.ActualS8Row325.job102=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J102.paid pe
  · have same : ClosedCusp.ActualS8Row325.job103=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J103.paid pe
  · have same : ClosedCusp.ActualS8Row325.job104=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J104.paid pe
  · have same : ClosedCusp.ActualS8Row325.job105=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J105.paid pe
  · have same : ClosedCusp.ActualS8Row325.job106=b := Option.some.inj hb
    exact same ▸ PrimeAlternative.SmoothSquares.S8Fund325.J106.paid pe
theorem squareOscillations (pe : LegendreInputs.PrimeEstimates) : Squares := by
  intro j b hb sq
  obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hb
  apply slot pe j _ b hb
  apply covers ⟨j,len⟩
  rw [List.getElem?_eq_getElem len] at hb;cases hb;exact sq
theorem paid (pe : LegendreInputs.PrimeEstimates) : ClosedCusp.GrantRows.RowGoal r := rowGoal pe (squareOscillations pe)
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (lo : 325≤logX n) (hi : logX n≤339) : Good n := by
  apply ClosedCusp.GrantRows.good pe r (ClosedCusp.S8RowBasis.mem 53) (paid pe) n hn
  change (325:ℝ)≤logX n ∧ ∀h:ℚ,some (339:ℚ)=some h → logX n≤(h:ℝ)
  exact ⟨lo,by intro h eq;cases eq;exact_mod_cast hi⟩
#print axioms squareOscillations
#print axioms paid
#print axioms good
end
end K1Next.SmoothPrices.S8Row325
