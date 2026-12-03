import PrimeAlternative.LcmSource.RankSchedule
import LegendreP2.Proofs.H28.RankMeans
import PrimeAlternative.LcmSource.RankSmallPrefixes
import PrimeAlternative.LcmSource.RankinProduct4
import PrimeAlternative.LcmSource.RankinWeights4
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def smallRoot : ℕ → ℚ
  | 2 => (924575386327/1099511627776)
  | 3 => (417724085787/549755813888)
  | 5 => (735287741285/1099511627776)
  | 7 => (675966722789/1099511627776)
  | _ => 0
private theorem smallOK : ∀ p ∈ (210:ℕ).primeFactors, 0 ≤ smallRoot p ∧ 1 ≤ p*(smallRoot p)^4 := by decide +kernel
theorem rankMarked4Bin0 : RankMarked 4 2 (rankMeans 4 0) := by
  intro R C N J r np axis
  rw [show rankMeans 4 0 = (703379376645/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 2 smallRoot rankWeight4Bin0 (rankCoprimeCap 0) 703379376645
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin0_bound
    (rankCoprimeCap_sound 0 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (703379376645/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin0
theorem rankMarked4Bin1 : RankMarked 4 4 (rankMeans 4 1) := by
  intro R C N J r np axis
  rw [show rankMeans 4 1 = (1154691772668/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 4 smallRoot rankWeight4Bin1 (rankCoprimeCap 1) 1154691772668
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin1_bound
    (rankCoprimeCap_sound 1 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (1154691772668/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin1
theorem rankMarked4Bin2 : RankMarked 4 8 (rankMeans 4 2) := by
  intro R C N J r np axis
  rw [show rankMeans 4 2 = (1693995350521/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 8 smallRoot rankWeight4Bin2 (rankCoprimeCap 2) 1693995350521
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin2_bound
    (rankCoprimeCap_sound 2 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (1693995350521/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin2
theorem rankMarked4Bin3 : RankMarked 4 16 (rankMeans 4 3) := by
  intro R C N J r np axis
  rw [show rankMeans 4 3 = (2262362886581/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 16 smallRoot rankWeight4Bin3 (rankCoprimeCap 3) 2262362886581
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin3_bound
    (rankCoprimeCap_sound 3 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (2262362886581/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin3
theorem rankMarked4Bin4 : RankMarked 4 32 (rankMeans 4 4) := by
  intro R C N J r np axis
  rw [show rankMeans 4 4 = (3011087574774/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 32 smallRoot rankWeight4Bin4 (rankCoprimeCap 4) 3011087574774
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin4_bound
    (rankCoprimeCap_sound 4 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (3011087574774/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin4
theorem rankMarked4Bin5 : RankMarked 4 64 (rankMeans 4 5) := by
  intro R C N J r np axis
  rw [show rankMeans 4 5 = (3799667347103/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 64 smallRoot rankWeight4Bin5 (rankCoprimeCap 5) 3799667347103
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin5_bound
    (rankCoprimeCap_sound 5 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (3799667347103/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin5
theorem rankMarked4Bin6 : RankMarked 4 128 (rankMeans 4 6) := by
  intro R C N J r np axis
  rw [show rankMeans 4 6 = (4723626604475/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 128 smallRoot rankWeight4Bin6 (rankCoprimeCap 6) 4723626604475
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin6_bound
    (rankCoprimeCap_sound 6 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (4723626604475/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin6
theorem rankMarked4Bin7 : RankMarked 4 256 (rankMeans 4 7) := by
  intro R C N J r np axis
  rw [show rankMeans 4 7 = (5754114054589/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 256 smallRoot rankWeight4Bin7 (rankCoprimeCap 7) 5754114054589
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin7_bound
    (rankCoprimeCap_sound 7 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (5754114054589/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin7
theorem rankMarked4Bin8 : RankMarked 4 512 (rankMeans 4 8) := by
  intro R C N J r np axis
  rw [show rankMeans 4 8 = (6856521406652/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 512 smallRoot rankWeight4Bin8 (rankCoprimeCap 8) 6856521406652
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin8_bound
    (rankCoprimeCap_sound 8 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (6856521406652/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin8
theorem rankMarked4Bin9 : RankMarked 4 1024 (rankMeans 4 9) := by
  intro R C N J r np axis
  rw [show rankMeans 4 9 = (8047939946332/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 1024 smallRoot rankWeight4Bin9 (rankCoprimeCap 9) 8047939946332
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin9_bound
    (rankCoprimeCap_sound 9 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (8047939946332/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin9
theorem rankMarked4Bin10 : RankMarked 4 2048 (rankMeans 4 10) := by
  intro R C N J r np axis
  rw [show rankMeans 4 10 = (9348644619807/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 2048 smallRoot rankWeight4Bin10 (rankCoprimeCap 10) 9348644619807
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin10_bound
    (rankCoprimeCap_sound 10 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (9348644619807/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin10
theorem rankMarked4Bin11 : RankMarked 4 4096 (rankMeans 4 11) := by
  intro R C N J r np axis
  rw [show rankMeans 4 11 = (10743222602611/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 4 4096 smallRoot rankWeight4Bin11 (rankCoprimeCap 11) 10743222602611
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight4Bin11_bound
    (rankCoprimeCap_sound 11 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 4 N (10743222602611/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankMarked4Bin11
theorem rankPlain4 : RankPlain 4 (rankMeans 4 12) := by
  intro R C N J np axis u
  rw [show rankMeans 4 12 = (101118057768/axisScale)*(627/250) by norm_num [rankMeans,axisScale]]
  exact (rankUnitReceipt 4 smallRoot rankWeight4Bin12 101118057768 (by decide) (by decide)
    smallOK (by decide +kernel) rankWeight4Bin12_bound (by decide +kernel) R C N np J axis u).trans
      (applyRankEuler 4 N (101118057768/axisScale) (627/250) np (by norm_num [axisScale]) rankProduct4)
#print axioms rankPlain4
end
end LegendreP2.Proofs.H28
