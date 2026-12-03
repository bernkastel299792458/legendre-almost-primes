import PrimeAlternative.LcmSource.RankSchedule
import LegendreP2.Proofs.H28.RankMeans
import PrimeAlternative.LcmSource.RankSmallPrefixes
import PrimeAlternative.LcmSource.RankinProduct2
import PrimeAlternative.LcmSource.RankinWeights2
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def smallRoot : ℕ → ℚ
  | 2 => (388736063997/549755813888)
  | 3 => (317401667137/549755813888)
  | 5 => (1920767767/4294967296)
  | 7 => (12986760405/34359738368)
  | _ => 0
private theorem smallOK : ∀ p ∈ (210:ℕ).primeFactors, 0 ≤ smallRoot p ∧ 1 ≤ p*(smallRoot p)^2 := by decide +kernel
theorem rankMarked2Bin0 : RankMarked 2 2 (rankMeans 2 0) := by
  intro R C N J r np axis
  rw [show rankMeans 2 0 = (592725621085/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 2 smallRoot rankWeight2Bin0 (rankCoprimeCap 0) 592725621085
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin0_bound
    (rankCoprimeCap_sound 0 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (592725621085/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin0
theorem rankMarked2Bin1 : RankMarked 2 4 (rankMeans 2 1) := by
  intro R C N J r np axis
  rw [show rankMeans 2 1 = (995888222181/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 4 smallRoot rankWeight2Bin1 (rankCoprimeCap 1) 995888222181
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin1_bound
    (rankCoprimeCap_sound 1 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (995888222181/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin1
theorem rankMarked2Bin2 : RankMarked 2 8 (rankMeans 2 2) := by
  intro R C N J r np axis
  rw [show rankMeans 2 2 = (1466862996456/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 8 smallRoot rankWeight2Bin2 (rankCoprimeCap 2) 1466862996456
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin2_bound
    (rankCoprimeCap_sound 2 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (1466862996456/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin2
theorem rankMarked2Bin3 : RankMarked 2 16 (rankMeans 2 3) := by
  intro R C N J r np axis
  rw [show rankMeans 2 3 = (1962791587749/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 16 smallRoot rankWeight2Bin3 (rankCoprimeCap 3) 1962791587749
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin3_bound
    (rankCoprimeCap_sound 3 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (1962791587749/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin3
theorem rankMarked2Bin4 : RankMarked 2 32 (rankMeans 2 4) := by
  intro R C N J r np axis
  rw [show rankMeans 2 4 = (2609969227799/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 32 smallRoot rankWeight2Bin4 (rankCoprimeCap 4) 2609969227799
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin4_bound
    (rankCoprimeCap_sound 4 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (2609969227799/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin4
theorem rankMarked2Bin5 : RankMarked 2 64 (rankMeans 2 5) := by
  intro R C N J r np axis
  rw [show rankMeans 2 5 = (3299118588978/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 64 smallRoot rankWeight2Bin5 (rankCoprimeCap 5) 3299118588978
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin5_bound
    (rankCoprimeCap_sound 5 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (3299118588978/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin5
theorem rankMarked2Bin6 : RankMarked 2 128 (rankMeans 2 6) := by
  intro R C N J r np axis
  rw [show rankMeans 2 6 = (4104216236574/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 128 smallRoot rankWeight2Bin6 (rankCoprimeCap 6) 4104216236574
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin6_bound
    (rankCoprimeCap_sound 6 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (4104216236574/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin6
theorem rankMarked2Bin7 : RankMarked 2 256 (rankMeans 2 7) := by
  intro R C N J r np axis
  rw [show rankMeans 2 7 = (5002355919774/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 256 smallRoot rankWeight2Bin7 (rankCoprimeCap 7) 5002355919774
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin7_bound
    (rankCoprimeCap_sound 7 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (5002355919774/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin7
theorem rankMarked2Bin8 : RankMarked 2 512 (rankMeans 2 8) := by
  intro R C N J r np axis
  rw [show rankMeans 2 8 = (5963776981713/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 512 smallRoot rankWeight2Bin8 (rankCoprimeCap 8) 5963776981713
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin8_bound
    (rankCoprimeCap_sound 8 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (5963776981713/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin8
theorem rankMarked2Bin9 : RankMarked 2 1024 (rankMeans 2 9) := by
  intro R C N J r np axis
  rw [show rankMeans 2 9 = (7002853918844/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 1024 smallRoot rankWeight2Bin9 (rankCoprimeCap 9) 7002853918844
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin9_bound
    (rankCoprimeCap_sound 9 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (7002853918844/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin9
theorem rankMarked2Bin10 : RankMarked 2 2048 (rankMeans 2 10) := by
  intro R C N J r np axis
  rw [show rankMeans 2 10 = (8145780433135/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 2048 smallRoot rankWeight2Bin10 (rankCoprimeCap 10) 8145780433135
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin10_bound
    (rankCoprimeCap_sound 10 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (8145780433135/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin10
theorem rankMarked2Bin11 : RankMarked 2 4096 (rankMeans 2 11) := by
  intro R C N J r np axis
  rw [show rankMeans 2 11 = (9379073880322/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 2 4096 smallRoot rankWeight2Bin11 (rankCoprimeCap 11) 9379073880322
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight2Bin11_bound
    (rankCoprimeCap_sound 11 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 2 N (9379073880322/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankMarked2Bin11
theorem rankPlain2 : RankPlain 2 (rankMeans 2 12) := by
  intro R C N J np axis u
  rw [show rankMeans 2 12 = (90380763815/axisScale)*(71/50) by norm_num [rankMeans,axisScale]]
  exact (rankUnitReceipt 2 smallRoot rankWeight2Bin12 90380763815 (by decide) (by decide)
    smallOK (by decide +kernel) rankWeight2Bin12_bound (by decide +kernel) R C N np J axis u).trans
      (applyRankEuler 2 N (90380763815/axisScale) (71/50) np (by norm_num [axisScale]) rankProduct2)
#print axioms rankPlain2
end
end LegendreP2.Proofs.H28
