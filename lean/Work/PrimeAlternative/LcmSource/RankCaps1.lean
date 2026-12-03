import PrimeAlternative.LcmSource.RankSchedule
import LegendreP2.Proofs.H28.RankMeans
import PrimeAlternative.LcmSource.RankSmallPrefixes
import PrimeAlternative.LcmSource.RankinProduct1
import PrimeAlternative.LcmSource.RankinWeights1
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def smallRoot : ℕ → ℚ
  | 2 => (1/2)
  | 3 => (183251937963/549755813888)
  | 5 => (54975581389/274877906944)
  | 7 => (157073089683/1099511627776)
  | _ => 0
private theorem smallOK : ∀ p ∈ (210:ℕ).primeFactors, 0 ≤ smallRoot p ∧ 1 ≤ p*(smallRoot p)^1 := by decide +kernel
theorem rankMarked1Bin0 : RankMarked 1 2 (rankMeans 1 0) := by
  intro R C N J r np axis
  rw [show rankMeans 1 0 = (470503441165/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 2 smallRoot rankWeight1Bin0 (rankCoprimeCap 0) 470503441165
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin0_bound
    (rankCoprimeCap_sound 0 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (470503441165/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin0
theorem rankMarked1Bin1 : RankMarked 1 4 (rankMeans 1 1) := by
  intro R C N J r np axis
  rw [show rankMeans 1 1 = (846669289154/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 4 smallRoot rankWeight1Bin1 (rankCoprimeCap 1) 846669289154
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin1_bound
    (rankCoprimeCap_sound 1 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (846669289154/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin1
theorem rankMarked1Bin2 : RankMarked 1 8 (rankMeans 1 2) := by
  intro R C N J r np axis
  rw [show rankMeans 1 2 = (1253593579521/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 8 smallRoot rankWeight1Bin2 (rankCoprimeCap 2) 1253593579521
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin2_bound
    (rankCoprimeCap_sound 2 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (1253593579521/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin2
theorem rankMarked1Bin3 : RankMarked 1 16 (rankMeans 1 3) := by
  intro R C N J r np axis
  rw [show rankMeans 1 3 = (1668437212942/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 16 smallRoot rankWeight1Bin3 (rankCoprimeCap 3) 1668437212942
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin3_bound
    (rankCoprimeCap_sound 3 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (1668437212942/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin3
theorem rankMarked1Bin4 : RankMarked 1 32 (rankMeans 1 4) := by
  intro R C N J r np axis
  rw [show rankMeans 1 4 = (2181155034843/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 32 smallRoot rankWeight1Bin4 (rankCoprimeCap 4) 2181155034843
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin4_bound
    (rankCoprimeCap_sound 4 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (2181155034843/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin4
theorem rankMarked1Bin5 : RankMarked 1 64 (rankMeans 1 5) := by
  intro R C N J r np axis
  rw [show rankMeans 1 5 = (2807537088203/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 64 smallRoot rankWeight1Bin5 (rankCoprimeCap 5) 2807537088203
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin5_bound
    (rankCoprimeCap_sound 5 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (2807537088203/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin5
theorem rankMarked1Bin6 : RankMarked 1 128 (rankMeans 1 6) := by
  intro R C N J r np axis
  rw [show rankMeans 1 6 = (3518823629466/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 128 smallRoot rankWeight1Bin6 (rankCoprimeCap 6) 3518823629466
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin6_bound
    (rankCoprimeCap_sound 6 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (3518823629466/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin6
theorem rankMarked1Bin7 : RankMarked 1 256 (rankMeans 1 7) := by
  intro R C N J r np axis
  rw [show rankMeans 1 7 = (4298395939189/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 256 smallRoot rankWeight1Bin7 (rankCoprimeCap 7) 4298395939189
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin7_bound
    (rankCoprimeCap_sound 7 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (4298395939189/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin7
theorem rankMarked1Bin8 : RankMarked 1 512 (rankMeans 1 8) := by
  intro R C N J r np axis
  rw [show rankMeans 1 8 = (5151556821202/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 512 smallRoot rankWeight1Bin8 (rankCoprimeCap 8) 5151556821202
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin8_bound
    (rankCoprimeCap_sound 8 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (5151556821202/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin8
theorem rankMarked1Bin9 : RankMarked 1 1024 (rankMeans 1 9) := by
  intro R C N J r np axis
  rw [show rankMeans 1 9 = (6067874170733/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 1024 smallRoot rankWeight1Bin9 (rankCoprimeCap 9) 6067874170733
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin9_bound
    (rankCoprimeCap_sound 9 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (6067874170733/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin9
theorem rankMarked1Bin10 : RankMarked 1 2048 (rankMeans 1 10) := by
  intro R C N J r np axis
  rw [show rankMeans 1 10 = (7068457102008/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 2048 smallRoot rankWeight1Bin10 (rankCoprimeCap 10) 7068457102008
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin10_bound
    (rankCoprimeCap_sound 10 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (7068457102008/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin10
theorem rankMarked1Bin11 : RankMarked 1 4096 (rankMeans 1 11) := by
  intro R C N J r np axis
  rw [show rankMeans 1 11 = (8144605099251/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankPrefixReceipt 1 4096 smallRoot rankWeight1Bin11 (rankCoprimeCap 11) 8144605099251
    (by decide) (by decide) smallOK (by decide +kernel) rankWeight1Bin11_bound
    (rankCoprimeCap_sound 11 (by decide)) (by decide +kernel) R C r N np J axis).trans
      (applyRankEuler 1 N (8144605099251/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankMarked1Bin11
theorem rankPlain1 : RankPlain 1 (rankMeans 1 12) := by
  intro R C N J np axis u
  rw [show rankMeans 1 12 = (79409173118/axisScale)*(599/500) by norm_num [rankMeans,axisScale]]
  exact (rankUnitReceipt 1 smallRoot rankWeight1Bin12 79409173118 (by decide) (by decide)
    smallOK (by decide +kernel) rankWeight1Bin12_bound (by decide +kernel) R C N np J axis u).trans
      (applyRankEuler 1 N (79409173118/axisScale) (599/500) np (by norm_num [axisScale]) rankProduct1)
#print axioms rankPlain1
end
end LegendreP2.Proofs.H28
