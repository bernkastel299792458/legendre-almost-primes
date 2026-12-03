import PrimeAlternative.LcmSource.RankCaps1
import PrimeAlternative.LcmSource.RankCaps2
import PrimeAlternative.LcmSource.RankCaps4
namespace LegendreP2.Proofs.H28
theorem rankPlainFor (d : ℕ) (degree : d=1 ∨ d=2 ∨ d=4) :
    RankPlain d (rankMeans d 12) := by
  rcases degree with rfl|rfl|rfl
  · exact rankPlain1
  · exact rankPlain2
  · exact rankPlain4
theorem rankMarkedFor (d j : ℕ) (degree : d=1 ∨ d=2 ∨ d=4) (small : j<12) :
    RankMarked d (2^(j+1)) (rankMeans d j) := by
  rcases degree with rfl|rfl|rfl
  · interval_cases j
    · exact rankMarked1Bin0
    · exact rankMarked1Bin1
    · exact rankMarked1Bin2
    · exact rankMarked1Bin3
    · exact rankMarked1Bin4
    · exact rankMarked1Bin5
    · exact rankMarked1Bin6
    · exact rankMarked1Bin7
    · exact rankMarked1Bin8
    · exact rankMarked1Bin9
    · exact rankMarked1Bin10
    · exact rankMarked1Bin11
  · interval_cases j
    · exact rankMarked2Bin0
    · exact rankMarked2Bin1
    · exact rankMarked2Bin2
    · exact rankMarked2Bin3
    · exact rankMarked2Bin4
    · exact rankMarked2Bin5
    · exact rankMarked2Bin6
    · exact rankMarked2Bin7
    · exact rankMarked2Bin8
    · exact rankMarked2Bin9
    · exact rankMarked2Bin10
    · exact rankMarked2Bin11
  · interval_cases j
    · exact rankMarked4Bin0
    · exact rankMarked4Bin1
    · exact rankMarked4Bin2
    · exact rankMarked4Bin3
    · exact rankMarked4Bin4
    · exact rankMarked4Bin5
    · exact rankMarked4Bin6
    · exact rankMarked4Bin7
    · exact rankMarked4Bin8
    · exact rankMarked4Bin9
    · exact rankMarked4Bin10
    · exact rankMarked4Bin11
#print axioms rankPlainFor
#print axioms rankMarkedFor
end LegendreP2.Proofs.H28
