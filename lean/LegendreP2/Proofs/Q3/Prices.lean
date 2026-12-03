import LegendreP2.Proofs.H27a.RootWeights
import LegendreP2.Proofs.H27a.RootListSteps

/-! Q3 · Prime masses in half-log buckets 0–111 (S8 SMOOTH_PROOF).
Buckets 0–97 are H27a's `bucketPrice`; buckets 98–111 use the same
`splitBucket` bound (data from H27a generate_support.weights, emitted by
tasks/Q3_k1pos/scripts/gen_q3.py). -/
namespace LegendreP2.Proofs.Q3
open LegendreP2.Proofs.H27a LegendreP2.Proofs.G27

def extraMoney : Array ℕ := #[5008088431, 5007989706, 5007893291, 5007799107, 5007707080, 5007617138, 5007529212, 5007443236, 5007359149, 5007276888, 5007196397, 5007117621, 5007040505, 5006965000]

/-- Bucket price on the extended range. -/
def q3Price (j : ℕ) : ℚ := if j < 98 then bucketPrice j else (extraMoney[j-98]?.getD 0 : ℕ)/10^10

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem extraBucket98 (pe : LegendreInputs.PrimeEstimates) : BucketBound 98 (q3Price 98) :=
  fun z => (splitBucket pe (j:=98) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket99 (pe : LegendreInputs.PrimeEstimates) : BucketBound 99 (q3Price 99) :=
  fun z => (splitBucket pe (j:=99) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket100 (pe : LegendreInputs.PrimeEstimates) : BucketBound 100 (q3Price 100) :=
  fun z => (splitBucket pe (j:=100) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket101 (pe : LegendreInputs.PrimeEstimates) : BucketBound 101 (q3Price 101) :=
  fun z => (splitBucket pe (j:=101) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket102 (pe : LegendreInputs.PrimeEstimates) : BucketBound 102 (q3Price 102) :=
  fun z => (splitBucket pe (j:=102) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket103 (pe : LegendreInputs.PrimeEstimates) : BucketBound 103 (q3Price 103) :=
  fun z => (splitBucket pe (j:=103) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket104 (pe : LegendreInputs.PrimeEstimates) : BucketBound 104 (q3Price 104) :=
  fun z => (splitBucket pe (j:=104) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket105 (pe : LegendreInputs.PrimeEstimates) : BucketBound 105 (q3Price 105) :=
  fun z => (splitBucket pe (j:=105) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket106 (pe : LegendreInputs.PrimeEstimates) : BucketBound 106 (q3Price 106) :=
  fun z => (splitBucket pe (j:=106) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket107 (pe : LegendreInputs.PrimeEstimates) : BucketBound 107 (q3Price 107) :=
  fun z => (splitBucket pe (j:=107) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket108 (pe : LegendreInputs.PrimeEstimates) : BucketBound 108 (q3Price 108) :=
  fun z => (splitBucket pe (j:=108) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket109 (pe : LegendreInputs.PrimeEstimates) : BucketBound 109 (q3Price 109) :=
  fun z => (splitBucket pe (j:=109) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket110 (pe : LegendreInputs.PrimeEstimates) : BucketBound 110 (q3Price 110) :=
  fun z => (splitBucket pe (j:=110) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem extraBucket111 (pe : LegendreInputs.PrimeEstimates) : BucketBound 111 (q3Price 111) :=
  fun z => (splitBucket pe (j:=111) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem q3Prices (pe : LegendreInputs.PrimeEstimates) : ∀ j : Fin 112, BucketBound j (q3Price j) := by
  intro ⟨j, hj⟩
  by_cases h : j < 98
  · have e : q3Price j = bucketPrice j := by simp only [q3Price, h, if_true]
    rw [e]; exact allBucketPrices pe ⟨j, h⟩
  · have h2 : 98 ≤ j := by omega
    interval_cases j
    · exact extraBucket98 pe
    · exact extraBucket99 pe
    · exact extraBucket100 pe
    · exact extraBucket101 pe
    · exact extraBucket102 pe
    · exact extraBucket103 pe
    · exact extraBucket104 pe
    · exact extraBucket105 pe
    · exact extraBucket106 pe
    · exact extraBucket107 pe
    · exact extraBucket108 pe
    · exact extraBucket109 pe
    · exact extraBucket110 pe
    · exact extraBucket111 pe
end LegendreP2.Proofs.Q3
