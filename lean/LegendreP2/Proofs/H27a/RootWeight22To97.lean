import LegendreP2.Proofs.H27a.RootBucketSplit
import LegendreP2.Proofs.H27a.RootWeightData

/-! S8 SMOOTH_PROOF, prime masses in half-log buckets 22 through 97. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Proofs.G27
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem bucket22 (pe : LegendreInputs.PrimeEstimates) : BucketBound 22 (bucketPrice 22) :=
  fun z => (splitBucket pe (j:=22) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket23 (pe : LegendreInputs.PrimeEstimates) : BucketBound 23 (bucketPrice 23) :=
  fun z => (splitBucket pe (j:=23) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket24 (pe : LegendreInputs.PrimeEstimates) : BucketBound 24 (bucketPrice 24) :=
  fun z => (splitBucket pe (j:=24) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket25 (pe : LegendreInputs.PrimeEstimates) : BucketBound 25 (bucketPrice 25) :=
  fun z => (splitBucket pe (j:=25) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket26 (pe : LegendreInputs.PrimeEstimates) : BucketBound 26 (bucketPrice 26) :=
  fun z => (splitBucket pe (j:=26) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket27 (pe : LegendreInputs.PrimeEstimates) : BucketBound 27 (bucketPrice 27) :=
  fun z => (splitBucket pe (j:=27) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket28 (pe : LegendreInputs.PrimeEstimates) : BucketBound 28 (bucketPrice 28) :=
  fun z => (splitBucket pe (j:=28) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket29 (pe : LegendreInputs.PrimeEstimates) : BucketBound 29 (bucketPrice 29) :=
  fun z => (splitBucket pe (j:=29) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket30 (pe : LegendreInputs.PrimeEstimates) : BucketBound 30 (bucketPrice 30) :=
  fun z => (splitBucket pe (j:=30) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket31 (pe : LegendreInputs.PrimeEstimates) : BucketBound 31 (bucketPrice 31) :=
  fun z => (splitBucket pe (j:=31) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket32 (pe : LegendreInputs.PrimeEstimates) : BucketBound 32 (bucketPrice 32) :=
  fun z => (splitBucket pe (j:=32) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket33 (pe : LegendreInputs.PrimeEstimates) : BucketBound 33 (bucketPrice 33) :=
  fun z => (splitBucket pe (j:=33) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket34 (pe : LegendreInputs.PrimeEstimates) : BucketBound 34 (bucketPrice 34) :=
  fun z => (splitBucket pe (j:=34) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket35 (pe : LegendreInputs.PrimeEstimates) : BucketBound 35 (bucketPrice 35) :=
  fun z => (splitBucket pe (j:=35) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket36 (pe : LegendreInputs.PrimeEstimates) : BucketBound 36 (bucketPrice 36) :=
  fun z => (splitBucket pe (j:=36) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket37 (pe : LegendreInputs.PrimeEstimates) : BucketBound 37 (bucketPrice 37) :=
  fun z => (splitBucket pe (j:=37) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket38 (pe : LegendreInputs.PrimeEstimates) : BucketBound 38 (bucketPrice 38) :=
  fun z => (splitBucket pe (j:=38) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket39 (pe : LegendreInputs.PrimeEstimates) : BucketBound 39 (bucketPrice 39) :=
  fun z => (splitBucket pe (j:=39) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket40 (pe : LegendreInputs.PrimeEstimates) : BucketBound 40 (bucketPrice 40) :=
  fun z => (splitBucket pe (j:=40) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket41 (pe : LegendreInputs.PrimeEstimates) : BucketBound 41 (bucketPrice 41) :=
  fun z => (splitBucket pe (j:=41) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket42 (pe : LegendreInputs.PrimeEstimates) : BucketBound 42 (bucketPrice 42) :=
  fun z => (splitBucket pe (j:=42) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket43 (pe : LegendreInputs.PrimeEstimates) : BucketBound 43 (bucketPrice 43) :=
  fun z => (splitBucket pe (j:=43) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket44 (pe : LegendreInputs.PrimeEstimates) : BucketBound 44 (bucketPrice 44) :=
  fun z => (splitBucket pe (j:=44) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket45 (pe : LegendreInputs.PrimeEstimates) : BucketBound 45 (bucketPrice 45) :=
  fun z => (splitBucket pe (j:=45) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket46 (pe : LegendreInputs.PrimeEstimates) : BucketBound 46 (bucketPrice 46) :=
  fun z => (splitBucket pe (j:=46) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket47 (pe : LegendreInputs.PrimeEstimates) : BucketBound 47 (bucketPrice 47) :=
  fun z => (splitBucket pe (j:=47) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket48 (pe : LegendreInputs.PrimeEstimates) : BucketBound 48 (bucketPrice 48) :=
  fun z => (splitBucket pe (j:=48) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket49 (pe : LegendreInputs.PrimeEstimates) : BucketBound 49 (bucketPrice 49) :=
  fun z => (splitBucket pe (j:=49) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket50 (pe : LegendreInputs.PrimeEstimates) : BucketBound 50 (bucketPrice 50) :=
  fun z => (splitBucket pe (j:=50) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket51 (pe : LegendreInputs.PrimeEstimates) : BucketBound 51 (bucketPrice 51) :=
  fun z => (splitBucket pe (j:=51) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket52 (pe : LegendreInputs.PrimeEstimates) : BucketBound 52 (bucketPrice 52) :=
  fun z => (splitBucket pe (j:=52) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket53 (pe : LegendreInputs.PrimeEstimates) : BucketBound 53 (bucketPrice 53) :=
  fun z => (splitBucket pe (j:=53) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket54 (pe : LegendreInputs.PrimeEstimates) : BucketBound 54 (bucketPrice 54) :=
  fun z => (splitBucket pe (j:=54) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket55 (pe : LegendreInputs.PrimeEstimates) : BucketBound 55 (bucketPrice 55) :=
  fun z => (splitBucket pe (j:=55) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket56 (pe : LegendreInputs.PrimeEstimates) : BucketBound 56 (bucketPrice 56) :=
  fun z => (splitBucket pe (j:=56) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket57 (pe : LegendreInputs.PrimeEstimates) : BucketBound 57 (bucketPrice 57) :=
  fun z => (splitBucket pe (j:=57) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket58 (pe : LegendreInputs.PrimeEstimates) : BucketBound 58 (bucketPrice 58) :=
  fun z => (splitBucket pe (j:=58) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket59 (pe : LegendreInputs.PrimeEstimates) : BucketBound 59 (bucketPrice 59) :=
  fun z => (splitBucket pe (j:=59) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket60 (pe : LegendreInputs.PrimeEstimates) : BucketBound 60 (bucketPrice 60) :=
  fun z => (splitBucket pe (j:=60) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket61 (pe : LegendreInputs.PrimeEstimates) : BucketBound 61 (bucketPrice 61) :=
  fun z => (splitBucket pe (j:=61) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket62 (pe : LegendreInputs.PrimeEstimates) : BucketBound 62 (bucketPrice 62) :=
  fun z => (splitBucket pe (j:=62) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket63 (pe : LegendreInputs.PrimeEstimates) : BucketBound 63 (bucketPrice 63) :=
  fun z => (splitBucket pe (j:=63) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket64 (pe : LegendreInputs.PrimeEstimates) : BucketBound 64 (bucketPrice 64) :=
  fun z => (splitBucket pe (j:=64) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket65 (pe : LegendreInputs.PrimeEstimates) : BucketBound 65 (bucketPrice 65) :=
  fun z => (splitBucket pe (j:=65) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket66 (pe : LegendreInputs.PrimeEstimates) : BucketBound 66 (bucketPrice 66) :=
  fun z => (splitBucket pe (j:=66) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket67 (pe : LegendreInputs.PrimeEstimates) : BucketBound 67 (bucketPrice 67) :=
  fun z => (splitBucket pe (j:=67) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket68 (pe : LegendreInputs.PrimeEstimates) : BucketBound 68 (bucketPrice 68) :=
  fun z => (splitBucket pe (j:=68) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket69 (pe : LegendreInputs.PrimeEstimates) : BucketBound 69 (bucketPrice 69) :=
  fun z => (splitBucket pe (j:=69) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket70 (pe : LegendreInputs.PrimeEstimates) : BucketBound 70 (bucketPrice 70) :=
  fun z => (splitBucket pe (j:=70) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket71 (pe : LegendreInputs.PrimeEstimates) : BucketBound 71 (bucketPrice 71) :=
  fun z => (splitBucket pe (j:=71) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket72 (pe : LegendreInputs.PrimeEstimates) : BucketBound 72 (bucketPrice 72) :=
  fun z => (splitBucket pe (j:=72) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket73 (pe : LegendreInputs.PrimeEstimates) : BucketBound 73 (bucketPrice 73) :=
  fun z => (splitBucket pe (j:=73) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket74 (pe : LegendreInputs.PrimeEstimates) : BucketBound 74 (bucketPrice 74) :=
  fun z => (splitBucket pe (j:=74) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket75 (pe : LegendreInputs.PrimeEstimates) : BucketBound 75 (bucketPrice 75) :=
  fun z => (splitBucket pe (j:=75) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket76 (pe : LegendreInputs.PrimeEstimates) : BucketBound 76 (bucketPrice 76) :=
  fun z => (splitBucket pe (j:=76) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket77 (pe : LegendreInputs.PrimeEstimates) : BucketBound 77 (bucketPrice 77) :=
  fun z => (splitBucket pe (j:=77) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket78 (pe : LegendreInputs.PrimeEstimates) : BucketBound 78 (bucketPrice 78) :=
  fun z => (splitBucket pe (j:=78) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket79 (pe : LegendreInputs.PrimeEstimates) : BucketBound 79 (bucketPrice 79) :=
  fun z => (splitBucket pe (j:=79) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket80 (pe : LegendreInputs.PrimeEstimates) : BucketBound 80 (bucketPrice 80) :=
  fun z => (splitBucket pe (j:=80) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket81 (pe : LegendreInputs.PrimeEstimates) : BucketBound 81 (bucketPrice 81) :=
  fun z => (splitBucket pe (j:=81) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket82 (pe : LegendreInputs.PrimeEstimates) : BucketBound 82 (bucketPrice 82) :=
  fun z => (splitBucket pe (j:=82) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket83 (pe : LegendreInputs.PrimeEstimates) : BucketBound 83 (bucketPrice 83) :=
  fun z => (splitBucket pe (j:=83) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket84 (pe : LegendreInputs.PrimeEstimates) : BucketBound 84 (bucketPrice 84) :=
  fun z => (splitBucket pe (j:=84) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket85 (pe : LegendreInputs.PrimeEstimates) : BucketBound 85 (bucketPrice 85) :=
  fun z => (splitBucket pe (j:=85) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket86 (pe : LegendreInputs.PrimeEstimates) : BucketBound 86 (bucketPrice 86) :=
  fun z => (splitBucket pe (j:=86) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket87 (pe : LegendreInputs.PrimeEstimates) : BucketBound 87 (bucketPrice 87) :=
  fun z => (splitBucket pe (j:=87) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket88 (pe : LegendreInputs.PrimeEstimates) : BucketBound 88 (bucketPrice 88) :=
  fun z => (splitBucket pe (j:=88) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket89 (pe : LegendreInputs.PrimeEstimates) : BucketBound 89 (bucketPrice 89) :=
  fun z => (splitBucket pe (j:=89) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket90 (pe : LegendreInputs.PrimeEstimates) : BucketBound 90 (bucketPrice 90) :=
  fun z => (splitBucket pe (j:=90) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket91 (pe : LegendreInputs.PrimeEstimates) : BucketBound 91 (bucketPrice 91) :=
  fun z => (splitBucket pe (j:=91) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket92 (pe : LegendreInputs.PrimeEstimates) : BucketBound 92 (bucketPrice 92) :=
  fun z => (splitBucket pe (j:=92) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket93 (pe : LegendreInputs.PrimeEstimates) : BucketBound 93 (bucketPrice 93) :=
  fun z => (splitBucket pe (j:=93) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket94 (pe : LegendreInputs.PrimeEstimates) : BucketBound 94 (bucketPrice 94) :=
  fun z => (splitBucket pe (j:=94) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket95 (pe : LegendreInputs.PrimeEstimates) : BucketBound 95 (bucketPrice 95) :=
  fun z => (splitBucket pe (j:=95) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket96 (pe : LegendreInputs.PrimeEstimates) : BucketBound 96 (bucketPrice 96) :=
  fun z => (splitBucket pe (j:=96) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))

theorem bucket97 (pe : LegendreInputs.PrimeEstimates) : BucketBound 97 (bucketPrice 97) :=
  fun z => (splitBucket pe (j:=97) (by decide) z).trans (Rat.cast_le.mpr (by decide +kernel))
end LegendreP2.Proofs.H27a
