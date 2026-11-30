import LegendreP2.Proofs.G28.PackedMasks283
import LegendreP2.Proofs.G28.Short167

/-! S7 EXTENSION_PROOF §V. All real-window prices of wheel block 167. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem cap90 (start : ℕ) : wheelCount 9699690 start 90 ≤ 21 :=
  packedWheel_bound 9699690 283 90 21 ((2^(16*90)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap94 (start : ℕ) : wheelCount 9699690 start 94 ≤ 22 :=
  packedWheel_bound 9699690 283 94 22 ((2^(16*94)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap100 (start : ℕ) : wheelCount 9699690 start 100 ≤ 23 :=
  packedWheel_bound 9699690 283 100 23 ((2^(16*100)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap107 (start : ℕ) : wheelCount 9699690 start 107 ≤ 24 :=
  packedWheel_bound 9699690 283 107 24 ((2^(16*107)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private def limits : List (ℕ × ℕ) := [(90,21), (94,22), (100,23), (107,24)]
private theorem paid : ∀ p ∈ limits, ∀ start, wheelCount 9699690 start p.1 ≤ p.2 := by
  intro p hp start
  simp only [limits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact cap90 start
  · exact cap94 start
  · exact cap100 start
  · exact cap107 start

private def cert0 : ShortCert := ⟨9699690, 103, 107, 105695/1024, [24, 24, 24, 24, 24]⟩
private theorem price0 : PrimeHeightJob tightRow tightBlock167 tightBlock167.block.steps[0] :=
  shortCell_price _ cert0 (by decide +kernel)
    (cert0.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert1 : ShortCert := ⟨9699690, 95, 105, 49105/512, [23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24]⟩
private theorem price1 : PrimeHeightJob tightRow tightBlock167 tightBlock167.block.steps[1] :=
  shortCell_price _ cert1 (by decide +kernel)
    (cert1.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert2 : ShortCert := ⟨9699690, 89, 98, 91255/1024, [21, 21, 22, 22, 22, 22, 23, 23, 23, 23]⟩
private theorem price2 : PrimeHeightJob tightRow tightBlock167 tightBlock167.block.steps[2] :=
  shortCell_price _ cert2 (by decide +kernel)
    (cert2.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

theorem tightBlock167_prices : ∀ s ∈ tightBlock167.block.steps,
    PrimeHeightJob tightRow tightBlock167 s := by
  intro s hs
  change s ∈ [tightBlock167.block.steps[0], tightBlock167.block.steps[1], tightBlock167.block.steps[2], tightBlock167.block.steps[3], tightBlock167.block.steps[4]] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact price0
  · exact price1
  · exact price2
  · exact tightBlock167_price3
  · exact tightBlock167_price4

#print axioms tightBlock167_prices

end LegendreP2.Proofs.G28
