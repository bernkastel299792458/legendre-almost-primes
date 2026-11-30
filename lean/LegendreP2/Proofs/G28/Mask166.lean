import LegendreP2.Proofs.G28.PackedMasks283

/-! S7 EXTENSION_PROOF §V. All real-window prices of wheel block 166. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem cap110 (start : ℕ) : wheelCount 9699690 start 110 ≤ 24 :=
  packedWheel_bound 9699690 283 110 24 ((2^(16*110)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap114 (start : ℕ) : wheelCount 9699690 start 114 ≤ 25 :=
  packedWheel_bound 9699690 283 114 25 ((2^(16*114)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap120 (start : ℕ) : wheelCount 9699690 start 120 ≤ 26 :=
  packedWheel_bound 9699690 283 120 26 ((2^(16*120)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap125 (start : ℕ) : wheelCount 9699690 start 125 ≤ 27 :=
  packedWheel_bound 9699690 283 125 27 ((2^(16*125)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap130 (start : ℕ) : wheelCount 9699690 start 130 ≤ 28 :=
  packedWheel_bound 9699690 283 130 28 ((2^(16*130)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap135 (start : ℕ) : wheelCount 9699690 start 135 ≤ 29 :=
  packedWheel_bound 9699690 283 135 29 ((2^(16*135)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap137 (start : ℕ) : wheelCount 9699690 start 137 ≤ 30 :=
  packedWheel_bound 9699690 283 137 30 ((2^(16*137)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private def limits : List (ℕ × ℕ) := [(110,24), (114,25), (120,26), (125,27), (130,28), (135,29), (137,30)]
private theorem paid : ∀ p ∈ limits, ∀ start, wheelCount 9699690 start p.1 ≤ p.2 := by
  intro p hp start
  simp only [limits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap110 start
  · exact cap114 start
  · exact cap120 start
  · exact cap125 start
  · exact cap130 start
  · exact cap135 start
  · exact cap137 start

private def cert0 : ShortCert := ⟨9699690, 128, 137, 65875/512, [28, 28, 28, 29, 29, 29, 29, 29, 30, 30]⟩
private theorem price0 : PrimeHeightJob tightRow tightBlock166 tightBlock166.block.steps[0] :=
  shortCell_price _ cert0 (by decide +kernel)
    (cert0.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert1 : ShortCert := ⟨9699690, 119, 131, 30605/256, [26, 26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 29, 29]⟩
private theorem price1 : PrimeHeightJob tightRow tightBlock166 tightBlock166.block.steps[1] :=
  shortCell_price _ cert1 (by decide +kernel)
    (cert1.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert2 : ShortCert := ⟨9699690, 111, 122, 113751/1024, [25, 25, 25, 25, 26, 26, 26, 26, 26, 27, 27, 27]⟩
private theorem price2 : PrimeHeightJob tightRow tightBlock166 tightBlock166.block.steps[2] :=
  shortCell_price _ cert2 (by decide +kernel)
    (cert2.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert3 : ShortCert := ⟨9699690, 105, 113, 107941/1024, [24, 24, 24, 24, 24, 24, 25, 25, 25]⟩
private theorem price3 : PrimeHeightJob tightRow tightBlock166 tightBlock166.block.steps[3] :=
  shortCell_price _ cert3 (by decide +kernel)
    (cert3.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

theorem tightBlock166_prices : ∀ s ∈ tightBlock166.block.steps,
    PrimeHeightJob tightRow tightBlock166 s := by
  intro s hs
  change s ∈ [tightBlock166.block.steps[0], tightBlock166.block.steps[1], tightBlock166.block.steps[2], tightBlock166.block.steps[3]] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact price0
  · exact price1
  · exact price2
  · exact price3

#print axioms tightBlock166_prices

end LegendreP2.Proofs.G28
