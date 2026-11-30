import LegendreP2.Proofs.G28.PackedMasks283

/-! S7 EXTENSION_PROOF §V. All real-window prices of wheel block 164. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem cap175 (start : ℕ) : wheelCount 9699690 start 175 ≤ 37 :=
  packedWheel_bound 9699690 283 175 37 ((2^(16*175)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap179 (start : ℕ) : wheelCount 9699690 start 179 ≤ 38 :=
  packedWheel_bound 9699690 283 179 38 ((2^(16*179)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap184 (start : ℕ) : wheelCount 9699690 start 184 ≤ 39 :=
  packedWheel_bound 9699690 283 184 39 ((2^(16*184)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap188 (start : ℕ) : wheelCount 9699690 start 188 ≤ 40 :=
  packedWheel_bound 9699690 283 188 40 ((2^(16*188)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap193 (start : ℕ) : wheelCount 9699690 start 193 ≤ 41 :=
  packedWheel_bound 9699690 283 193 41 ((2^(16*193)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap198 (start : ℕ) : wheelCount 9699690 start 198 ≤ 42 :=
  packedWheel_bound 9699690 283 198 42 ((2^(16*198)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap205 (start : ℕ) : wheelCount 9699690 start 205 ≤ 43 :=
  packedWheel_bound 9699690 283 205 43 ((2^(16*205)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap209 (start : ℕ) : wheelCount 9699690 start 209 ≤ 44 :=
  packedWheel_bound 9699690 283 209 44 ((2^(16*209)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap214 (start : ℕ) : wheelCount 9699690 start 214 ≤ 45 :=
  packedWheel_bound 9699690 283 214 45 ((2^(16*214)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap218 (start : ℕ) : wheelCount 9699690 start 218 ≤ 46 :=
  packedWheel_bound 9699690 283 218 46 ((2^(16*218)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap222 (start : ℕ) : wheelCount 9699690 start 222 ≤ 47 :=
  packedWheel_bound 9699690 283 222 47 ((2^(16*222)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private def limits : List (ℕ × ℕ) := [(175,37), (179,38), (184,39), (188,40), (193,41), (198,42), (205,43), (209,44), (214,45), (218,46), (222,47)]
private theorem paid : ∀ p ∈ limits, ∀ start, wheelCount 9699690 start p.1 ≤ p.2 := by
  intro p hp start
  simp only [limits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap175 start
  · exact cap179 start
  · exact cap184 start
  · exact cap188 start
  · exact cap193 start
  · exact cap198 start
  · exact cap205 start
  · exact cap209 start
  · exact cap214 start
  · exact cap218 start
  · exact cap222 start

private def cert0 : ShortCert := ⟨9699690, 215, 222, 55079/256, [46, 46, 46, 46, 47, 47, 47, 47]⟩
private theorem price0 : PrimeHeightJob tightRow tightBlock164 tightBlock164.block.steps[0] :=
  shortCell_price _ cert0 (by decide +kernel)
    (cert0.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert1 : ShortCert := ⟨9699690, 199, 219, 204713/1024, [43, 43, 43, 43, 43, 43, 43, 44, 44, 44, 44, 45, 45, 45, 45, 45, 46, 46, 46, 46, 47]⟩
private theorem price1 : PrimeHeightJob tightRow tightBlock164 tightBlock164.block.steps[1] :=
  shortCell_price _ cert1 (by decide +kernel)
    (cert1.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert2 : ShortCert := ⟨9699690, 185, 203, 23777/128, [40, 40, 40, 40, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 43, 43, 43, 43, 44]⟩
private theorem price2 : PrimeHeightJob tightRow tightBlock164 tightBlock164.block.steps[2] :=
  shortCell_price _ cert2 (by decide +kernel)
    (cert2.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert3 : ShortCert := ⟨9699690, 172, 189, 88373/512, [37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 40, 40, 40, 40, 41]⟩
private theorem price3 : PrimeHeightJob tightRow tightBlock164 tightBlock164.block.steps[3] :=
  shortCell_price _ cert3 (by decide +kernel)
    (cert3.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert4 : ShortCert := ⟨9699690, 171, 175, 175563/1024, [37, 37, 37, 37, 37]⟩
private theorem price4 : PrimeHeightJob tightRow tightBlock164 tightBlock164.block.steps[4] :=
  shortCell_price _ cert4 (by decide +kernel)
    (cert4.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

theorem tightBlock164_prices : ∀ s ∈ tightBlock164.block.steps,
    PrimeHeightJob tightRow tightBlock164 s := by
  intro s hs
  change s ∈ [tightBlock164.block.steps[0], tightBlock164.block.steps[1], tightBlock164.block.steps[2], tightBlock164.block.steps[3], tightBlock164.block.steps[4]] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact price0
  · exact price1
  · exact price2
  · exact price3
  · exact price4

#print axioms tightBlock164_prices

end LegendreP2.Proofs.G28
