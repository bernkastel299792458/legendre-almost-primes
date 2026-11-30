import LegendreP2.Proofs.G28.PackedMasks283

/-! S7 EXTENSION_PROOF §V. All real-window prices of wheel block 165. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem cap135 (start : ℕ) : wheelCount 9699690 start 135 ≤ 29 :=
  packedWheel_bound 9699690 283 135 29 ((2^(16*135)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap140 (start : ℕ) : wheelCount 9699690 start 140 ≤ 30 :=
  packedWheel_bound 9699690 283 140 30 ((2^(16*140)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap144 (start : ℕ) : wheelCount 9699690 start 144 ≤ 31 :=
  packedWheel_bound 9699690 283 144 31 ((2^(16*144)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap149 (start : ℕ) : wheelCount 9699690 start 149 ≤ 32 :=
  packedWheel_bound 9699690 283 149 32 ((2^(16*149)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap153 (start : ℕ) : wheelCount 9699690 start 153 ≤ 33 :=
  packedWheel_bound 9699690 283 153 33 ((2^(16*153)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap158 (start : ℕ) : wheelCount 9699690 start 158 ≤ 34 :=
  packedWheel_bound 9699690 283 158 34 ((2^(16*158)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap162 (start : ℕ) : wheelCount 9699690 start 162 ≤ 35 :=
  packedWheel_bound 9699690 283 162 35 ((2^(16*162)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap167 (start : ℕ) : wheelCount 9699690 start 167 ≤ 36 :=
  packedWheel_bound 9699690 283 167 36 ((2^(16*167)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap171 (start : ℕ) : wheelCount 9699690 start 171 ≤ 37 :=
  packedWheel_bound 9699690 283 171 37 ((2^(16*171)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private theorem cap174 (start : ℕ) : wheelCount 9699690 start 174 ≤ 38 :=
  packedWheel_bound 9699690 283 174 38 ((2^(16*174)-1)/65535) packedLevels283
    packedLevels283_valid (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) start

private def limits : List (ℕ × ℕ) := [(135,29), (140,30), (144,31), (149,32), (153,33), (158,34), (162,35), (167,36), (171,37), (174,38)]
private theorem paid : ∀ p ∈ limits, ∀ start, wheelCount 9699690 start p.1 ≤ p.2 := by
  intro p hp start
  simp only [limits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap135 start
  · exact cap140 start
  · exact cap144 start
  · exact cap149 start
  · exact cap153 start
  · exact cap158 start
  · exact cap162 start
  · exact cap167 start
  · exact cap171 start
  · exact cap174 start

private def cert0 : ShortCert := ⟨9699690, 160, 174, 164229/1024, [35, 35, 35, 36, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38]⟩
private theorem price0 : PrimeHeightJob tightRow tightBlock165 tightBlock165.block.steps[0] :=
  shortCell_price _ cert0 (by decide +kernel)
    (cert0.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert1 : ShortCert := ⟨9699690, 149, 163, 152599/1024, [33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 36]⟩
private theorem price1 : PrimeHeightJob tightRow tightBlock165 tightBlock165.block.steps[1] :=
  shortCell_price _ cert1 (by decide +kernel)
    (cert1.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert2 : ShortCert := ⟨9699690, 138, 151, 4431/32, [30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33]⟩
private theorem price2 : PrimeHeightJob tightRow tightBlock165 tightBlock165.block.steps[2] :=
  shortCell_price _ cert2 (by decide +kernel)
    (cert2.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

private def cert3 : ShortCert := ⟨9699690, 134, 141, 137661/1024, [29, 29, 30, 30, 30, 30, 30, 31]⟩
private theorem price3 : PrimeHeightJob tightRow tightBlock165 tightBlock165.block.steps[3] :=
  shortCell_price _ cert3 (by decide +kernel)
    (cert3.counts_of_limits limits paid (by decide +kernel)) (by decide +kernel)

theorem tightBlock165_prices : ∀ s ∈ tightBlock165.block.steps,
    PrimeHeightJob tightRow tightBlock165 s := by
  intro s hs
  change s ∈ [tightBlock165.block.steps[0], tightBlock165.block.steps[1], tightBlock165.block.steps[2], tightBlock165.block.steps[3]] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact price0
  · exact price1
  · exact price2
  · exact price3

#print axioms tightBlock165_prices

end LegendreP2.Proofs.G28
