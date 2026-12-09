import WavePrefix3998135588_8434feda093702ed
import WaveSpan3998135588_3998635588
import WaveSpan3998635588_3999135588
import WaveSpan3999135588_3999635588
import WaveSpan3999635588_4000000000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace WavePrefix4000000000_fe44dee1c549b5e0
open DusartGap
private theorem span : Span 3998135588 4000000000 4256120398372566927751855797879 4256121262090453992616672500791 4256147158384236419592488970364 4256148022102123484457307537688 :=
  (DusartGap.join (DusartGap.join WaveSpan3998135588_3998635588.span WaveSpan3998635588_3999135588.span) (DusartGap.join WaveSpan3999135588_3999635588.span WaveSpan3999635588_4000000000.span))
theorem boundary : Prefix 4000000000 4256147158384236419592488970364 4256148022102123484457307537688 := span.extend WavePrefix3998135588_8434feda093702ed.boundary
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 4000000000) :
    LegendreInputs.reciprocalBound (1/5) x := by
  by_cases h : x < 3998135588
  · exact WavePrefix3998135588_8434feda093702ed.verified x hx h
  · exact span.cover WavePrefix3998135588_8434feda093702ed.boundary x (le_of_not_gt h) hu
end WavePrefix4000000000_fe44dee1c549b5e0
#print axioms WavePrefix4000000000_fe44dee1c549b5e0.boundary
#print axioms WavePrefix4000000000_fe44dee1c549b5e0.verified
