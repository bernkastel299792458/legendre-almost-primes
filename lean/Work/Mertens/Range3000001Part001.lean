import Mertens.Range3000001Input
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge16 : Span 1733 mask 2520211 2521681 3323743373865301 3323785356496971 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690554926474/1000000000000) (2690594486094/1000000000000) (14740436300594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge17 : Span 1733 mask 2521681 2523047 3323785356496971 3323829992840230 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690594486089/1000000000000) (2690631224866/1000000000000) (14740977856069/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge18 : Span 1733 mask 2523047 2524217 3323829992840230 3323871037346717 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690631224861/1000000000000) (2690662675306/1000000000000) (14741441473594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge19 : Span 1733 mask 2524217 2525269 3323871037346717 3323906712942615 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690662675301/1000000000000) (2690690940533/1000000000000) (14741858149673/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge20 : Span 1733 mask 2525269 2526401 3323906712942615 3323938361876204 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690690940528/1000000000000) (2690721341166/1000000000000) (14742306318306/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge21 : Span 1733 mask 2526401 2527477 3323938361876204 3323972670484374 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690721341161/1000000000000) (2690750224400/1000000000000) (14742732129937/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge22 : Span 1733 mask 2527477 2528783 3323972670484374 3324005180901173 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690750224395/1000000000000) (2690785263924/1000000000000) (14743248717307/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge23 : Span 1733 mask 2528783 2529899 3324005180901173 3324044798592923 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690785263919/1000000000000) (2690815190507/1000000000000) (14743689938961/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge24 : Span 1733 mask 2529899 2530873 3324044798592923 3324078170698227 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690815190502/1000000000000) (2690841297709/1000000000000) (14744074860475/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge25 : Span 1733 mask 2530873 2531803 3324078170698227 3324107526533534 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690841297704/1000000000000) (2690866215519/1000000000000) (14744442255114/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge26 : Span 1733 mask 2531803 2532787 3324107526533534 3324135537520637 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690866215514/1000000000000) (2690892569531/1000000000000) (14744830835439/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge27 : Span 1733 mask 2532787 2533837 3324135537520637 3324165315274610 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690892569526/1000000000000) (2690920679135/1000000000000) (14745245312619/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge28 : Span 1733 mask 2533837 2534881 3324165315274610 3324196856928458 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690920679130/1000000000000) (2690948615783/1000000000000) (14745657251107/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge29 : Span 1733 mask 2534881 2535983 3324196856928458 3324228386214021 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690948615778/1000000000000) (2690978091142/1000000000000) (14746091891049/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge30 : Span 1733 mask 2535983 2537083 3324228386214021 3324261676837110 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690978091137/1000000000000) (2691007499370/1000000000000) (14746525553855/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge31 : Span 1733 mask 2537083 2538317 3324261676837110 3324294951516313 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2691007499365/1000000000000) (2691040473855/1000000000000) (14747011820957/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 1733 mask 2520211 2538317 3323743373865301 3324294951516313 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge16 edge17) (Grid.join edge18 edge19)) (Grid.join (Grid.join edge20 edge21) (Grid.join edge22 edge23))) (Grid.join (Grid.join (Grid.join edge24 edge25) (Grid.join edge26 edge27)) (Grid.join (Grid.join edge28 edge29) (Grid.join edge30 edge31))))
end DusartWork.Range3000001
