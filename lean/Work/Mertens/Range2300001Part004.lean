import Mertens.Range2300001Input
namespace DusartWork.Range2300001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge64 : Span 1517 mask 2295841 2296363 3316626554546807 3316641755687443 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684208894561/1000000000000) (2684224416250/1000000000000) (14646837124973/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge65 : Span 1517 mask 2296363 2296913 3316641755687443 3316658913766496 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684224416245/1000000000000) (2684240766438/1000000000000) (14647076605467/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge66 : Span 1517 mask 2296913 2297479 3316658913766496 3316677538370245 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684240766433/1000000000000) (2684257587901/1000000000000) (14647322992803/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge67 : Span 1517 mask 2297479 2297983 3316677538370245 3316696648512869 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684257587896/1000000000000) (2684272563005/1000000000000) (14647542339629/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge68 : Span 1517 mask 2297983 2298427 3316696648512869 3316713305470578 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684272563000/1000000000000) (2684285752452/1000000000000) (14647735533883/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge69 : Span 1517 mask 2298427 2298871 3316713305470578 3316727999601564 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684285752447/1000000000000) (2684298939177/1000000000000) (14647928690821/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge70 : Span 1517 mask 2298871 2299357 3316727999601564 3316743180688924 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684298939172/1000000000000) (2684313370177/1000000000000) (14648140076599/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge71 : Span 1517 mask 2299357 2299789 3316743180688924 3316759337920813 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684313370172/1000000000000) (2684326194997/1000000000000) (14648327937563/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge72 : Span 1517 mask 2299789 2300001 3316759337920813 3316766681080669 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684326194992/1000000000000) (2684332487717/1000000000000) (14648420115684/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part004 : Span 1517 mask 2295841 2300001 3316626554546807 3316766681080669 :=
  (Grid.join (Grid.join (Grid.join edge64 edge65) (Grid.join edge66 edge67)) (Grid.join (Grid.join edge68 edge69) (Grid.join edge70 (Grid.join edge71 edge72))))
end DusartWork.Range2300001
