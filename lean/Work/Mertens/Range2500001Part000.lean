import Mertens.Range2500001Input
namespace DusartWork.Range2500001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge0 : Span 1582 mask 2300001 2300377 3316766681080669 3316780876145209 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684332487712/1000000000000) (2684343646867/1000000000000) (14648583580513/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1 : Span 1582 mask 2300377 2300761 3316780876145209 3316793111147668 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684343646862/1000000000000) (2684355041435/1000000000000) (14648750495742/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge2 : Span 1582 mask 2300761 2301097 3316793111147668 3316806322889059 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684355041430/1000000000000) (2684365010015/1000000000000) (14648896523716/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge3 : Span 1582 mask 2301097 2301401 3316806322889059 3316817575844080 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684365010010/1000000000000) (2684374027867/1000000000000) (14649028625892/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge4 : Span 1582 mask 2301401 2301683 3316817575844080 3316827359801923 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684374027862/1000000000000) (2684382391974/1000000000000) (14649151152442/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge5 : Span 1582 mask 2301683 2301941 3316827359801923 3316837142591280 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684382391969/1000000000000) (2684390043283/1000000000000) (14649263238051/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge6 : Span 1582 mask 2301941 2302219 3316837142591280 3316845457003768 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684390043278/1000000000000) (2684398286691/1000000000000) (14649383998407/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge7 : Span 1582 mask 2302219 2302453 3316845457003768 3316854748491664 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684398286686/1000000000000) (2684405224563/1000000000000) (14649485634311/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge8 : Span 1582 mask 2302453 2302753 3316854748491664 3316862572048822 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684405224558/1000000000000) (2684414118169/1000000000000) (14649615921642/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge9 : Span 1582 mask 2302753 2303137 3316862572048822 3316872838890373 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684414118164/1000000000000) (2684425500179/1000000000000) (14649782664661/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge10 : Span 1582 mask 2303137 2303533 3316872838890373 3316885548080213 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684425500174/1000000000000) (2684437235753/1000000000000) (14649954589284/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge11 : Span 1582 mask 2303533 2303867 3316885548080213 3316898744038737 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684437235748/1000000000000) (2684447132264/1000000000000) (14650099573440/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge12 : Span 1582 mask 2303867 2304223 3316898744038737 3316909983279905 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684447132259/1000000000000) (2684457678954/1000000000000) (14650254084311/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge13 : Span 1582 mask 2304223 2304559 3316909983279905 3316921709535667 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684457678949/1000000000000) (2684467631537/1000000000000) (14650399892900/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge14 : Span 1582 mask 2304559 2304857 3316921709535667 3316932945543408 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684467631532/1000000000000) (2684476457232/1000000000000) (14650529193445/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge15 : Span 1582 mask 2304857 2305291 3316932945543408 3316942714508606 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684476457227/1000000000000) (2684489308583/1000000000000) (14650717473735/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part000 : Span 1582 mask 2300001 2305291 3316766681080669 3316942714508606 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge0 edge1) (Grid.join edge2 edge3)) (Grid.join (Grid.join edge4 edge5) (Grid.join edge6 edge7))) (Grid.join (Grid.join (Grid.join edge8 edge9) (Grid.join edge10 edge11)) (Grid.join (Grid.join edge12 edge13) (Grid.join edge14 edge15))))
end DusartWork.Range2500001
