import Mertens.Range98000001Input
namespace DusartWork.Range98000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge0 : Span 9900 mask 94000001 94049317 3570914944881187 3570947767074033 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910109315038/1000000000000) (2910137884071/1000000000000) (18359329851593/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1 : Span 9900 mask 94049317 94097923 3570947767074033 3570979925874951 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910137884066/1000000000000) (2910166026339/1000000000000) (18359846532051/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge2 : Span 9900 mask 94097923 94147429 3570979925874951 3571011613414216 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910166026334/1000000000000) (2910194673944/1000000000000) (18360372505209/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge3 : Span 9900 mask 94147429 94197203 3571011613414216 3571043858190979 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910194673939/1000000000000) (2910223460623/1000000000000) (18360901046964/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge4 : Span 9900 mask 94197203 94246307 3571043858190979 3571076277139053 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910223460618/1000000000000) (2910251844096/1000000000000) (18361422200503/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge5 : Span 9900 mask 94246307 94295507 3571076277139053 3571108225214539 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910251844091/1000000000000) (2910280267424/1000000000000) (18361944100660/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge6 : Span 9900 mask 94295507 94345421 3571108225214539 3571140228209346 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910280267419/1000000000000) (2910309087263/1000000000000) (18362473296542/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge7 : Span 9900 mask 94345421 94395529 3571140228209346 3571172667653478 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910309087258/1000000000000) (2910338002947/1000000000000) (18363004267708/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge8 : Span 9900 mask 94395529 94445551 3571172667653478 3571205221046819 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910338002942/1000000000000) (2910366852865/1000000000000) (18363534046517/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge9 : Span 9900 mask 94445551 94495273 3571205221046819 3571237697599885 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910366852860/1000000000000) (2910395513797/1000000000000) (18364060370051/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge10 : Span 9900 mask 94495273 94544767 3571237697599885 3571269966585293 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910395513792/1000000000000) (2910424027515/1000000000000) (18364584005162/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge11 : Span 9900 mask 94544767 94594751 3571269966585293 3571302063722223 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910424027510/1000000000000) (2910452807555/1000000000000) (18365112546227/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge12 : Span 9900 mask 94594751 94644569 3571302063722223 3571334465339008 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910452807550/1000000000000) (2910481476063/1000000000000) (18365639054155/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge13 : Span 9900 mask 94644569 94694311 3571334465339008 3571366742796873 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910481476058/1000000000000) (2910510084965/1000000000000) (18366164482437/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge14 : Span 9900 mask 94694311 94744157 3571366742796873 3571398955659673 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910510084960/1000000000000) (2910538737791/1000000000000) (18366690732482/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge15 : Span 9900 mask 94744157 94794107 3571398955659673 3571431211049870 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910538737786/1000000000000) (2910567434458/1000000000000) (18367217802848/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge16 : Span 9900 mask 94794107 94842941 3571431211049870 3571463509047146 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910567434453/1000000000000) (2910595474564/1000000000000) (18367732828805/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge17 : Span 9900 mask 94842941 94891081 3571463509047146 3571495078435370 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910595474559/1000000000000) (2910623101284/1000000000000) (18368240276026/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge18 : Span 9900 mask 94891081 94938527 3571495078435370 3571526181117095 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910623101279/1000000000000) (2910650315272/1000000000000) (18368740155907/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge19 : Span 9900 mask 94938527 94985711 3571526181117095 3571556817812314 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910650315267/1000000000000) (2910677364765/1000000000000) (18369237027728/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge20 : Span 9900 mask 94985711 95033509 3571556817812314 3571587273401568 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910677364760/1000000000000) (2910704751807/1000000000000) (18369740113690/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge21 : Span 9900 mask 95033509 95081269 3571587273401568 3571618104437045 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910704751802/1000000000000) (2910732102573/1000000000000) (18370242547025/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge22 : Span 9900 mask 95081269 95129621 3571618104437045 3571648896229237 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910732102568/1000000000000) (2910759777608/1000000000000) (18370750951155/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge23 : Span 9900 mask 95129621 95177969 3571648896229237 3571680050986620 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910759777603/1000000000000) (2910787435526/1000000000000) (18371259054916/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge24 : Span 9900 mask 95177969 95225747 3571680050986620 3571711190027979 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910787435521/1000000000000) (2910814752821/1000000000000) (18371760914879/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge25 : Span 9900 mask 95225747 95273951 3571711190027979 3571741946952557 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910814752816/1000000000000) (2910842299042/1000000000000) (18372266994433/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge26 : Span 9900 mask 95273951 95321981 3571741946952557 3571772948301439 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910842299037/1000000000000) (2910869731218/1000000000000) (18372770992608/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge27 : Span 9900 mask 95321981 95370889 3571772948301439 3571803839389248 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910869731213/1000000000000) (2910897649889/1000000000000) (18373283943104/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge28 : Span 9900 mask 95370889 95419031 3571803839389248 3571835269518816 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910897649884/1000000000000) (2910925116555/1000000000000) (18373788602899/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge29 : Span 9900 mask 95419031 95466733 3571835269518816 3571866188434252 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910925116550/1000000000000) (2910952317778/1000000000000) (18374288399217/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge30 : Span 9900 mask 95466733 95514031 3571866188434252 3571896809028985 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910952317773/1000000000000) (2910979274481/1000000000000) (18374783716128/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge31 : Span 9900 mask 95514031 95560609 3571896809028985 3571927155242349 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2910979274476/1000000000000) (2911005807080/1000000000000) (18375271253363/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge32 : Span 9900 mask 95560609 95607899 3571927155242349 3571957027084170 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911005807075/1000000000000) (2911032731314/1000000000000) (18375766000134/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge33 : Span 9900 mask 95607899 95655773 3571957027084170 3571987343235737 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911032731309/1000000000000) (2911059973746/1000000000000) (18376266607494/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge34 : Span 9900 mask 95655773 95703737 3571987343235737 3572018009050761 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911059973741/1000000000000) (2911087252978/1000000000000) (18376767904775/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge35 : Span 9900 mask 95703737 95752627 3572018009050761 3572048718118726 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911087252973/1000000000000) (2911115044035/1000000000000) (18377278621682/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge36 : Span 9900 mask 95752627 95801323 3572048718118726 3572080011072633 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911115044030/1000000000000) (2911142709946/1000000000000) (18377787052869/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge37 : Span 9900 mask 95801323 95849557 3572080011072633 3572111147167214 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911142709941/1000000000000) (2911170098765/1000000000000) (18378290405643/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge38 : Span 9900 mask 95849557 95897497 3572111147167214 3572141985863365 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911170098760/1000000000000) (2911197306245/1000000000000) (18378790439411/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge39 : Span 9900 mask 95897497 95945389 3572141985863365 3572172621372514 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911197306240/1000000000000) (2911224472167/1000000000000) (18379289722986/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge40 : Span 9900 mask 95945389 95992261 3572172621372514 3572203194785275 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911224472162/1000000000000) (2911251045671/1000000000000) (18379778131602/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge41 : Span 9900 mask 95992261 96039893 3572203194785275 3572233119909727 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911251045666/1000000000000) (2911278036035/1000000000000) (18380274215200/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge42 : Span 9900 mask 96039893 96088361 3572233119909727 3572263498901032 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911278036030/1000000000000) (2911305485629/1000000000000) (18380778753185/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge43 : Span 9900 mask 96088361 96136639 3572263498901032 3572294401552183 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911305485624/1000000000000) (2911332813108/1000000000000) (18381281060387/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge44 : Span 9900 mask 96136639 96184217 3572294401552183 3572325171606315 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911332813103/1000000000000) (2911359730202/1000000000000) (18381775837729/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge45 : Span 9900 mask 96184217 96233359 3572325171606315 3572355469700868 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911359730197/1000000000000) (2911387517390/1000000000000) (18382286622680/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge46 : Span 9900 mask 96233359 96282409 3572355469700868 3572386758341014 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911387517385/1000000000000) (2911415237641/1000000000000) (18382796191341/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge47 : Span 9900 mask 96282409 96331789 3572386758341014 3572417960907580 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911415237636/1000000000000) (2911443129352/1000000000000) (18383308926141/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge48 : Span 9900 mask 96331789 96380957 3572417960907580 3572449357835707 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911443129347/1000000000000) (2911470886344/1000000000000) (18383819198576/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge49 : Span 9900 mask 96380957 96429539 3572449357835707 3572480610401292 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911470886339/1000000000000) (2911498297859/1000000000000) (18384323133808/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge50 : Span 9900 mask 96429539 96478793 3572480610401292 3572511473577192 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911498297854/1000000000000) (2911526073676/1000000000000) (18384833780503/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge51 : Span 9900 mask 96478793 96528727 3572511473577192 3572542740912628 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911526073671/1000000000000) (2911554217708/1000000000000) (18385351211130/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge52 : Span 9900 mask 96528727 96578191 3572542740912628 3572574423557624 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911554217703/1000000000000) (2911582081705/1000000000000) (18385863507651/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge53 : Span 9900 mask 96578191 96626707 3572574423557624 3572605798703283 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911582081700/1000000000000) (2911609397063/1000000000000) (18386365730954/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge54 : Span 9900 mask 96626707 96675331 3572605798703283 3572636540767032 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911609397058/1000000000000) (2911636758722/1000000000000) (18386868819297/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge55 : Span 9900 mask 96675331 96723391 3572636540767032 3572667349036681 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911636758717/1000000000000) (2911663788752/1000000000000) (18387365823626/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge56 : Span 9900 mask 96723391 96771853 3572667349036681 3572697781027627 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911663788747/1000000000000) (2911691030540/1000000000000) (18387866735173/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge57 : Span 9900 mask 96771853 96819809 3572697781027627 3572728442152330 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911691030535/1000000000000) (2911717973736/1000000000000) (18388362169743/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge58 : Span 9900 mask 96819809 96868319 3572728442152330 3572758774141161 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911717973731/1000000000000) (2911745213874/1000000000000) (18388863078101/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge59 : Span 9900 mask 96868319 96917207 3572758774141161 3572789451097025 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911745213869/1000000000000) (2911772651726/1000000000000) (18389367635918/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge60 : Span 9900 mask 96917207 96965867 3572789451097025 3572820333236311 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911772651721/1000000000000) (2911799947128/1000000000000) (18389869587946/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge61 : Span 9900 mask 96965867 97013957 3572820333236311 3572851060782203 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911799947123/1000000000000) (2911826908607/1000000000000) (18390365412717/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge62 : Span 9900 mask 97013957 97061663 3572851060782203 3572881413402753 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911826908602/1000000000000) (2911853640878/1000000000000) (18390857035529/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge63 : Span 9900 mask 97061663 97109843 3572881413402753 3572911507465366 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911853640873/1000000000000) (2911880624701/1000000000000) (18391353297848/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge64 : Span 9900 mask 97109843 97158521 3572911507465366 3572941887936379 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911880624696/1000000000000) (2911907873103/1000000000000) (18391854439671/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge65 : Span 9900 mask 97158521 97208747 3572941887936379 3572972565848463 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911907873098/1000000000000) (2911935972943/1000000000000) (18392371255096/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge66 : Span 9900 mask 97208747 97258433 3572972565848463 3573004200493724 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911935972938/1000000000000) (2911963755612/1000000000000) (18392882251359/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge67 : Span 9900 mask 97258433 97308181 3573004200493724 3573035471882542 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911963755607/1000000000000) (2911991557961/1000000000000) (18393393623789/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge68 : Span 9900 mask 97308181 97358267 3573035471882542 3573066773514090 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2911991557956/1000000000000) (2912019534070/1000000000000) (18393908206570/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge69 : Span 9900 mask 97358267 97408189 3573066773514090 3573098267142108 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912019534065/1000000000000) (2912047403478/1000000000000) (18394420841056/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge70 : Span 9900 mask 97408189 97457959 3573098267142108 3573129652211267 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912047403473/1000000000000) (2912075173045/1000000000000) (18394931653238/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge71 : Span 9900 mask 97457959 97506401 3573129652211267 3573160905987931 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912075173040/1000000000000) (2912102187287/1000000000000) (18395428585098/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge72 : Span 9900 mask 97506401 97554277 3573160905987931 3573191324697727 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912102187282/1000000000000) (2912128871994/1000000000000) (18395919468257/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge73 : Span 9900 mask 97554277 97601773 3573191324697727 3573221359393539 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912128871989/1000000000000) (2912155331259/1000000000000) (18396406217204/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge74 : Span 9900 mask 97601773 97649369 3573221359393539 3573251148746713 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912155331254/1000000000000) (2912181832617/1000000000000) (18396893753415/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge75 : Span 9900 mask 97649369 97697111 3573251148746713 3573280981203648 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912181832612/1000000000000) (2912208401589/1000000000000) (18397382546466/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge76 : Span 9900 mask 97697111 97744463 3573280981203648 3573310902729125 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912208401584/1000000000000) (2912234740003/1000000000000) (18397867110727/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge77 : Span 9900 mask 97744463 97791823 3573310902729125 3573340544871845 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912234739998/1000000000000) (2912261069414/1000000000000) (18398351522105/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge78 : Span 9900 mask 97791823 97838747 3573340544871845 3573370195779543 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912261069409/1000000000000) (2912287143178/1000000000000) (18398831242641/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge79 : Span 9900 mask 97838747 97886539 3573370195779543 3573399544759555 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912287143173/1000000000000) (2912313685706/1000000000000) (18399319600603/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge80 : Span 9900 mask 97886539 97932727 3573399544759555 3573429420050805 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912313685701/1000000000000) (2912339324430/1000000000000) (18399791341733/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge81 : Span 9900 mask 97932727 97979587 3573429420050805 3573458292735874 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912339324425/1000000000000) (2912365323152/1000000000000) (18400269719022/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge82 : Span 9900 mask 97979587 98000001 3573458292735874 3573470805326284 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2912365323147/1000000000000) (2912376645086/1000000000000) (18400478046841/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part000 : Span 9900 mask 94000001 98000001 3570914944881187 3573470805326284 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge0 edge1) (Grid.join edge2 (Grid.join edge3 edge4))) (Grid.join (Grid.join edge5 edge6) (Grid.join edge7 (Grid.join edge8 edge9)))) (Grid.join (Grid.join (Grid.join edge10 edge11) (Grid.join edge12 (Grid.join edge13 edge14))) (Grid.join (Grid.join edge15 edge16) (Grid.join edge17 (Grid.join edge18 edge19))))) (Grid.join (Grid.join (Grid.join (Grid.join edge20 edge21) (Grid.join edge22 (Grid.join edge23 edge24))) (Grid.join (Grid.join edge25 edge26) (Grid.join edge27 (Grid.join edge28 edge29)))) (Grid.join (Grid.join (Grid.join edge30 edge31) (Grid.join edge32 (Grid.join edge33 edge34))) (Grid.join (Grid.join edge35 (Grid.join edge36 edge37)) (Grid.join edge38 (Grid.join edge39 edge40)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge41 edge42) (Grid.join edge43 (Grid.join edge44 edge45))) (Grid.join (Grid.join edge46 edge47) (Grid.join edge48 (Grid.join edge49 edge50)))) (Grid.join (Grid.join (Grid.join edge51 edge52) (Grid.join edge53 (Grid.join edge54 edge55))) (Grid.join (Grid.join edge56 (Grid.join edge57 edge58)) (Grid.join edge59 (Grid.join edge60 edge61))))) (Grid.join (Grid.join (Grid.join (Grid.join edge62 edge63) (Grid.join edge64 (Grid.join edge65 edge66))) (Grid.join (Grid.join edge67 edge68) (Grid.join edge69 (Grid.join edge70 edge71)))) (Grid.join (Grid.join (Grid.join edge72 edge73) (Grid.join edge74 (Grid.join edge75 edge76))) (Grid.join (Grid.join edge77 (Grid.join edge78 edge79)) (Grid.join edge80 (Grid.join edge81 edge82)))))))
end DusartWork.Range98000001
