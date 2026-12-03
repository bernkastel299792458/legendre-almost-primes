import Mertens.Range18000001Input
namespace DusartWork.Range18000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge192 : Span 4243 mask 16643857 16653137 3459403811514368 3459442021239773 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811061063926/1000000000000) (2811094586506/1000000000000) (16628109165055/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge193 : Span 4243 mask 16653137 16662433 3459442021239773 3459479736794365 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811094586501/1000000000000) (2811128147029/1000000000000) (16628667222458/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge194 : Span 4243 mask 16662433 16671653 3459479736794365 3459517498532254 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811128147024/1000000000000) (2811161413574/1000000000000) (16629220409981/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge195 : Span 4243 mask 16671653 16680913 3459517498532254 3459554969355211 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811161413569/1000000000000) (2811194804819/1000000000000) (16629775689610/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge196 : Span 4243 mask 16680913 16690033 3459554969355211 3459592554475482 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811194804814/1000000000000) (2811227672025/1000000000000) (16630322272870/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge197 : Span 4243 mask 16690033 16699391 3459592554475482 3459629579447907 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811227672020/1000000000000) (2811261377166/1000000000000) (16630882809659/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge198 : Span 4243 mask 16699391 16708981 3459629579447907 3459667526765611 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811261377161/1000000000000) (2811295897143/1000000000000) (16631456917266/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge199 : Span 4243 mask 16708981 16718489 3459667526765611 3459706328464621 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811295897138/1000000000000) (2811330101226/1000000000000) (16632025790726/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge200 : Span 4243 mask 16718489 16727947 3459706328464621 3459744838707764 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811330101221/1000000000000) (2811364104985/1000000000000) (16632591351748/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge201 : Span 4243 mask 16727947 16737187 3459744838707764 3459783125569665 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811364104980/1000000000000) (2811397305306/1000000000000) (16633143568286/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge202 : Span 4243 mask 16737187 16746361 3459783125569665 3459820517288811 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811397305301/1000000000000) (2811430249265/1000000000000) (16633691538903/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge203 : Span 4243 mask 16746361 16755521 3459820517288811 3459857619398571 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811430249260/1000000000000) (2811463123866/1000000000000) (16634238373868/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge204 : Span 4243 mask 16755521 16764509 3459857619398571 3459894634322210 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811463123861/1000000000000) (2811495362657/1000000000000) (16634774650251/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge205 : Span 4243 mask 16764509 16773529 3459894634322210 3459930890611004 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811495362652/1000000000000) (2811527697812/1000000000000) (16635312546965/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge206 : Span 4243 mask 16773529 16782457 3459930890611004 3459967328913874 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811527697807/1000000000000) (2811559685016/1000000000000) (16635844672601/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge207 : Span 4243 mask 16782457 16791331 3459967328913874 3460003345293355 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811559685011/1000000000000) (2811591460877/1000000000000) (16636373299291/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge208 : Span 4243 mask 16791331 16799977 3460003345293355 3460039075338103 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811591460872/1000000000000) (2811622403202/1000000000000) (16636888075327/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge209 : Span 4243 mask 16799977 16809017 3460039075338103 3460073915389905 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811622403197/1000000000000) (2811654737528/1000000000000) (16637426026580/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge210 : Span 4243 mask 16809017 16817461 3460073915389905 3460110344440463 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811654737523/1000000000000) (2811684923430/1000000000000) (16637928249869/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge211 : Span 4243 mask 16817461 16825969 3460110344440463 3460144278700867 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811684923425/1000000000000) (2811715321875/1000000000000) (16638434024707/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge212 : Span 4243 mask 16825969 16834733 3460144278700867 3460178529805951 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811715321870/1000000000000) (2811746617956/1000000000000) (16638954750638/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge213 : Span 4243 mask 16834733 16843493 3460178529805951 3460213766300838 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811746617951/1000000000000) (2811777882498/1000000000000) (16639474968075/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge214 : Span 4243 mask 16843493 16852379 3460213766300838 3460248984375210 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811777882493/1000000000000) (2811809579130/1000000000000) (16640002391743/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge215 : Span 4243 mask 16852379 16861343 3460248984375210 3460284650975986 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811809579125/1000000000000) (2811841536044/1000000000000) (16640534163359/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge216 : Span 4243 mask 16861343 16870429 3460284650975986 3460320632628905 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811841536039/1000000000000) (2811873909516/1000000000000) (16641072883958/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge217 : Span 4243 mask 16870429 16879477 3460320632628905 3460357062133449 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811873909511/1000000000000) (2811906129233/1000000000000) (16641609063242/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge218 : Span 4243 mask 16879477 16888771 3460357062133449 3460393338208558 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811906129228/1000000000000) (2811939205892/1000000000000) (16642159521189/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge219 : Span 4243 mask 16888771 16897901 3460393338208558 3460430594237358 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811939205887/1000000000000) (2811971680106/1000000000000) (16642699970999/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge220 : Span 4243 mask 16897901 16906933 3460430594237358 3460467097435016 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2811971680101/1000000000000) (2812003787449/1000000000000) (16643234332458/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge221 : Span 4243 mask 16906933 16916101 3460467097435016 3460503248256033 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812003787444/1000000000000) (2812036359660/1000000000000) (16643776448238/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge222 : Span 4243 mask 16916101 16925383 3460503248256033 3460539912006650 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812036359655/1000000000000) (2812069317834/1000000000000) (16644325005756/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge223 : Span 4243 mask 16925383 16934513 3460539912006650 3460577021064995 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812069317829/1000000000000) (2812101717605/1000000000000) (16644864286811/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge224 : Span 4243 mask 16934513 16943533 3460577021064995 3460613511744437 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812101717600/1000000000000) (2812133708839/1000000000000) (16645396785067/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge225 : Span 4243 mask 16943533 16952359 3460613511744437 3460649518362814 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812133708834/1000000000000) (2812164994542/1000000000000) (16645917556151/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge226 : Span 4243 mask 16952359 16960481 3460649518362814 3460684776694352 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812164994537/1000000000000) (2812193769509/1000000000000) (16646396548777/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge227 : Span 4243 mask 16960481 16968953 3460684776694352 3460717164016052 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812193769504/1000000000000) (2812223768910/1000000000000) (16646895938197/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge228 : Span 4243 mask 16968953 16977167 3460717164016052 3460750928367192 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812223768905/1000000000000) (2812252839576/1000000000000) (16647379881585/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge229 : Span 4243 mask 16977167 16985173 3460750928367192 3460783615842846 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812252839571/1000000000000) (2812281159752/1000000000000) (16647851344985/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge230 : Span 4243 mask 16985173 16993381 3460783615842846 3460815492132250 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812281159747/1000000000000) (2812310179790/1000000000000) (16648334473264/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge231 : Span 4243 mask 16993381 17001631 3460815492132250 3460848214523163 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812310179785/1000000000000) (2812339333352/1000000000000) (16648819838597/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge232 : Span 4243 mask 17001631 17009479 3460848214523163 3460880987353961 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812339333347/1000000000000) (2812367052426/1000000000000) (16649281334864/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge233 : Span 4243 mask 17009479 17017267 3460880987353961 3460912223146604 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812367052421/1000000000000) (2812394546181/1000000000000) (16649739092425/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge234 : Span 4243 mask 17017267 17025131 3460912223146604 3460943179886483 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812394546176/1000000000000) (2812422294707/1000000000000) (16650201104540/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge235 : Span 4243 mask 17025131 17032723 3460943179886483 3460974387159744 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812422294702/1000000000000) (2812449070579/1000000000000) (16650646934164/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge236 : Span 4243 mask 17032723 17040467 3460974387159744 3461004522883793 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812449070574/1000000000000) (2812476369502/1000000000000) (16651101485096/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge237 : Span 4243 mask 17040467 17048303 3461004522883793 3461035305289827 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812476369497/1000000000000) (2812503979357/1000000000000) (16651561225951/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge238 : Span 4243 mask 17048303 17056591 3461035305289827 3461066337096949 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812503979352/1000000000000) (2812533167183/1000000000000) (16652047255913/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge239 : Span 4243 mask 17056591 17064589 3461066337096949 3461099202366123 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812533167178/1000000000000) (2812561319466/1000000000000) (16652516055652/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge240 : Span 4243 mask 17064589 17072339 3461099202366123 3461130930966492 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812561319461/1000000000000) (2812588585469/1000000000000) (16652970109405/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge241 : Span 4243 mask 17072339 17079991 3461130930966492 3461161590246182 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812588585464/1000000000000) (2812615493820/1000000000000) (16653418219395/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge242 : Span 4243 mask 17079991 17088017 3461161590246182 3461191906042747 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812615493815/1000000000000) (2812643703619/1000000000000) (16653888015594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge243 : Span 4243 mask 17088017 17095633 3461191906042747 3461223657229622 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812643703614/1000000000000) (2812670459364/1000000000000) (16654333608743/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge244 : Span 4243 mask 17095633 17103209 3461223657229622 3461253748117729 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812670459359/1000000000000) (2812697062053/1000000000000) (16654776664688/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge245 : Span 4243 mask 17103209 17110949 3461253748117729 3461283693628044 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812697062048/1000000000000) (2812724227721/1000000000000) (16655229108973/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge246 : Span 4243 mask 17110949 17118781 3461283693628044 3461314283538985 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812724227716/1000000000000) (2812751703033/1000000000000) (16655686722874/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge247 : Span 4243 mask 17118781 17126717 3461314283538985 3461345254032975 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812751703028/1000000000000) (2812779529597/1000000000000) (16656150199863/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge248 : Span 4243 mask 17126717 17134631 3461345254032975 3461376538872810 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812779529592/1000000000000) (2812807265414/1000000000000) (16656612178191/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge249 : Span 4243 mask 17134631 17142869 3461376538872810 3461407808986325 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812807265409/1000000000000) (2812836122316/1000000000000) (16657092843360/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge250 : Span 4243 mask 17142869 17151107 3461407808986325 3461440246079886 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812836122311/1000000000000) (2812864964523/1000000000000) (16657573277601/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge251 : Span 4243 mask 17151107 17159369 3461440246079886 3461472732975918 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812864964518/1000000000000) (2812893876011/1000000000000) (16658054879789/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge252 : Span 4243 mask 17159369 17167949 3461472732975918 3461505269538048 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812893876006/1000000000000) (2812923884671/1000000000000) (16658554773208/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge253 : Span 4243 mask 17167949 17176673 3461505269538048 3461539101019973 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812923884666/1000000000000) (2812954380678/1000000000000) (16659062800356/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge254 : Span 4243 mask 17176673 17185673 3461539101019973 3461573373683030 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812954380673/1000000000000) (2812985824282/1000000000000) (16659586629562/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge255 : Span 4243 mask 17185673 17194757 3461573373683030 3461608807212239 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2812985824277/1000000000000) (2813017543664/1000000000000) (16660115069736/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge256 : Span 4243 mask 17194757 17203933 3461608807212239 3461644483702602 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813017543659/1000000000000) (2813049566262/1000000000000) (16660648578438/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge257 : Span 4243 mask 17203933 17213491 3461644483702602 3461680533615231 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813049566257/1000000000000) (2813082902725/1000000000000) (16661203994801/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge258 : Span 4243 mask 17213491 17222809 3461680533615231 3461718067552677 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813082902720/1000000000000) (2813115383232/1000000000000) (16661745167937/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge259 : Span 4243 mask 17222809 17232167 3461718067552677 3461754666202723 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813115383227/1000000000000) (2813147984428/1000000000000) (16662288369606/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge260 : Span 4243 mask 17232167 17241097 3461754666202723 3461791376247593 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813147984423/1000000000000) (2813179077072/1000000000000) (16662806452268/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge261 : Span 4243 mask 17241097 17250367 3461791376247593 3461826369465142 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813179077067/1000000000000) (2813211335482/1000000000000) (16663343976580/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge262 : Span 4243 mask 17250367 17259527 3461826369465142 3461862648725111 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813211335477/1000000000000) (2813243193062/1000000000000) (16663874838843/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge263 : Span 4243 mask 17259527 17268983 3461862648725111 3461898517400156 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813243193057/1000000000000) (2813276061305/1000000000000) (16664422560146/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge264 : Span 4243 mask 17268983 17278301 3461898517400156 3461935539729828 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813276061300/1000000000000) (2813308431216/1000000000000) (16664961994750/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge265 : Span 4243 mask 17278301 17287661 3461935539729828 3461971955845294 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813308431211/1000000000000) (2813340928407/1000000000000) (16665503568002/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge266 : Span 4243 mask 17287661 17296703 3461971955845294 3462008547872355 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813340928402/1000000000000) (2813372303821/1000000000000) (16666026463274/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge267 : Span 4243 mask 17296703 17305559 3462008547872355 3462043884588315 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813372303816/1000000000000) (2813403016973/1000000000000) (16666538337335/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge268 : Span 4243 mask 17305559 17314487 3462043884588315 3462078422683822 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813403016968/1000000000000) (2813433962966/1000000000000) (16667054107892/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge269 : Span 4243 mask 17314487 17322709 3462078422683822 3462113268620994 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813433962961/1000000000000) (2813462446883/1000000000000) (16667528857646/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge270 : Span 4243 mask 17322709 17330647 3462113268620994 3462145369000805 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813462446878/1000000000000) (2813489933331/1000000000000) (16667986995100/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge271 : Span 4243 mask 17330647 17338943 3462145369000805 3462176285624497 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813489933326/1000000000000) (2813518645146/1000000000000) (16668465570137/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge272 : Span 4243 mask 17338943 17347049 3462176285624497 3462208615954756 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813518645141/1000000000000) (2813546685325/1000000000000) (16668932963438/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge273 : Span 4243 mask 17347049 17355301 3462208615954756 3462240216778221 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813546685320/1000000000000) (2813575216282/1000000000000) (16669408550835/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge274 : Span 4243 mask 17355301 17363611 3462240216778221 3462272321539103 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813575216277/1000000000000) (2813603933244/1000000000000) (16669887252481/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge275 : Span 4243 mask 17363611 17372191 3462272321539103 3462304604954335 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813603933239/1000000000000) (2813633567966/1000000000000) (16670381267283/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge276 : Span 4243 mask 17372191 17380603 3462304604954335 3462337974257548 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813633567961/1000000000000) (2813662607371/1000000000000) (16670865372254/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge277 : Span 4243 mask 17380603 17389051 3462337974257548 3462370679753149 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813662607366/1000000000000) (2813691756062/1000000000000) (16671351313251/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge278 : Span 4243 mask 17389051 17397469 3462370679753149 3462403498757703 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813691756057/1000000000000) (2813720786316/1000000000000) (16671835293837/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge279 : Span 4243 mask 17397469 17405527 3462403498757703 3462436172918877 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813720786311/1000000000000) (2813748561132/1000000000000) (16672298357427/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge280 : Span 4243 mask 17405527 17413261 3462436172918877 3462467474155920 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813748561127/1000000000000) (2813775206349/1000000000000) (16672742600353/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge281 : Span 4243 mask 17413261 17421029 3462467474155920 3462497468774359 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813775206344/1000000000000) (2813801956079/1000000000000) (16673188597681/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge282 : Span 4243 mask 17421029 17428967 3462497468774359 3462527578999204 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813801956074/1000000000000) (2813829278160/1000000000000) (16673644150108/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge283 : Span 4243 mask 17428967 17436869 3462527578999204 3462558321293792 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813829278155/1000000000000) (2813856463233/1000000000000) (16674097430514/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge284 : Span 4243 mask 17436869 17444767 3462558321293792 3462588920593248 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813856463228/1000000000000) (2813883621501/1000000000000) (16674550276254/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge285 : Span 4243 mask 17444767 17452691 3462588920593248 3462619506149529 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813883621496/1000000000000) (2813910856077/1000000000000) (16675004406760/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge286 : Span 4243 mask 17452691 17460761 3462619506149529 3462650142071846 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813910856072/1000000000000) (2813938578985/1000000000000) (16675466692766/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge287 : Span 4243 mask 17460761 17468917 3462650142071846 3462681343886050 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2813938578980/1000000000000) (2813966583532/1000000000000) (16675933688205/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part002 : Span 4243 mask 16643857 17468917 3459403811514368 3462681343886050 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge192 (Grid.join edge193 edge194)) (Grid.join edge195 (Grid.join edge196 edge197))) (Grid.join (Grid.join edge198 (Grid.join edge199 edge200)) (Grid.join edge201 (Grid.join edge202 edge203)))) (Grid.join (Grid.join (Grid.join edge204 (Grid.join edge205 edge206)) (Grid.join edge207 (Grid.join edge208 edge209))) (Grid.join (Grid.join edge210 (Grid.join edge211 edge212)) (Grid.join edge213 (Grid.join edge214 edge215))))) (Grid.join (Grid.join (Grid.join (Grid.join edge216 (Grid.join edge217 edge218)) (Grid.join edge219 (Grid.join edge220 edge221))) (Grid.join (Grid.join edge222 (Grid.join edge223 edge224)) (Grid.join edge225 (Grid.join edge226 edge227)))) (Grid.join (Grid.join (Grid.join edge228 (Grid.join edge229 edge230)) (Grid.join edge231 (Grid.join edge232 edge233))) (Grid.join (Grid.join edge234 (Grid.join edge235 edge236)) (Grid.join edge237 (Grid.join edge238 edge239)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge240 (Grid.join edge241 edge242)) (Grid.join edge243 (Grid.join edge244 edge245))) (Grid.join (Grid.join edge246 (Grid.join edge247 edge248)) (Grid.join edge249 (Grid.join edge250 edge251)))) (Grid.join (Grid.join (Grid.join edge252 (Grid.join edge253 edge254)) (Grid.join edge255 (Grid.join edge256 edge257))) (Grid.join (Grid.join edge258 (Grid.join edge259 edge260)) (Grid.join edge261 (Grid.join edge262 edge263))))) (Grid.join (Grid.join (Grid.join (Grid.join edge264 (Grid.join edge265 edge266)) (Grid.join edge267 (Grid.join edge268 edge269))) (Grid.join (Grid.join edge270 (Grid.join edge271 edge272)) (Grid.join edge273 (Grid.join edge274 edge275)))) (Grid.join (Grid.join (Grid.join edge276 (Grid.join edge277 edge278)) (Grid.join edge279 (Grid.join edge280 edge281))) (Grid.join (Grid.join edge282 (Grid.join edge283 edge284)) (Grid.join edge285 (Grid.join edge286 edge287)))))))
end DusartWork.Range18000001
