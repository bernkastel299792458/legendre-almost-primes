import Mertens.Range4000001Input
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge480 : Span 2001 mask 3378439 3379297 3345929024096703 3345947684540604 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710242750802/1000000000000) (2710259642335/1000000000000) (15033178257663/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge481 : Span 2001 mask 3379297 3380249 3345947684540604 3345967006141018 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710259642330/1000000000000) (2710278379097/1000000000000) (15033459933387/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge482 : Span 2001 mask 3380249 3381187 3345967006141018 3345987987153769 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710278379092/1000000000000) (2710296834815/1000000000000) (15033737389243/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge483 : Span 2001 mask 3381187 3382217 3345987987153769 3346008629388535 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710296834810/1000000000000) (2710317094399/1000000000000) (15034041969602/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge484 : Span 2001 mask 3382217 3383239 3346008629388535 3346031595483482 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710317094394/1000000000000) (2710337190125/1000000000000) (15034344092624/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge485 : Span 2001 mask 3383239 3384313 3346031595483482 3346054221803532 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710337190120/1000000000000) (2710358301359/1000000000000) (15034661489523/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge486 : Span 2001 mask 3384313 3385253 3346054221803532 3346077838976863 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710358301354/1000000000000) (2710376772740/1000000000000) (15034939203045/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge487 : Span 2001 mask 3385253 3386197 3346077838976863 3346098789218544 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710376772735/1000000000000) (2710395317218/1000000000000) (15035218020730/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge488 : Span 2001 mask 3386197 3387079 3346098789218544 3346119733574184 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710395317213/1000000000000) (2710412638750/1000000000000) (15035478456006/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge489 : Span 2001 mask 3387079 3387863 3346119733574184 3346139011127328 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710412638745/1000000000000) (2710428031630/1000000000000) (15035709897103/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge490 : Span 2001 mask 3387863 3388687 3346139011127328 3346156290605369 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710428031625/1000000000000) (2710444205767/1000000000000) (15035953088699/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge491 : Span 2001 mask 3388687 3389521 3346156290605369 3346174562206135 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710444205762/1000000000000) (2710460571921/1000000000000) (15036199171441/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge492 : Span 2001 mask 3389521 3390323 3346174562206135 3346193161597896 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710460571916/1000000000000) (2710476306068/1000000000000) (15036435755056/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge493 : Span 2001 mask 3390323 3391117 3346193161597896 3346210760340736 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710476306063/1000000000000) (2710491879355/1000000000000) (15036669923611/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge494 : Span 2001 mask 3391117 3391939 3346210760340736 3346228354920244 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710491879350/1000000000000) (2710507997729/1000000000000) (15036912292244/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge495 : Span 2001 mask 3391939 3392951 3346228354920244 3346246276816526 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710507997724/1000000000000) (2710527836042/1000000000000) (15037210602167/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge496 : Span 2001 mask 3392951 3393893 3346246276816526 3346268838465909 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710527836037/1000000000000) (2710546296469/1000000000000) (15037488198059/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge497 : Span 2001 mask 3393893 3394847 3346268838465909 3346289403514483 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710546296464/1000000000000) (2710564986492/1000000000000) (15037769251688/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge498 : Span 2001 mask 3394847 3395723 3346289403514483 3346310626346308 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710564986487/1000000000000) (2710582143468/1000000000000) (15038027256540/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge499 : Span 2001 mask 3395723 3396581 3346310626346308 3346329854566976 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710582143463/1000000000000) (2710598943327/1000000000000) (15038279895411/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge500 : Span 2001 mask 3396581 3397393 3346329854566976 3346348746651922 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710598943322/1000000000000) (2710614838327/1000000000000) (15038518930769/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge501 : Span 2001 mask 3397393 3398141 3346348746651922 3346366640380280 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710614838322/1000000000000) (2710629476934/1000000000000) (15038739075353/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge502 : Span 2001 mask 3398141 3399007 3346366640380280 3346383204801805 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710629476929/1000000000000) (2710646420549/1000000000000) (15038993888108/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge503 : Span 2001 mask 3399007 3399943 3346383204801805 3346402414220105 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710646420544/1000000000000) (2710664728563/1000000000000) (15039269224742/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge504 : Span 2001 mask 3399943 3400907 3346402414220105 3346422942985482 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710664728558/1000000000000) (2710683578635/1000000000000) (15039552718719/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge505 : Span 2001 mask 3400907 3401777 3346422942985482 3346444128067007 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710683578630/1000000000000) (2710700585738/1000000000000) (15039808500115/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge506 : Span 2001 mask 3401777 3402647 3346444128067007 3346463322241121 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710700585733/1000000000000) (2710717588203/1000000000000) (15040064216104/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge507 : Span 2001 mask 3402647 3403409 3346463322241121 3346482511889882 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710717588198/1000000000000) (2710732476208/1000000000000) (15040288134333/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge508 : Span 2001 mask 3403409 3404083 3346482511889882 3346499051048604 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710732476203/1000000000000) (2710745641902/1000000000000) (15040486151459/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge509 : Span 2001 mask 3404083 3404651 3346499051048604 3346513933664983 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710745641897/1000000000000) (2710756734868/1000000000000) (15040652995986/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge510 : Span 2001 mask 3404651 3405289 3346513933664983 3346526498983472 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710756734863/1000000000000) (2710769192571/1000000000000) (15040840369150/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge511 : Span 2001 mask 3405289 3405973 3346526498983472 3346540383970306 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710769192566/1000000000000) (2710782545715/1000000000000) (15041041212989/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge512 : Span 2001 mask 3405973 3406747 3346540383970306 3346555588293171 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710782545710/1000000000000) (2710797652402/1000000000000) (15041268435009/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge513 : Span 2001 mask 3406747 3407431 3346555588293171 3346572441642067 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710797652397/1000000000000) (2710810999451/1000000000000) (15041469192901/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge514 : Span 2001 mask 3407431 3408281 3346572441642067 3346587639215409 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710810999446/1000000000000) (2710827581716/1000000000000) (15041718616586/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge515 : Span 2001 mask 3408281 3409033 3346587639215409 3346606136364070 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710827581711/1000000000000) (2710842248466/1000000000000) (15041939231334/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge516 : Span 2001 mask 3409033 3409699 3346606136364070 3346622648367293 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710842248461/1000000000000) (2710855235021/1000000000000) (15042134575571/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge517 : Span 2001 mask 3409699 3410431 3346622648367293 3346637175819143 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710855235016/1000000000000) (2710869505411/1000000000000) (15042349234237/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge518 : Span 2001 mask 3410431 3411049 3346637175819143 3346653350908769 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710869505406/1000000000000) (2710881550821/1000000000000) (15042530426589/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge519 : Span 2001 mask 3411049 3411649 3346653350908769 3346666882813213 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710881550816/1000000000000) (2710893243167/1000000000000) (15042706310089/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge520 : Span 2001 mask 3411649 3412151 3346666882813213 3346680082520929 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710893243162/1000000000000) (2710903024078/1000000000000) (15042853442186/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge521 : Span 2001 mask 3412151 3412649 3346680082520929 3346690970689475 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710903024073/1000000000000) (2710912725538/1000000000000) (15042999380528/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge522 : Span 2001 mask 3412649 3413129 3346690970689475 3346702187174961 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710912725533/1000000000000) (2710922074914/1000000000000) (15043140023837/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge523 : Span 2001 mask 3413129 3413639 3346702187174961 3346712412511376 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710922074909/1000000000000) (2710932007089/1000000000000) (15043289435682/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge524 : Span 2001 mask 3413639 3414163 3346712412511376 3346723625683489 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710932007084/1000000000000) (2710942210264/1000000000000) (15043442925780/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge525 : Span 2001 mask 3414163 3414581 3346723625683489 3346735167188154 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710942210259/1000000000000) (2710950348240/1000000000000) (15043565349465/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge526 : Span 2001 mask 3414581 3415051 3346735167188154 3346744399106431 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710950348235/1000000000000) (2710959497328/1000000000000) (15043702984992/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge527 : Span 2001 mask 3415051 3415627 3346744399106431 3346754618511384 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710959497323/1000000000000) (2710970707996/1000000000000) (15043871635894/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge528 : Span 2001 mask 3415627 3416239 3346754618511384 3346767143397585 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710970707991/1000000000000) (2710982617121/1000000000000) (15044050796317/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge529 : Span 2001 mask 3416239 3416887 3346767143397585 3346780654680895 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710982617116/1000000000000) (2710995224304/1000000000000) (15044240460609/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge530 : Span 2001 mask 3416887 3417521 3346780654680895 3346794822432956 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2710995224299/1000000000000) (2711007556642/1000000000000) (15044425992407/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge531 : Span 2001 mask 3417521 3418069 3346794822432956 3346808658210353 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711007556637/1000000000000) (2711018214173/1000000000000) (15044586329700/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge532 : Span 2001 mask 3418069 3418699 3346808658210353 3346820844913541 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711018214168/1000000000000) (2711030464193/1000000000000) (15044770627311/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge533 : Span 2001 mask 3418699 3419309 3346820844913541 3346834675856626 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711030464188/1000000000000) (2711042323029/1000000000000) (15044949041843/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge534 : Span 2001 mask 3419309 3420023 3346834675856626 3346847845570092 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711042323024/1000000000000) (2711056200835/1000000000000) (15045157834165/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge535 : Span 2001 mask 3420023 3420631 3346847845570092 3346863646222019 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711056200830/1000000000000) (2711068015914/1000000000000) (15045335594947/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge536 : Span 2001 mask 3420631 3421219 3346863646222019 3346876811224094 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711068015909/1000000000000) (2711079440209/1000000000000) (15045507478283/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge537 : Span 2001 mask 3421219 3421903 3346876811224094 3346889644468111 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711079440204/1000000000000) (2711092727061/1000000000000) (15045707387039/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge538 : Span 2001 mask 3421903 3422521 3346889644468111 3346904778393300 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711092727056/1000000000000) (2711104729412/1000000000000) (15045887971994/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge539 : Span 2001 mask 3422521 3423289 3346904778393300 3346918264771599 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711104729407/1000000000000) (2711119641736/1000000000000) (15046112342814/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge540 : Span 2001 mask 3423289 3424037 3346918264771599 3346935036740934 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711119641731/1000000000000) (2711134162288/1000000000000) (15046330822263/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge541 : Span 2001 mask 3424037 3424699 3346935036740934 3346951147618411 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711134162283/1000000000000) (2711147010544/1000000000000) (15046524142607/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge542 : Span 2001 mask 3424699 3425291 3346951147618411 3346965611840751 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711147010539/1000000000000) (2711158497979/1000000000000) (15046696989575/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge543 : Span 2001 mask 3425291 3425927 3346965611840751 3346978758715238 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711158497974/1000000000000) (2711170836851/1000000000000) (15046882649994/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge544 : Span 2001 mask 3425927 3426509 3346978758715238 3346992560402054 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711170836846/1000000000000) (2711182125943/1000000000000) (15047052516594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge545 : Span 2001 mask 3426509 3427121 3346992560402054 3347005374209775 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711182125938/1000000000000) (2711193994742/1000000000000) (15047231108085/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge546 : Span 2001 mask 3427121 3427691 3347005374209775 3347018514317231 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711193994737/1000000000000) (2711205046982/1000000000000) (15047397414616/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge547 : Span 2001 mask 3427691 3428239 3347018514317231 3347030995405141 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711205046977/1000000000000) (2711215670796/1000000000000) (15047557276225/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge548 : Span 2001 mask 3428239 3428819 3347030995405141 3347043145990282 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711215670791/1000000000000) (2711226913007/1000000000000) (15047726444986/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge549 : Span 2001 mask 3428819 3429403 3347043145990282 3347055622848016 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711226913002/1000000000000) (2711238230701/1000000000000) (15047896751518/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge550 : Span 2001 mask 3429403 3429989 3347055622848016 3347068425807108 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711238230696/1000000000000) (2711249585089/1000000000000) (15048067612142/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge551 : Span 2001 mask 3429989 3430643 3347068425807108 3347081226260048 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711249585084/1000000000000) (2711262254608/1000000000000) (15048258265132/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge552 : Span 2001 mask 3430643 3431327 3347081226260048 3347095665100502 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711262254603/1000000000000) (2711275502543/1000000000000) (15048457624792/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge553 : Span 2001 mask 3431327 3431963 3347095665100502 3347110429418521 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711275502538/1000000000000) (2711287818271/1000000000000) (15048642958649/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge554 : Span 2001 mask 3431963 3432547 3347110429418521 3347124206999562 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711287818266/1000000000000) (2711299124910/1000000000000) (15048813109177/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge555 : Span 2001 mask 3432547 3433127 3347124206999562 3347136998182261 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711299124905/1000000000000) (2711310352075/1000000000000) (15048982065641/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge556 : Span 2001 mask 3433127 3433613 3347136998182261 3347149787398816 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711310352070/1000000000000) (2711319758108/1000000000000) (15049123617528/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge557 : Span 2001 mask 3433613 3434161 3347149787398816 3347160279482136 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711319758103/1000000000000) (2711330362385/1000000000000) (15049283203443/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge558 : Span 2001 mask 3434161 3434681 3347160279482136 3347172081397358 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711330362380/1000000000000) (2711340423169/1000000000000) (15049434611789/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge559 : Span 2001 mask 3434681 3435323 3347172081397358 3347183553452171 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711340423164/1000000000000) (2711352842126/1000000000000) (15049621511244/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge560 : Span 2001 mask 3435323 3435881 3347183553452171 3347197317496944 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711352842121/1000000000000) (2711363634164/1000000000000) (15049783928195/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge561 : Span 2001 mask 3435881 3436403 3347197317496944 3347209768668058 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711363634159/1000000000000) (2711373728248/1000000000000) (15049935842755/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge562 : Span 2001 mask 3436403 3436843 3347209768668058 3347220907752377 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711373728243/1000000000000) (2711382235402/1000000000000) (15050063875420/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge563 : Span 2001 mask 3436843 3437227 3347220907752377 3347230407521886 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711382235397/1000000000000) (2711389658878/1000000000000) (15050175599624/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge564 : Span 2001 mask 3437227 3437617 3347230407521886 3347238923663286 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711389658873/1000000000000) (2711397197441/1000000000000) (15050289056744/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge565 : Span 2001 mask 3437617 3437953 3347238923663286 3347247438934032 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711397197436/1000000000000) (2711403691471/1000000000000) (15050386794095/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge566 : Span 2001 mask 3437953 3438263 3347247438934032 3347254643454773 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711403691466/1000000000000) (2711409682387/1000000000000) (15050476959966/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge567 : Span 2001 mask 3438263 3438593 3347254643454773 3347261519853472 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711409682382/1000000000000) (2711416059181/1000000000000) (15050572934056/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge568 : Span 2001 mask 3438593 3438889 3347261519853472 3347268723032011 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711416059176/1000000000000) (2711421778416/1000000000000) (15050659012071/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge569 : Span 2001 mask 3438889 3439237 3347268723032011 3347274943298605 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711421778411/1000000000000) (2711428501711/1000000000000) (15050760202425/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge570 : Span 2001 mask 3439237 3439577 3347274943298605 3347282799746097 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711428501706/1000000000000) (2711435069746/1000000000000) (15050859056675/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge571 : Span 2001 mask 3439577 3439867 3347282799746097 3347290000898091 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711435069741/1000000000000) (2711440671347/1000000000000) (15050943365814/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge572 : Span 2001 mask 3439867 3440131 3347290000898091 3347296219547752 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711440671342/1000000000000) (2711445770297/1000000000000) (15051020110022/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge573 : Span 2001 mask 3440131 3440419 3347296219547752 3347302110422104 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711445770292/1000000000000) (2711451332312/1000000000000) (15051103824260/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge574 : Span 2001 mask 3440419 3440771 3347302110422104 3347308328029532 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711451332307/1000000000000) (2711458129657/1000000000000) (15051206132146/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge575 : Span 2001 mask 3440771 3441091 3347308328029532 3347315853804288 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711458129652/1000000000000) (2711464308417/1000000000000) (15051299130233/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part005 : Span 2001 mask 3378439 3441091 3345929024096703 3347315853804288 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge480 (Grid.join edge481 edge482)) (Grid.join edge483 (Grid.join edge484 edge485))) (Grid.join (Grid.join edge486 (Grid.join edge487 edge488)) (Grid.join edge489 (Grid.join edge490 edge491)))) (Grid.join (Grid.join (Grid.join edge492 (Grid.join edge493 edge494)) (Grid.join edge495 (Grid.join edge496 edge497))) (Grid.join (Grid.join edge498 (Grid.join edge499 edge500)) (Grid.join edge501 (Grid.join edge502 edge503))))) (Grid.join (Grid.join (Grid.join (Grid.join edge504 (Grid.join edge505 edge506)) (Grid.join edge507 (Grid.join edge508 edge509))) (Grid.join (Grid.join edge510 (Grid.join edge511 edge512)) (Grid.join edge513 (Grid.join edge514 edge515)))) (Grid.join (Grid.join (Grid.join edge516 (Grid.join edge517 edge518)) (Grid.join edge519 (Grid.join edge520 edge521))) (Grid.join (Grid.join edge522 (Grid.join edge523 edge524)) (Grid.join edge525 (Grid.join edge526 edge527)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge528 (Grid.join edge529 edge530)) (Grid.join edge531 (Grid.join edge532 edge533))) (Grid.join (Grid.join edge534 (Grid.join edge535 edge536)) (Grid.join edge537 (Grid.join edge538 edge539)))) (Grid.join (Grid.join (Grid.join edge540 (Grid.join edge541 edge542)) (Grid.join edge543 (Grid.join edge544 edge545))) (Grid.join (Grid.join edge546 (Grid.join edge547 edge548)) (Grid.join edge549 (Grid.join edge550 edge551))))) (Grid.join (Grid.join (Grid.join (Grid.join edge552 (Grid.join edge553 edge554)) (Grid.join edge555 (Grid.join edge556 edge557))) (Grid.join (Grid.join edge558 (Grid.join edge559 edge560)) (Grid.join edge561 (Grid.join edge562 edge563)))) (Grid.join (Grid.join (Grid.join edge564 (Grid.join edge565 edge566)) (Grid.join edge567 (Grid.join edge568 edge569))) (Grid.join (Grid.join edge570 (Grid.join edge571 edge572)) (Grid.join edge573 (Grid.join edge574 edge575)))))))
end DusartWork.Range4000001
