import Mertens.Range5000001Input
namespace DusartWork.Range5000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge288 : Span 2237 mask 4527869 4529839 3367632589596861 3367665405590238 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729535201129/1000000000000) (2729563583570/1000000000000) (15326196955991/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge289 : Span 2237 mask 4529839 4531841 3367665405590238 3367697461697341 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729563583565/1000000000000) (2729592413573/1000000000000) (15326638816669/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge290 : Span 2237 mask 4531841 4533953 3367697461697341 3367730000049701 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729592413568/1000000000000) (2729622812941/1000000000000) (15327104743876/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge291 : Span 2237 mask 4533953 4536121 3367730000049701 3367764260965479 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729622812936/1000000000000) (2729654002666/1000000000000) (15327582799521/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge292 : Span 2237 mask 4536121 4538491 3367764260965479 3367799249438893 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729654002661/1000000000000) (2729688080283/1000000000000) (15328105135915/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge293 : Span 2237 mask 4538491 4540763 3367799249438893 3367837692183092 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729688080278/1000000000000) (2729720730991/1000000000000) (15328605617573/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge294 : Span 2237 mask 4540763 4543031 3367837692183092 3367874380466242 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729720730986/1000000000000) (2729753306864/1000000000000) (15329104968406/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge295 : Span 2237 mask 4543031 4545269 3367874380466242 3367911050117756 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729753306859/1000000000000) (2729785434861/1000000000000) (15329597469763/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge296 : Span 2237 mask 4545269 4547377 3367911050117756 3367947207083904 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729785434856/1000000000000) (2729815681214/1000000000000) (15330061141183/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge297 : Span 2237 mask 4547377 4549739 3367947207083904 3367981366184635 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729815681209/1000000000000) (2729849554312/1000000000000) (15330580426647/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge298 : Span 2237 mask 4549739 4552151 3367981366184635 3368019465983591 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729849554307/1000000000000) (2729884125127/1000000000000) (15331110426473/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge299 : Span 2237 mask 4552151 4554323 3368019465983591 3368058288343268 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729884125122/1000000000000) (2729915239368/1000000000000) (15331587449751/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge300 : Span 2237 mask 4554323 4556399 3368058288343268 3368093385437009 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729915239363/1000000000000) (2729944963623/1000000000000) (15332043176539/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge301 : Span 2237 mask 4556399 4558633 3368093385437009 3368126736638599 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729944963618/1000000000000) (2729976934018/1000000000000) (15332533355848/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge302 : Span 2237 mask 4558633 4561001 3368126736638599 3368162786785214 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2729976934013/1000000000000) (2730010803848/1000000000000) (15333052674946/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge303 : Span 2237 mask 4561001 4563103 3368162786785214 3368200793276185 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730010803843/1000000000000) (2730040853354/1000000000000) (15333513432526/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge304 : Span 2237 mask 4563103 4565107 3368200793276185 3368234835994261 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730040853349/1000000000000) (2730069488157/1000000000000) (15333952510950/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge305 : Span 2237 mask 4565107 4567183 3368234835994261 3368266890842219 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730069488152/1000000000000) (2730099137639/1000000000000) (15334407161435/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge306 : Span 2237 mask 4567183 4569013 3368266890842219 3368300410767455 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730099137634/1000000000000) (2730125261840/1000000000000) (15334807765805/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge307 : Span 2237 mask 4569013 4570927 3368300410767455 3368329728320813 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730125261835/1000000000000) (2730152573263/1000000000000) (15335226586942/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge308 : Span 2237 mask 4570927 4573133 3368329728320813 3368360510279379 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730152573258/1000000000000) (2730184036211/1000000000000) (15335709085972/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge309 : Span 2237 mask 4573133 4575271 3368360510279379 3368395954347764 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730184036206/1000000000000) (2730214513890/1000000000000) (15336176489913/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge310 : Span 2237 mask 4575271 4577383 3368395954347764 3368430151987402 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730214513885/1000000000000) (2730244606041/1000000000000) (15336637995403/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge311 : Span 2237 mask 4577383 4579427 3368430151987402 3368464088322691 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730244606036/1000000000000) (2730273715237/1000000000000) (15337084439096/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge312 : Span 2237 mask 4579427 4581481 3368464088322691 3368496780557588 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730273715232/1000000000000) (2730302952907/1000000000000) (15337532866268/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge313 : Span 2237 mask 4581481 4583549 3368496780557588 3368529703637750 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730302952902/1000000000000) (2730332375758/1000000000000) (15337984146850/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge314 : Span 2237 mask 4583549 4585541 3368529703637750 3368562858034761 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730332375753/1000000000000) (2730360703937/1000000000000) (15338418650171/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge315 : Span 2237 mask 4585541 4587563 3368562858034761 3368594769914652 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730360703932/1000000000000) (2730389445343/1000000000000) (15338859504223/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge316 : Span 2237 mask 4587563 4589731 3368594769914652 3368627158155947 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730389445338/1000000000000) (2730420247057/1000000000000) (15339331974657/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge317 : Span 2237 mask 4589731 4591739 3368627158155947 3368661738872469 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730420247052/1000000000000) (2730448761760/1000000000000) (15339769377390/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge318 : Span 2237 mask 4591739 4593703 3368661738872469 3368693853300463 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730448761755/1000000000000) (2730476638793/1000000000000) (15340197010601/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge319 : Span 2237 mask 4593703 4595713 3368693853300463 3368725219060943 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730476638788/1000000000000) (2730505155608/1000000000000) (15340634470399/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge320 : Span 2237 mask 4595713 4597679 3368725219060943 3368757306130563 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730505155603/1000000000000) (2730533035325/1000000000000) (15341062168909/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge321 : Span 2237 mask 4597679 4599799 3368757306130563 3368788889297369 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730533035320/1000000000000) (2730563084679/1000000000000) (15341523164855/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge322 : Span 2237 mask 4599799 4601977 3368788889297369 3368822660131178 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730563084674/1000000000000) (2730593940780/1000000000000) (15341996551740/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge323 : Span 2237 mask 4601977 4604129 3368822660131178 3368857393344440 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730593940775/1000000000000) (2730624413260/1000000000000) (15342464067548/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge324 : Span 2237 mask 4604129 4606363 3368857393344440 3368891621291319 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730624413255/1000000000000) (2730656030821/1000000000000) (15342949166507/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge325 : Span 2237 mask 4606363 4608413 3368891621291319 3368927299223914 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730656030816/1000000000000) (2730685029882/1000000000000) (15343394104080/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge326 : Span 2237 mask 4608413 4610387 3368927299223914 3368959786446390 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730685029877/1000000000000) (2730712940873/1000000000000) (15343822359391/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge327 : Span 2237 mask 4610387 4612261 3368959786446390 3368991283262087 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730712940868/1000000000000) (2730739426157/1000000000000) (15344228750273/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge328 : Span 2237 mask 4612261 4614151 3368991283262087 3369021058860247 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730739426152/1000000000000) (2730766125963/1000000000000) (15344638443667/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge329 : Span 2237 mask 4614151 4616257 3369021058860247 3369051309422649 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730766125958/1000000000000) (2730795863456/1000000000000) (15345094761533/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge330 : Span 2237 mask 4616257 4618309 3369051309422649 3369084715992108 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730795863451/1000000000000) (2730824824553/1000000000000) (15345539178744/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge331 : Span 2237 mask 4618309 4620229 3369084715992108 3369117377576888 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730824824548/1000000000000) (2730851910246/1000000000000) (15345954828932/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge332 : Span 2237 mask 4620229 4622329 3369117377576888 3369147832415850 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730851910241/1000000000000) (2730881521498/1000000000000) (15346409248592/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge333 : Span 2237 mask 4622329 4624393 3369147832415850 3369181195425385 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730881521493/1000000000000) (2730910611168/1000000000000) (15346855677075/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge334 : Span 2237 mask 4624393 4626313 3369181195425385 3369213814044531 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730910611163/1000000000000) (2730937658914/1000000000000) (15347270780533/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge335 : Span 2237 mask 4626313 4628417 3369213814044531 3369244228418385 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730937658909/1000000000000) (2730967285008/1000000000000) (15347725466956/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge336 : Span 2237 mask 4628417 4630397 3369244228418385 3369277547557294 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730967285003/1000000000000) (2730995151978/1000000000000) (15348153167529/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge337 : Span 2237 mask 4630397 4632487 3369277547557294 3369308907627921 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2730995151973/1000000000000) (2731024553347/1000000000000) (15348604430880/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge338 : Span 2237 mask 4632487 4634527 3369308907627921 3369342197111768 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731024553342/1000000000000) (2731053237712/1000000000000) (15349044702155/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge339 : Span 2237 mask 4634527 4636613 3369342197111768 3369374500305642 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731053237707/1000000000000) (2731082554976/1000000000000) (15349494700760/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge340 : Span 2237 mask 4636613 4638659 3369374500305642 3369407517650895 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731082554971/1000000000000) (2731111296425/1000000000000) (15349935873813/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge341 : Span 2237 mask 4638659 4640719 3369407517650895 3369439792358103 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731111296420/1000000000000) (2731140220902/1000000000000) (15350379869097/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge342 : Span 2237 mask 4640719 4642877 3369439792358103 3369472295473591 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731140220897/1000000000000) (2731170506734/1000000000000) (15350844775161/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge343 : Span 2237 mask 4642877 4645153 3369472295473591 3369506479948342 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731170506729/1000000000000) (2731202432361/1000000000000) (15351334868334/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge344 : Span 2237 mask 4645153 4647283 3369506479948342 3369542344077109 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731202432356/1000000000000) (2731232294946/1000000000000) (15351793305720/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge345 : Span 2237 mask 4647283 4649371 3369542344077109 3369576012425567 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731232294941/1000000000000) (2731261554544/1000000000000) (15352242499599/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge346 : Span 2237 mask 4649371 4651453 3369576012425567 3369608939175387 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731261554539/1000000000000) (2731290716131/1000000000000) (15352690201875/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge347 : Span 2237 mask 4651453 4653713 3369608939175387 3369641850409736 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731290716126/1000000000000) (2731322355146/1000000000000) (15353175953562/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge348 : Span 2237 mask 4653713 4656089 3369641850409736 3369677406144744 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731322355141/1000000000000) (2731355600469/1000000000000) (15353686383333/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge349 : Span 2237 mask 4656089 4658617 3369677406144744 3369714876500622 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731355600464/1000000000000) (2731390952761/1000000000000) (15354229180940/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge350 : Span 2237 mask 4658617 4661093 3369714876500622 3369754501475305 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731390952756/1000000000000) (2731425558069/1000000000000) (15354760527958/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge351 : Span 2237 mask 4661093 4663583 3369754501475305 3369793622562622 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731425558064/1000000000000) (2731460339304/1000000000000) (15355294594785/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge352 : Span 2237 mask 4663583 4666117 3369793622562622 3369832723238379 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731460339299/1000000000000) (2731495714846/1000000000000) (15355837806262/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge353 : Span 2237 mask 4666117 4668539 3369832723238379 3369872525829858 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731495714841/1000000000000) (2731529507708/1000000000000) (15356356732735/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge354 : Span 2237 mask 4668539 4670929 3369872525829858 3369910620779057 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731529507703/1000000000000) (2731562835791/1000000000000) (15356868539200/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge355 : Span 2237 mask 4670929 4673353 3369910620779057 3369947973275912 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731562835786/1000000000000) (2731596619450/1000000000000) (15357387359170/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge356 : Span 2237 mask 4673353 4675613 3369947973275912 3369986029190294 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731596619445/1000000000000) (2731628100607/1000000000000) (15357870835106/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge357 : Span 2237 mask 4675613 4677899 3369986029190294 3370021418843641 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731628100602/1000000000000) (2731659927453/1000000000000) (15358359635472/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge358 : Span 2237 mask 4677899 4680041 3370021418843641 3370057272277462 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731659927448/1000000000000) (2731689734429/1000000000000) (15358817428542/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge359 : Span 2237 mask 4680041 4682129 3370057272277462 3370090944858416 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731689734424/1000000000000) (2731718775985/1000000000000) (15359263478984/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge360 : Span 2237 mask 4682129 4684103 3370090944858416 3370123641493722 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731718775980/1000000000000) (2731746219257/1000000000000) (15359684993213/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge361 : Span 2237 mask 4684103 4686007 3370123641493722 3370154401439210 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731746219252/1000000000000) (2731772677695/1000000000000) (15360091391863/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge362 : Span 2237 mask 4686007 4687799 3370154401439210 3370184188955541 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731772677690/1000000000000) (2731797569297/1000000000000) (15360473733896/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge363 : Span 2237 mask 4687799 4689689 3370184188955541 3370212284250702 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731797569292/1000000000000) (2731823811179/1000000000000) (15360876826926/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge364 : Span 2237 mask 4689689 4691801 3370212284250702 3370241807512939 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731823811174/1000000000000) (2731853122117/1000000000000) (15361327075241/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge365 : Span 2237 mask 4691801 4693901 3370241807512939 3370274916285215 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731853122112/1000000000000) (2731882252586/1000000000000) (15361774564419/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge366 : Span 2237 mask 4693901 4695919 3370274916285215 3370307530612169 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731882252581/1000000000000) (2731910232504/1000000000000) (15362204391621/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge367 : Span 2237 mask 4695919 4697753 3370307530612169 3370339173126354 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731910232499/1000000000000) (2731935650124/1000000000000) (15362594867257/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge368 : Span 2237 mask 4697753 4699727 3370339173126354 3370367688034623 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731935650119/1000000000000) (2731962996213/1000000000000) (15363014979889/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge369 : Span 2237 mask 4699727 4701589 3370367688034623 3370398586167141 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731962996208/1000000000000) (2731988779541/1000000000000) (15363411094651/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge370 : Span 2237 mask 4701589 4703443 3370398586167141 3370427556570976 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2731988779536/1000000000000) (2732014441289/1000000000000) (15363805351688/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge371 : Span 2237 mask 4703443 4705297 3370427556570976 3370456515587099 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732014441284/1000000000000) (2732040092265/1000000000000) (15364199453348/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge372 : Span 2237 mask 4705297 4707361 3370456515587099 3370485223502564 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732040092260/1000000000000) (2732068636032/1000000000000) (15364638011730/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge373 : Span 2237 mask 4707361 4709377 3370485223502564 3370517505653636 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732068636027/1000000000000) (2732096503124/1000000000000) (15365066185484/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge374 : Span 2237 mask 4709377 4711451 3370517505653636 3370548817810075 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732096503119/1000000000000) (2732125158692/1000000000000) (15365506486492/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge375 : Span 2237 mask 4711451 4713557 3370548817810075 3370581071754454 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732125158687/1000000000000) (2732154242646/1000000000000) (15365953382672/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge376 : Span 2237 mask 4713557 4715609 3370581071754454 3370613788644758 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732154242641/1000000000000) (2732182567548/1000000000000) (15366388627960/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge377 : Span 2237 mask 4715609 4717577 3370613788644758 3370645775494225 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732182567543/1000000000000) (2732209720621/1000000000000) (15366805878299/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge378 : Span 2237 mask 4717577 4719571 3370645775494225 3370676317816185 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732209720616/1000000000000) (2732237220122/1000000000000) (15367228463603/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge379 : Span 2237 mask 4719571 4721527 3370676317816185 3370707324398908 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732237220117/1000000000000) (2732264183540/1000000000000) (15367642822193/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge380 : Span 2237 mask 4721527 4723517 3370707324398908 3370737602998754 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732264183535/1000000000000) (2732291603441/1000000000000) (15368064207213/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge381 : Span 2237 mask 4723517 4725527 3370737602998754 3370768344413851 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732291603436/1000000000000) (2732319286432/1000000000000) (15368489647085/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge382 : Span 2237 mask 4725527 4727557 3370768344413851 3370799549726809 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732319286427/1000000000000) (2732347232150/1000000000000) (15368919136557/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge383 : Span 2237 mask 4727557 4729687 3370799549726809 3370830979735246 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732347232145/1000000000000) (2732376540766/1000000000000) (15369369584920/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part003 : Span 2237 mask 4527869 4729687 3367632589596861 3370830979735246 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge288 (Grid.join edge289 edge290)) (Grid.join edge291 (Grid.join edge292 edge293))) (Grid.join (Grid.join edge294 (Grid.join edge295 edge296)) (Grid.join edge297 (Grid.join edge298 edge299)))) (Grid.join (Grid.join (Grid.join edge300 (Grid.join edge301 edge302)) (Grid.join edge303 (Grid.join edge304 edge305))) (Grid.join (Grid.join edge306 (Grid.join edge307 edge308)) (Grid.join edge309 (Grid.join edge310 edge311))))) (Grid.join (Grid.join (Grid.join (Grid.join edge312 (Grid.join edge313 edge314)) (Grid.join edge315 (Grid.join edge316 edge317))) (Grid.join (Grid.join edge318 (Grid.join edge319 edge320)) (Grid.join edge321 (Grid.join edge322 edge323)))) (Grid.join (Grid.join (Grid.join edge324 (Grid.join edge325 edge326)) (Grid.join edge327 (Grid.join edge328 edge329))) (Grid.join (Grid.join edge330 (Grid.join edge331 edge332)) (Grid.join edge333 (Grid.join edge334 edge335)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge336 (Grid.join edge337 edge338)) (Grid.join edge339 (Grid.join edge340 edge341))) (Grid.join (Grid.join edge342 (Grid.join edge343 edge344)) (Grid.join edge345 (Grid.join edge346 edge347)))) (Grid.join (Grid.join (Grid.join edge348 (Grid.join edge349 edge350)) (Grid.join edge351 (Grid.join edge352 edge353))) (Grid.join (Grid.join edge354 (Grid.join edge355 edge356)) (Grid.join edge357 (Grid.join edge358 edge359))))) (Grid.join (Grid.join (Grid.join (Grid.join edge360 (Grid.join edge361 edge362)) (Grid.join edge363 (Grid.join edge364 edge365))) (Grid.join (Grid.join edge366 (Grid.join edge367 edge368)) (Grid.join edge369 (Grid.join edge370 edge371)))) (Grid.join (Grid.join (Grid.join edge372 (Grid.join edge373 edge374)) (Grid.join edge375 (Grid.join edge376 edge377))) (Grid.join (Grid.join edge378 (Grid.join edge379 edge380)) (Grid.join edge381 (Grid.join edge382 edge383)))))))
end DusartWork.Range5000001
