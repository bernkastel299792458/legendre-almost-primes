import Mertens.Range4000001Input
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge96 : Span 2001 mask 3130537 3131641 3340196650167466 3340226495801709 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705160370445/1000000000000) (2705183944398/1000000000000) (14957067706282/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge97 : Span 2001 mask 3131641 3132907 3340226495801709 3340253094833418 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705183944393/1000000000000) (2705210966656/1000000000000) (14957471885487/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge98 : Span 2001 mask 3132907 3134123 3340253094833418 3340283635784398 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705210966651/1000000000000) (2705236910718/1000000000000) (14957859948099/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge99 : Span 2001 mask 3134123 3135401 3340283635784398 3340312728243825 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705236910713/1000000000000) (2705264166014/1000000000000) (14958267634558/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge100 : Span 2001 mask 3135401 3136649 3340312728243825 3340343603862210 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705264166009/1000000000000) (2705290770079/1000000000000) (14958665590574/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge101 : Span 2001 mask 3136649 3138067 3340343603862210 3340373389836738 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705290770074/1000000000000) (2705320984394/1000000000000) (14959117563229/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge102 : Span 2001 mask 3138067 3139483 3340373389836738 3340407466718846 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705320984389/1000000000000) (2705351141561/1000000000000) (14959568694649/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge103 : Span 2001 mask 3139483 3140911 3340407466718846 3340441170482941 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705351141556/1000000000000) (2705381539606/1000000000000) (14960023443197/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge104 : Span 2001 mask 3140911 3142441 3340441170482941 3340475574919156 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705381539601/1000000000000) (2705414092582/1000000000000) (14960510444412/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge105 : Span 2001 mask 3142441 3143993 3340475574919156 3340512112650175 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705414092577/1000000000000) (2705447096370/1000000000000) (14961004206068/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge106 : Span 2001 mask 3143993 3145511 3340512112650175 3340549347620711 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705447096365/1000000000000) (2705479360327/1000000000000) (14961486915048/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge107 : Span 2001 mask 3145511 3147049 3340549347620711 3340585848844214 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705479360322/1000000000000) (2705512032432/1000000000000) (14961975746312/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge108 : Span 2001 mask 3147049 3148567 3340585848844214 3340622332101282 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705512032427/1000000000000) (2705544262973/1000000000000) (14962457986662/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge109 : Span 2001 mask 3148567 3150047 3340622332101282 3340658797940185 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705544262968/1000000000000) (2705575670733/1000000000000) (14962927931328/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge110 : Span 2001 mask 3150047 3151559 3340658797940185 3340694174585539 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705575670728/1000000000000) (2705607741327/1000000000000) (14963407809006/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge111 : Span 2001 mask 3151559 3152911 3340694174585539 3340730249694220 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705607741322/1000000000000) (2705636404309/1000000000000) (14963836711046/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge112 : Span 2001 mask 3152911 3154147 3340730249694220 3340762382011730 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705636404304/1000000000000) (2705662596571/1000000000000) (14964228652904/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge113 : Span 2001 mask 3154147 3155407 3340762382011730 3340792004004457 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705662596566/1000000000000) (2705689286152/1000000000000) (14964628047225/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge114 : Span 2001 mask 3155407 3156599 3340792004004457 3340821970570661 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705689286147/1000000000000) (2705714524879/1000000000000) (14965005740153/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge115 : Span 2001 mask 3156599 3157751 3340821970570661 3340850499981783 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705714524874/1000000000000) (2705738907009/1000000000000) (14965370623320/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge116 : Span 2001 mask 3157751 3159067 3340850499981783 3340877948680306 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705738907004/1000000000000) (2705766748597/1000000000000) (14965787288805/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge117 : Span 2001 mask 3159067 3160379 3340877948680306 3340909305389279 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705766748592/1000000000000) (2705794493246/1000000000000) (14966202515083/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge118 : Span 2001 mask 3160379 3161801 3340909305389279 3340940292533321 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705794493241/1000000000000) (2705824550175/1000000000000) (14966652359922/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge119 : Span 2001 mask 3161801 3163417 3340940292533321 3340974112374198 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705824550170/1000000000000) (2705858690195/1000000000000) (14967163330464/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge120 : Span 2001 mask 3163417 3164911 3340974112374198 3341012542690263 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705858690190/1000000000000) (2705890236266/1000000000000) (14967635493104/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge121 : Span 2001 mask 3164911 3166211 3341012542690263 3341048110138029 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705890236261/1000000000000) (2705917673070/1000000000000) (14968046162814/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge122 : Span 2001 mask 3166211 3167429 3341048110138029 3341079041918955 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705917673065/1000000000000) (2705943368342/1000000000000) (14968430775775/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge123 : Span 2001 mask 3167429 3168827 3341079041918955 3341108183979354 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705943368337/1000000000000) (2705972847955/1000000000000) (14968872045832/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge124 : Span 2001 mask 3168827 3170201 3341108183979354 3341141220341984 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2705972847950/1000000000000) (2706001807965/1000000000000) (14969305550786/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge125 : Span 2001 mask 3170201 3171547 3341141220341984 3341173887565144 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706001807960/1000000000000) (2706030164833/1000000000000) (14969730039435/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge126 : Span 2001 mask 3171547 3172717 3341173887565144 3341205832125005 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706030164828/1000000000000) (2706054803392/1000000000000) (14970098876549/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge127 : Span 2001 mask 3172717 3173813 3341205832125005 3341233507374434 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706054803387/1000000000000) (2706077874823/1000000000000) (14970444262141/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge128 : Span 2001 mask 3173813 3174953 3341233507374434 3341259399022434 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706077874818/1000000000000) (2706101863464/1000000000000) (14970803387052/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge129 : Span 2001 mask 3174953 3176171 3341259399022434 3341286344838753 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706101863459/1000000000000) (2706127483281/1000000000000) (14971186941212/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge130 : Span 2001 mask 3176171 3177457 3341286344838753 3341315406507750 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706127483276/1000000000000) (2706154522060/1000000000000) (14971591749305/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge131 : Span 2001 mask 3177457 3178759 3341315406507750 3341345873549023 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706154522055/1000000000000) (2706181885357/1000000000000) (14972001427019/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge132 : Span 2001 mask 3178759 3180223 3341345873549023 3341376681833329 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706181885352/1000000000000) (2706212639027/1000000000000) (14972461878086/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge133 : Span 2001 mask 3180223 3181663 3341376681833329 3341411015272947 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706212639022/1000000000000) (2706242873808/1000000000000) (14972914574040/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge134 : Span 2001 mask 3181663 3182951 3341411015272947 3341445333765884 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706242873803/1000000000000) (2706269904775/1000000000000) (14973319311866/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge135 : Span 2001 mask 3182951 3184099 3341445333765884 3341475748599378 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706269904770/1000000000000) (2706293987760/1000000000000) (14973679918430/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge136 : Span 2001 mask 3184099 3185321 3341475748599378 3341502616930615 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706293987755/1000000000000) (2706319612956/1000000000000) (14974063626842/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge137 : Span 2001 mask 3185321 3186569 3341502616930615 3341531595345178 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706319612951/1000000000000) (2706345772548/1000000000000) (14974455347357/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge138 : Span 2001 mask 3186569 3187813 3341531595345178 3341560915939000 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706345772543/1000000000000) (2706371837420/1000000000000) (14974845659709/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge139 : Span 2001 mask 3187813 3188989 3341560915939000 3341590225014365 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706371837415/1000000000000) (2706396467549/1000000000000) (14975214496632/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge140 : Span 2001 mask 3188989 3190079 3341590225014365 3341618112069111 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706396467544/1000000000000) (2706419287845/1000000000000) (14975556239347/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge141 : Span 2001 mask 3190079 3191263 3341618112069111 3341643872060507 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706419287840/1000000000000) (2706444066706/1000000000000) (14975927321171/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge142 : Span 2001 mask 3191263 3192391 3341643872060507 3341671739255905 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706444066701/1000000000000) (2706467664473/1000000000000) (14976280723787/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge143 : Span 2001 mask 3192391 3193453 3341671739255905 3341698186007976 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706467664468/1000000000000) (2706489873392/1000000000000) (14976613334483/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge144 : Span 2001 mask 3193453 3194533 3341698186007976 3341723213956222 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706489873387/1000000000000) (2706512450654/1000000000000) (14976951469229/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge145 : Span 2001 mask 3194533 3195623 3341723213956222 3341748585930933 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706512450649/1000000000000) (2706535228711/1000000000000) (14977292618963/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge146 : Span 2001 mask 3195623 3196703 3341748585930933 3341774301365098 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706535228706/1000000000000) (2706557789621/1000000000000) (14977630524136/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge147 : Span 2001 mask 3196703 3197771 3341774301365098 3341799656162201 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706557789616/1000000000000) (2706580091861/1000000000000) (14977964562560/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge148 : Span 2001 mask 3197771 3198799 3341799656162201 3341824650576661 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706580091856/1000000000000) (2706601551306/1000000000000) (14978285984825/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge149 : Span 2001 mask 3198799 3199787 3341824650576661 3341848933495307 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706601551301/1000000000000) (2706622168822/1000000000000) (14978594803057/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge150 : Span 2001 mask 3199787 3200599 3341848933495307 3341872153755864 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706622168817/1000000000000) (2706639108499/1000000000000) (14978848537755/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge151 : Span 2001 mask 3200599 3201421 3341872153755864 3341891147276310 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706639108494/1000000000000) (2706656252123/1000000000000) (14979105331706/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge152 : Span 2001 mask 3201421 3202183 3341891147276310 3341910487661727 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706656252118/1000000000000) (2706672140194/1000000000000) (14979343322688/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge153 : Span 2001 mask 3202183 3202873 3341910487661727 3341928417854409 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706672140189/1000000000000) (2706686523551/1000000000000) (14979558777480/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge154 : Span 2001 mask 3202873 3203539 3341928417854409 3341944586531202 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706686523546/1000000000000) (2706700403482/1000000000000) (14979766694174/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge155 : Span 2001 mask 3203539 3204247 3341944586531202 3341960049154276 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706700403477/1000000000000) (2706715155350/1000000000000) (14979987675338/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge156 : Span 2001 mask 3204247 3204973 3341960049154276 3341976913263437 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706715155345/1000000000000) (2706730278655/1000000000000) (14980214223967/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge157 : Span 2001 mask 3204973 3205859 3341976913263437 3341993773247460 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706730278650/1000000000000) (2706748729968/1000000000000) (14980490631150/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge158 : Span 2001 mask 3205859 3206717 3341993773247460 3342014491398774 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706748729963/1000000000000) (2706766592987/1000000000000) (14980758230319/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge159 : Span 2001 mask 3206717 3207431 3342014491398774 3342034853492388 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706766592982/1000000000000) (2706781454130/1000000000000) (14980980863162/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge160 : Span 2001 mask 3207431 3208091 3342034853492388 3342051350213064 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706781454125/1000000000000) (2706795188182/1000000000000) (14981186614152/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge161 : Span 2001 mask 3208091 3208811 3342051350213064 3342066790439081 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706795188177/1000000000000) (2706810167348/1000000000000) (14981411021507/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge162 : Span 2001 mask 3208811 3209431 3342066790439081 3342083631068668 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706810167343/1000000000000) (2706823063201/1000000000000) (14981604220830/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge163 : Span 2001 mask 3209431 3210091 3342083631068668 3342098363526046 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706823063196/1000000000000) (2706836788124/1000000000000) (14981809843617/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge164 : Span 2001 mask 3210091 3210661 3342098363526046 3342113794636763 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706836788119/1000000000000) (2706848639045/1000000000000) (14981987392913/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge165 : Span 2001 mask 3210661 3211289 3342113794636763 3342127119133874 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706848639040/1000000000000) (2706861693251/1000000000000) (14982182972138/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge166 : Span 2001 mask 3211289 3211829 3342127119133874 3342141843505902 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706861693246/1000000000000) (2706872916028/1000000000000) (14982351114776/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge167 : Span 2001 mask 3211829 3212329 3342141843505902 3342154462338193 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706872916023/1000000000000) (2706883305693/1000000000000) (14982506777199/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge168 : Span 2001 mask 3212329 3212927 3342154462338193 3342166027667156 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706883305688/1000000000000) (2706895729468/1000000000000) (14982692917643/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge169 : Span 2001 mask 3212927 3213619 3342166027667156 3342180043471190 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706895729463/1000000000000) (2706910103065/1000000000000) (14982908274385/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge170 : Span 2001 mask 3213619 3214333 3342180043471190 3342196157739326 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706910103060/1000000000000) (2706924930166/1000000000000) (14983130429125/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge171 : Span 2001 mask 3214333 3214949 3342196157739326 3342212969439352 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706924930161/1000000000000) (2706937719352/1000000000000) (14983322052389/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge172 : Span 2001 mask 3214949 3215593 3342212969439352 3342227326587398 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706937719347/1000000000000) (2706951087070/1000000000000) (14983522346548/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge173 : Span 2001 mask 3215593 3216121 3342227326587398 3342242381186862 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706951087065/1000000000000) (2706962044807/1000000000000) (14983686532954/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge174 : Span 2001 mask 3216121 3216611 3342242381186862 3342254633062217 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706962044802/1000000000000) (2706972212203/1000000000000) (14983838878800/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge175 : Span 2001 mask 3216611 3217121 3342254633062217 3342266183081585 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706972212198/1000000000000) (2706982792840/1000000000000) (14983997418199/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge176 : Span 2001 mask 3217121 3217673 3342266183081585 3342278081146955 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706982792835/1000000000000) (2706994242808/1000000000000) (14984168985463/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge177 : Span 2001 mask 3217673 3218143 3342278081146955 3342291026971775 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2706994242803/1000000000000) (2707003990223/1000000000000) (14984315043088/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge178 : Span 2001 mask 3218143 3218639 3342291026971775 3342301871897265 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707003990218/1000000000000) (2707014275210/1000000000000) (14984469157365/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge179 : Span 2001 mask 3218639 3219157 3342301871897265 3342313414771446 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707014275205/1000000000000) (2707025014581/1000000000000) (14984630082005/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge180 : Span 2001 mask 3219157 3219767 3342313414771446 3342325655044656 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707025014576/1000000000000) (2707037658967/1000000000000) (14984819554657/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge181 : Span 2001 mask 3219767 3220351 3342325655044656 3342339990802835 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707037658962/1000000000000) (2707049762018/1000000000000) (14985000917794/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge182 : Span 2001 mask 3220351 3220879 3342339990802835 3342353624872542 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707049762013/1000000000000) (2707060702488/1000000000000) (14985164861637/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge183 : Span 2001 mask 3220879 3221441 3342353624872542 3342365858449826 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707060702483/1000000000000) (2707072345356/1000000000000) (14985339332946/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge184 : Span 2001 mask 3221441 3221983 3342365858449826 3342378789076173 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707072345351/1000000000000) (2707083571834/1000000000000) (14985507566482/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge185 : Span 2001 mask 3221983 3222581 3342378789076173 3342391717412980 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707083571829/1000000000000) (2707095955907/1000000000000) (14985693149246/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge186 : Span 2001 mask 3222581 3223127 3342391717412980 3342405342005225 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707095955902/1000000000000) (2707107260963/1000000000000) (14985862564305/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge187 : Span 2001 mask 3223127 3223739 3342405342005225 3342418265634068 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707107260958/1000000000000) (2707119930137/1000000000000) (14986052423999/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge188 : Span 2001 mask 3223739 3224261 3342418265634068 3342432583979287 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707119930132/1000000000000) (2707130734169/1000000000000) (14986214334669/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge189 : Span 2001 mask 3224261 3224801 3342432583979287 3342444804771579 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707130734164/1000000000000) (2707141908791/1000000000000) (14986381800884/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge190 : Span 2001 mask 3224801 3225323 3342444804771579 3342457372667997 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707141908786/1000000000000) (2707152709028/1000000000000) (14986543658238/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge191 : Span 2001 mask 3225323 3225853 3342457372667997 3342469240480524 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707152709023/1000000000000) (2707163672879/1000000000000) (14986707969366/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 2001 mask 3130537 3225853 3340196650167466 3342469240480524 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge96 (Grid.join edge97 edge98)) (Grid.join edge99 (Grid.join edge100 edge101))) (Grid.join (Grid.join edge102 (Grid.join edge103 edge104)) (Grid.join edge105 (Grid.join edge106 edge107)))) (Grid.join (Grid.join (Grid.join edge108 (Grid.join edge109 edge110)) (Grid.join edge111 (Grid.join edge112 edge113))) (Grid.join (Grid.join edge114 (Grid.join edge115 edge116)) (Grid.join edge117 (Grid.join edge118 edge119))))) (Grid.join (Grid.join (Grid.join (Grid.join edge120 (Grid.join edge121 edge122)) (Grid.join edge123 (Grid.join edge124 edge125))) (Grid.join (Grid.join edge126 (Grid.join edge127 edge128)) (Grid.join edge129 (Grid.join edge130 edge131)))) (Grid.join (Grid.join (Grid.join edge132 (Grid.join edge133 edge134)) (Grid.join edge135 (Grid.join edge136 edge137))) (Grid.join (Grid.join edge138 (Grid.join edge139 edge140)) (Grid.join edge141 (Grid.join edge142 edge143)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge144 (Grid.join edge145 edge146)) (Grid.join edge147 (Grid.join edge148 edge149))) (Grid.join (Grid.join edge150 (Grid.join edge151 edge152)) (Grid.join edge153 (Grid.join edge154 edge155)))) (Grid.join (Grid.join (Grid.join edge156 (Grid.join edge157 edge158)) (Grid.join edge159 (Grid.join edge160 edge161))) (Grid.join (Grid.join edge162 (Grid.join edge163 edge164)) (Grid.join edge165 (Grid.join edge166 edge167))))) (Grid.join (Grid.join (Grid.join (Grid.join edge168 (Grid.join edge169 edge170)) (Grid.join edge171 (Grid.join edge172 edge173))) (Grid.join (Grid.join edge174 (Grid.join edge175 edge176)) (Grid.join edge177 (Grid.join edge178 edge179)))) (Grid.join (Grid.join (Grid.join edge180 (Grid.join edge181 edge182)) (Grid.join edge183 (Grid.join edge184 edge185))) (Grid.join (Grid.join edge186 (Grid.join edge187 edge188)) (Grid.join edge189 (Grid.join edge190 edge191)))))))
end DusartWork.Range4000001
