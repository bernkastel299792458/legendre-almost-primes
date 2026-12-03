import Mertens.Range66000001Input
namespace DusartWork.Range66000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge0 : Span 8125 mask 62000001 62032637 3545101029324885 3545134597701200 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887180279381/1000000000000) (2887209608444/1000000000000) (17943171207736/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1 : Span 8125 mask 62032637 62065763 3545134597701200 3545167603792557 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887209608439/1000000000000) (2887239361197/1000000000000) (17943705074422/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge2 : Span 8125 mask 62065763 62098417 3545167603792557 3545201100376791 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887239361192/1000000000000) (2887268673611/1000000000000) (17944231055438/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge3 : Span 8125 mask 62098417 62130587 3545201100376791 3545234108192237 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887268673606/1000000000000) (2887297535645/1000000000000) (17944748969929/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge4 : Span 8125 mask 62130587 62162887 3545234108192237 3545266591791619 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887297535640/1000000000000) (2887326498444/1000000000000) (17945268707607/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge5 : Span 8125 mask 62162887 62195167 3545266591791619 3545299203115148 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887326498439/1000000000000) (2887355427440/1000000000000) (17945787853728/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge6 : Span 8125 mask 62195167 62228053 3545299203115148 3545331761172977 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887355427435/1000000000000) (2887384883232/1000000000000) (17946316468898/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge7 : Span 8125 mask 62228053 62261261 3545331761172977 3545364935171555 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887384883227/1000000000000) (2887414610765/1000000000000) (17946849976550/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge8 : Span 8125 mask 62261261 62294279 3545364935171555 3545398398730945 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887414610760/1000000000000) (2887444151621/1000000000000) (17947380149688/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge9 : Span 8125 mask 62294279 62326769 3545398398730945 3545431645982492 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887444151616/1000000000000) (2887473203949/1000000000000) (17947901570447/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge10 : Span 8125 mask 62326769 62358641 3545431645982492 3545464352380096 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887473203944/1000000000000) (2887501688136/1000000000000) (17948412809103/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge11 : Span 8125 mask 62358641 62391221 3545464352380096 3545496428151311 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887501688131/1000000000000) (2887530789185/1000000000000) (17948935134342/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge12 : Span 8125 mask 62391221 62423761 3545496428151311 3545529190758770 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887530789180/1000000000000) (2887559838496/1000000000000) (17949456546118/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge13 : Span 8125 mask 62423761 62456341 3545529190758770 3545561882255754 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887559838491/1000000000000) (2887588907505/1000000000000) (17949978326614/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge14 : Span 8125 mask 62456341 62489047 3545561882255754 3545594610749725 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887588907500/1000000000000) (2887618072838/1000000000000) (17950501851351/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge15 : Span 8125 mask 62489047 62521633 3545594610749725 3545627448151578 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887618072833/1000000000000) (2887647115141/1000000000000) (17951023182821/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge16 : Span 8125 mask 62521633 62554801 3545627448151578 3545660142362879 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887647115136/1000000000000) (2887676659745/1000000000000) (17951553546531/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge17 : Span 8125 mask 62554801 62588863 3545660142362879 3545693412695950 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887676659740/1000000000000) (2887706983478/1000000000000) (17952097912897/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge18 : Span 8125 mask 62588863 62622773 3545693412695950 3545727546338130 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887706983473/1000000000000) (2887737154592/1000000000000) (17952639555861/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge19 : Span 8125 mask 62622773 62657311 3545727546338130 3545761517496309 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887737154587/1000000000000) (2887767866738/1000000000000) (17953190928430/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge20 : Span 8125 mask 62657311 62691617 3545761517496309 3545796080847851 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887767866733/1000000000000) (2887798354897/1000000000000) (17953738296507/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge21 : Span 8125 mask 62691617 62725633 3545796080847851 3545830409869360 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887798354892/1000000000000) (2887828567944/1000000000000) (17954280741838/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge22 : Span 8125 mask 62725633 62759573 3545830409869360 3545864415245075 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887828567939/1000000000000) (2887858696253/1000000000000) (17954821682112/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge23 : Span 8125 mask 62759573 62792633 3545864415245075 3545898330698488 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887858696248/1000000000000) (2887888026860/1000000000000) (17955348315643/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge24 : Span 8125 mask 62792633 62825743 3545898330698488 3545931349826255 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887888026855/1000000000000) (2887917385491/1000000000000) (17955875467829/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge25 : Span 8125 mask 62825743 62859383 3545931349826255 3545964405211239 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887917385486/1000000000000) (2887947197349/1000000000000) (17956410773825/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge26 : Span 8125 mask 62859383 62893279 3545964405211239 3545997980133109 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887947197344/1000000000000) (2887977219045/1000000000000) (17956949863818/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge27 : Span 8125 mask 62893279 62926477 3545997980133109 3546031769862311 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2887977219040/1000000000000) (2888006605969/1000000000000) (17957477571100/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge28 : Span 8125 mask 62926477 62959489 3546031769862311 3546064844022291 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888006605964/1000000000000) (2888035812021/1000000000000) (17958002045779/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge29 : Span 8125 mask 62959489 62992921 3546064844022291 3546097739854466 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888035812016/1000000000000) (2888065373179/1000000000000) (17958532912966/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge30 : Span 8125 mask 62992921 63026449 3546097739854466 3546131011298632 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888065373174/1000000000000) (2888095002593/1000000000000) (17959065021653/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge31 : Span 8125 mask 63026449 63060721 3546131011298632 3546164372026631 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888095002588/1000000000000) (2888125272303/1000000000000) (17959608645574/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge32 : Span 8125 mask 63060721 63094223 3546164372026631 3546198446820717 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888125272298/1000000000000) (2888154845153/1000000000000) (17960139770232/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge33 : Span 8125 mask 63094223 63128243 3546198446820717 3546231736114730 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888154845148/1000000000000) (2888184858292/1000000000000) (17960678818500/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge34 : Span 8125 mask 63128243 63162559 3546231736114730 3546265524496990 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888184858287/1000000000000) (2888215115276/1000000000000) (17961222262683/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge35 : Span 8125 mask 63162559 63196583 3546265524496990 3546299579760080 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888215115271/1000000000000) (2888245097670/1000000000000) (17961760791202/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge36 : Span 8125 mask 63196583 63230329 3546299579760080 3546333349625298 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888245097665/1000000000000) (2888274818259/1000000000000) (17962294633250/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge37 : Span 8125 mask 63230329 63263887 3546333349625298 3546366798851303 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888274818254/1000000000000) (2888304356674/1000000000000) (17962825218787/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge38 : Span 8125 mask 63263887 63297457 3546366798851303 3546400052421336 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888304356669/1000000000000) (2888333889106/1000000000000) (17963355712534/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge39 : Span 8125 mask 63297457 63331529 3546400052421336 3546433306030092 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888333889101/1000000000000) (2888363846258/1000000000000) (17963893851580/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge40 : Span 8125 mask 63331529 63365837 3546433306030092 3546467021429032 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888363846253/1000000000000) (2888393993723/1000000000000) (17964435425598/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge41 : Span 8125 mask 63365837 63399559 3546467021429032 3546500967555380 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888393993718/1000000000000) (2888423609464/1000000000000) (17964967463550/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge42 : Span 8125 mask 63399559 63433187 3546500967555380 3546534309689361 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888423609459/1000000000000) (2888453126096/1000000000000) (17965497736714/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge43 : Span 8125 mask 63433187 63466589 3546534309689361 3546567545631139 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888453126091/1000000000000) (2888482428011/1000000000000) (17966024167916/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge44 : Span 8125 mask 63466589 63499739 3546567545631139 3546600515832728 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888482428006/1000000000000) (2888511492768/1000000000000) (17966546353621/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge45 : Span 8125 mask 63499739 63533083 3546600515832728 3546633238055316 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888511492763/1000000000000) (2888540711462/1000000000000) (17967071320322/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge46 : Span 8125 mask 63533083 63566389 3546633238055316 3546666138233362 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888540711457/1000000000000) (2888569880702/1000000000000) (17967595413778/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge47 : Span 8125 mask 63566389 63599603 3546666138233362 3546698985826446 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888569880697/1000000000000) (2888598953306/1000000000000) (17968117786155/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge48 : Span 8125 mask 63599603 63633121 3546698985826446 3546731709949518 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888598953301/1000000000000) (2888628275761/1000000000000) (17968644663199/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge49 : Span 8125 mask 63633121 63666749 3546731709949518 3546764717562394 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888628275756/1000000000000) (2888657678066/1000000000000) (17969172990538/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge50 : Span 8125 mask 63666749 63700477 3546764717562394 3546797813888752 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888657678061/1000000000000) (2888687151342/1000000000000) (17969702608743/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge51 : Span 8125 mask 63700477 63734267 3546797813888752 3546830998509777 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888687151337/1000000000000) (2888716662283/1000000000000) (17970232919390/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge52 : Span 8125 mask 63734267 63767783 3546830998509777 3546864218680285 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888716662278/1000000000000) (2888745917610/1000000000000) (17970758652126/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge53 : Span 8125 mask 63767783 63800501 3546864218680285 3546897156753303 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888745917605/1000000000000) (2888774460729/1000000000000) (17971271600951/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge54 : Span 8125 mask 63800501 63833083 3546897156753303 3546929284149883 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888774460724/1000000000000) (2888802869850/1000000000000) (17971782156241/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge55 : Span 8125 mask 63833083 63865717 3546929284149883 3546961271722134 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888802869845/1000000000000) (2888831308972/1000000000000) (17972293265205/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge56 : Span 8125 mask 63865717 63897791 3546961271722134 3546993295985461 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888831308967/1000000000000) (2888859245134/1000000000000) (17972795349113/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge57 : Span 8125 mask 63897791 63929597 3546993295985461 3547024740455636 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888859245129/1000000000000) (2888886933256/1000000000000) (17973292988956/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge58 : Span 8125 mask 63929597 63961409 3547024740455636 3547055905139608 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888886933251/1000000000000) (2888914612059/1000000000000) (17973790475083/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge59 : Span 8125 mask 63961409 63993667 3547055905139608 3547087071905467 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888914612054/1000000000000) (2888942664081/1000000000000) (17974294683305/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge60 : Span 8125 mask 63993667 64026121 3547087071905467 3547118645043803 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888942664076/1000000000000) (2888970871487/1000000000000) (17974801698685/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge61 : Span 8125 mask 64026121 64058707 3547118645043803 3547150413114911 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888970871482/1000000000000) (2888999178439/1000000000000) (17975310517742/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge62 : Span 8125 mask 64058707 64090703 3547150413114911 3547182270541898 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2888999178434/1000000000000) (2889026958081/1000000000000) (17975809872373/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge63 : Span 8125 mask 64090703 64122889 3547182270541898 3547213550088337 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889026958076/1000000000000) (2889054887919/1000000000000) (17976311940838/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge64 : Span 8125 mask 64122889 64154501 3547213550088337 3547244989577796 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889054887914/1000000000000) (2889082305259/1000000000000) (17976804810246/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge65 : Span 8125 mask 64154501 64186799 3547244989577796 3547275851823608 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889082305254/1000000000000) (2889110302847/1000000000000) (17977308124466/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge66 : Span 8125 mask 64186799 64218793 3547275851823608 3547307382673166 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889110302842/1000000000000) (2889138022253/1000000000000) (17977806451684/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge67 : Span 8125 mask 64218793 64251547 3547307382673166 3547338582119614 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889138022248/1000000000000) (2889166385021/1000000000000) (17978316359273/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge68 : Span 8125 mask 64251547 64283641 3547338582119614 3547370519098479 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889166385016/1000000000000) (2889194161473/1000000000000) (17978815740045/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge69 : Span 8125 mask 64283641 64315651 3547370519098479 3547401774973608 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889194161468/1000000000000) (2889221850648/1000000000000) (17979313565502/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge70 : Span 8125 mask 64315651 64347571 3547401774973608 3547432945119070 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889221850643/1000000000000) (2889249447488/1000000000000) (17979809744599/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge71 : Span 8125 mask 64347571 64379713 3547432945119070 3547464029795695 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889249447483/1000000000000) (2889277221663/1000000000000) (17980309125921/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge72 : Span 8125 mask 64379713 64411327 3547464029795695 3547495291420238 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889277221658/1000000000000) (2889304525314/1000000000000) (17980800060704/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge73 : Span 8125 mask 64411327 64443173 3547495291420238 3547526030901312 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889304525309/1000000000000) (2889332015035/1000000000000) (17981294354666/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge74 : Span 8125 mask 64443173 64475273 3547526030901312 3547556982220808 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889332015030/1000000000000) (2889359709502/1000000000000) (17981792343925/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge75 : Span 8125 mask 64475273 64507609 3547556982220808 3547588144948499 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889359709497/1000000000000) (2889387592867/1000000000000) (17982293743803/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge76 : Span 8125 mask 64507609 64539869 3547588144948499 3547619536507152 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889387592862/1000000000000) (2889415395999/1000000000000) (17982793714840/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge77 : Span 8125 mask 64539869 64572679 3547619536507152 3547650842455651 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889415395994/1000000000000) (2889443658103/1000000000000) (17983301953600/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge78 : Span 8125 mask 64572679 64606123 3547650842455651 3547682655197809 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889443658098/1000000000000) (2889472450729/1000000000000) (17983819747545/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge79 : Span 8125 mask 64606123 64640117 3547682655197809 3547715078543546 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889472450724/1000000000000) (2889501700742/1000000000000) (17984345782203/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge80 : Span 8125 mask 64640117 64673911 3547715078543546 3547748007310457 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889501700737/1000000000000) (2889530762576/1000000000000) (17984868447861/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge81 : Span 8125 mask 64673911 64707619 3547748007310457 3547780727481328 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889530762571/1000000000000) (2889559734487/1000000000000) (17985389511428/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge82 : Span 8125 mask 64707619 64742129 3547780727481328 3547813343526126 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889559734482/1000000000000) (2889589379215/1000000000000) (17985922691312/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge83 : Span 8125 mask 64742129 64776997 3547813343526126 3547846707035664 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889589379210/1000000000000) (2889619314536/1000000000000) (17986461113735/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge84 : Span 8125 mask 64776997 64811959 3547846707035664 3547880417424843 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889619314531/1000000000000) (2889649313485/1000000000000) (17987000696766/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge85 : Span 8125 mask 64811959 64846429 3547880417424843 3547914179155791 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889649313480/1000000000000) (2889678873558/1000000000000) (17987532401677/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge86 : Span 8125 mask 64846429 64881823 3547914179155791 3547947453901326 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889678873553/1000000000000) (2889709208762/1000000000000) (17988078065406/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge87 : Span 8125 mask 64881823 64916617 3547947453901326 3547981613036820 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889709208757/1000000000000) (2889739012700/1000000000000) (17988614188966/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge88 : Span 8125 mask 64916617 64951717 3547981613036820 3548015164159624 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889739012695/1000000000000) (2889769061672/1000000000000) (17989154736454/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge89 : Span 8125 mask 64951717 64986737 3548015164159624 3548048991817683 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889769061667/1000000000000) (2889799025079/1000000000000) (17989693760888/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge90 : Span 8125 mask 64986737 65021381 3548048991817683 3548082731983995 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889799025074/1000000000000) (2889828650011/1000000000000) (17990226712236/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge91 : Span 8125 mask 65021381 65056051 3548082731983995 3548116073568372 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889828650006/1000000000000) (2889858280500/1000000000000) (17990759779352/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge92 : Span 8125 mask 65056051 65090489 3548116073568372 3548149431929806 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889858280495/1000000000000) (2889887696215/1000000000000) (17991288998198/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge93 : Span 8125 mask 65090489 65125667 3548149431929806 3548182547626072 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889887696210/1000000000000) (2889917727055/1000000000000) (17991829299830/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge94 : Span 8125 mask 65125667 65160961 3548182547626072 3548216353984966 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889917727050/1000000000000) (2889947839719/1000000000000) (17992371089904/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge95 : Span 8125 mask 65160961 65196721 3548216353984966 3548250262854226 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2889947839714/1000000000000) (2889978332418/1000000000000) (17992919734224/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part000 : Span 8125 mask 62000001 65196721 3545101029324885 3548250262854226 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge0 (Grid.join edge1 edge2)) (Grid.join edge3 (Grid.join edge4 edge5))) (Grid.join (Grid.join edge6 (Grid.join edge7 edge8)) (Grid.join edge9 (Grid.join edge10 edge11)))) (Grid.join (Grid.join (Grid.join edge12 (Grid.join edge13 edge14)) (Grid.join edge15 (Grid.join edge16 edge17))) (Grid.join (Grid.join edge18 (Grid.join edge19 edge20)) (Grid.join edge21 (Grid.join edge22 edge23))))) (Grid.join (Grid.join (Grid.join (Grid.join edge24 (Grid.join edge25 edge26)) (Grid.join edge27 (Grid.join edge28 edge29))) (Grid.join (Grid.join edge30 (Grid.join edge31 edge32)) (Grid.join edge33 (Grid.join edge34 edge35)))) (Grid.join (Grid.join (Grid.join edge36 (Grid.join edge37 edge38)) (Grid.join edge39 (Grid.join edge40 edge41))) (Grid.join (Grid.join edge42 (Grid.join edge43 edge44)) (Grid.join edge45 (Grid.join edge46 edge47)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge48 (Grid.join edge49 edge50)) (Grid.join edge51 (Grid.join edge52 edge53))) (Grid.join (Grid.join edge54 (Grid.join edge55 edge56)) (Grid.join edge57 (Grid.join edge58 edge59)))) (Grid.join (Grid.join (Grid.join edge60 (Grid.join edge61 edge62)) (Grid.join edge63 (Grid.join edge64 edge65))) (Grid.join (Grid.join edge66 (Grid.join edge67 edge68)) (Grid.join edge69 (Grid.join edge70 edge71))))) (Grid.join (Grid.join (Grid.join (Grid.join edge72 (Grid.join edge73 edge74)) (Grid.join edge75 (Grid.join edge76 edge77))) (Grid.join (Grid.join edge78 (Grid.join edge79 edge80)) (Grid.join edge81 (Grid.join edge82 edge83)))) (Grid.join (Grid.join (Grid.join edge84 (Grid.join edge85 edge86)) (Grid.join edge87 (Grid.join edge88 edge89))) (Grid.join (Grid.join edge90 (Grid.join edge91 edge92)) (Grid.join edge93 (Grid.join edge94 edge95)))))))
end DusartWork.Range66000001
