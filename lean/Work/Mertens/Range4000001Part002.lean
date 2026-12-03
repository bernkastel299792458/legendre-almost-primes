import Mertens.Range4000001Input
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge192 : Span 2001 mask 3225853 3226423 3342469240480524 3342481804223974 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707163672874/1000000000000) (2707175462046/1000000000000) (14986884651207/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge193 : Span 2001 mask 3226423 3226999 3342481804223974 3342495063658309 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707175462041/1000000000000) (2707187373052/1000000000000) (14987063161151/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge194 : Span 2001 mask 3226999 3227639 3342495063658309 3342508320598991 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707187373047/1000000000000) (2707200604844/1000000000000) (14987261468168/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge195 : Span 2001 mask 3227639 3228151 3342508320598991 3342523319189498 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707200604839/1000000000000) (2707211188263/1000000000000) (14987420085471/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge196 : Span 2001 mask 3228151 3228733 3342523319189498 3342535176690182 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707211188258/1000000000000) (2707223216459/1000000000000) (14987600358185/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge197 : Span 2001 mask 3228733 3229231 3342535176690182 3342548775485127 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707223216454/1000000000000) (2707233506791/1000000000000) (14987754586360/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge198 : Span 2001 mask 3229231 3229691 3342548775485127 3342560280499109 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707233506786/1000000000000) (2707243010413/1000000000000) (14987897024990/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge199 : Span 2001 mask 3229691 3230243 3342560280499109 3342571086436276 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707243010408/1000000000000) (2707254412854/1000000000000) (14988067924570/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge200 : Span 2001 mask 3230243 3230791 3342571086436276 3342583981769812 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707254412849/1000000000000) (2707265730612/1000000000000) (14988237556861/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge201 : Span 2001 mask 3230791 3231367 3342583981769812 3342596526321161 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707265730607/1000000000000) (2707277624443/1000000000000) (14988415825483/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge202 : Span 2001 mask 3231367 3231947 3342596526321161 3342610113879848 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707277624438/1000000000000) (2707289598585/1000000000000) (14988595299976/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge203 : Span 2001 mask 3231947 3232507 3342610113879848 3342623350643139 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707289598580/1000000000000) (2707301157651/1000000000000) (14988768555135/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge204 : Span 2001 mask 3232507 3232997 3342623350643139 3342636585275287 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707301157646/1000000000000) (2707311270081/1000000000000) (14988920128779/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge205 : Span 2001 mask 3232997 3233443 3342636585275287 3342647728549283 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707311270076/1000000000000) (2707320473035/1000000000000) (14989058071759/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge206 : Span 2001 mask 3233443 3233903 3342647728549283 3342658173922921 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707320473030/1000000000000) (2707329963453/1000000000000) (14989200324856/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge207 : Span 2001 mask 3233903 3234373 3342658173922921 3342668966025000 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707329963448/1000000000000) (2707339658697/1000000000000) (14989345649515/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge208 : Span 2001 mask 3234373 3234857 3342668966025000 3342679756354265 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707339658692/1000000000000) (2707349641165/1000000000000) (14989495280924/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge209 : Span 2001 mask 3234857 3235361 3342679756354265 3342690893239568 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707349641160/1000000000000) (2707360034438/1000000000000) (14989651071657/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge210 : Span 2001 mask 3235361 3235753 3342690893239568 3342702724448938 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707360034433/1000000000000) (2707368116901/1000000000000) (14989772225449/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge211 : Span 2001 mask 3235753 3236203 3342702724448938 3342711770696297 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707368116896/1000000000000) (2707377393951/1000000000000) (14989911286963/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge212 : Span 2001 mask 3236203 3236509 3342711770696297 3342722207447290 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707377393946/1000000000000) (2707383701560/1000000000000) (14990005837748/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge213 : Span 2001 mask 3236509 3236791 3342722207447290 3342729512490826 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707383701555/1000000000000) (2707389513890/1000000000000) (14990092964870/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge214 : Span 2001 mask 3236791 3237079 3342729512490826 3342736121186409 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707389513885/1000000000000) (2707395449330/1000000000000) (14990181937927/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge215 : Span 2001 mask 3237079 3237383 3342736121186409 3342742729351211 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707395449325/1000000000000) (2707401713905/1000000000000) (14990275845343/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge216 : Span 2001 mask 3237383 3237643 3342742729351211 3342749684693150 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707401713900/1000000000000) (2707407071268/1000000000000) (14990356153901/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge217 : Span 2001 mask 3237643 3237947 3342749684693150 3342755596275489 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707407071263/1000000000000) (2707413334679/1000000000000) (14990450044960/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge218 : Span 2001 mask 3237947 3238199 3342755596275489 3342762898107148 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707413334674/1000000000000) (2707418526242/1000000000000) (14990527869024/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge219 : Span 2001 mask 3238199 3238421 3342762898107148 3342768461020990 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707418526237/1000000000000) (2707423099404/1000000000000) (14990596423300/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge220 : Span 2001 mask 3238421 3238591 3342768461020990 3342773675915648 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707423099399/1000000000000) (2707426601149/1000000000000) (14990648916642/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge221 : Span 2001 mask 3238591 3238801 3342773675915648 3342777847612089 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707426601144/1000000000000) (2707430926564/1000000000000) (14990713757553/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge222 : Span 2001 mask 3238801 3238999 3342777847612089 3342782714294207 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707430926559/1000000000000) (2707435004538/1000000000000) (14990774889419/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge223 : Span 2001 mask 3238999 3239191 3342782714294207 3342787233088637 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707435004533/1000000000000) (2707438958683/1000000000000) (14990834165235/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge224 : Span 2001 mask 3239191 3239417 3342787233088637 3342791751564364 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707438958678/1000000000000) (2707443612721/1000000000000) (14990903933309/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge225 : Span 2001 mask 3239417 3239629 3342791751564364 3342796964844741 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707443612716/1000000000000) (2707447978141/1000000000000) (14990969375042/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge226 : Span 2001 mask 3239629 3239791 3342796964844741 3342801830286685 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707447978136/1000000000000) (2707451313775/1000000000000) (14991019379518/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge227 : Span 2001 mask 3239791 3240031 3342801830286685 3342805652868201 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707451313770/1000000000000) (2707456255129/1000000000000) (14991093455626/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge228 : Span 2001 mask 3240031 3240269 3342805652868201 3342811212634791 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707456255124/1000000000000) (2707461154919/1000000000000) (14991166909016/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge229 : Span 2001 mask 3240269 3240527 3342811212634791 3342816424514183 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707461154914/1000000000000) (2707466466022/1000000000000) (14991246528865/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge230 : Span 2001 mask 3240527 3240751 3342816424514183 3342822678282636 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707466466017/1000000000000) (2707471076847/1000000000000) (14991315651035/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge231 : Span 2001 mask 3240751 3241097 3342822678282636 3342827889309067 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707471076842/1000000000000) (2707478198256/1000000000000) (14991422410713/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge232 : Span 2001 mask 3241097 3241487 3342827889309067 3342835878614936 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707478198251/1000000000000) (2707486224306/1000000000000) (14991542733103/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge233 : Span 2001 mask 3241487 3241867 3342835878614936 3342844908955160 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707486224301/1000000000000) (2707494043570/1000000000000) (14991659956380/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge234 : Span 2001 mask 3241867 3242221 3342844908955160 3342853591025572 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707494043565/1000000000000) (2707501326951/1000000000000) (14991769146755/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge235 : Span 2001 mask 3242221 3242627 3342853591025572 3342861924818692 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707501326946/1000000000000) (2707509679163/1000000000000) (14991894361717/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge236 : Span 2001 mask 3242627 3243061 3342861924818692 3342871299108127 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707509679158/1000000000000) (2707518606157/1000000000000) (14992028194859/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge237 : Span 2001 mask 3243061 3243521 3342871299108127 3342881366445349 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707518606152/1000000000000) (2707528066556/1000000000000) (14992170026104/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge238 : Span 2001 mask 3243521 3243979 3342881366445349 3342891779346456 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707528066551/1000000000000) (2707537484402/1000000000000) (14992311220709/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge239 : Span 2001 mask 3243979 3244391 3342891779346456 3342902537923363 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707537484397/1000000000000) (2707545955138/1000000000000) (14992438217166/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge240 : Span 2001 mask 3244391 3244889 3342902537923363 3342911907035189 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707545955133/1000000000000) (2707556192507/1000000000000) (14992591701066/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge241 : Span 2001 mask 3244889 3245387 3342911907035189 3342923703455925 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707556192502/1000000000000) (2707566428199/1000000000000) (14992745161412/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge242 : Span 2001 mask 3245387 3245897 3342923703455925 3342935151045788 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707566428194/1000000000000) (2707576908799/1000000000000) (14992902295194/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge243 : Span 2001 mask 3245897 3246329 3342935151045788 3342946943752784 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707576908794/1000000000000) (2707585785109/1000000000000) (14993035377438/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge244 : Span 2001 mask 3246329 3246743 3342946943752784 3342957000901847 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707585785104/1000000000000) (2707594290391/1000000000000) (14993162897970/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge245 : Span 2001 mask 3246743 3247177 3342957000901847 3342966363286605 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707594290386/1000000000000) (2707603205314/1000000000000) (14993296561459/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge246 : Span 2001 mask 3247177 3247571 3342966363286605 3342976417901034 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707603205309/1000000000000) (2707611297485/1000000000000) (14993417890262/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge247 : Span 2001 mask 3247571 3247961 3342976417901034 3342985778009291 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707611297480/1000000000000) (2707619306470/1000000000000) (14993537972805/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge248 : Span 2001 mask 3247961 3248351 3342985778009291 3342994790348457 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707619306465/1000000000000) (2707627314429/1000000000000) (14993658040930/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge249 : Span 2001 mask 3248351 3248797 3342994790348457 3343003801514334 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707627314424/1000000000000) (2707636470993/1000000000000) (14993795331938/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge250 : Span 2001 mask 3248797 3249263 3343003801514334 3343013851014903 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707636470988/1000000000000) (2707646036732/1000000000000) (14993938759362/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge251 : Span 2001 mask 3249263 3249733 3343013851014903 3343024592010412 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707646036727/1000000000000) (2707655683098/1000000000000) (14994083397087/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge252 : Span 2001 mask 3249733 3250223 3343024592010412 3343035677824171 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707655683093/1000000000000) (2707665738364/1000000000000) (14994234167339/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge253 : Span 2001 mask 3250223 3250679 3343035677824171 3343046762001947 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707665738359/1000000000000) (2707675094465/1000000000000) (14994374455564/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge254 : Span 2001 mask 3250679 3251159 3343046762001947 3343057498396355 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707675094460/1000000000000) (2707684941480/1000000000000) (14994522106121/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge255 : Span 2001 mask 3251159 3251663 3343057498396355 3343068579436521 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707684941475/1000000000000) (2707695279177/1000000000000) (14994677115746/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge256 : Span 2001 mask 3251663 3252169 3343068579436521 3343080005097159 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707695279172/1000000000000) (2707705656177/1000000000000) (14994832716322/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge257 : Span 2001 mask 3252169 3252619 3343080005097159 3343091775068990 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707705656172/1000000000000) (2707714883288/1000000000000) (14994971075943/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge258 : Span 2001 mask 3252619 3253091 3343091775068990 3343102158861994 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707714883283/1000000000000) (2707724560039/1000000000000) (14995116179244/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge259 : Span 2001 mask 3253091 3253571 3343102158861994 3343113233280583 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707724560034/1000000000000) (2707734399267/1000000000000) (14995263720334/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge260 : Span 2001 mask 3253571 3254159 3343113233280583 3343124305769424 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707734399262/1000000000000) (2707746450211/1000000000000) (14995444428508/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge261 : Span 2001 mask 3254159 3254749 3343124305769424 3343137798212960 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707746450206/1000000000000) (2707758539810/1000000000000) (14995625718519/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge262 : Span 2001 mask 3254749 3255377 3343137798212960 3343151288078480 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707758539805/1000000000000) (2707771405494/1000000000000) (14995818648733/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge263 : Span 2001 mask 3255377 3255929 3343151288078480 3343165812901724 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707771405489/1000000000000) (2707782711997/1000000000000) (14995988199973/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge264 : Span 2001 mask 3255929 3256499 3343165812901724 3343178606392781 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707782711992/1000000000000) (2707794385046/1000000000000) (14996163249893/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge265 : Span 2001 mask 3256499 3257083 3343178606392781 3343191743350120 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707794385041/1000000000000) (2707806342541/1000000000000) (14996342567510/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge266 : Span 2001 mask 3257083 3257663 3343191743350120 3343205223698955 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707806342536/1000000000000) (2707818215872/1000000000000) (14996520625105/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge267 : Span 2001 mask 3257663 3258173 3343205223698955 3343218701667861 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707818215867/1000000000000) (2707828654351/1000000000000) (14996677166798/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge268 : Span 2001 mask 3258173 3258691 3343218701667861 3343230449752075 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707828654346/1000000000000) (2707839254788/1000000000000) (14996836138967/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge269 : Span 2001 mask 3258691 3259283 3343230449752075 3343242196015002 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707839254783/1000000000000) (2707851367372/1000000000000) (14997017790505/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge270 : Span 2001 mask 3259283 3259853 3343242196015002 3343256012486467 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707851367367/1000000000000) (2707863027609/1000000000000) (14997192660304/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge271 : Span 2001 mask 3259853 3260297 3343256012486467 3343269136146183 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707863027604/1000000000000) (2707872108813/1000000000000) (14997328853490/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge272 : Span 2001 mask 3260297 3260701 3343269136146183 3343279150269140 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707872108808/1000000000000) (2707880370744/1000000000000) (14997452760904/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge273 : Span 2001 mask 3260701 3261113 3343279150269140 3343288472719437 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707880370739/1000000000000) (2707888795154/1000000000000) (14997579106121/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge274 : Span 2001 mask 3261113 3261491 3343288472719437 3343298139219358 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707888795149/1000000000000) (2707896523347/1000000000000) (14997695010750/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge275 : Span 2001 mask 3261491 3261877 3343298139219358 3343306768998943 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707896523342/1000000000000) (2707904414113/1000000000000) (14997813354526/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge276 : Span 2001 mask 3261877 3262339 3343306768998943 3343315742761009 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707904414108/1000000000000) (2707913857193/1000000000000) (14997954980739/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge277 : Span 2001 mask 3262339 3262823 3343315742761009 3343326095695843 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707913857188/1000000000000) (2707923748413/1000000000000) (14998103329546/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge278 : Span 2001 mask 3262823 3263243 3343326095695843 3343337482201928 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707923748408/1000000000000) (2707932330435/1000000000000) (14998232044150/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge279 : Span 2001 mask 3263243 3263713 3343337482201928 3343347142204647 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707932330430/1000000000000) (2707941932729/1000000000000) (14998376062281/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge280 : Span 2001 mask 3263713 3264193 3343347142204647 3343357835621552 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707941932724/1000000000000) (2707951737805/1000000000000) (14998523123222/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge281 : Span 2001 mask 3264193 3264721 3343357835621552 3343368872362866 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707951737800/1000000000000) (2707962521613/1000000000000) (14998684865283/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge282 : Span 2001 mask 3264721 3265183 3343368872362866 3343380941833808 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707962521608/1000000000000) (2707971955919/1000000000000) (14998826368129/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge283 : Span 2001 mask 3265183 3265667 3343380941833808 3343391630356399 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707971955914/1000000000000) (2707981837950/1000000000000) (14998974587733/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge284 : Span 2001 mask 3265667 3266113 3343391630356399 3343402662329314 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707981837945/1000000000000) (2707990942736/1000000000000) (14999111150814/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge285 : Span 2001 mask 3266113 3266503 3343402662329314 3343413003413953 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707990942731/1000000000000) (2707998903234/1000000000000) (14999230551679/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge286 : Span 2001 mask 3266503 3266909 3343413003413953 3343421964627232 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2707998903229/1000000000000) (2708007189239/1000000000000) (14999354835897/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge287 : Span 2001 mask 3266909 3267317 3343421964627232 3343431269318152 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708007189234/1000000000000) (2708015514956/1000000000000) (14999479716794/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part002 : Span 2001 mask 3225853 3267317 3342469240480524 3343431269318152 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge192 (Grid.join edge193 edge194)) (Grid.join edge195 (Grid.join edge196 edge197))) (Grid.join (Grid.join edge198 (Grid.join edge199 edge200)) (Grid.join edge201 (Grid.join edge202 edge203)))) (Grid.join (Grid.join (Grid.join edge204 (Grid.join edge205 edge206)) (Grid.join edge207 (Grid.join edge208 edge209))) (Grid.join (Grid.join edge210 (Grid.join edge211 edge212)) (Grid.join edge213 (Grid.join edge214 edge215))))) (Grid.join (Grid.join (Grid.join (Grid.join edge216 (Grid.join edge217 edge218)) (Grid.join edge219 (Grid.join edge220 edge221))) (Grid.join (Grid.join edge222 (Grid.join edge223 edge224)) (Grid.join edge225 (Grid.join edge226 edge227)))) (Grid.join (Grid.join (Grid.join edge228 (Grid.join edge229 edge230)) (Grid.join edge231 (Grid.join edge232 edge233))) (Grid.join (Grid.join edge234 (Grid.join edge235 edge236)) (Grid.join edge237 (Grid.join edge238 edge239)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge240 (Grid.join edge241 edge242)) (Grid.join edge243 (Grid.join edge244 edge245))) (Grid.join (Grid.join edge246 (Grid.join edge247 edge248)) (Grid.join edge249 (Grid.join edge250 edge251)))) (Grid.join (Grid.join (Grid.join edge252 (Grid.join edge253 edge254)) (Grid.join edge255 (Grid.join edge256 edge257))) (Grid.join (Grid.join edge258 (Grid.join edge259 edge260)) (Grid.join edge261 (Grid.join edge262 edge263))))) (Grid.join (Grid.join (Grid.join (Grid.join edge264 (Grid.join edge265 edge266)) (Grid.join edge267 (Grid.join edge268 edge269))) (Grid.join (Grid.join edge270 (Grid.join edge271 edge272)) (Grid.join edge273 (Grid.join edge274 edge275)))) (Grid.join (Grid.join (Grid.join edge276 (Grid.join edge277 edge278)) (Grid.join edge279 (Grid.join edge280 edge281))) (Grid.join (Grid.join edge282 (Grid.join edge283 edge284)) (Grid.join edge285 (Grid.join edge286 edge287)))))))
end DusartWork.Range4000001
