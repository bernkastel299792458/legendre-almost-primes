import Mertens.Range4000001Input
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge576 : Span 2001 mask 3441091 3441391 3347315853804288 3347323051762193 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711464308412/1000000000000) (2711470100449/1000000000000) (15051386308086/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge577 : Span 2001 mask 3441391 3441709 3347323051762193 3347329594729474 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711470100444/1000000000000) (2711476239415/1000000000000) (15051478708312/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge578 : Span 2001 mask 3441709 3441959 3347329594729474 3347336464240268 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711476239410/1000000000000) (2711481065221/1000000000000) (15051551344006/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge579 : Span 2001 mask 3441959 3442217 3347336464240268 3347341697807931 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711481065216/1000000000000) (2711486045061/1000000000000) (15051626298510/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge580 : Span 2001 mask 3442217 3442489 3347341697807931 3347347585103408 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711486045056/1000000000000) (2711491294694/1000000000000) (15051705314230/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge581 : Span 2001 mask 3442489 3442841 3347347585103408 3347353471891938 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711491294689/1000000000000) (2711498087680/1000000000000) (15051807560600/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge582 : Span 2001 mask 3442841 3443117 3347353471891938 3347360993227536 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711498087675/1000000000000) (2711503413480/1000000000000) (15051887723738/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge583 : Span 2001 mask 3443117 3443411 3347360993227536 3347366879027492 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711503413475/1000000000000) (2711509086115/1000000000000) (15051973107839/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge584 : Span 2001 mask 3443411 3443681 3347366879027492 3347373418229972 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711509086110/1000000000000) (2711514295222/1000000000000) (15052051515387/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge585 : Span 2001 mask 3443681 3443933 3347373418229972 3347379303055745 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711514295217/1000000000000) (2711519156663/1000000000000) (15052124690220/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge586 : Span 2001 mask 3443933 3444101 3347379303055745 3347384860600736 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711519156658/1000000000000) (2711522397412/1000000000000) (15052173470467/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge587 : Span 2001 mask 3444101 3444299 3347384860600736 3347388456485515 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711522397407/1000000000000) (2711526216651/1000000000000) (15052230958418/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge588 : Span 2001 mask 3444299 3444499 3347388456485515 3347392705929654 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711526216646/1000000000000) (2711530074230/1000000000000) (15052289023700/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge589 : Span 2001 mask 3444499 3444653 3347392705929654 3347396955139397 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711530074225/1000000000000) (2711533044403/1000000000000) (15052333731670/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge590 : Span 2001 mask 3444653 3444803 3347396955139397 3347400223608003 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711533044398/1000000000000) (2711535937293/1000000000000) (15052377276472/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge591 : Span 2001 mask 3444803 3444911 3347400223608003 3347403491965031 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711535937288/1000000000000) (2711538020090/1000000000000) (15052408627556/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge592 : Span 2001 mask 3444911 3444989 3347403491965031 3347405779757798 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711538020085/1000000000000) (2711539524289/1000000000000) (15052431269394/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge593 : Span 2001 mask 3444989 3445109 3347405779757798 3347407740672094 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711539524284/1000000000000) (2711541838371/1000000000000) (15052466101990/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge594 : Span 2001 mask 3445109 3445249 3347407740672094 3347410355112047 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711541838366/1000000000000) (2711544538024/1000000000000) (15052506738485/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge595 : Span 2001 mask 3445249 3445391 3347410355112047 3347413296241506 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711544538019/1000000000000) (2711547276125/1000000000000) (15052547953815/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge596 : Span 2001 mask 3445391 3445499 3347413296241506 3347416237259047 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711547276120/1000000000000) (2711549358543/1000000000000) (15052579299548/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge597 : Span 2001 mask 3445499 3445601 3347416237259047 3347418851426023 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711549358538/1000000000000) (2711551325207/1000000000000) (15052608902950/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge598 : Span 2001 mask 3445601 3445667 3347418851426023 3347420811996962 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711551325202/1000000000000) (2711552597722/1000000000000) (15052628057625/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge599 : Span 2001 mask 3445667 3445759 3347420811996962 3347422445768746 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711552597717/1000000000000) (2711554371486/1000000000000) (15052654757469/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge600 : Span 2001 mask 3445759 3445811 3347422445768746 3347424406250546 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711554371481/1000000000000) (2711555374027/1000000000000) (15052669848370/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge601 : Span 2001 mask 3445811 3445873 3347424406250546 3347425386479024 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711555374022/1000000000000) (2711556569342/1000000000000) (15052687841070/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge602 : Span 2001 mask 3445873 3445919 3347425386479024 3347426693423209 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711556569337/1000000000000) (2711557456174/1000000000000) (15052701190283/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge603 : Span 2001 mask 3445919 3445943 3347426693423209 3347427673623620 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711557456169/1000000000000) (2711557918864/1000000000000) (15052708155019/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge604 : Span 2001 mask 3445943 3445999 3347427673623620 3347428327085756 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711557918859/1000000000000) (2711558998461/1000000000000) (15052724405881/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge605 : Span 2001 mask 3445999 3446081 3347428327085756 3347429633982722 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711558998456/1000000000000) (2711560579265/1000000000000) (15052748201310/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge606 : Span 2001 mask 3446081 3446197 3347429633982722 3347431267558232 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711560579260/1000000000000) (2711562815456/1000000000000) (15052781862169/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge607 : Span 2001 mask 3446197 3446351 3347431267558232 3347433881161229 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711562815451/1000000000000) (2711565784069/1000000000000) (15052826548111/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge608 : Span 2001 mask 3446351 3446491 3347433881161229 3347437148026719 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711565784064/1000000000000) (2711568482685/1000000000000) (15052867169962/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge609 : Span 2001 mask 3446491 3446693 3347437148026719 3347440088053662 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711568482680/1000000000000) (2711572376196/1000000000000) (15052925778582/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge610 : Span 2001 mask 3446693 3446917 3347440088053662 3347444661178595 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711572376191/1000000000000) (2711576693468/1000000000000) (15052990766302/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge611 : Span 2001 mask 3446917 3447233 3347444661178595 3347449560581606 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711576693463/1000000000000) (2711582783397/1000000000000) (15053082438227/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge612 : Span 2001 mask 3447233 3447551 3347449560581606 3347456419093969 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711582783392/1000000000000) (2711588911269/1000000000000) (15053174681871/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge613 : Span 2001 mask 3447551 3447827 3347456419093969 3347463277009347 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711588911264/1000000000000) (2711594229311/1000000000000) (15053254735496/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge614 : Span 2001 mask 3447827 3448111 3347463277009347 3347469154732185 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711594229306/1000000000000) (2711599701025/1000000000000) (15053337102825/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge615 : Span 2001 mask 3448111 3448453 3347469154732185 3347475358470438 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711599701020/1000000000000) (2711606289564/1000000000000) (15053436282649/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge616 : Span 2001 mask 3448453 3448771 3347475358470438 3347482867482596 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711606289559/1000000000000) (2711612415124/1000000000000) (15053528493660/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge617 : Span 2001 mask 3448771 3449003 3347482867482596 3347489723031150 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711612415119/1000000000000) (2711616883706/1000000000000) (15053595761738/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge618 : Span 2001 mask 3449003 3449291 3347489723031150 3347494619466326 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711616883701/1000000000000) (2711622430465/1000000000000) (15053679260644/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge619 : Span 2001 mask 3449291 3449531 3347494619466326 3347500821109053 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711622430460/1000000000000) (2711627052388/1000000000000) (15053748837740/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge620 : Span 2001 mask 3449531 3449731 3347500821109053 3347506043244862 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711627052383/1000000000000) (2711630903727/1000000000000) (15053806814956/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge621 : Span 2001 mask 3449731 3449951 3347506043244862 3347510612331053 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711630903722/1000000000000) (2711635139926/1000000000000) (15053870586011/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge622 : Span 2001 mask 3449951 3450127 3347510612331053 3347515181152183 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711635139921/1000000000000) (2711638528678/1000000000000) (15053921599927/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge623 : Span 2001 mask 3450127 3450241 3347515181152183 3347519097132428 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711638528673/1000000000000) (2711640723567/1000000000000) (15053954641643/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge624 : Span 2001 mask 3450241 3450319 3347519097132428 3347521707699350 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711640723562/1000000000000) (2711642225288/1000000000000) (15053977248504/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge625 : Span 2001 mask 3450319 3450401 3347521707699350 3347523339273293 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711642225283/1000000000000) (2711643803981/1000000000000) (15054001014140/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge626 : Span 2001 mask 3450401 3450487 3347523339273293 3347524970810543 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711643803976/1000000000000) (2711645459642/1000000000000) (15054025938468/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge627 : Span 2001 mask 3450487 3450607 3347524970810543 3347526928591657 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711645459637/1000000000000) (2711647769791/1000000000000) (15054060715563/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge628 : Span 2001 mask 3450607 3450737 3347526928591657 3347529538879604 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711647769786/1000000000000) (2711650272357/1000000000000) (15054098389384/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge629 : Span 2001 mask 3450737 3450791 3347529538879604 3347532149088503 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711650272352/1000000000000) (2711651311855/1000000000000) (15054114038093/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge630 : Span 2001 mask 3450791 3450869 3347532149088503 3347533454169693 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711651311850/1000000000000) (2711652813321/1000000000000) (15054136641351/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge631 : Span 2001 mask 3450869 3450947 3347533454169693 3347535085486245 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711652813316/1000000000000) (2711654314750/1000000000000) (15054159244097/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge632 : Span 2001 mask 3450947 3451009 3347535085486245 3347536716764036 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711654314745/1000000000000) (2711655508169/1000000000000) (15054177210019/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge633 : Span 2001 mask 3451009 3451079 3347536716764036 3347538348009684 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711655508164/1000000000000) (2711656855549/1000000000000) (15054197493736/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge634 : Span 2001 mask 3451079 3451159 3347538348009684 3347539652980451 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711656855544/1000000000000) (2711658395377/1000000000000) (15054220674623/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge635 : Span 2001 mask 3451159 3451211 3347539652980451 3347541284160492 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711658395372/1000000000000) (2711659396244/1000000000000) (15054235741912/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge636 : Span 2001 mask 3451211 3451321 3347541284160492 3347542589080969 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711659396239/1000000000000) (2711661513411/1000000000000) (15054267614274/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge637 : Span 2001 mask 3451321 3451423 3347542589080969 3347544872603001 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711661513406/1000000000000) (2711663476538/1000000000000) (15054297167738/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge638 : Span 2001 mask 3451423 3451573 3347544872603001 3347547156054714 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711663476533/1000000000000) (2711666363377/1000000000000) (15054340627129/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge639 : Span 2001 mask 3451573 3451681 3347547156054714 3347550418007807 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711666363372/1000000000000) (2711668441818/1000000000000) (15054371916721/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge640 : Span 2001 mask 3451681 3451859 3347550418007807 3347552701278448 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711668441813/1000000000000) (2711671867245/1000000000000) (15054423484467/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge641 : Span 2001 mask 3451859 3452039 3347552701278448 3347556615252832 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711671867240/1000000000000) (2711675330969/1000000000000) (15054475628923/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge642 : Span 2001 mask 3452039 3452279 3347556615252832 3347560528980053 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711675330964/1000000000000) (2711679948968/1000000000000) (15054545150633/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge643 : Span 2001 mask 3452279 3452557 3347560528980053 3347565746911944 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711679948963/1000000000000) (2711685297722/1000000000000) (15054625673907/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge644 : Span 2001 mask 3452557 3452903 3347565746911944 3347571616512936 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711685297717/1000000000000) (2711691954163/1000000000000) (15054725884465/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge645 : Span 2001 mask 3452903 3453217 3347571616512936 3347579115884412 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711691954158/1000000000000) (2711697994363/1000000000000) (15054816818304/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge646 : Span 2001 mask 3453217 3453589 3347579115884412 3347585962465120 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711697994358/1000000000000) (2711705149512/1000000000000) (15054924538139/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge647 : Span 2001 mask 3453589 3453971 3347585962465120 3347594112320734 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711705149507/1000000000000) (2711712496147/1000000000000) (15055035141593/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge648 : Span 2001 mask 3453971 3454327 3347594112320734 3347602261226722 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711712496142/1000000000000) (2711719341970/1000000000000) (15055138206053/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge649 : Span 2001 mask 3454327 3454681 3347602261226722 3347610083346761 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711719341965/1000000000000) (2711726148588/1000000000000) (15055240680967/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge650 : Span 2001 mask 3454681 3454967 3347610083346761 3347617578853463 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711726148583/1000000000000) (2711731647176/1000000000000) (15055323463766/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge651 : Span 2001 mask 3454967 3455227 3347617578853463 3347623770308203 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711731647171/1000000000000) (2711736645472/1000000000000) (15055398714909/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge652 : Span 2001 mask 3455227 3455509 3347623770308203 3347629635457484 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711736645467/1000000000000) (2711742066246/1000000000000) (15055480327056/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge653 : Span 2001 mask 3455509 3455791 3347629635457484 3347635500176974 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711742066241/1000000000000) (2711747486550/1000000000000) (15055561932543/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge654 : Span 2001 mask 3455791 3456053 3347635500176974 3347641690174709 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711747486545/1000000000000) (2711752522011/1000000000000) (15055637744439/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge655 : Span 2001 mask 3456053 3456361 3347641690174709 3347647553919626 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711752522006/1000000000000) (2711758441041/1000000000000) (15055726859472/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge656 : Span 2001 mask 3456361 3456667 3347647553919626 3347654068598926 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711758441036/1000000000000) (2711764321079/1000000000000) (15055815387972/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge657 : Span 2001 mask 3456667 3457019 3347654068598926 3347660582646702 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711764321074/1000000000000) (2711771084357/1000000000000) (15055917214986/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge658 : Span 2001 mask 3457019 3457319 3347660582646702 3347668398748653 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711771084352/1000000000000) (2711776847935/1000000000000) (15056003991189/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge659 : Span 2001 mask 3457319 3457631 3347668398748653 3347674911665233 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711776847930/1000000000000) (2711782841490/1000000000000) (15056094230454/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge660 : Span 2001 mask 3457631 3457973 3347674911665233 3347681423900537 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711782841485/1000000000000) (2711789410687/1000000000000) (15056193137216/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge661 : Span 2001 mask 3457973 3458311 3347681423900537 3347688912203829 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711789410682/1000000000000) (2711795902369/1000000000000) (15056290877563/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge662 : Span 2001 mask 3458311 3458617 3347688912203829 3347696074295917 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711795902364/1000000000000) (2711801778871/1000000000000) (15056379356148/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge663 : Span 2001 mask 3458617 3458929 3347696074295917 3347702910178618 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711801778866/1000000000000) (2711807770028/1000000000000) (15056469561548/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge664 : Span 2001 mask 3458929 3459299 3347702910178618 3347709745422351 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711807770023/1000000000000) (2711814874179/1000000000000) (15056576525354/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge665 : Span 2001 mask 3459299 3459749 3347709745422351 3347717556285502 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711814874174/1000000000000) (2711823513270/1000000000000) (15056706601052/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge666 : Span 2001 mask 3459749 3460217 3347717556285502 3347727318456910 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711823513265/1000000000000) (2711832496654/1000000000000) (15056841861833/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge667 : Span 2001 mask 3460217 3460693 3347727318456910 3347737404648424 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711832496649/1000000000000) (2711841632270/1000000000000) (15056979415999/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge668 : Span 2001 mask 3460693 3461231 3347737404648424 3347747814708329 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711841632265/1000000000000) (2711851956207/1000000000000) (15057134864108/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge669 : Span 2001 mask 3461231 3461719 3347747814708329 3347759199081503 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711851956202/1000000000000) (2711861319191/1000000000000) (15057275844471/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge670 : Span 2001 mask 3461719 3462287 3347759199081503 3347769931291771 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711861319186/1000000000000) (2711872215317/1000000000000) (15057439911343/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge671 : Span 2001 mask 3462287 3462911 3347769931291771 3347782287535394 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2711872215312/1000000000000) (2711884183512/1000000000000) (15057620122797/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part006 : Span 2001 mask 3441091 3462911 3347315853804288 3347782287535394 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge576 (Grid.join edge577 edge578)) (Grid.join edge579 (Grid.join edge580 edge581))) (Grid.join (Grid.join edge582 (Grid.join edge583 edge584)) (Grid.join edge585 (Grid.join edge586 edge587)))) (Grid.join (Grid.join (Grid.join edge588 (Grid.join edge589 edge590)) (Grid.join edge591 (Grid.join edge592 edge593))) (Grid.join (Grid.join edge594 (Grid.join edge595 edge596)) (Grid.join edge597 (Grid.join edge598 edge599))))) (Grid.join (Grid.join (Grid.join (Grid.join edge600 (Grid.join edge601 edge602)) (Grid.join edge603 (Grid.join edge604 edge605))) (Grid.join (Grid.join edge606 (Grid.join edge607 edge608)) (Grid.join edge609 (Grid.join edge610 edge611)))) (Grid.join (Grid.join (Grid.join edge612 (Grid.join edge613 edge614)) (Grid.join edge615 (Grid.join edge616 edge617))) (Grid.join (Grid.join edge618 (Grid.join edge619 edge620)) (Grid.join edge621 (Grid.join edge622 edge623)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge624 (Grid.join edge625 edge626)) (Grid.join edge627 (Grid.join edge628 edge629))) (Grid.join (Grid.join edge630 (Grid.join edge631 edge632)) (Grid.join edge633 (Grid.join edge634 edge635)))) (Grid.join (Grid.join (Grid.join edge636 (Grid.join edge637 edge638)) (Grid.join edge639 (Grid.join edge640 edge641))) (Grid.join (Grid.join edge642 (Grid.join edge643 edge644)) (Grid.join edge645 (Grid.join edge646 edge647))))) (Grid.join (Grid.join (Grid.join (Grid.join edge648 (Grid.join edge649 edge650)) (Grid.join edge651 (Grid.join edge652 edge653))) (Grid.join (Grid.join edge654 (Grid.join edge655 edge656)) (Grid.join edge657 (Grid.join edge658 edge659)))) (Grid.join (Grid.join (Grid.join edge660 (Grid.join edge661 edge662)) (Grid.join edge663 (Grid.join edge664 edge665))) (Grid.join (Grid.join edge666 (Grid.join edge667 edge668)) (Grid.join edge669 (Grid.join edge670 edge671)))))))
end DusartWork.Range4000001
