import Mertens.Range5000001Input
namespace DusartWork.Range5000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge384 : Span 2237 mask 4729687 4731689 3370830979735246 3370864061807508 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732376540761/1000000000000) (2732404075301/1000000000000) (15369792779184/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge385 : Span 2237 mask 4731689 4733473 3370864061807508 3370894989116222 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732404075296/1000000000000) (2732428601117/1000000000000) (15370169740513/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge386 : Span 2237 mask 4733473 4735201 3370894989116222 3370922575684070 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732428601112/1000000000000) (2732452347679/1000000000000) (15370534733545/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge387 : Span 2237 mask 4735201 4736939 3370922575684070 3370949438795866 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732452347674/1000000000000) (2732476222356/1000000000000) (15370901704477/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge388 : Span 2237 mask 4736939 4738583 3370949438795866 3370976292610990 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732476222351/1000000000000) (2732498797183/1000000000000) (15371248703833/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge389 : Span 2237 mask 4738583 4740413 3370976292610990 3371001710951743 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732498797178/1000000000000) (2732523916287/1000000000000) (15371634820680/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge390 : Span 2237 mask 4740413 4742251 3371001710951743 3371029968991568 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732523916282/1000000000000) (2732549134808/1000000000000) (15372022475462/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge391 : Span 2237 mask 4742251 4744063 3371029968991568 3371058453933439 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732549134803/1000000000000) (2732573986404/1000000000000) (15372404499507/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge392 : Span 2237 mask 4744063 4745963 3371058453933439 3371086215808853 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732573986399/1000000000000) (2732600034066/1000000000000) (15372804919911/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge393 : Span 2237 mask 4745963 4747937 3371086215808853 3371115626750815 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732600034061/1000000000000) (2732627084454/1000000000000) (15373220765881/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge394 : Span 2237 mask 4747937 4749911 3371115626750815 3371146211013820 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732627084449/1000000000000) (2732654122867/1000000000000) (15373636438996/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge395 : Span 2237 mask 4749911 4752031 3371146211013820 3371176545123702 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732654122862/1000000000000) (2732683147757/1000000000000) (15374082663575/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge396 : Span 2237 mask 4752031 4754273 3371176545123702 3371209233915946 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732683147752/1000000000000) (2732713827947/1000000000000) (15374554350582/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge397 : Span 2237 mask 4754273 4756489 3371209233915946 3371243801831476 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732713827942/1000000000000) (2732744137206/1000000000000) (15375020349004/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge398 : Span 2237 mask 4756489 4758707 3371243801831476 3371277879983274 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732744137201/1000000000000) (2732774458765/1000000000000) (15375486550654/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge399 : Span 2237 mask 4758707 4760807 3371277879983274 3371311942940571 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732774458760/1000000000000) (2732803153315/1000000000000) (15375927749655/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge400 : Span 2237 mask 4760807 4762957 3371311942940571 3371344335544406 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732803153310/1000000000000) (2732832517107/1000000000000) (15376379251821/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge401 : Span 2237 mask 4762957 4765109 3371344335544406 3371377422051991 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732832517102/1000000000000) (2732861894081/1000000000000) (15376830969942/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge402 : Span 2237 mask 4765109 4767181 3371377422051991 3371410494288549 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732861894076/1000000000000) (2732890165625/1000000000000) (15377265702841/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge403 : Span 2237 mask 4767181 4769201 3371410494288549 3371442371473693 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732890165620/1000000000000) (2732917715055/1000000000000) (15377689343595/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge404 : Span 2237 mask 4769201 4771307 3371442371473693 3371473290893534 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732917715050/1000000000000) (2732946424154/1000000000000) (15378130829528/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge405 : Span 2237 mask 4771307 4773739 3371473290893534 3371505610978392 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732946424149/1000000000000) (2732979560514/1000000000000) (15378640413254/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge406 : Span 2237 mask 4773739 4775921 3371505610978392 3371542867171468 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2732979560509/1000000000000) (2733009275289/1000000000000) (15379097392882/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge407 : Span 2237 mask 4775921 4778197 3371542867171468 3371576334803522 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733009275284/1000000000000) (2733040254766/1000000000000) (15379573836661/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge408 : Span 2237 mask 4778197 4780561 3371576334803522 3371611199625159 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733040254761/1000000000000) (2733072415409/1000000000000) (15380068461600/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge409 : Span 2237 mask 4780561 4782803 3371611199625159 3371647460682694 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733072415404/1000000000000) (2733102900679/1000000000000) (15380537334278/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge410 : Span 2237 mask 4782803 4785239 3371647460682694 3371681821651788 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733102900674/1000000000000) (2733136006588/1000000000000) (15381046529378/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge411 : Span 2237 mask 4785239 4787599 3371681821651788 3371718987935848 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733136006583/1000000000000) (2733168062523/1000000000000) (15381539591111/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge412 : Span 2237 mask 4787599 4789963 3371718987935848 3371755195445034 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733168062518/1000000000000) (2733200155923/1000000000000) (15382033244934/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge413 : Span 2237 mask 4789963 4792481 3371755195445034 3371791149147037 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733200155918/1000000000000) (2733234321462/1000000000000) (15382558789369/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge414 : Span 2237 mask 4792481 4795079 3371791149147037 3371829667214446 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733234321457/1000000000000) (2733269552450/1000000000000) (15383100741662/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge415 : Span 2237 mask 4795079 4797577 3371829667214446 3371869338611006 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733269552445/1000000000000) (2733303408192/1000000000000) (15383621556764/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge416 : Span 2237 mask 4797577 4800053 3371869338611006 3371907346893869 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733303408187/1000000000000) (2733336947243/1000000000000) (15384137517486/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge417 : Span 2237 mask 4800053 4802527 3371907346893869 3371945101270222 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733336947238/1000000000000) (2733370440805/1000000000000) (15384652795683/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge418 : Span 2237 mask 4802527 4804741 3371945101270222 3371982837396982 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733370440800/1000000000000) (2733400398853/1000000000000) (15385113696751/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge419 : Span 2237 mask 4804741 4806959 3371982837396982 3372016572940137 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733400398848/1000000000000) (2733430396288/1000000000000) (15385575217614/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge420 : Span 2237 mask 4806959 4809271 3372016572940137 3372050293091763 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733430396283/1000000000000) (2733461649342/1000000000000) (15386056071347/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge421 : Span 2237 mask 4809271 4811717 3372050293091763 3372085634571013 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733461649337/1000000000000) (2733494696362/1000000000000) (15386564543045/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge422 : Span 2237 mask 4811717 4814129 3372085634571013 3372122829943481 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733494696357/1000000000000) (2733527266504/1000000000000) (15387065693811/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge423 : Span 2237 mask 4814129 4816649 3372122829943481 3372159538577799 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733527266499/1000000000000) (2733561276453/1000000000000) (15387589016030/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge424 : Span 2237 mask 4816649 4819039 3372159538577799 3372197631039340 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733561276448/1000000000000) (2733593514417/1000000000000) (15388085088558/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge425 : Span 2237 mask 4819039 4821451 3372197631039340 3372234069549136 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733593514412/1000000000000) (2733626031873/1000000000000) (15388585478071/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge426 : Span 2237 mask 4821451 4823803 3372234069549136 3372270723648804 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733626031868/1000000000000) (2733657723758/1000000000000) (15389073179079/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge427 : Span 2237 mask 4823803 4826291 3372270723648804 3372306192497833 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733657723753/1000000000000) (2733691230260/1000000000000) (15389588821735/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge428 : Span 2237 mask 4826291 4828871 3372306192497833 3372343974156582 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733691230255/1000000000000) (2733725956326/1000000000000) (15390123250896/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge429 : Span 2237 mask 4828871 4831657 3372343974156582 3372383134306365 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733725956321/1000000000000) (2733763432912/1000000000000) (15390700030980/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge430 : Span 2237 mask 4831657 4834363 3372383134306365 3372425300988292 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733763432907/1000000000000) (2733799811333/1000000000000) (15391259930519/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge431 : Span 2237 mask 4834363 4836701 3372425300988292 3372466280794734 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733799811328/1000000000000) (2733831225045/1000000000000) (15391743434722/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge432 : Span 2237 mask 4836701 4838839 3372466280794734 3372501656141661 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733831225040/1000000000000) (2733859937375/1000000000000) (15392185373887/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge433 : Span 2237 mask 4838839 4841101 3372501656141661 3372533991241543 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733859937370/1000000000000) (2733890300262/1000000000000) (15392652732165/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge434 : Span 2237 mask 4841101 4843427 3372533991241543 3372568171020370 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733890300257/1000000000000) (2733921506470/1000000000000) (15393133085992/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge435 : Span 2237 mask 4843427 4845899 3372568171020370 3372603263324458 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733921506465/1000000000000) (2733954653963/1000000000000) (15393643338212/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge436 : Span 2237 mask 4845899 4848269 3372603263324458 3372640660698032 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733954653958/1000000000000) (2733986416815/1000000000000) (15394132291993/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge437 : Span 2237 mask 4848269 4850617 3372640660698032 3372676414837969 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2733986416810/1000000000000) (2734017868520/1000000000000) (15394616471320/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge438 : Span 2237 mask 4850617 4852843 3372676414837969 3372711687984397 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734017868515/1000000000000) (2734047671055/1000000000000) (15395075276744/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge439 : Span 2237 mask 4852843 4855099 3372711687984397 3372745320937772 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734047671050/1000000000000) (2734077860390/1000000000000) (15395540050851/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge440 : Span 2237 mask 4855099 4857533 3372745320937772 3372779169425173 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734077860385/1000000000000) (2734110414936/1000000000000) (15396041253831/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge441 : Span 2237 mask 4857533 4860043 3372779169425173 3372816013590170 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734110414931/1000000000000) (2734143967787/1000000000000) (15396557843577/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge442 : Span 2237 mask 4860043 4862489 3372816013590170 3372853765986035 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734143967782/1000000000000) (2734176647358/1000000000000) (15397061004698/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge443 : Span 2237 mask 4862489 4864901 3372853765986035 3372890572816421 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734176647353/1000000000000) (2734208855536/1000000000000) (15397556923963/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge444 : Span 2237 mask 4864901 4867133 3372890572816421 3372926667752248 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734208855531/1000000000000) (2734238644973/1000000000000) (15398015615340/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge445 : Span 2237 mask 4867133 4869289 3372926667752248 3372960202770234 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734238644968/1000000000000) (2734267406263/1000000000000) (15398458488510/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge446 : Span 2237 mask 4869289 4871473 3372960202770234 3372992566678307 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734267406258/1000000000000) (2734296527253/1000000000000) (15398906913394/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge447 : Span 2237 mask 4871473 4873643 3372992566678307 3373025378704297 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734296527248/1000000000000) (2734325447803/1000000000000) (15399352264693/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge448 : Span 2237 mask 4873643 4875943 3373025378704297 3373057944405824 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734325447798/1000000000000) (2734356085955/1000000000000) (15399824079608/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge449 : Span 2237 mask 4875943 4878319 3373057944405824 3373092572065735 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734356085950/1000000000000) (2734387720340/1000000000000) (15400311251276/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge450 : Span 2237 mask 4878319 4880741 3373092572065735 3373128105830675 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734387720335/1000000000000) (2734419950291/1000000000000) (15400807610567/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge451 : Span 2237 mask 4880741 4882979 3373128105830675 3373164315051720 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734419950286/1000000000000) (2734449716588/1000000000000) (15401266042402/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge452 : Span 2237 mask 4882979 4885277 3373164315051720 3373197971225762 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734449716583/1000000000000) (2734480265795/1000000000000) (15401736546050/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge453 : Span 2237 mask 4885277 4887559 3373197971225762 3373232303396174 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734480265790/1000000000000) (2734510587161/1000000000000) (15402203554817/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge454 : Span 2237 mask 4887559 4889609 3373232303396174 3373266389623507 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734510587156/1000000000000) (2734537813046/1000000000000) (15402622899156/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge455 : Span 2237 mask 4889609 4891499 3373266389623507 3373297008657002 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734537813041/1000000000000) (2734562903217/1000000000000) (15403009358446/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge456 : Span 2237 mask 4891499 4893419 3373297008657002 3373325314408404 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734562903212/1000000000000) (2734588381076/1000000000000) (15403401799144/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge457 : Span 2237 mask 4893419 4895291 3373325314408404 3373354069753086 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734588381071/1000000000000) (2734613211741/1000000000000) (15403784280599/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge458 : Span 2237 mask 4895291 4897021 3373354069753086 3373381894525955 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734613211736/1000000000000) (2734636149894/1000000000000) (15404137619018/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge459 : Span 2237 mask 4897021 4898723 3373381894525955 3373407640562756 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734636149889/1000000000000) (2734658708375/1000000000000) (15404485116873/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge460 : Span 2237 mask 4898723 4900319 3373407640562756 3373433148111645 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734658708370/1000000000000) (2734679854339/1000000000000) (15404810863005/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge461 : Span 2237 mask 4900319 4901711 3373433148111645 3373457039944071 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734679854334/1000000000000) (2734698291448/1000000000000) (15405094885806/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge462 : Span 2237 mask 4901711 4903207 3373457039944071 3373477709318216 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734698291443/1000000000000) (2734718099828/1000000000000) (15405400038794/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge463 : Span 2237 mask 4903207 4904849 3373477709318216 3373499979152822 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734718099823/1000000000000) (2734739833970/1000000000000) (15405734865597/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge464 : Span 2237 mask 4904849 4906543 3373499979152822 3373524536458097 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734739833965/1000000000000) (2734762248287/1000000000000) (15406080178477/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge465 : Span 2237 mask 4906543 4908089 3373524536458097 3373549774134840 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734762248282/1000000000000) (2734782697136/1000000000000) (15406395218310/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge466 : Span 2237 mask 4908089 4909601 3373549774134840 3373572710491983 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734782697131/1000000000000) (2734802689636/1000000000000) (15406703233742/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge467 : Span 2237 mask 4909601 4911241 3373572710491983 3373595180461830 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734802689631/1000000000000) (2734824367211/1000000000000) (15407037217328/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge468 : Span 2237 mask 4911241 4912951 3373595180461830 3373619705871717 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734824367206/1000000000000) (2734846961841/1000000000000) (15407385337564/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge469 : Span 2237 mask 4912951 4914719 3373619705871717 3373645139024283 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734846961836/1000000000000) (2734870314034/1000000000000) (15407745138009/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge470 : Span 2237 mask 4914719 4916419 3373645139024283 3373671250631286 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734870314029/1000000000000) (2734892759631/1000000000000) (15408090977934/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge471 : Span 2237 mask 4916419 4918427 3373671250631286 3373696665369369 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734892759626/1000000000000) (2734919261199/1000000000000) (15408499321904/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge472 : Span 2237 mask 4918427 4920271 3373696665369369 3373726418950226 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734919261194/1000000000000) (2734943588149/1000000000000) (15408874168255/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge473 : Span 2237 mask 4920271 4922039 3373726418950226 3373753873662841 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734943588144/1000000000000) (2734966903354/1000000000000) (15409233433513/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge474 : Span 2237 mask 4922039 4923739 3373753873662841 3373780175026051 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734966903349/1000000000000) (2734989313412/1000000000000) (15409578759198/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge475 : Span 2237 mask 4923739 4925471 3373780175026051 3373805324068174 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2734989313407/1000000000000) (2735012136835/1000000000000) (15409930462536/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge476 : Span 2237 mask 4925471 4927189 3373805324068174 3373830921244649 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2735012136830/1000000000000) (2735034767330/1000000000000) (15410279200850/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge477 : Span 2237 mask 4927189 4928899 3373830921244649 3373856509631187 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2735034767325/1000000000000) (2735057284103/1000000000000) (15410626194508/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge478 : Span 2237 mask 4928899 4930637 3373856509631187 3373881860611216 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2735057284098/1000000000000) (2735080161049/1000000000000) (15410978746600/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge479 : Span 2237 mask 4930637 4932371 3373881860611216 3373907659292881 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2735080161044/1000000000000) (2735102976787/1000000000000) (15411330363473/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part004 : Span 2237 mask 4729687 4932371 3370830979735246 3373907659292881 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge384 (Grid.join edge385 edge386)) (Grid.join edge387 (Grid.join edge388 edge389))) (Grid.join (Grid.join edge390 (Grid.join edge391 edge392)) (Grid.join edge393 (Grid.join edge394 edge395)))) (Grid.join (Grid.join (Grid.join edge396 (Grid.join edge397 edge398)) (Grid.join edge399 (Grid.join edge400 edge401))) (Grid.join (Grid.join edge402 (Grid.join edge403 edge404)) (Grid.join edge405 (Grid.join edge406 edge407))))) (Grid.join (Grid.join (Grid.join (Grid.join edge408 (Grid.join edge409 edge410)) (Grid.join edge411 (Grid.join edge412 edge413))) (Grid.join (Grid.join edge414 (Grid.join edge415 edge416)) (Grid.join edge417 (Grid.join edge418 edge419)))) (Grid.join (Grid.join (Grid.join edge420 (Grid.join edge421 edge422)) (Grid.join edge423 (Grid.join edge424 edge425))) (Grid.join (Grid.join edge426 (Grid.join edge427 edge428)) (Grid.join edge429 (Grid.join edge430 edge431)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge432 (Grid.join edge433 edge434)) (Grid.join edge435 (Grid.join edge436 edge437))) (Grid.join (Grid.join edge438 (Grid.join edge439 edge440)) (Grid.join edge441 (Grid.join edge442 edge443)))) (Grid.join (Grid.join (Grid.join edge444 (Grid.join edge445 edge446)) (Grid.join edge447 (Grid.join edge448 edge449))) (Grid.join (Grid.join edge450 (Grid.join edge451 edge452)) (Grid.join edge453 (Grid.join edge454 edge455))))) (Grid.join (Grid.join (Grid.join (Grid.join edge456 (Grid.join edge457 edge458)) (Grid.join edge459 (Grid.join edge460 edge461))) (Grid.join (Grid.join edge462 (Grid.join edge463 edge464)) (Grid.join edge465 (Grid.join edge466 edge467)))) (Grid.join (Grid.join (Grid.join edge468 (Grid.join edge469 edge470)) (Grid.join edge471 (Grid.join edge472 edge473))) (Grid.join (Grid.join edge474 (Grid.join edge475 edge476)) (Grid.join edge477 (Grid.join edge478 edge479)))))))
end DusartWork.Range5000001
