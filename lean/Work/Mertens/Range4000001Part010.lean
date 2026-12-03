import Mertens.Range4000001Input
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge960 : Span 2001 mask 3902929 3904591 3356673931706787 3356702773225887 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719796795913/1000000000000) (2719824846966/1000000000000) (15177663598257/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge961 : Span 2001 mask 3904591 3906361 3356702773225887 3356734485234478 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719824846961/1000000000000) (2719854706834/1000000000000) (15178116808066/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge962 : Span 2001 mask 3906361 3907927 3356734485234478 3356768200838854 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719854706829/1000000000000) (2719881113205/1000000000000) (15178517612341/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge963 : Span 2001 mask 3907927 3909427 3356768200838854 3356797870454030 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719881113200/1000000000000) (2719906396091/1000000000000) (15178901373910/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge964 : Span 2001 mask 3909427 3910727 3356797870454030 3356826377454585 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719906396086/1000000000000) (2719928299562/1000000000000) (15179233848184/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge965 : Span 2001 mask 3910727 3912109 3356826377454585 3356850844820600 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719928299557/1000000000000) (2719951576128/1000000000000) (15179587172737/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge966 : Span 2001 mask 3912109 3913589 3356850844820600 3356877029544032 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719951576123/1000000000000) (2719976493559/1000000000000) (15179965413762/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge967 : Span 2001 mask 3913589 3915127 3356877029544032 3356905217438226 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2719976493554/1000000000000) (2720002376844/1000000000000) (15180358326219/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge968 : Span 2001 mask 3915127 3916609 3356905217438226 3356934257441335 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720002376839/1000000000000) (2720027307444/1000000000000) (15180736786376/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge969 : Span 2001 mask 3916609 3918259 3356934257441335 3356962423630744 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720027307439/1000000000000) (2720055052358/1000000000000) (15181157980460/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge970 : Span 2001 mask 3918259 3919771 3356962423630744 3356993738376661 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720055052353/1000000000000) (2720080465856/1000000000000) (15181543791695/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge971 : Span 2001 mask 3919771 3921287 3356993738376661 3357022169612868 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720080465851/1000000000000) (2720105936098/1000000000000) (15181930474212/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge972 : Span 2001 mask 3921287 3922781 3357022169612868 3357050876329428 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720105936093/1000000000000) (2720131026453/1000000000000) (15182311399012/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge973 : Span 2001 mask 3922781 3924247 3357050876329428 3357078998194142 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720131026448/1000000000000) (2720155636675/1000000000000) (15182685043662/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge974 : Span 2001 mask 3924247 3925699 3357078998194142 3357106823518427 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720155636670/1000000000000) (2720180002217/1000000000000) (15183054982517/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge975 : Span 2001 mask 3925699 3927109 3357106823518427 3357134351511381 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720180002212/1000000000000) (2720203653779/1000000000000) (15183414089735/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge976 : Span 2001 mask 3927109 3928447 3357134351511381 3357161009907087 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720203653774/1000000000000) (2720226089234/1000000000000) (15183754740355/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge977 : Span 2001 mask 3928447 3929699 3357161009907087 3357186226662305 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720226089229/1000000000000) (2720247075274/1000000000000) (15184073390584/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge978 : Span 2001 mask 3929699 3930841 3357186226662305 3357209716956696 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720247075269/1000000000000) (2720266211279/1000000000000) (15184363955865/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge979 : Span 2001 mask 3930841 3932063 3357209716956696 3357231195415353 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720266211274/1000000000000) (2720286681248/1000000000000) (15184674782504/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge980 : Span 2001 mask 3932063 3933277 3357231195415353 3357254385006887 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720286681243/1000000000000) (2720307010494/1000000000000) (15184983478634/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge981 : Span 2001 mask 3933277 3934621 3357254385006887 3357277280911403 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720307010489/1000000000000) (2720329508878/1000000000000) (15185325120077/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge982 : Span 2001 mask 3934621 3936007 3357277280911403 3357302457754595 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720329508873/1000000000000) (2720352701760/1000000000000) (15185677315610/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge983 : Span 2001 mask 3936007 3937369 3357302457754595 3357328769553915 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720352701755/1000000000000) (2720375484555/1000000000000) (15186023291724/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge984 : Span 2001 mask 3937369 3938657 3357328769553915 3357354215172871 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720375484550/1000000000000) (2720397021792/1000000000000) (15186350360225/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge985 : Span 2001 mask 3938657 3940033 3357354215172871 3357378508791715 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720397021787/1000000000000) (2720420022225/1000000000000) (15186699656876/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge986 : Span 2001 mask 3940033 3941209 3357378508791715 3357404509173470 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720420022220/1000000000000) (2720439672787/1000000000000) (15186998086999/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge987 : Span 2001 mask 3941209 3942527 3357404509173470 3357426502043702 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720439672782/1000000000000) (2720461688696/1000000000000) (15187332446245/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge988 : Span 2001 mask 3942527 3943757 3357426502043702 3357451343421415 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720461688691/1000000000000) (2720482227575/1000000000000) (15187644380233/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge989 : Span 2001 mask 3943757 3944909 3357451343421415 3357474464664512 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720482227570/1000000000000) (2720501457798/1000000000000) (15187936444825/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge990 : Span 2001 mask 3944909 3946231 3357474464664512 3357496152002945 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720501457793/1000000000000) (2720523518440/1000000000000) (15188271504148/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge991 : Span 2001 mask 3946231 3947453 3357496152002945 3357520970406489 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720523518435/1000000000000) (2720543903345/1000000000000) (15188581118774/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge992 : Span 2001 mask 3947453 3948577 3357520970406489 3357543784933859 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720543903340/1000000000000) (2720562647516/1000000000000) (15188865818808/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge993 : Span 2001 mask 3948577 3949541 3357543784933859 3357564882755547 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720562647511/1000000000000) (2720578718948/1000000000000) (15189109927596/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge994 : Span 2001 mask 3949541 3950599 3357564882755547 3357583124794956 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720578718943/1000000000000) (2720596352700/1000000000000) (15189377770952/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge995 : Span 2001 mask 3950599 3951557 3357583124794956 3357603071875790 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720596352695/1000000000000) (2720612315404/1000000000000) (15189620236428/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge996 : Span 2001 mask 3951557 3952583 3357603071875790 3357621019686026 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720612315399/1000000000000) (2720629406586/1000000000000) (15189879847215/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge997 : Span 2001 mask 3952583 3953819 3357621019686026 3357640101517897 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720629406581/1000000000000) (2720649989686/1000000000000) (15190192505238/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge998 : Span 2001 mask 3953819 3955121 3357640101517897 3357663448134005 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720649989681/1000000000000) (2720671664467/1000000000000) (15190521752903/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge999 : Span 2001 mask 3955121 3956327 3357663448134005 3357687641421591 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720671664462/1000000000000) (2720691734324/1000000000000) (15190826627563/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1000 : Span 2001 mask 3956327 3957647 3357687641421591 3357710404243978 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720691734319/1000000000000) (2720713693859/1000000000000) (15191160214712/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1001 : Span 2001 mask 3957647 3958957 3357710404243978 3357735150723774 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720713693854/1000000000000) (2720735479317/1000000000000) (15191491164703/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1002 : Span 2001 mask 3958957 3960373 3357735150723774 3357759604365081 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720735479312/1000000000000) (2720759018929/1000000000000) (15191848770717/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1003 : Span 2001 mask 3960373 3961813 3357759604365081 3357786038915241 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720759018924/1000000000000) (2720782948319/1000000000000) (15192212306745/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1004 : Span 2001 mask 3961813 3963359 3357786038915241 3357813031758172 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720782948314/1000000000000) (2720808628862/1000000000000) (15192602456011/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1005 : Span 2001 mask 3963359 3964843 3357813031758172 3357842002078688 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720808628857/1000000000000) (2720833269484/1000000000000) (15192976815801/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1006 : Span 2001 mask 3964843 3966541 3357842002078688 3357869541684321 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720833269479/1000000000000) (2720861451348/1000000000000) (15193404988242/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1007 : Span 2001 mask 3966541 3968227 3357869541684321 3357901326179456 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720861451343/1000000000000) (2720889421328/1000000000000) (15193829953414/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1008 : Span 2001 mask 3968227 3969853 3357901326179456 3357932813373810 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720889421323/1000000000000) (2720916383939/1000000000000) (15194239624273/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1009 : Span 2001 mask 3969853 3971477 3357932813373810 3357963153868771 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720916383934/1000000000000) (2720943301640/1000000000000) (15194648623778/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1010 : Span 2001 mask 3971477 3973129 3357963153868771 3357993481759163 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720943301635/1000000000000) (2720970671406/1000000000000) (15195064503439/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1011 : Span 2001 mask 3973129 3974687 3357993481759163 3358024364151010 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720970671401/1000000000000) (2720996472701/1000000000000) (15195456560834/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1012 : Span 2001 mask 3974687 3976229 3358024364151010 3358053252123640 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2720996472696/1000000000000) (2721021998415/1000000000000) (15195844440676/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1013 : Span 2001 mask 3976229 3977599 3358053252123640 3358082129146077 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721021998410/1000000000000) (2721044668055/1000000000000) (15196188928893/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1014 : Span 2001 mask 3977599 3978971 3358082129146077 3358107600357406 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721044668050/1000000000000) (2721067362450/1000000000000) (15196533801122/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1015 : Span 2001 mask 3978971 3980429 3358107600357406 3358133062286241 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721067362445/1000000000000) (2721091470241/1000000000000) (15196900160399/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1016 : Span 2001 mask 3980429 3981863 3358133062286241 3358160211773346 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721091470236/1000000000000) (2721115172017/1000000000000) (15197260358195/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1017 : Span 2001 mask 3981863 3983431 3358160211773346 3358187068653439 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721115172012/1000000000000) (2721141078194/1000000000000) (15197654066204/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1018 : Span 2001 mask 3983431 3985181 3358187068653439 3358216174988577 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721141078189/1000000000000) (2721169978506/1000000000000) (15198093289504/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1019 : Span 2001 mask 3985181 3986929 3358216174988577 3358248657651124 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721169978501/1000000000000) (2721198832290/1000000000000) (15198531818332/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1020 : Span 2001 mask 3986929 3988717 3358248657651124 3358281126149829 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721198832285/1000000000000) (2721228332398/1000000000000) (15198980183274/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1021 : Span 2001 mask 3988717 3990617 3358281126149829 3358314426301496 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721228332393/1000000000000) (2721259664946/1000000000000) (15199456413505/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1022 : Span 2001 mask 3990617 3992453 3358314426301496 3358349684574014 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721259664941/1000000000000) (2721289926980/1000000000000) (15199916386932/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1023 : Span 2001 mask 3992453 3994357 3358349684574014 3358383799715576 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721289926975/1000000000000) (2721321294168/1000000000000) (15200393173042/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1024 : Span 2001 mask 3994357 3996221 3358383799715576 3358419025532474 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721321294163/1000000000000) (2721351986948/1000000000000) (15200859722529/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1025 : Span 2001 mask 3996221 3998353 3358419025532474 3358453670029565 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721351986943/1000000000000) (2721387073937/1000000000000) (15201393084294/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1026 : Span 2001 mask 3998353 4000001 3358453670029565 3358484920266866 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2721387073932/1000000000000) (2721414181927/1000000000000) (15201805169087/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part010 : Span 2001 mask 3902929 4000001 3356673931706787 3358484920266866 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge960 edge961) (Grid.join edge962 edge963)) (Grid.join (Grid.join edge964 edge965) (Grid.join edge966 edge967))) (Grid.join (Grid.join (Grid.join edge968 edge969) (Grid.join edge970 edge971)) (Grid.join (Grid.join edge972 edge973) (Grid.join edge974 edge975)))) (Grid.join (Grid.join (Grid.join (Grid.join edge976 edge977) (Grid.join edge978 edge979)) (Grid.join (Grid.join edge980 edge981) (Grid.join edge982 edge983))) (Grid.join (Grid.join (Grid.join edge984 edge985) (Grid.join edge986 edge987)) (Grid.join (Grid.join edge988 edge989) (Grid.join edge990 (Grid.join edge991 edge992)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge993 edge994) (Grid.join edge995 edge996)) (Grid.join (Grid.join edge997 edge998) (Grid.join edge999 edge1000))) (Grid.join (Grid.join (Grid.join edge1001 edge1002) (Grid.join edge1003 edge1004)) (Grid.join (Grid.join edge1005 edge1006) (Grid.join edge1007 (Grid.join edge1008 edge1009))))) (Grid.join (Grid.join (Grid.join (Grid.join edge1010 edge1011) (Grid.join edge1012 edge1013)) (Grid.join (Grid.join edge1014 edge1015) (Grid.join edge1016 edge1017))) (Grid.join (Grid.join (Grid.join edge1018 edge1019) (Grid.join edge1020 edge1021)) (Grid.join (Grid.join edge1022 edge1023) (Grid.join edge1024 (Grid.join edge1025 edge1026)))))))
end DusartWork.Range4000001
