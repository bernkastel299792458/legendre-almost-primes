import Mertens.Range50000001Input
namespace DusartWork.Range50000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge96 : Span 7072 mask 48132961 48157591 3529104878013448 3529136939536820 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2872969985985/1000000000000) (2872998905401/1000000000000) (17689989336952/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge97 : Span 7072 mask 48157591 48182243 3529136939536820 3529169475518062 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2872998905396/1000000000000) (2873027835000/1000000000000) (17690501108657/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge98 : Span 7072 mask 48182243 48206867 3529169475518062 3529202064802402 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873027834995/1000000000000) (2873056716134/1000000000000) (17691012037755/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge99 : Span 7072 mask 48206867 48232493 3529202064802402 3529234567236549 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873056716129/1000000000000) (2873086755952/1000000000000) (17691543480531/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge100 : Span 7072 mask 48232493 48257753 3529234567236549 3529268382593746 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873086755947/1000000000000) (2873116350233/1000000000000) (17692067056781/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge101 : Span 7072 mask 48257753 48282889 3529268382593746 3529301713736312 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873116350228/1000000000000) (2873145782995/1000000000000) (17692587790848/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge102 : Span 7072 mask 48282889 48308111 3529301713736312 3529334841098908 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873145782990/1000000000000) (2873175300191/1000000000000) (17693110034133/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge103 : Span 7072 mask 48308111 48333071 3529334841098908 3529368067822589 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873175300186/1000000000000) (2873204494744/1000000000000) (17693626584118/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge104 : Span 7072 mask 48333071 48357767 3529368067822589 3529400928140209 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873204494739/1000000000000) (2873233364837/1000000000000) (17694137408123/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge105 : Span 7072 mask 48357767 48382907 3529400928140209 3529433445518440 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873233364832/1000000000000) (2873262737978/1000000000000) (17694657148156/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge106 : Span 7072 mask 48382907 48407533 3529433445518440 3529466504677106 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873262737973/1000000000000) (2873291494941/1000000000000) (17695166000075/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge107 : Span 7072 mask 48407533 48432887 3529466504677106 3529498872427350 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873291494936/1000000000000) (2873321085881/1000000000000) (17695689624416/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge108 : Span 7072 mask 48432887 48458867 3529498872427350 3529532199147174 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873321085876/1000000000000) (2873351390461/1000000000000) (17696225892975/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge109 : Span 7072 mask 48458867 48484727 3529532199147174 3529566298002815 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873351390456/1000000000000) (2873381538023/1000000000000) (17696759399100/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge110 : Span 7072 mask 48484727 48509707 3529566298002815 3529600239569651 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873381538018/1000000000000) (2873410643557/1000000000000) (17697274480214/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge111 : Span 7072 mask 48509707 48534547 3529600239569651 3529633003538385 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873410643552/1000000000000) (2873439570271/1000000000000) (17697786411617/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge112 : Span 7072 mask 48534547 48560089 3529633003538385 3529665588126339 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873439570266/1000000000000) (2873469298173/1000000000000) (17698312537501/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge113 : Span 7072 mask 48560089 48585671 3529665588126339 3529699036238187 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873469298168/1000000000000) (2873499056076/1000000000000) (17698839210010/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge114 : Span 7072 mask 48585671 48610829 3529699036238187 3529732536539024 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873499056071/1000000000000) (2873528304627/1000000000000) (17699356882983/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge115 : Span 7072 mask 48610829 48636317 3529732536539024 3529765463655958 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873528304622/1000000000000) (2873557920530/1000000000000) (17699881073185/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge116 : Span 7072 mask 48636317 48661703 3529765463655958 3529798812929452 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873557920525/1000000000000) (2873587401620/1000000000000) (17700402892655/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge117 : Span 7072 mask 48661703 48687311 3529798812929452 3529832006197867 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873587401615/1000000000000) (2873617124063/1000000000000) (17700928999690/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge118 : Span 7072 mask 48687311 48712957 3529832006197867 3529865459412352 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873617124058/1000000000000) (2873646874063/1000000000000) (17701455610163/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge119 : Span 7072 mask 48712957 48738931 3529865459412352 3529898964113510 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873646874058/1000000000000) (2873676987690/1000000000000) (17701988673219/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge120 : Span 7072 mask 48738931 48765817 3529898964113510 3529932866427648 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873676987685/1000000000000) (2873708140815/1000000000000) (17702540154070/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge121 : Span 7072 mask 48765817 48792577 3529932866427648 3529967927230049 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873708140810/1000000000000) (2873739129928/1000000000000) (17703088748600/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge122 : Span 7072 mask 48792577 48818569 3529967927230049 3530002807525146 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873739129923/1000000000000) (2873769212483/1000000000000) (17703621310745/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge123 : Span 7072 mask 48818569 48844513 3530002807525146 3530036678126928 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873769212478/1000000000000) (2873799222614/1000000000000) (17704152606708/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge124 : Span 7072 mask 48844513 48870629 3530036678126928 3530070461298858 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873799222609/1000000000000) (2873829414698/1000000000000) (17704687140048/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge125 : Span 7072 mask 48870629 48896791 3530070461298858 3530104456952019 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873829414693/1000000000000) (2873859642876/1000000000000) (17705222328572/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge126 : Span 7072 mask 48896791 48923131 3530104456952019 3530138480308163 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873859642871/1000000000000) (2873890059463/1000000000000) (17705760869191/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge127 : Span 7072 mask 48923131 48948881 3530138480308163 3530172738522917 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873890059458/1000000000000) (2873919778017/1000000000000) (17706287066621/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge128 : Span 7072 mask 48948881 48975053 3530172738522917 3530206173790525 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873919778012/1000000000000) (2873949966689/1000000000000) (17706821603982/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge129 : Span 7072 mask 48975053 49001417 3530206173790525 3530240165811712 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873949966684/1000000000000) (2873980359601/1000000000000) (17707359774027/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge130 : Span 7072 mask 49001417 49028383 3530240165811712 3530274392070494 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2873980359596/1000000000000) (2874011428643/1000000000000) (17707909933278/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge131 : Span 7072 mask 49028383 49054667 3530274392070494 3530309357220964 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874011428638/1000000000000) (2874041694545/1000000000000) (17708445887260/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge132 : Span 7072 mask 49054667 49081553 3530309357220964 3530343431617182 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874041694540/1000000000000) (2874072635927/1000000000000) (17708993819526/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge133 : Span 7072 mask 49081553 49107983 3530343431617182 3530378267291336 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874072635922/1000000000000) (2874103035079/1000000000000) (17709532166110/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge134 : Span 7072 mask 49107983 49134689 3530378267291336 3530412488050102 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874103035074/1000000000000) (2874133734129/1000000000000) (17710075840261/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge135 : Span 7072 mask 49134689 49161353 3530412488050102 3530447056747026 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874133734124/1000000000000) (2874164367318/1000000000000) (17710618364662/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge136 : Span 7072 mask 49161353 49188049 3530447056747026 3530481537925517 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874164367313/1000000000000) (2874195019690/1000000000000) (17711161245454/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge137 : Span 7072 mask 49188049 49213699 3530481537925517 3530516046593903 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874195019685/1000000000000) (2874224454493/1000000000000) (17711682577669/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge138 : Span 7072 mask 49213699 49239493 3530516046593903 3530549187783125 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874224454488/1000000000000) (2874254038204/1000000000000) (17712206562723/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge139 : Span 7072 mask 49239493 49265317 3530549187783125 3530582494370992 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874254038199/1000000000000) (2874283639927/1000000000000) (17712730882309/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge140 : Span 7072 mask 49265317 49291399 3530582494370992 3530615806337048 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874283639922/1000000000000) (2874313520757/1000000000000) (17713260161320/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge141 : Span 7072 mask 49291399 49317803 3530615806337048 3530649443119382 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874313520752/1000000000000) (2874343753477/1000000000000) (17713795689448/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge142 : Span 7072 mask 49317803 49344259 3530649443119382 3530683495664136 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874343753472/1000000000000) (2874374028592/1000000000000) (17714331984759/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge143 : Span 7072 mask 49344259 49370147 3530683495664136 3530717575741858 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874374028587/1000000000000) (2874403637116/1000000000000) (17714856487750/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge144 : Span 7072 mask 49370147 49396007 3530717575741858 3530750908320154 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874403637111/1000000000000) (2874433197245/1000000000000) (17715380148934/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge145 : Span 7072 mask 49396007 49421443 3530750908320154 3530784178034169 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874433197240/1000000000000) (2874462256762/1000000000000) (17715894956806/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge146 : Span 7072 mask 49421443 49447121 3530784178034169 3530816884001229 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874462256757/1000000000000) (2874491576731/1000000000000) (17716414393916/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge147 : Span 7072 mask 49447121 49473079 3530816884001229 3530849891617495 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874491576726/1000000000000) (2874521200068/1000000000000) (17716939221011/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge148 : Span 7072 mask 49473079 49497923 3530849891617495 3530883246353750 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874521200063/1000000000000) (2874549536732/1000000000000) (17717441267065/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge149 : Span 7072 mask 49497923 49522559 3530883246353750 3530915151608216 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874549536727/1000000000000) (2874577621320/1000000000000) (17717938861098/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge150 : Span 7072 mask 49522559 49547387 3530915151608216 3530946768152377 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874577621315/1000000000000) (2874605909856/1000000000000) (17718440082741/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge151 : Span 7072 mask 49547387 49572091 3530946768152377 3530978618793828 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874605909851/1000000000000) (2874634042250/1000000000000) (17718938551881/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge152 : Span 7072 mask 49572091 49596247 3530978618793828 3531010294905853 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874634042245/1000000000000) (2874661536274/1000000000000) (17719425723512/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge153 : Span 7072 mask 49596247 49620101 3531010294905853 3531041229363354 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874661536269/1000000000000) (2874688672688/1000000000000) (17719906571698/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge154 : Span 7072 mask 49620101 49644239 3531041229363354 3531071785951963 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874688672683/1000000000000) (2874716118156/1000000000000) (17720392909500/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge155 : Span 7072 mask 49644239 49668301 3531071785951963 3531102690412467 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874716118151/1000000000000) (2874743463183/1000000000000) (17720877480743/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge156 : Span 7072 mask 49668301 49692757 3531102690412467 3531133466484566 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874743463178/1000000000000) (2874771241630/1000000000000) (17721369746043/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge157 : Span 7072 mask 49692757 49717303 3531133466484566 3531164748434418 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874771241625/1000000000000) (2874799107786/1000000000000) (17721863579373/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge158 : Span 7072 mask 49717303 49741919 3531164748434418 3531196105439777 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874799107781/1000000000000) (2874827038817/1000000000000) (17722358576217/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge159 : Span 7072 mask 49741919 49766153 3531196105439777 3531227560276803 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874827038812/1000000000000) (2874854522144/1000000000000) (17722845652290/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge160 : Span 7072 mask 49766153 49790471 3531227560276803 3531258502035396 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874854522139/1000000000000) (2874882086526/1000000000000) (17723334178307/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge161 : Span 7072 mask 49790471 49814719 3531258502035396 3531289519197024 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874882086521/1000000000000) (2874909557406/1000000000000) (17723821060576/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge162 : Span 7072 mask 49814719 49839541 3531289519197024 3531320453240335 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874909557401/1000000000000) (2874937663950/1000000000000) (17724319222933/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge163 : Span 7072 mask 49839541 49863829 3531320453240335 3531352094926502 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874937663945/1000000000000) (2874965151523/1000000000000) (17724806428140/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge164 : Span 7072 mask 49863829 49888087 3531352094926502 3531383043844953 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874965151518/1000000000000) (2874992591029/1000000000000) (17725292794747/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge165 : Span 7072 mask 49888087 49911833 3531383043844953 3531413932898998 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2874992591024/1000000000000) (2875019437736/1000000000000) (17725768666881/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge166 : Span 7072 mask 49911833 49935689 3531413932898998 3531444153042051 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2875019437731/1000000000000) (2875046395223/1000000000000) (17726246515504/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge167 : Span 7072 mask 49935689 49960081 3531444153042051 3531474493932482 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2875046395218/1000000000000) (2875073944332/1000000000000) (17726734864520/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge168 : Span 7072 mask 49960081 49983821 3531474493932482 3531505518654839 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2875073944327/1000000000000) (2875100743409/1000000000000) (17727209931032/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge169 : Span 7072 mask 49983821 50000001 3531505518654839 3531525788123264 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2875100743404/1000000000000) (2875119000620/1000000000000) (17727533583395/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 7072 mask 48132961 50000001 3529104878013448 3531525788123264 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge96 edge97) (Grid.join edge98 edge99)) (Grid.join (Grid.join edge100 edge101) (Grid.join edge102 (Grid.join edge103 edge104)))) (Grid.join (Grid.join (Grid.join edge105 edge106) (Grid.join edge107 edge108)) (Grid.join (Grid.join edge109 edge110) (Grid.join edge111 (Grid.join edge112 edge113))))) (Grid.join (Grid.join (Grid.join (Grid.join edge114 edge115) (Grid.join edge116 edge117)) (Grid.join (Grid.join edge118 edge119) (Grid.join edge120 (Grid.join edge121 edge122)))) (Grid.join (Grid.join (Grid.join edge123 edge124) (Grid.join edge125 (Grid.join edge126 edge127))) (Grid.join (Grid.join edge128 edge129) (Grid.join edge130 (Grid.join edge131 edge132)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge133 edge134) (Grid.join edge135 edge136)) (Grid.join (Grid.join edge137 edge138) (Grid.join edge139 (Grid.join edge140 edge141)))) (Grid.join (Grid.join (Grid.join edge142 edge143) (Grid.join edge144 edge145)) (Grid.join (Grid.join edge146 edge147) (Grid.join edge148 (Grid.join edge149 edge150))))) (Grid.join (Grid.join (Grid.join (Grid.join edge151 edge152) (Grid.join edge153 edge154)) (Grid.join (Grid.join edge155 edge156) (Grid.join edge157 (Grid.join edge158 edge159)))) (Grid.join (Grid.join (Grid.join edge160 edge161) (Grid.join edge162 (Grid.join edge163 edge164))) (Grid.join (Grid.join edge165 edge166) (Grid.join edge167 (Grid.join edge168 edge169)))))))
end DusartWork.Range50000001
