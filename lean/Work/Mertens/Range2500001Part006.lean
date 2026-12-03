import Mertens.Range2500001Input
namespace DusartWork.Range2500001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge96 : Span 1582 mask 2363741 2364647 3318844897383076 3318879662296766 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686196886799/1000000000000) (2686222998732/1000000000000) (14676139308728/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge97 : Span 1582 mask 2364647 2365537 3318879662296766 3318908701223670 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686222998727/1000000000000) (2686248639119/1000000000000) (14676515615447/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge98 : Span 1582 mask 2365537 2366459 3318908701223670 3318937729238074 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686248639114/1000000000000) (2686275190544/1000000000000) (14676905303017/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge99 : Span 1582 mask 2366459 2367397 3318937729238074 3318967697313894 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686275190539/1000000000000) (2686302191394/1000000000000) (14677301597291/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge100 : Span 1582 mask 2367397 2368337 3318967697313894 3318998128846653 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686302191389/1000000000000) (2686329238354/1000000000000) (14677698579052/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge101 : Span 1582 mask 2368337 2369231 3318998128846653 3319028548774580 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686329238349/1000000000000) (2686354951104/1000000000000) (14678075987887/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge102 : Span 1582 mask 2369231 2370113 3319028548774580 3319057531659014 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686354951099/1000000000000) (2686380308562/1000000000000) (14678448191302/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge103 : Span 1582 mask 2370113 2371073 3319057531659014 3319086028648789 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686380308557/1000000000000) (2686407897063/1000000000000) (14678853153273/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge104 : Span 1582 mask 2371073 2372087 3319086028648789 3319116887532800 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686407897058/1000000000000) (2686437024464/1000000000000) (14679280716339/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge105 : Span 1582 mask 2372087 2372999 3319116887532800 3319149631253058 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686437024459/1000000000000) (2686463210532/1000000000000) (14679665114013/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge106 : Span 1582 mask 2372999 2373971 3319149631253058 3319179517102935 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686463210527/1000000000000) (2686491107536/1000000000000) (14680074638410/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge107 : Span 1582 mask 2373971 2375111 3319179517102935 3319210811890855 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686491107531/1000000000000) (2686523810704/1000000000000) (14680554731203/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge108 : Span 1582 mask 2375111 2376229 3319210811890855 3319247304421618 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686523810699/1000000000000) (2686555866478/1000000000000) (14681025335294/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge109 : Span 1582 mask 2376229 2377339 3319247304421618 3319283780564592 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686555866473/1000000000000) (2686587676940/1000000000000) (14681492352920/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge110 : Span 1582 mask 2377339 2378483 3319283780564592 3319319291995515 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686587676935/1000000000000) (2686620445180/1000000000000) (14681973447470/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge111 : Span 1582 mask 2378483 2379659 3319319291995515 3319356206051446 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2686620445175/1000000000000) (2686654112472/1000000000000) (14682467758074/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part006 : Span 1582 mask 2363741 2379659 3318844897383076 3319356206051446 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge96 edge97) (Grid.join edge98 edge99)) (Grid.join (Grid.join edge100 edge101) (Grid.join edge102 edge103))) (Grid.join (Grid.join (Grid.join edge104 edge105) (Grid.join edge106 edge107)) (Grid.join (Grid.join edge108 edge109) (Grid.join edge110 edge111))))
end DusartWork.Range2500001
