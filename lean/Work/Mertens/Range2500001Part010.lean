import Mertens.Range2500001Input
namespace DusartWork.Range2500001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge160 : Span 1582 mask 2427043 2428043 3320872764220627 3320904766723072 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2687996067908/1000000000000) (2688024086429/1000000000000) (14702596141057/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge161 : Span 1582 mask 2428043 2429047 3320904766723072 3320936292533572 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688024086424/1000000000000) (2688052204623/1000000000000) (14703009557326/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge162 : Span 1582 mask 2429047 2430139 3320936292533572 3320967804886135 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688052204618/1000000000000) (2688082773272/1000000000000) (14703459015329/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge163 : Span 1582 mask 2430139 2431279 3320967804886135 3321002544859857 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688082773267/1000000000000) (2688114669949/1000000000000) (14703928014301/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge164 : Span 1582 mask 2431279 2432429 3321002544859857 3321038194964132 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688114669944/1000000000000) (2688146830243/1000000000000) (14704400904541/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge165 : Span 1582 mask 2432429 2433679 3321038194964132 3321074752668049 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688146830238/1000000000000) (2688181768670/1000000000000) (14704914662159/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge166 : Span 1582 mask 2433679 2434843 3321074752668049 3321114067083157 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688181768665/1000000000000) (2688214286105/1000000000000) (14705392836037/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge167 : Span 1582 mask 2434843 2435929 3321114067083157 3321150589416364 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688214286100/1000000000000) (2688244609569/1000000000000) (14705838761248/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge168 : Span 1582 mask 2435929 2437151 3321150589416364 3321184784135411 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688244609564/1000000000000) (2688278713188/1000000000000) (14706340292118/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge169 : Span 1582 mask 2437151 2438461 3321184784135411 3321223117853859 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688278713183/1000000000000) (2688315252437/1000000000000) (14706877660568/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge170 : Span 1582 mask 2438461 2439901 3321223117853859 3321264199874768 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688315252432/1000000000000) (2688355393538/1000000000000) (14707468022678/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge171 : Span 1582 mask 2439901 2441119 3321264199874768 3321309411227955 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688355393533/1000000000000) (2688389326473/1000000000000) (14707967098701/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge172 : Span 1582 mask 2441119 2442413 3321309411227955 3321347683231325 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688389326468/1000000000000) (2688425356930/1000000000000) (14708497043025/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge173 : Span 1582 mask 2442413 2443783 3321347683231325 3321388238128434 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688425356925/1000000000000) (2688463481338/1000000000000) (14709057806463/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge174 : Span 1582 mask 2443783 2445011 3321388238128434 3321431074855708 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688463481333/1000000000000) (2688497634771/1000000000000) (14709560179861/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge175 : Span 1582 mask 2445011 2446151 3321431074855708 3321469286596914 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2688497634766/1000000000000) (2688529324333/1000000000000) (14710026326769/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part010 : Span 1582 mask 2427043 2446151 3320872764220627 3321469286596914 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge160 edge161) (Grid.join edge162 edge163)) (Grid.join (Grid.join edge164 edge165) (Grid.join edge166 edge167))) (Grid.join (Grid.join (Grid.join edge168 edge169) (Grid.join edge170 edge171)) (Grid.join (Grid.join edge172 edge173) (Grid.join edge174 edge175))))
end DusartWork.Range2500001
