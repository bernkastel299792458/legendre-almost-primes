import Mertens.Range114000001Input
namespace DusartWork.Range114000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge0 : Span 10678 mask 110000001 110047211 3580519099405800 3580545603545576 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918634733474/1000000000000) (2918657907219/1000000000000) (18516420022592/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1 : Span 10678 mask 110047211 110093383 3580545603545576 3580571687185024 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918657907214/1000000000000) (2918680561309/1000000000000) (18516839499980/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge2 : Span 10678 mask 110093383 110139901 3580571687185024 3580597197590840 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918680561304/1000000000000) (2918703375037/1000000000000) (18517261942945/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge3 : Span 10678 mask 110139901 110187793 3580597197590840 3580622881036200 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918703375032/1000000000000) (2918726852006/1000000000000) (18517696677225/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge4 : Span 10678 mask 110187793 110236501 3580622881036200 3580649309268494 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918726852001/1000000000000) (2918750717954/1000000000000) (18518138624888/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge5 : Span 10678 mask 110236501 110285033 3580649309268494 3580676175070805 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918750717949/1000000000000) (2918774486614/1000000000000) (18518578781456/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge6 : Span 10678 mask 110285033 110334571 3580676175070805 3580702937094355 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918774486609/1000000000000) (2918798736597/1000000000000) (18519027862135/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge7 : Span 10678 mask 110334571 110385631 3580702937094355 3580730237782241 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918798736592/1000000000000) (2918823719628/1000000000000) (18519490529353/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge8 : Span 10678 mask 110385631 110435707 3580730237782241 3580758362136983 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918823719623/1000000000000) (2918848209372/1000000000000) (18519944072488/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge9 : Span 10678 mask 110435707 110485313 3580758362136983 3580785933643868 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918848209367/1000000000000) (2918872457724/1000000000000) (18520393156064/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge10 : Span 10678 mask 110485313 110535991 3580785933643868 3580813227759913 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918872457719/1000000000000) (2918897218244/1000000000000) (18520851736300/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge11 : Span 10678 mask 110535991 110587153 3580813227759913 3580841110135897 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918897218239/1000000000000) (2918922203105/1000000000000) (18521314482985/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge12 : Span 10678 mask 110587153 110637473 3580841110135897 3580869234163848 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918922203100/1000000000000) (2918946764895/1000000000000) (18521769405222/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge13 : Span 10678 mask 110637473 110688031 3580869234163848 3580896887524171 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918946764890/1000000000000) (2918971431002/1000000000000) (18522226270788/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge14 : Span 10678 mask 110688031 110738279 3580896887524171 3580924650285301 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918971430997/1000000000000) (2918995934103/1000000000000) (18522680128334/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge15 : Span 10678 mask 110738279 110788793 3580924650285301 3580952237871937 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2918995934098/1000000000000) (2919020555108/1000000000000) (18523136180955/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge16 : Span 10678 mask 110788793 110839283 3580952237871937 3580979955016601 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919020555103/1000000000000) (2919045152595/1000000000000) (18523591809157/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge17 : Span 10678 mask 110839283 110889689 3580979955016601 3581007649395316 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919045152590/1000000000000) (2919069697382/1000000000000) (18524046472347/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge18 : Span 10678 mask 110889689 110939987 3581007649395316 3581035280555494 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919069697377/1000000000000) (2919094177860/1000000000000) (18524499955413/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge19 : Span 10678 mask 110939987 110989729 3581035280555494 3581062838267336 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919094177855/1000000000000) (2919118376226/1000000000000) (18524948223466/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge20 : Span 10678 mask 110989729 111039821 3581062838267336 3581090079418035 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919118376221/1000000000000) (2919142733311/1000000000000) (18525399442692/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge21 : Span 10678 mask 111039821 111089521 3581090079418035 3581117500904476 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919142733306/1000000000000) (2919166888344/1000000000000) (18525846929732/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge22 : Span 10678 mask 111089521 111139673 3581117500904476 3581144697219171 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919166888339/1000000000000) (2919191251513/1000000000000) (18526298283579/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge23 : Span 10678 mask 111139673 111189457 3581144697219171 3581172124402056 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919191251508/1000000000000) (2919215424456/1000000000000) (18526746124137/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge24 : Span 10678 mask 111189457 111239507 3581172124402056 3581199336817232 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919215424451/1000000000000) (2919239715060/1000000000000) (18527196155464/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge25 : Span 10678 mask 111239507 111291139 3581199336817232 3581226688604946 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919239715055/1000000000000) (2919264761384/1000000000000) (18527660199422/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge26 : Span 10678 mask 111291139 111342017 3581226688604946 3581254877364069 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919264761379/1000000000000) (2919289429970/1000000000000) (18528117256240/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge27 : Span 10678 mask 111342017 111392821 3581254877364069 3581282648969132 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919289429965/1000000000000) (2919314050824/1000000000000) (18528573439936/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge28 : Span 10678 mask 111392821 111444353 3581282648969132 3581310367446929 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919314050819/1000000000000) (2919339012398/1000000000000) (18529035948054/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge29 : Span 10678 mask 111444353 111496093 3581310367446929 3581338476926054 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919339012393/1000000000000) (2919364062488/1000000000000) (18529500107894/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge30 : Span 10678 mask 111496093 111548519 3581338476926054 3581366674347368 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919364062483/1000000000000) (2919389432214/1000000000000) (18529970202200/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge31 : Span 10678 mask 111548519 111601603 3581366674347368 3581395231728114 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919389432209/1000000000000) (2919415107555/1000000000000) (18530445971610/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge32 : Span 10678 mask 111601603 111654869 3581395231728114 3581424138709275 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919415107550/1000000000000) (2919440857990/1000000000000) (18530923144796/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge33 : Span 10678 mask 111654869 111707683 3581424138709275 3581453132680171 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919440857985/1000000000000) (2919466377134/1000000000000) (18531396044130/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge34 : Span 10678 mask 111707683 111760303 3581453132680171 3581481861088837 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919466377129/1000000000000) (2919491789897/1000000000000) (18531866984079/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge35 : Span 10678 mask 111760303 111812521 3581481861088837 3581510465178739 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919491789892/1000000000000) (2919516996050/1000000000000) (18532334107050/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge36 : Span 10678 mask 111812521 111864509 3581510465178739 3581538844661663 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919516996045/1000000000000) (2919542078858/1000000000000) (18532798955863/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge37 : Span 10678 mask 111864509 111916801 3581538844661663 3581567080111766 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919542078853/1000000000000) (2919567295948/1000000000000) (18533266304999/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge38 : Span 10678 mask 111916801 111969449 3581567080111766 3581595473179908 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919567295943/1000000000000) (2919592672171/1000000000000) (18533736615266/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge39 : Span 10678 mask 111969449 112021573 3581595473179908 3581624044000206 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919592672166/1000000000000) (2919617783441/1000000000000) (18534202026785/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge40 : Span 10678 mask 112021573 112073483 3581624044000206 3581652310126124 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919617783436/1000000000000) (2919642779379/1000000000000) (18534665312338/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge41 : Span 10678 mask 112073483 112124687 3581652310126124 3581680452884184 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919642779374/1000000000000) (2919667423409/1000000000000) (18535122086815/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge42 : Span 10678 mask 112124687 112175551 3581680452884184 3581708191196004 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919667423404/1000000000000) (2919691892059/1000000000000) (18535575621785/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge43 : Span 10678 mask 112175551 112226021 3581708191196004 3581735746508318 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919691892054/1000000000000) (2919716159617/1000000000000) (18536025440388/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge44 : Span 10678 mask 112226021 112277719 3581735746508318 3581763058560187 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919716159612/1000000000000) (2919741005712/1000000000000) (18536485993971/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge45 : Span 10678 mask 112277719 112328939 3581763058560187 3581791029855653 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919741005707/1000000000000) (2919765610193/1000000000000) (18536942080192/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge46 : Span 10678 mask 112328939 112379621 3581791029855653 3581818737928990 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919765610188/1000000000000) (2919789944599/1000000000000) (18537393171159/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge47 : Span 10678 mask 112379621 112431533 3581818737928990 3581846132857149 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919789944594/1000000000000) (2919814857588/1000000000000) (18537854998786/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge48 : Span 10678 mask 112431533 112483333 3581846132857149 3581874175873204 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919814857583/1000000000000) (2919839704747/1000000000000) (18538315617525/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge49 : Span 10678 mask 112483333 112536007 3581874175873204 3581902145852193 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919839704742/1000000000000) (2919864958777/1000000000000) (18538783790624/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge50 : Span 10678 mask 112536007 112588117 3581902145852193 3581930582961569 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919864958772/1000000000000) (2919889930148/1000000000000) (18539246735244/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge51 : Span 10678 mask 112588117 112640519 3581930582961569 3581958696815485 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919889930143/1000000000000) (2919915029165/1000000000000) (18539712057965/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge52 : Span 10678 mask 112640519 112692661 3581958696815485 3581986947617841 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919915029160/1000000000000) (2919939991439/1000000000000) (18540174857105/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge53 : Span 10678 mask 112692661 112744763 3581986947617841 3582015055461690 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919939991434/1000000000000) (2919964922407/1000000000000) (18540637087377/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge54 : Span 10678 mask 112744763 112795843 3582015055461690 3582043120557399 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919964922402/1000000000000) (2919989352560/1000000000000) (18541090043515/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge55 : Span 10678 mask 112795843 112846967 3582043120557399 3582070623938931 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2919989352555/1000000000000) (2920013792085/1000000000000) (18541543184485/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge56 : Span 10678 mask 112846967 112898393 3582070623938931 3582098134803400 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920013792080/1000000000000) (2920038364210/1000000000000) (18541998795186/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge57 : Span 10678 mask 112898393 112950221 3582098134803400 3582125802648108 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920038364205/1000000000000) (2920063116483/1000000000000) (18542457757497/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge58 : Span 10678 mask 112950221 113001961 3582125802648108 3582153667033428 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920063116478/1000000000000) (2920087814793/1000000000000) (18542915730511/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge59 : Span 10678 mask 113001961 113054219 3582153667033428 3582181468852726 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920087814788/1000000000000) (2920112748277/1000000000000) (18543378075764/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge60 : Span 10678 mask 113054219 113105299 3582181468852726 3582209536767969 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920112748272/1000000000000) (2920137107973/1000000000000) (18543829792334/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge61 : Span 10678 mask 113105299 113155087 3582209536767969 3582236965101889 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920137107968/1000000000000) (2920160840369/1000000000000) (18544269887056/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge62 : Span 10678 mask 113155087 113205623 3582236965101889 3582263684999285 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920160840364/1000000000000) (2920184918061/1000000000000) (18544716395647/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge63 : Span 10678 mask 113205623 113256569 3582263684999285 3582290790631186 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920184918056/1000000000000) (2920209179632/1000000000000) (18545166325063/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge64 : Span 10678 mask 113256569 113307917 3582290790631186 3582318102692000 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920209179627/1000000000000) (2920233621008/1000000000000) (18545619599994/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge65 : Span 10678 mask 113307917 113358683 3582318102692000 3582345621025823 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920233621003/1000000000000) (2920257773883/1000000000000) (18546067535427/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge66 : Span 10678 mask 113358683 113409853 3582345621025823 3582372809179953 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920257773878/1000000000000) (2920282107435/1000000000000) (18546518832611/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge67 : Span 10678 mask 113409853 113461741 3582372809179953 3582400203352677 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920282107430/1000000000000) (2920306770613/1000000000000) (18546976254362/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge68 : Span 10678 mask 113461741 113512951 3582400203352677 3582427972021471 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920306770608/1000000000000) (2920331099876/1000000000000) (18547427494106/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge69 : Span 10678 mask 113512951 113564651 3582427972021471 3582455361191615 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920331099871/1000000000000) (2920355650200/1000000000000) (18547882845056/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge70 : Span 10678 mask 113564651 113617423 3582455361191615 3582482995530122 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920355650195/1000000000000) (2920380697431/1000000000000) (18548347423972/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge71 : Span 10678 mask 113617423 113671241 3582482995530122 3582511191627122 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920380697426/1000000000000) (2920406228501/1000000000000) (18548820989174/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge72 : Span 10678 mask 113671241 113724197 3582511191627122 3582539938867010 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920406228496/1000000000000) (2920431338209/1000000000000) (18549286750505/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge73 : Span 10678 mask 113724197 113778073 3582539938867010 3582568207388454 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920431338204/1000000000000) (2920456871504/1000000000000) (18549760380953/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge74 : Span 10678 mask 113778073 113831407 3582568207388454 3582596947277882 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920456871499/1000000000000) (2920482135382/1000000000000) (18550229025765/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge75 : Span 10678 mask 113831407 113885509 3582596947277882 3582625396767384 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920482135377/1000000000000) (2920507750313/1000000000000) (18550704194690/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge76 : Span 10678 mask 113885509 113939717 3582625396767384 3582654228013680 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920507750308/1000000000000) (2920533402572/1000000000000) (18551180068253/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge77 : Span 10678 mask 113939717 113994217 3582654228013680 3582683104901912 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920533402567/1000000000000) (2920559180047/1000000000000) (18551658277004/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge78 : Span 10678 mask 113994217 114000001 3582683104901912 3582686137004743 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2920559180042/1000000000000) (2920561915008/1000000000000) (18551709015133/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part000 : Span 10678 mask 110000001 114000001 3580519099405800 3582686137004743 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge0 edge1) (Grid.join edge2 edge3)) (Grid.join (Grid.join edge4 edge5) (Grid.join edge6 (Grid.join edge7 edge8)))) (Grid.join (Grid.join (Grid.join edge9 edge10) (Grid.join edge11 (Grid.join edge12 edge13))) (Grid.join (Grid.join edge14 edge15) (Grid.join edge16 (Grid.join edge17 edge18))))) (Grid.join (Grid.join (Grid.join (Grid.join edge19 edge20) (Grid.join edge21 (Grid.join edge22 edge23))) (Grid.join (Grid.join edge24 edge25) (Grid.join edge26 (Grid.join edge27 edge28)))) (Grid.join (Grid.join (Grid.join edge29 edge30) (Grid.join edge31 (Grid.join edge32 edge33))) (Grid.join (Grid.join edge34 edge35) (Grid.join edge36 (Grid.join edge37 edge38)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge39 edge40) (Grid.join edge41 (Grid.join edge42 edge43))) (Grid.join (Grid.join edge44 edge45) (Grid.join edge46 (Grid.join edge47 edge48)))) (Grid.join (Grid.join (Grid.join edge49 edge50) (Grid.join edge51 (Grid.join edge52 edge53))) (Grid.join (Grid.join edge54 edge55) (Grid.join edge56 (Grid.join edge57 edge58))))) (Grid.join (Grid.join (Grid.join (Grid.join edge59 edge60) (Grid.join edge61 (Grid.join edge62 edge63))) (Grid.join (Grid.join edge64 edge65) (Grid.join edge66 (Grid.join edge67 edge68)))) (Grid.join (Grid.join (Grid.join edge69 edge70) (Grid.join edge71 (Grid.join edge72 edge73))) (Grid.join (Grid.join edge74 edge75) (Grid.join edge76 (Grid.join edge77 edge78)))))))
end DusartWork.Range114000001
