import Mertens.Range26000001Input
namespace DusartWork.Range26000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge96 : Span 5100 mask 23108413 23120171 3481409817743783 3481443135624904 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830604491504/1000000000000) (2830634492143/1000000000000) (16956215997937/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge97 : Span 5100 mask 23120171 23132251 3481443135624904 3481476922996386 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830634492138/1000000000000) (2830665297542/1000000000000) (16956738348973/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge98 : Span 5100 mask 23132251 23144161 3481476922996386 3481511617466016 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830665297537/1000000000000) (2830695652747/1000000000000) (16957253082063/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge99 : Span 5100 mask 23144161 23155999 3481511617466016 3481545758933600 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830695652742/1000000000000) (2830725808058/1000000000000) (16957764440998/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge100 : Span 5100 mask 23155999 23167093 3481545758933600 3481579737635166 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830725808053/1000000000000) (2830754053338/1000000000000) (16958243424578/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge101 : Span 5100 mask 23167093 23178481 3481579737635166 3481611513841437 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830754053333/1000000000000) (2830783032248/1000000000000) (16958734863101/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge102 : Span 5100 mask 23178481 23190331 3481611513841437 3481644148294042 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830783032243/1000000000000) (2830813170800/1000000000000) (16959245982526/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge103 : Span 5100 mask 23190331 23202299 3481644148294042 3481678076192321 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830813170795/1000000000000) (2830843592918/1000000000000) (16959761926557/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge104 : Span 5100 mask 23202299 23214403 3481678076192321 3481712326054573 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830843592913/1000000000000) (2830874343845/1000000000000) (16960283462976/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge105 : Span 5100 mask 23214403 23226449 3481712326054573 3481746946088868 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830874343840/1000000000000) (2830904930567/1000000000000) (16960802230387/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge106 : Span 5100 mask 23226449 23238707 3481746946088868 3481781354146500 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830904930562/1000000000000) (2830936038352/1000000000000) (16961329851570/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge107 : Span 5100 mask 23238707 23250979 3481781354146500 3481816373765827 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830936038347/1000000000000) (2830967164263/1000000000000) (16961857796641/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge108 : Span 5100 mask 23250979 23263151 3481816373765827 3481851423358565 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830967164258/1000000000000) (2830998019361/1000000000000) (16962381164498/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge109 : Span 5100 mask 23263151 23275073 3481851423358565 3481886164594144 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2830998019356/1000000000000) (2831028224160/1000000000000) (16962893517537/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge110 : Span 5100 mask 23275073 23286581 3481886164594144 3481920162927430 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831028224155/1000000000000) (2831057364538/1000000000000) (16963387829884/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge111 : Span 5100 mask 23286581 23298361 3481920162927430 3481952983934450 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831057364533/1000000000000) (2831087177881/1000000000000) (16963893572717/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge112 : Span 5100 mask 23298361 23309677 3481952983934450 3481986561752387 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831087177876/1000000000000) (2831115801884/1000000000000) (16964379154205/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge113 : Span 5100 mask 23309677 23320987 3481986561752387 3482018771251125 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831115801879/1000000000000) (2831144396010/1000000000000) (16964864242739/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge114 : Span 5100 mask 23320987 23332499 3482018771251125 3482050965180198 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831144396005/1000000000000) (2831173485760/1000000000000) (16965357753566/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge115 : Span 5100 mask 23332499 23343977 3482050965180198 3482083721961838 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831173485755/1000000000000) (2831202474467/1000000000000) (16965849564483/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge116 : Span 5100 mask 23343977 23355083 3482083721961838 3482116318001695 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831202474462/1000000000000) (2831230509291/1000000000000) (16966325205757/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge117 : Span 5100 mask 23355083 23366341 3482116318001695 3482147886573952 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831230509286/1000000000000) (2831258913403/1000000000000) (16966807126010/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge118 : Span 5100 mask 23366341 23377279 3482147886573952 3482179873902304 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831258913398/1000000000000) (2831286496274/1000000000000) (16967275125715/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge119 : Span 5100 mask 23377279 23388767 3482179873902304 3482210930891271 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831286496269/1000000000000) (2831315451395/1000000000000) (16967766422338/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge120 : Span 5100 mask 23388767 23400847 3482210930891271 3482243512233743 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831315451390/1000000000000) (2831345882393/1000000000000) (16968282776257/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge121 : Span 5100 mask 23400847 23412811 3482243512233743 3482277760461323 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831345882388/1000000000000) (2831376004781/1000000000000) (16968793909151/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge122 : Span 5100 mask 23412811 23424901 3482277760461323 3482311702416720 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831376004776/1000000000000) (2831406427852/1000000000000) (16969310159828/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge123 : Span 5100 mask 23424901 23437223 3482311702416720 3482345915123351 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831406427847/1000000000000) (2831437417620/1000000000000) (16969836042961/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge124 : Span 5100 mask 23437223 23449183 3482345915123351 3482380830684083 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831437417615/1000000000000) (2831467480464/1000000000000) (16970346212167/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge125 : Span 5100 mask 23449183 23461043 3482380830684083 3482414672237571 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831467480459/1000000000000) (2831497275918/1000000000000) (16970851858857/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge126 : Span 5100 mask 23461043 23472601 3482414672237571 3482448209166347 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831497275913/1000000000000) (2831526297325/1000000000000) (16971344384016/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge127 : Span 5100 mask 23472601 23484049 3482448209166347 3482480866555394 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831526297320/1000000000000) (2831555027617/1000000000000) (16971831982694/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge128 : Span 5100 mask 23484049 23495891 3482480866555394 3482513219974608 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831555027612/1000000000000) (2831584731104/1000000000000) (16972336112765/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge129 : Span 5100 mask 23495891 23507711 3482513219974608 3482546659151825 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831584731099/1000000000000) (2831614363603/1000000000000) (16972839052954/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge130 : Span 5100 mask 23507711 23519851 3482546659151825 3482580033306114 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831614363598/1000000000000) (2831644781916/1000000000000) (16973355345943/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge131 : Span 5100 mask 23519851 23531749 3482580033306114 3482614251771453 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831644781911/1000000000000) (2831674577740/1000000000000) (16973861088585/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge132 : Span 5100 mask 23531749 23543519 3482614251771453 3482647831203998 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831674577735/1000000000000) (2831704037325/1000000000000) (16974361138856/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge133 : Span 5100 mask 23543519 23555137 3482647831203998 3482680963678706 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831704037320/1000000000000) (2831733101173/1000000000000) (16974854486277/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge134 : Span 5100 mask 23555137 23567123 3482680963678706 3482713697349669 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831733101168/1000000000000) (2831763069714/1000000000000) (16975363205521/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge135 : Span 5100 mask 23567123 23578939 3482713697349669 3482747417471353 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831763069709/1000000000000) (2831792597411/1000000000000) (16975864456305/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge136 : Span 5100 mask 23578939 23591333 3482747417471353 3482780690632843 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831792597406/1000000000000) (2831823552674/1000000000000) (16976389956784/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge137 : Span 5100 mask 23591333 23603347 3482780690632843 3482815521313949 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831823552669/1000000000000) (2831853542416/1000000000000) (16976899081976/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge138 : Span 5100 mask 23603347 23615437 3482815521313949 3482849284931608 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831853542411/1000000000000) (2831883705559/1000000000000) (16977411166331/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge139 : Span 5100 mask 23615437 23627293 3482849284931608 3482883222009613 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831883705554/1000000000000) (2831913269023/1000000000000) (16977913084838/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge140 : Span 5100 mask 23627293 23639327 3482883222009613 3482916522780118 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831913269018/1000000000000) (2831943260279/1000000000000) (16978422281402/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge141 : Span 5100 mask 23639327 23651417 3482916522780118 3482950282478789 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831943260274/1000000000000) (2831973374823/1000000000000) (16978933586543/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge142 : Span 5100 mask 23651417 23663351 3482950282478789 3482984167914088 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2831973374818/1000000000000) (2832003084810/1000000000000) (16979438037934/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge143 : Span 5100 mask 23663351 23675189 3482984167914088 3483017608387584 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832003084805/1000000000000) (2832032540132/1000000000000) (16979938180112/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge144 : Span 5100 mask 23675189 23687003 3483017608387584 3483050794362806 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832032540127/1000000000000) (2832061920193/1000000000000) (16980437059059/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge145 : Span 5100 mask 23687003 23698813 3483050794362806 3483083868591791 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832061920188/1000000000000) (2832091274802/1000000000000) (16980935520465/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge146 : Span 5100 mask 23698813 23710927 3483083868591791 3483116926300169 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832091274797/1000000000000) (2832121368936/1000000000000) (16981446554707/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge147 : Span 5100 mask 23710927 23723221 3483116926300169 3483150773890891 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832121368931/1000000000000) (2832151893593/1000000000000) (16981964915457/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge148 : Span 5100 mask 23723221 23735783 3483150773890891 3483185173214734 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832151893588/1000000000000) (2832183066368/1000000000000) (16982494298682/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge149 : Span 5100 mask 23735783 23748323 3483185173214734 3483220265551443 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832183066363/1000000000000) (2832214167132/1000000000000) (16983022475428/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge150 : Span 5100 mask 23748323 23760739 3483220265551443 3483255244533805 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832214167127/1000000000000) (2832244943232/1000000000000) (16983545154671/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge151 : Span 5100 mask 23760739 23773303 3483255244533805 3483289921064884 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832244943227/1000000000000) (2832276068857/1000000000000) (16984073786353/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge152 : Span 5100 mask 23773303 23785693 3483289921064884 3483324958298607 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832276068852/1000000000000) (2832306746366/1000000000000) (16984594823437/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge153 : Span 5100 mask 23785693 23798273 3483324958298607 3483359503876697 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832306746361/1000000000000) (2832337877007/1000000000000) (16985123572986/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge154 : Span 5100 mask 23798273 23810903 3483359503876697 3483394504149196 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832337877002/1000000000000) (2832369113855/1000000000000) (16985654142988/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge155 : Span 5100 mask 23810903 23823379 3483394504149196 3483429674895191 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832369113850/1000000000000) (2832399952605/1000000000000) (16986177967417/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge156 : Span 5100 mask 23823379 23836331 3483429674895191 3483464402118680 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832399952600/1000000000000) (2832431949868/1000000000000) (16986721487313/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge157 : Span 5100 mask 23836331 23849591 3483464402118680 3483500432398505 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832431949863/1000000000000) (2832464688963/1000000000000) (16987277626307/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge158 : Span 5100 mask 23849591 23862973 3483500432398505 3483537291699035 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832464688958/1000000000000) (2832497709743/1000000000000) (16987838568718/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge159 : Span 5100 mask 23862973 23876221 3483537291699035 3483574460872782 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832497709738/1000000000000) (2832530380562/1000000000000) (16988393584387/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge160 : Span 5100 mask 23876221 23889133 3483574460872782 3483611232265402 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832530380557/1000000000000) (2832562204308/1000000000000) (16988934227311/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge161 : Span 5100 mask 23889133 23902127 3483611232265402 3483647088596941 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832562204303/1000000000000) (2832594211775/1000000000000) (16989478008760/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge162 : Span 5100 mask 23902127 23914333 3483647088596941 3483683114342733 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832594211770/1000000000000) (2832624261423/1000000000000) (16989988544265/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge163 : Span 5100 mask 23914333 23926949 3483683114342733 3483716909223111 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832624261418/1000000000000) (2832655303377/1000000000000) (16990515954893/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge164 : Span 5100 mask 23926949 23939477 3483716909223111 3483751862473882 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832655303372/1000000000000) (2832686111659/1000000000000) (16991039411576/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge165 : Span 5100 mask 23939477 23952193 3483751862473882 3483786562385782 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832686111654/1000000000000) (2832717364810/1000000000000) (16991570443394/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge166 : Span 5100 mask 23952193 23965187 3483786562385782 3483821760382701 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832717364805/1000000000000) (2832749283081/1000000000000) (16992112793594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge167 : Span 5100 mask 23965187 23978137 3483821760382701 3483857690897101 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832749283076/1000000000000) (2832781075044/1000000000000) (16992653014807/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge168 : Span 5100 mask 23978137 23991169 3483857690897101 3483893461070768 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832781075039/1000000000000) (2832813049967/1000000000000) (16993196362268/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge169 : Span 5100 mask 23991169 24003773 3483893461070768 3483929446825039 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832813049962/1000000000000) (2832843957273/1000000000000) (16993721584292/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge170 : Span 5100 mask 24003773 24016339 3483929446825039 3483964241520594 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832843957268/1000000000000) (2832874754293/1000000000000) (16994244948348/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge171 : Span 5100 mask 24016339 24028913 3483964241520594 3483998924083831 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832874754288/1000000000000) (2832905553847/1000000000000) (16994768371569/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge172 : Span 5100 mask 24028913 24041317 3483998924083831 3484033588335116 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832905553842/1000000000000) (2832935920276/1000000000000) (16995284449827/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge173 : Span 5100 mask 24041317 24053819 3484033588335116 3484067766556064 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832935920271/1000000000000) (2832966509838/1000000000000) (16995804336091/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge174 : Span 5100 mask 24053819 24066311 3484067766556064 3484102208090913 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832966509833/1000000000000) (2832997058123/1000000000000) (16996323536695/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge175 : Span 5100 mask 24066311 24078517 3484102208090913 3484136631766832 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2832997058118/1000000000000) (2833026890803/1000000000000) (16996830590132/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge176 : Span 5100 mask 24078517 24090907 3484136631766832 3484170196320922 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833026890798/1000000000000) (2833057156824/1000000000000) (16997345024362/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge177 : Span 5100 mask 24090907 24103649 3484170196320922 3484204257158498 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833057156819/1000000000000) (2833088265518/1000000000000) (16997873797790/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge178 : Span 5100 mask 24103649 24116441 3484204257158498 3484239280837681 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833088265513/1000000000000) (2833119478773/1000000000000) (16998404365041/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge179 : Span 5100 mask 24116441 24129877 3484239280837681 3484274425551259 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833119478768/1000000000000) (2833152244557/1000000000000) (16998961340202/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge180 : Span 5100 mask 24129877 24143279 3484274425551259 3484311323524173 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833152244552/1000000000000) (2833184908187/1000000000000) (16999516597055/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge181 : Span 5100 mask 24143279 24156019 3484311323524173 3484348061619965 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833184908182/1000000000000) (2833215940583/1000000000000) (17000044140966/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge182 : Span 5100 mask 24156019 24168479 3484348061619965 3484383009874805 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833215940578/1000000000000) (2833246274190/1000000000000) (17000559821451/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge183 : Span 5100 mask 24168479 24180979 3484383009874805 3484417148047698 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833246274185/1000000000000) (2833276688543/1000000000000) (17001076890340/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge184 : Span 5100 mask 24180979 24193343 3484417148047698 3484451408288583 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833276688538/1000000000000) (2833306755616/1000000000000) (17001588070643/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge185 : Span 5100 mask 24193343 24205939 3484451408288583 3484485232230902 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833306755611/1000000000000) (2833337370146/1000000000000) (17002108574244/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge186 : Span 5100 mask 24205939 24218549 3484485232230902 3484519736021209 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833337370141/1000000000000) (2833368001812/1000000000000) (17002629385131/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge187 : Span 5100 mask 24218549 24231043 3484519736021209 3484554222106788 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833368001807/1000000000000) (2833398335045/1000000000000) (17003145137680/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge188 : Span 5100 mask 24231043 24243379 3484554222106788 3484588365645484 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833398335040/1000000000000) (2833428268440/1000000000000) (17003654107143/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge189 : Span 5100 mask 24243379 24255463 3484588365645484 3484622027233987 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833428268435/1000000000000) (2833457574722/1000000000000) (17004152428329/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge190 : Span 5100 mask 24255463 24267787 3484622027233987 3484655022391250 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833457574717/1000000000000) (2833487447137/1000000000000) (17004660391018/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge191 : Span 5100 mask 24267787 24279869 3484655022391250 3484688650249884 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 7) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2833487447132/1000000000000) (2833516717375/1000000000000) (17005158128756/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 5100 mask 23108413 24279869 3481409817743783 3484688650249884 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge96 (Grid.join edge97 edge98)) (Grid.join edge99 (Grid.join edge100 edge101))) (Grid.join (Grid.join edge102 (Grid.join edge103 edge104)) (Grid.join edge105 (Grid.join edge106 edge107)))) (Grid.join (Grid.join (Grid.join edge108 (Grid.join edge109 edge110)) (Grid.join edge111 (Grid.join edge112 edge113))) (Grid.join (Grid.join edge114 (Grid.join edge115 edge116)) (Grid.join edge117 (Grid.join edge118 edge119))))) (Grid.join (Grid.join (Grid.join (Grid.join edge120 (Grid.join edge121 edge122)) (Grid.join edge123 (Grid.join edge124 edge125))) (Grid.join (Grid.join edge126 (Grid.join edge127 edge128)) (Grid.join edge129 (Grid.join edge130 edge131)))) (Grid.join (Grid.join (Grid.join edge132 (Grid.join edge133 edge134)) (Grid.join edge135 (Grid.join edge136 edge137))) (Grid.join (Grid.join edge138 (Grid.join edge139 edge140)) (Grid.join edge141 (Grid.join edge142 edge143)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge144 (Grid.join edge145 edge146)) (Grid.join edge147 (Grid.join edge148 edge149))) (Grid.join (Grid.join edge150 (Grid.join edge151 edge152)) (Grid.join edge153 (Grid.join edge154 edge155)))) (Grid.join (Grid.join (Grid.join edge156 (Grid.join edge157 edge158)) (Grid.join edge159 (Grid.join edge160 edge161))) (Grid.join (Grid.join edge162 (Grid.join edge163 edge164)) (Grid.join edge165 (Grid.join edge166 edge167))))) (Grid.join (Grid.join (Grid.join (Grid.join edge168 (Grid.join edge169 edge170)) (Grid.join edge171 (Grid.join edge172 edge173))) (Grid.join (Grid.join edge174 (Grid.join edge175 edge176)) (Grid.join edge177 (Grid.join edge178 edge179)))) (Grid.join (Grid.join (Grid.join edge180 (Grid.join edge181 edge182)) (Grid.join edge183 (Grid.join edge184 edge185))) (Grid.join (Grid.join edge186 (Grid.join edge187 edge188)) (Grid.join edge189 (Grid.join edge190 edge191)))))))
end DusartWork.Range26000001
