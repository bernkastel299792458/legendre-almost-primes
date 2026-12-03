import MaskLegacyTotientClass1
import MaskLegacyTotientClass2
import MaskLegacyTotientClass3
import MaskLegacyTotientClass5
import MaskLegacyTotientClass6
import MaskLegacyTotientClass7
import MaskLegacyTotientClass10
import MaskLegacyTotientClass14
import MaskLegacyTotientClass15
import MaskLegacyTotientClass21
import MaskLegacyTotientClass30
import MaskLegacyTotientClass35
import MaskLegacyTotientClass42
import MaskLegacyTotientClass70
import MaskLegacyTotientClass105
import MaskLegacyTotientClass210
namespace LegendreP2.Proofs.H28
open Finset
set_option maxRecDepth 65536
def rankCoprimeCap : ℕ → ℕ → ℚ
  | 0, 1 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 2 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 3 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 5 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 6 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 7 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 10 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 14 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 15 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 21 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 30 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 35 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 42 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 70 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 105 => 145071098353755500964741120/(totientUnit:ℚ)
  | 0, 210 => 145071098353755500964741120/(totientUnit:ℚ)
  | 1, 1 => 362677745884388752411852800/(totientUnit:ℚ)
  | 1, 2 => 217606647530633251447111680/(totientUnit:ℚ)
  | 1, 3 => 290142196707511001929482240/(totientUnit:ℚ)
  | 1, 5 => 362677745884388752411852800/(totientUnit:ℚ)
  | 1, 6 => 145071098353755500964741120/(totientUnit:ℚ)
  | 1, 7 => 362677745884388752411852800/(totientUnit:ℚ)
  | 1, 10 => 217606647530633251447111680/(totientUnit:ℚ)
  | 1, 14 => 217606647530633251447111680/(totientUnit:ℚ)
  | 1, 15 => 290142196707511001929482240/(totientUnit:ℚ)
  | 1, 21 => 290142196707511001929482240/(totientUnit:ℚ)
  | 1, 30 => 145071098353755500964741120/(totientUnit:ℚ)
  | 1, 35 => 362677745884388752411852800/(totientUnit:ℚ)
  | 1, 42 => 145071098353755500964741120/(totientUnit:ℚ)
  | 1, 70 => 217606647530633251447111680/(totientUnit:ℚ)
  | 1, 105 => 290142196707511001929482240/(totientUnit:ℚ)
  | 1, 210 => 145071098353755500964741120/(totientUnit:ℚ)
  | 2, 1 => 495659586041997961629532160/(totientUnit:ℚ)
  | 2, 2 => 278052938511364710182420480/(totientUnit:ℚ)
  | 2, 3 => 350588487688242460664791040/(totientUnit:ℚ)
  | 2, 5 => 459391811453559086388346880/(totientUnit:ℚ)
  | 2, 6 => 205517389334486959700049920/(totientUnit:ℚ)
  | 2, 7 => 471481069649705378135408640/(totientUnit:ℚ)
  | 2, 10 => 241785163922925834941235200/(totientUnit:ℚ)
  | 2, 14 => 253874422119072126688296960/(totientUnit:ℚ)
  | 2, 15 => 314320713099803585423605760/(totientUnit:ℚ)
  | 2, 21 => 326409971295949877170667520/(totientUnit:ℚ)
  | 2, 30 => 169249614746048084458864640/(totientUnit:ℚ)
  | 2, 35 => 435213295061266502894223360/(totientUnit:ℚ)
  | 2, 42 => 181338872942194376205926400/(totientUnit:ℚ)
  | 2, 70 => 217606647530633251447111680/(totientUnit:ℚ)
  | 2, 105 => 290142196707511001929482240/(totientUnit:ℚ)
  | 2, 210 => 145071098353755500964741120/(totientUnit:ℚ)
  | 3, 1 => 600836132348470699828969472/(totientUnit:ℚ)
  | 3, 2 => 322783193837105989646548992/(totientUnit:ℚ)
  | 3, 3 => 437631146700495761243635712/(totientUnit:ℚ)
  | 3, 5 => 510166695877373511726006272/(totientUnit:ℚ)
  | 3, 6 => 232113757366008801543585792/(totientUnit:ℚ)
  | 3, 7 => 552479099563885532840722432/(totientUnit:ℚ)
  | 3, 10 => 268381531954447676784771072/(totientUnit:ℚ)
  | 3, 14 => 298604677444813406152425472/(totientUnit:ℚ)
  | 3, 15 => 365095597523618010761265152/(totientUnit:ℚ)
  | 3, 21 => 389274113915910594255388672/(totientUnit:ℚ)
  | 3, 30 => 195845982777569926302400512/(totientUnit:ℚ)
  | 3, 35 => 461809663092788344737759232/(totientUnit:ℚ)
  | 3, 42 => 207935240973716218049462272/(totientUnit:ℚ)
  | 3, 70 => 244203015562155093290647552/(totientUnit:ℚ)
  | 3, 105 => 316738564739032843773018112/(totientUnit:ℚ)
  | 3, 210 => 171667466385277342808276992/(totientUnit:ℚ)
  | 4, 1 => 691393049749776915952468679/(totientUnit:ℚ)
  | 4, 2 => 368609855912670926305919687/(totientUnit:ℚ)
  | 4, 3 => 497964918611436247999480519/(totientUnit:ℚ)
  | 4, 5 => 582589725984460290228912839/(totientUnit:ℚ)
  | 4, 6 => 265851161245427446455894727/(totientUnit:ℚ)
  | 4, 7 => 630946758769045457217159879/(totientUnit:ℚ)
  | 4, 10 => 314208194030012613444141767/(totientUnit:ℚ)
  | 4, 14 => 332342081324232051064734407/(totientUnit:ℚ)
  | 4, 15 => 425429369434558497517109959/(totientUnit:ℚ)
  | 4, 21 => 449607885826851081011233479/(totientUnit:ℚ)
  | 4, 30 => 229583386656988571214709447/(totientUnit:ℚ)
  | 4, 35 => 522143435003728831493604039/(totientUnit:ℚ)
  | 4, 42 => 241672644853134862961771207/(totientUnit:ℚ)
  | 4, 70 => 277940419441573738202956487/(totientUnit:ℚ)
  | 4, 105 => 377072336649973330528862919/(totientUnit:ℚ)
  | 4, 210 => 205404870264695987720585927/(totientUnit:ℚ)
  | 5, 1 => 790725756731683057148600852/(totientUnit:ℚ)
  | 5, 2 => 422115900819012130842681165/(totientUnit:ℚ)
  | 5, 3 => 563346958825831553205947582/(totientUnit:ℚ)
  | 5, 5 => 672251026409449398027395604/(totientUnit:ℚ)
  | 5, 6 => 297495797580404106750052855/(totientUnit:ℚ)
  | 5, 7 => 712145578456732160792699412/(totientUnit:ℚ)
  | 5, 10 => 358042832379436784583253837/(totientUnit:ℚ)
  | 5, 14 => 379803497132500109727965005/(totientUnit:ℚ)
  | 5, 15 => 481140003092036769325927614/(totientUnit:ℚ)
  | 5, 21 => 508945296943173240344169662/(totientUnit:ℚ)
  | 5, 30 => 251556616435048198111218167/(totientUnit:ℚ)
  | 5, 35 => 599715477232571647545025044/(totientUnit:ℚ)
  | 5, 42 => 267272652090038377382398455/(totientUnit:ℚ)
  | 5, 70 => 321775057790997909342068557/(totientUnit:ℚ)
  | 5, 105 => 432782970307451602337680574/(totientUnit:ℚ)
  | 5, 210 => 227378100042755614617094647/(totientUnit:ℚ)
  | 6, 1 => 895389770069357546337896733/(totientUnit:ℚ)
  | 6, 2 => 473273869250345415495215568/(totientUnit:ℚ)
  | 6, 3 => 630993506563552900360652728/(totientUnit:ℚ)
  | 6, 5 => 755268856605766492865039613/(totientUnit:ℚ)
  | 6, 6 => 333497708983148793610599873/(totientUnit:ℚ)
  | 6, 7 => 801798762867525004396060274/(totientUnit:ℚ)
  | 6, 10 => 397226024226329708281785776/(totientUnit:ℚ)
  | 6, 14 => 421995265735024894668095269/(totientUnit:ℚ)
  | 6, 15 => 530162682237437295065746328/(totientUnit:ℚ)
  | 6, 21 => 564603330303049514849705229/(totientUnit:ℚ)
  | 6, 30 => 278606065802389096954528161/(totientUnit:ℚ)
  | 6, 35 => 676789422149116815607030354/(totientUnit:ℚ)
  | 6, 42 => 297330678213011137467306774/(totientUnit:ℚ)
  | 6, 70 => 355014364358118906264961797/(totientUnit:ℚ)
  | 6, 105 => 475861764173080201301860589/(totientUnit:ℚ)
  | 6, 210 => 248483664130324586684765942/(totientUnit:ℚ)
  | 7, 1 => 997899352200015433210543126/(totientUnit:ℚ)
  | 7, 2 => 524625482949670017715327558/(totientUnit:ℚ)
  | 7, 3 => 700564635499931943646580573/(totientUnit:ℚ)
  | 7, 5 => 835275463836005219859395192/(totientUnit:ℚ)
  | 7, 6 => 367066926516783150035980700/(totientUnit:ℚ)
  | 7, 7 => 890021475977708274697927582/(totientUnit:ℚ)
  | 7, 10 => 438049439609675511577609416/(totientUnit:ℚ)
  | 7, 14 => 468026210242683380029832313/(totientUnit:ℚ)
  | 7, 15 => 584711064782262696491877823/(totientUnit:ℚ)
  | 7, 21 => 624118830587605143676325605/(totientUnit:ℚ)
  | 7, 30 => 306104998979873599537349662/(totientUnit:ℚ)
  | 7, 35 => 745531474907917498967372288/(totientUnit:ℚ)
  | 7, 42 => 326788152374594006209018831/(totientUnit:ℚ)
  | 7, 70 => 390517110549798592702410491/(totientUnit:ℚ)
  | 7, 105 => 520354518066082188268684615/(totientUnit:ℚ)
  | 7, 210 => 271870853935757601583918673/(totientUnit:ℚ)
  | 8, 1 => 1099299472494906569636336706/(totientUnit:ℚ)
  | 8, 2 => 574673989545236551921009148/(totientUnit:ℚ)
  | 8, 3 => 767974066114478078463162660/(totientUnit:ℚ)
  | 8, 5 => 916396965549726129362668090/(totientUnit:ℚ)
  | 8, 6 => 400907139597694928427181960/(totientUnit:ℚ)
  | 8, 7 => 977298824842646223643164872/(totientUnit:ℚ)
  | 8, 10 => 478347525940050617785058674/(totientUnit:ℚ)
  | 8, 14 => 509272614599962843613332559/(totientUnit:ℚ)
  | 8, 15 => 639383598304506165230419831/(totientUnit:ℚ)
  | 8, 21 => 681598569603613982859469921/(totientUnit:ℚ)
  | 8, 30 => 333278599324632565693070169/(totientUnit:ℚ)
  | 8, 35 => 813638387192998631066902891/(totientUnit:ℚ)
  | 8, 42 => 354810417229019976650451090/(totientUnit:ℚ)
  | 8, 70 => 423121276643200038364492400/(totientUnit:ℚ)
  | 8, 105 => 566205541991101771450602847/(totientUnit:ℚ)
  | 8, 210 => 294334688055344169866684174/(totientUnit:ℚ)
  | 9, 1 => 1199135594167813737952875775/(totientUnit:ℚ)
  | 9, 2 => 624461604622577186031866627/(totientUnit:ℚ)
  | 9, 3 => 834885025620902366701464718/(totientUnit:ℚ)
  | 9, 5 => 996748694868340743768667514/(totientUnit:ℚ)
  | 9, 6 => 433977886023207438274282758/(totientUnit:ℚ)
  | 9, 7 => 1061894679807551154825626727/(totientUnit:ℚ)
  | 9, 10 => 518401168928290125983608840/(totientUnit:ℚ)
  | 9, 14 => 552622065207588311212294168/(totientUnit:ℚ)
  | 9, 15 => 692915382576028202586339728/(totientUnit:ℚ)
  | 9, 21 => 738276844532553914583626885/(totientUnit:ℚ)
  | 9, 30 => 359636783251395636893269559/(totientUnit:ℚ)
  | 9, 35 => 881062269329964423757867607/(totientUnit:ℚ)
  | 9, 42 => 383466427303533937933175795/(totientUnit:ℚ)
  | 9, 70 => 457940992686764385393375207/(totientUnit:ℚ)
  | 9, 105 => 611817061211492867711420156/(totientUnit:ℚ)
  | 9, 210 => 317482373156148697844735982/(totientUnit:ℚ)
  | 10, 1 => 1299230079765628184416928382/(totientUnit:ℚ)
  | 10, 2 => 674768475143050998385061755/(totientUnit:ℚ)
  | 10, 3 => 901617315998701563284596340/(totientUnit:ℚ)
  | 10, 5 => 1076960118873012293502456251/(totientUnit:ℚ)
  | 10, 6 => 467639429975494125010313582/(totientUnit:ℚ)
  | 10, 7 => 1148212520305650172199374072/(totientUnit:ℚ)
  | 10, 10 => 558558949944722167518847411/(totientUnit:ℚ)
  | 10, 14 => 595590455098061860987079904/(totientUnit:ℚ)
  | 10, 15 => 746199844058419698224612253/(totientUnit:ℚ)
  | 10, 21 => 795898727616146160502833135/(totientUnit:ℚ)
  | 10, 30 => 386563060807024061331342694/(totientUnit:ℚ)
  | 10, 35 => 950524255099750882652609535/(totientUnit:ℚ)
  | 10, 42 => 412432300312612222569657340/(totientUnit:ℚ)
  | 10, 70 => 492583262412986497259234328/(totientUnit:ℚ)
  | 10, 105 => 658107430240700894926917288/(totientUnit:ℚ)
  | 10, 210 => 340625057084552197082181306/(totientUnit:ℚ)
  | 11, 1 => 1399965005299143752129641298/(totientUnit:ℚ)
  | 11, 2 => 725196530156092753744579543/(totientUnit:ℚ)
  | 11, 3 => 968727320195425133115248798/(totientUnit:ℚ)
  | 11, 5 => 1157285562485887688493241819/(totientUnit:ℚ)
  | 11, 6 => 501087890219931008104935216/(totientUnit:ℚ)
  | 11, 7 => 1234499426588101211998149479/(totientUnit:ℚ)
  | 11, 10 => 598726612541165520974394408/(totientUnit:ℚ)
  | 11, 14 => 638908971490039351011069575/(totientUnit:ℚ)
  | 11, 15 => 799802986578050710519196100/(totientUnit:ℚ)
  | 11, 21 => 853467801146384745446072349/(totientUnit:ℚ)
  | 11, 30 => 413239925771026649187853406/(totientUnit:ℚ)
  | 11, 35 => 1019691050359150884605410109/(totientUnit:ℚ)
  | 11, 42 => 441035500833772522876415009/(totientUnit:ℚ)
  | 11, 70 => 527107787946164387346175781/(totientUnit:ℚ)
  | 11, 105 => 704118106228040447821050152/(totientUnit:ℚ)
  | 11, 210 => 363493049143488250738868846/(totientUnit:ℚ)
  | _, _ => 0
theorem rankCoprimeCap_sound (j : ℕ) (small : j<12) (s : ℕ)
    (member : s ∈ (210:ℕ).divisors) : coprimePrefix (2^(j+1)) s ≤ rankCoprimeCap j s := by
  have support := (by decide +kernel : ∀ a ∈ (210:ℕ).divisors, a=1 ∨ a=2 ∨ a=3 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=10 ∨ a=14 ∨ a=15 ∨ a=21 ∨ a=30 ∨ a=35 ∨ a=42 ∨ a=70 ∨ a=105 ∨ a=210) s member
  rcases support with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · interval_cases j
    · exact coprimeCap1Bin0
    · exact coprimeCap1Bin1
    · exact coprimeCap1Bin2
    · exact coprimeCap1Bin3
    · exact coprimeCap1Bin4
    · exact coprimeCap1Bin5
    · exact coprimeCap1Bin6
    · exact coprimeCap1Bin7
    · exact coprimeCap1Bin8
    · exact coprimeCap1Bin9
    · exact coprimeCap1Bin10
    · exact coprimeCap1Bin11
  · interval_cases j
    · exact coprimeCap2Bin0
    · exact coprimeCap2Bin1
    · exact coprimeCap2Bin2
    · exact coprimeCap2Bin3
    · exact coprimeCap2Bin4
    · exact coprimeCap2Bin5
    · exact coprimeCap2Bin6
    · exact coprimeCap2Bin7
    · exact coprimeCap2Bin8
    · exact coprimeCap2Bin9
    · exact coprimeCap2Bin10
    · exact coprimeCap2Bin11
  · interval_cases j
    · exact coprimeCap3Bin0
    · exact coprimeCap3Bin1
    · exact coprimeCap3Bin2
    · exact coprimeCap3Bin3
    · exact coprimeCap3Bin4
    · exact coprimeCap3Bin5
    · exact coprimeCap3Bin6
    · exact coprimeCap3Bin7
    · exact coprimeCap3Bin8
    · exact coprimeCap3Bin9
    · exact coprimeCap3Bin10
    · exact coprimeCap3Bin11
  · interval_cases j
    · exact coprimeCap5Bin0
    · exact coprimeCap5Bin1
    · exact coprimeCap5Bin2
    · exact coprimeCap5Bin3
    · exact coprimeCap5Bin4
    · exact coprimeCap5Bin5
    · exact coprimeCap5Bin6
    · exact coprimeCap5Bin7
    · exact coprimeCap5Bin8
    · exact coprimeCap5Bin9
    · exact coprimeCap5Bin10
    · exact coprimeCap5Bin11
  · interval_cases j
    · exact coprimeCap6Bin0
    · exact coprimeCap6Bin1
    · exact coprimeCap6Bin2
    · exact coprimeCap6Bin3
    · exact coprimeCap6Bin4
    · exact coprimeCap6Bin5
    · exact coprimeCap6Bin6
    · exact coprimeCap6Bin7
    · exact coprimeCap6Bin8
    · exact coprimeCap6Bin9
    · exact coprimeCap6Bin10
    · exact coprimeCap6Bin11
  · interval_cases j
    · exact coprimeCap7Bin0
    · exact coprimeCap7Bin1
    · exact coprimeCap7Bin2
    · exact coprimeCap7Bin3
    · exact coprimeCap7Bin4
    · exact coprimeCap7Bin5
    · exact coprimeCap7Bin6
    · exact coprimeCap7Bin7
    · exact coprimeCap7Bin8
    · exact coprimeCap7Bin9
    · exact coprimeCap7Bin10
    · exact coprimeCap7Bin11
  · interval_cases j
    · exact coprimeCap10Bin0
    · exact coprimeCap10Bin1
    · exact coprimeCap10Bin2
    · exact coprimeCap10Bin3
    · exact coprimeCap10Bin4
    · exact coprimeCap10Bin5
    · exact coprimeCap10Bin6
    · exact coprimeCap10Bin7
    · exact coprimeCap10Bin8
    · exact coprimeCap10Bin9
    · exact coprimeCap10Bin10
    · exact coprimeCap10Bin11
  · interval_cases j
    · exact coprimeCap14Bin0
    · exact coprimeCap14Bin1
    · exact coprimeCap14Bin2
    · exact coprimeCap14Bin3
    · exact coprimeCap14Bin4
    · exact coprimeCap14Bin5
    · exact coprimeCap14Bin6
    · exact coprimeCap14Bin7
    · exact coprimeCap14Bin8
    · exact coprimeCap14Bin9
    · exact coprimeCap14Bin10
    · exact coprimeCap14Bin11
  · interval_cases j
    · exact coprimeCap15Bin0
    · exact coprimeCap15Bin1
    · exact coprimeCap15Bin2
    · exact coprimeCap15Bin3
    · exact coprimeCap15Bin4
    · exact coprimeCap15Bin5
    · exact coprimeCap15Bin6
    · exact coprimeCap15Bin7
    · exact coprimeCap15Bin8
    · exact coprimeCap15Bin9
    · exact coprimeCap15Bin10
    · exact coprimeCap15Bin11
  · interval_cases j
    · exact coprimeCap21Bin0
    · exact coprimeCap21Bin1
    · exact coprimeCap21Bin2
    · exact coprimeCap21Bin3
    · exact coprimeCap21Bin4
    · exact coprimeCap21Bin5
    · exact coprimeCap21Bin6
    · exact coprimeCap21Bin7
    · exact coprimeCap21Bin8
    · exact coprimeCap21Bin9
    · exact coprimeCap21Bin10
    · exact coprimeCap21Bin11
  · interval_cases j
    · exact coprimeCap30Bin0
    · exact coprimeCap30Bin1
    · exact coprimeCap30Bin2
    · exact coprimeCap30Bin3
    · exact coprimeCap30Bin4
    · exact coprimeCap30Bin5
    · exact coprimeCap30Bin6
    · exact coprimeCap30Bin7
    · exact coprimeCap30Bin8
    · exact coprimeCap30Bin9
    · exact coprimeCap30Bin10
    · exact coprimeCap30Bin11
  · interval_cases j
    · exact coprimeCap35Bin0
    · exact coprimeCap35Bin1
    · exact coprimeCap35Bin2
    · exact coprimeCap35Bin3
    · exact coprimeCap35Bin4
    · exact coprimeCap35Bin5
    · exact coprimeCap35Bin6
    · exact coprimeCap35Bin7
    · exact coprimeCap35Bin8
    · exact coprimeCap35Bin9
    · exact coprimeCap35Bin10
    · exact coprimeCap35Bin11
  · interval_cases j
    · exact coprimeCap42Bin0
    · exact coprimeCap42Bin1
    · exact coprimeCap42Bin2
    · exact coprimeCap42Bin3
    · exact coprimeCap42Bin4
    · exact coprimeCap42Bin5
    · exact coprimeCap42Bin6
    · exact coprimeCap42Bin7
    · exact coprimeCap42Bin8
    · exact coprimeCap42Bin9
    · exact coprimeCap42Bin10
    · exact coprimeCap42Bin11
  · interval_cases j
    · exact coprimeCap70Bin0
    · exact coprimeCap70Bin1
    · exact coprimeCap70Bin2
    · exact coprimeCap70Bin3
    · exact coprimeCap70Bin4
    · exact coprimeCap70Bin5
    · exact coprimeCap70Bin6
    · exact coprimeCap70Bin7
    · exact coprimeCap70Bin8
    · exact coprimeCap70Bin9
    · exact coprimeCap70Bin10
    · exact coprimeCap70Bin11
  · interval_cases j
    · exact coprimeCap105Bin0
    · exact coprimeCap105Bin1
    · exact coprimeCap105Bin2
    · exact coprimeCap105Bin3
    · exact coprimeCap105Bin4
    · exact coprimeCap105Bin5
    · exact coprimeCap105Bin6
    · exact coprimeCap105Bin7
    · exact coprimeCap105Bin8
    · exact coprimeCap105Bin9
    · exact coprimeCap105Bin10
    · exact coprimeCap105Bin11
  · interval_cases j
    · exact coprimeCap210Bin0
    · exact coprimeCap210Bin1
    · exact coprimeCap210Bin2
    · exact coprimeCap210Bin3
    · exact coprimeCap210Bin4
    · exact coprimeCap210Bin5
    · exact coprimeCap210Bin6
    · exact coprimeCap210Bin7
    · exact coprimeCap210Bin8
    · exact coprimeCap210Bin9
    · exact coprimeCap210Bin10
    · exact coprimeCap210Bin11
#print axioms rankCoprimeCap_sound
end LegendreP2.Proofs.H28
