import SmoothPrices.Envelope
namespace K1Next.SmoothPrices.PairBank
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.Q7 LegendreP2.Proofs.G28
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false

def p000 : PairBlock :=
  ⟨.odd,
   ⟨(19/100), (190745623827/1000000000000), (200000000000002269/200000000000000000), (21/50), (72599/250000), (41624970527373501/31250000000000000), (9824208833/125000000000000000), 11, 2059857997400793135516, (163585964399719897/1000000000000000000), 20, [((300813/1000000), (91892947413286297/200000000000000000)), ((160823/500000), (263213744870845701/500000000000000000)), ((4281/12500), (117837837935241119/200000000000000000))]⟩,
   (19/100), 700, (302467748194389057/1000000000000000000)⟩

theorem p000_check : p000.check envelope 565 = true := by decide +kernel

theorem p000_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p000.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p000.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p000.cut)) ≤
        envelope.unitMass n * p000.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p000_check rfl hn hc q hq hqt hqt1

#print axioms p000_pairs

def p001 : PairBlock :=
  ⟨.odd,
   ⟨(95372811913/500000000000), (96058127931/500000000000), (500000000000005001/500000000000000000), (21/50), (144669/500000), (166499874869530989/125000000000000000), (41710156337/500000000000000000), 11, 1722600464674773395863, (163585964399719897/1000000000000000000), 20, [((299817/1000000), (9044631211271601/20000000000000000)), ((12831/40000), (259899607407078071/500000000000000000)), ((85433/250000), (583086076169547331/1000000000000000000))]⟩,
   (91795461666666666666666825353/481245440000000000000000832000), 700, (38084934650992717/125000000000000000)⟩

theorem p001_check : p001.check envelope 565 = true := by decide +kernel

theorem p001_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p001.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p001.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p001.cut)) ≤
        envelope.unitMass n * p001.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p001_check rfl hn hc q hq hqt hqt1

#print axioms p001_pairs

def p002 : PairBlock :=
  ⟨.odd,
   ⟨(192116255861/1000000000000), (193486887897/1000000000000), (500000000000003967/500000000000000000), (21/50), (287967/1000000), (66599945928934281/50000000000000000), (18023688573/200000000000000000), 11, 1366340567091151363886, (163585964399719897/1000000000000000000), 20, [((298561/1000000), (22043678950038681/50000000000000000)), ((319747/1000000), (509429370021892593/1000000000000000000)), ((340933/1000000), (573585288977092157/1000000000000000000))]⟩,
   (369820288333333333333333972537/1924981760000000000000003328000), 700, (154243903359687153/500000000000000000)⟩

theorem p002_check : p002.check envelope 565 = true := by decide +kernel

theorem p002_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p002.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p002.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p002.cut)) ≤
        envelope.unitMass n * p002.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p002_check rfl hn hc q hq hqt hqt1

#print axioms p002_pairs

def p003 : PairBlock :=
  ⟨.odd,
   ⟨(24185860987/125000000000), (48714379983/250000000000), (500000000000003147/500000000000000000), (21/50), (286597/1000000), (332999707953279177/250000000000000000), (97348906941/1000000000000000000), 11, 1083943789669895003858, (163585964399719897/1000000000000000000), 20, [((37163/125000), (107386359243555191/250000000000000000)), ((318719/1000000), (31193755592415471/62500000000000000)), ((340133/1000000), (141031742557190837/250000000000000000))]⟩,
   (62076455000000000000000107277/320830293333333333333333888000), 700, (78079973654224191/250000000000000000)⟩

theorem p003_check : p003.check envelope 565 = true := by decide +kernel

theorem p003_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p003.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p003.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p003.cut)) ≤
        envelope.unitMass n * p003.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p003_check rfl hn hc q hq hqt hqt1

#print axioms p003_pairs

def p004 : PairBlock :=
  ⟨.odd,
   ⟨(194857519931/1000000000000), (196228151967/1000000000000), (1000000000000004993/1000000000000000000), (21/50), (142613/500000), (166499842251875589/125000000000000000), (52582708137/500000000000000000), 11, 859767777057992743420, (163585964399719897/1000000000000000000), 20, [((18503/62500), (20912648943168713/50000000000000000)), ((317691/1000000), (488810587786323637/1000000000000000000)), ((169667/500000), (138679062150246141/250000000000000000))]⟩,
   (375097171666666666666667314787/1924981760000000000000003328000), 700, (63239337946288339/200000000000000000)⟩

theorem p004_check : p004.check envelope 565 = true := by decide +kernel

theorem p004_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p004.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p004.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p004.cut)) ≤
        envelope.unitMass n * p004.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p004_check rfl hn hc q hq hqt hqt1

#print axioms p004_pairs

def p005 : PairBlock :=
  ⟨.odd,
   ⟨(98114075983/500000000000), (49742354009/250000000000), (25000000000000099/25000000000000000), (21/50), (28317/100000), (16649982288115551/12500000000000000), (5903961483/50000000000000000), 11, 607406543856343626705, (163585964399719897/1000000000000000000), 20, [((147053/500000), (404662223672560219/1000000000000000000)), ((315977/1000000), (238195701612241157/500000000000000000)), ((337849/1000000), (54332102719699893/100000000000000000))]⟩,
   (47216951666666666666666748239/240622720000000000000000416000), 700, (320506645791661519/1000000000000000000)⟩

theorem p005_check : p005.check envelope 565 = true := by decide +kernel

theorem p005_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p005.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p005.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p005.cut)) ≤
        envelope.unitMass n * p005.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p005_check rfl hn hc q hq hqt hqt1

#print axioms p005_pairs

def p006 : PairBlock :=
  ⟨.odd,
   ⟨(39793883207/200000000000), (200340048071/1000000000000), (250000000000000623/250000000000000000), (21/50), (140557/500000), (66599920452721221/50000000000000000), (26515759593/200000000000000000), 11, 429119024188116644025, (163585964399719897/1000000000000000000), 20, [((292279/1000000), (96139425223373529/250000000000000000)), ((314607/1000000), (1789738735181747/3906250000000000)), ((67387/200000), (263369454381877977/500000000000000000))]⟩,
   (191506248333333333333333664081/962490880000000000000001664000), 700, (41001948323608097/125000000000000000)⟩

theorem p006_check : p006.check envelope 565 = true := by decide +kernel

theorem p006_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p006.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p006.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p006.cut)) ≤
        envelope.unitMass n * p006.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p006_check rfl hn hc q hq hqt hqt1

#print axioms p006_pairs

def p007 : PairBlock :=
  ⟨.odd,
   ⟨(20034004807/100000000000), (100855340053/500000000000), (1000000000000001977/1000000000000000000), (21/50), (279743/1000000), (66599914065571467/50000000000000000), (28644809511/200000000000000000), 11, 340370702831251202874, (163585964399719897/1000000000000000000), 20, [((145511/500000), (186691351281368157/500000000000000000)), ((313579/1000000), (56004394852830479/125000000000000000)), ((42017/125000), (517499676848277247/1000000000000000000))]⟩,
   (385650938333333333333333999287/1924981760000000000000003328000), 700, (41504968603415723/125000000000000000)⟩

theorem p007_check : p007.check envelope 565 = true := by decide +kernel

theorem p007_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p007.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p007.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p007.cut)) ≤
        envelope.unitMass n * p007.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p007_check rfl hn hc q hq hqt hqt1

#print axioms p007_pairs

def p008 : PairBlock :=
  ⟨.odd,
   ⟨(40342136021/200000000000), (8178077767/40000000000), (31250000000000049/31250000000000000), (21/50), (277687/1000000), (332999517566159961/250000000000000000), (160811280013/1000000000000000000), 11, 240464225054039988033, (163585964399719897/1000000000000000000), 20, [((7227/25000), (71973814482046661/200000000000000000)), ((155933/500000), (1702106306130521/3906250000000000)), ((334651/1000000), (506253803734262987/1000000000000000000))]⟩,
   (32357448333333333333333389201/160415146666666666666666944000), 700, (336552902443443907/1000000000000000000)⟩

theorem p008_check : p008.check envelope 565 = true := by decide +kernel

theorem p008_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p008.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p008.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p008.cut)) ≤
        envelope.unitMass n * p008.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p008_check rfl hn hc q hq hqt hqt1

#print axioms p008_pairs

def p009 : PairBlock :=
  ⟨.odd,
   ⟨(102225972087/500000000000), (41438641649/200000000000), (1000000000000000987/1000000000000000000), (21/50), (137473/500000), (166499718507366531/125000000000000000), (93830877823/500000000000000000), 11, 151311757270610766553, (163585964399719897/1000000000000000000), 20, [((35821/125000), (168821449616774117/500000000000000000)), ((30981/100000), (103906562574412609/250000000000000000)), ((83263/250000), (243982838945862341/500000000000000000))]⟩,
   (196783131666666666666667006331/962490880000000000000001664000), 700, (344816865722304259/1000000000000000000)⟩

theorem p009_check : p009.check envelope 565 = true := by decide +kernel

theorem p009_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p009.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p009.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p009.cut)) ≤
        envelope.unitMass n * p009.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p009_check rfl hn hc q hq hqt hqt1

#print axioms p009_pairs

def p010 : PairBlock :=
  ⟨.odd,
   ⟨(51798302061/250000000000), (41986894463/200000000000), (1000000000000000621/1000000000000000000), (21/50), (54441/200000), (33299934301372647/25000000000000000), (21899542451/100000000000000000), 11, 95212699033192622709, (81792982199859949/500000000000000000), 20, [((56811/200000), (1262064601120239/4000000000000000)), ((153877/500000), (98912257860033437/250000000000000000)), ((331453/1000000), (117458572170613951/250000000000000000))]⟩,
   (12463848333333333333333354841/60155680000000000000000104000), 700, (353242381666951991/1000000000000000000)⟩

theorem p010_check : p010.check envelope 565 = true := by decide +kernel

theorem p010_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p010.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p010.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p010.cut)) ≤
        envelope.unitMass n * p010.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p010_check rfl hn hc q hq hqt hqt1

#print axioms p010_pairs

def p011 : PairBlock :=
  ⟨.odd,
   ⟨(104967236157/500000000000), (3323058381/15625000000), (1000000000000000391/1000000000000000000), (21/50), (33683/125000), (83249808329369811/62500000000000000), (63890210063/250000000000000000), 11, 59912449770656536319, (81792982199859949/500000000000000000), 20, [((140771/500000), (7337154793424687/25000000000000000)), ((152849/500000), (375802241089676749/1000000000000000000)), ((329853/1000000), (225925827623401799/500000000000000000))]⟩,
   (22451112777777777777777816509/106943431111111111111111296000), 700, (361849880126830991/1000000000000000000)⟩

theorem p011_check : p011.check envelope 565 = true := by decide +kernel

theorem p011_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p011.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p011.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p011.cut)) ≤
        envelope.unitMass n * p011.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p011_check rfl hn hc q hq hqt hqt1

#print axioms p011_pairs
end
end K1Next.SmoothPrices.PairBank
