import SmoothPrices.Envelope
namespace K1Next.SmoothPrices.PairBank
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.Q7 LegendreP2.Proofs.G28
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false

def p108 : PairBlock :=
  ⟨.square (124030816333333333333333558297/962490880000000000000001664000) (32201256455858991/250000000000000000) (1282440690807947089/1000000000000000000) (25000423860053009/25000000000000000),
   ⟨(738998437747/1000000000000), (749963494027/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (21639/500000), (35496192575192331/125000000000000000), (43667935808269223/500000000000000000), 2, 1501, (9305341993565587/40000000000000000), 20, [((738998437747/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (120328928333333333333333551897/962490880000000000000001664000), 60, (0)⟩

theorem p108_check : p108.check envelope 565 = true := by decide +kernel

def p108_w : Q5.RestrictedCheck.SlabWit := ⟨26, (30300991200023182441/1000000000000000000000), (2), (200000000133419519970387414151/200000000000000000000000000000), (3319/2500), (140711410738320946485795217/200000000000000000000000000000)⟩
theorem p108_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo envelope : ℚ) : ℝ) ≤ ℓ →
    (((32201256455858991/250000000000000000):ℚ):ℝ)*ℓ + (((1282440690807947089/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((124030816333333333333333558297/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((120328928333333333333333551897/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo envelope = (169) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (124030816333333333333333558297/962490880000000000000001664000) (120328928333333333333333551897/962490880000000000000001664000) (169) p108_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (124030816333333333333333558297/962490880000000000000001664000) (120328928333333333333333551897/962490880000000000000001664000) (169) p108_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((32201256455858991/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (124030816333333333333333558297/962490880000000000000001664000) (120328928333333333333333551897/962490880000000000000001664000) (169) p108_w := by decide +kernel
  have ed : ((1282440690807947089/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (124030816333333333333333558297/962490880000000000000001664000) (120328928333333333333333551897/962490880000000000000001664000) (169) p108_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem p108_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => (envelope.kernel n).Valid → ∀ q : ℕ, q.Prime →
      envelope.cut n p108.pq.t ≤ q → (q:ℝ) < envelope.cut n p108.pq.t1 →
      quotientTotal envelope n q (remainingMarks (envelope.kernel n) q
        (gramSupport (envelope.cut n (124030816333333333333333558297/962490880000000000000001664000)) (envelope.cut n p108.cut))) ≤
        envelope.unitMass n * p108.claim / q :=
  fun _ hn hc hk q hq hqt hqt1 => squarePairs_le pe p108_check (124030816333333333333333558297/962490880000000000000001664000) (32201256455858991/250000000000000000) (1282440690807947089/1000000000000000000) (25000423860053009/25000000000000000) rfl (p108_gram pe) hn hc hk q hq hqt hqt1

#print axioms p108_pairs

def p109 : PairBlock :=
  ⟨.odd,
   ⟨(374981747013/500000000000), (152185710061/200000000000), (1000000000000000001/1000000000000000000), (21/50), (3919/62500), (6132236149771851/6250000000000000), (730921283409383/25000000000000000), 2, 40013, (40463803413421/244140625000000), 20, [((374981747013/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1742), 700, (60512051915314713/1000000000000000000)⟩

theorem p109_check : p109.check envelope 565 = true := by decide +kernel

theorem p109_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p109.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p109.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p109.cut)) ≤
        envelope.unitMass n * p109.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p109_check rfl hn hc q hq hqt hqt1

#print axioms p109_pairs

def p110 : PairBlock :=
  ⟨.odd,
   ⟨(23779017197/31250000000), (153282215689/200000000000), (1000000000000000001/1000000000000000000), (21/50), (59963/1000000), (7207641094735851/7812500000000000), (1066202968421383/31250000000000000), 2, 25178, (167187694503934757/1000000000000000000), 20, [((23779017197/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1742), 700, (15815336526538291/250000000000000000)⟩

theorem p110_check : p110.check envelope 565 = true := by decide +kernel

theorem p110_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p110.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p110.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p110.cut)) ≤
        envelope.unitMass n * p110.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p110_check rfl hn hc q hq hqt hqt1

#print axioms p110_pairs

def p111 : PairBlock :=
  ⟨.odd,
   ⟨(191602769611/250000000000), (777376134723/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (681/12500), (38720555661714429/50000000000000000), (9293148112761857/200000000000000000), 1, 9967, (173156838107088063/1000000000000000000), 20, [((191602769611/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1742), 700, (69718304594682621/1000000000000000000)⟩

theorem p111_check : p111.check envelope 565 = true := by decide +kernel

theorem p111_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p111.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p111.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p111.cut)) ≤
        envelope.unitMass n * p111.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p111_check rfl hn hc q hq hqt hqt1

#print axioms p111_pairs

def p112 : PairBlock :=
  ⟨.odd,
   ⟨(388688067361/500000000000), (788341191001/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (49441/1000000), (73922692358167581/125000000000000000), (30859102547277473/500000000000000000), 1, 4253, (186757216416766209/1000000000000000000), 20, [((388688067361/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (655/8814), 700, (35238604857762257/500000000000000000)⟩

theorem p112_check : p112.check envelope 565 = true := by decide +kernel

theorem p112_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p112.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p112.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p112.cut)) ≤
        envelope.unitMass n * p112.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p112_check rfl hn hc q hq hqt hqt1

#print axioms p112_pairs

def p113 : PairBlock :=
  ⟨.odd,
   ⟨(788341191/1000000000), (9991328091/12500000000), (1000000000000000001/1000000000000000000), (21/50), (43959/1000000), (8085342439374453/25000000000000000), (8404885853541849/100000000000000000), 1, 1684, (56160337641454923/250000000000000000), 20, [((788341191/2000000000), (-346573590279972143/500000000000000000))]⟩,
   (655/8814), 700, (40163712665365561/500000000000000000)⟩

theorem p113_check : p113.check envelope 565 = true := by decide +kernel

theorem p113_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p113.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p113.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p113.cut)) ≤
        envelope.unitMass n * p113.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p113_check rfl hn hc q hq hqt hqt1

#print axioms p113_pairs

def p114 : PairBlock :=
  ⟨.odd,
   ⟨(799306247279/1000000000000), (405135651779/500000000000), (1000000000000000001/1000000000000000000), (21/50), (40807/1000000), (3982576737093537/31250000000000000), (12547474420968821/125000000000000000), 1, 988, (271943485017444431/1000000000000000000), 20, [((799306247279/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (16760131666666666666666697587/240622720000000000000000416000), 700, (44192472031174731/1000000000000000000)⟩

theorem p114_check : p114.check envelope 565 = true := by decide +kernel

theorem p114_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p114.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p114.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p114.cut)) ≤
        envelope.unitMass n * p114.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p114_check rfl hn hc q hq hqt hqt1

#print axioms p114_pairs

def p115 : PairBlock :=
  ⟨.odd,
   ⟨(810271303557/1000000000000), (821236359837/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (1171/31250), (-3037846737878031/25000000000000000), (12112615579292677/100000000000000000), 1, 562, (183740833785904913/500000000000000000), 20, [((810271303557/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (11794804333333333333333355209/180467040000000000000000312000), 700, (5343813686735471/1000000000000000000)⟩

theorem p115_check : p115.check envelope 565 = true := by decide +kernel

theorem p115_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p115.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p115.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p115.cut)) ≤
        envelope.unitMass n * p115.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p115_check rfl hn hc q hq hqt hqt1

#print axioms p115_pairs

def p116 : PairBlock :=
  ⟨.odd,
   ⟨(388688067361/500000000000), (788341191001/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (24499/500000), (143166589449198951/250000000000000000), (63277803516933683/1000000000000000000), 1, 3946, (188629652321704317/1000000000000000000), 20, [((388688067361/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1742), 700, (38973319240305027/500000000000000000)⟩

theorem p116_check : p116.check envelope 565 = true := by decide +kernel

theorem p116_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p116.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p116.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p116.cut)) ≤
        envelope.unitMass n * p116.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p116_check rfl hn hc q hq hqt hqt1

#print axioms p116_pairs

def p117 : PairBlock :=
  ⟨.odd,
   ⟨(788341191/1000000000), (9991328091/12500000000), (1000000000000000001/1000000000000000000), (21/50), (9451/200000), (30895309096501713/62500000000000000), (17451563634499429/250000000000000000), 1, 2939, (49401183127655581/250000000000000000), 20, [((788341191/2000000000), (-346573590279972143/500000000000000000))]⟩,
   (655/9672), 700, (22082705703278381/1000000000000000000)⟩

theorem p117_check : p117.check envelope 565 = true := by decide +kernel

theorem p117_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p117.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p117.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p117.cut)) ≤
        envelope.unitMass n * p117.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p117_check rfl hn hc q hq hqt hqt1

#print axioms p117_pairs

def p118 : PairBlock :=
  ⟨.odd,
   ⟨(799306247279/1000000000000), (405135651779/500000000000), (1000000000000000001/1000000000000000000), (21/50), (10443/250000), (47794045215632691/250000000000000000), (95068651594789103/1000000000000000000), 1, 1163, (127166018412076467/500000000000000000), 20, [((799306247279/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (655/9672), 700, (3194810937173101/125000000000000000)⟩

theorem p118_check : p118.check envelope 565 = true := by decide +kernel

theorem p118_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p118.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p118.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p118.cut)) ≤
        envelope.unitMass n * p118.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p118_check rfl hn hc q hq hqt hqt1

#print axioms p118_pairs

def p119 : PairBlock :=
  ⟨.square (40101268333333333333333402909/120311360000000000000000208000) (164625192615275127/500000000000000000) (43790784231112349/40000000000000000) (25000423860053009/25000000000000000),
   ⟨(283948602193/1000000000000), (36864207309/125000000000), (1000000000000000001/1000000000000000000), (21/50), (95669/500000), (332937484438278189/250000000000000000), (20838520573937/1000000000000000000), 9, 110509433026657, (163520533288527567/1000000000000000000), 20, [((286759/1000000), (9848898152863713/1000000000000000000)), ((292381/1000000), (5852900539037557/200000000000000000)), ((149001/500000), (12076738575816343/250000000000000000))]⟩,
   (7591609444444444444444457471/26735857777777777777777824000), 700, (1838489426064877/100000000000000000)⟩

theorem p119_check : p119.check envelope 565 = true := by decide +kernel

def p119_w : Q5.RestrictedCheck.SlabWit := ⟨26, (80143474675653167029/500000000000000000000), (21/50), (1000000000000000000001443359211/1000000000000000000000000000000), (332999978984095548523295125959/250000000000000000000000000000), (7005301483825568291347/1000000000000000000000000000000)⟩
theorem p119_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo envelope : ℚ) : ℝ) ≤ ℓ →
    (((164625192615275127/500000000000000000):ℚ):ℝ)*ℓ + (((43790784231112349/40000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((40101268333333333333333402909/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((7591609444444444444444457471/26735857777777777777777824000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo envelope = (169) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (40101268333333333333333402909/120311360000000000000000208000) (7591609444444444444444457471/26735857777777777777777824000) (169) p119_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (40101268333333333333333402909/120311360000000000000000208000) (7591609444444444444444457471/26735857777777777777777824000) (169) p119_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164625192615275127/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (40101268333333333333333402909/120311360000000000000000208000) (7591609444444444444444457471/26735857777777777777777824000) (169) p119_w := by decide +kernel
  have ed : ((43790784231112349/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (40101268333333333333333402909/120311360000000000000000208000) (7591609444444444444444457471/26735857777777777777777824000) (169) p119_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem p119_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => (envelope.kernel n).Valid → ∀ q : ℕ, q.Prime →
      envelope.cut n p119.pq.t ≤ q → (q:ℝ) < envelope.cut n p119.pq.t1 →
      quotientTotal envelope n q (remainingMarks (envelope.kernel n) q
        (gramSupport (envelope.cut n (40101268333333333333333402909/120311360000000000000000208000)) (envelope.cut n p119.cut))) ≤
        envelope.unitMass n * p119.claim / q :=
  fun _ hn hc hk q hq hqt hqt1 => squarePairs_le pe p119_check (40101268333333333333333402909/120311360000000000000000208000) (164625192615275127/500000000000000000) (43790784231112349/40000000000000000) (25000423860053009/25000000000000000) rfl (p119_gram pe) hn hc hk q hq hqt hqt1

#print axioms p119_pairs
end
end K1Next.SmoothPrices.PairBank
