import SmoothPrices.Envelope
namespace K1Next.SmoothPrices.PairBank
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.Q7 LegendreP2.Proofs.G28
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false

def p120 : PairBlock :=
  ⟨.odd,
   ⟨(374981747013/500000000000), (152185710061/200000000000), (1000000000000000001/1000000000000000000), (21/50), (61547/1000000), (239382259480980519/250000000000000000), (31205913506339827/1000000000000000000), 2, 32907, (81186489384219/488281250000000), 20, [((374981747013/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1690), 700, (38017185207366401/500000000000000000)⟩

theorem p120_check : p120.check envelope 565 = true := by decide +kernel

theorem p120_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p120.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p120.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p120.cut)) ≤
        envelope.unitMass n * p120.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p120_check rfl hn hc q hq hqt hqt1

#print axioms p120_pairs

def p121 : PairBlock :=
  ⟨.odd,
   ⟨(23779017197/31250000000), (153282215689/200000000000), (1000000000000000001/1000000000000000000), (21/50), (29403/500000), (55937753085341337/62500000000000000), (9104082304886221/250000000000000000), 2, 20706, (42008270105864549/250000000000000000), 20, [((23779017197/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1690), 700, (15909165363123411/200000000000000000)⟩

theorem p121_check : p121.check envelope 565 = true := by decide +kernel

theorem p121_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p121.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p121.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p121.cut)) ≤
        envelope.unitMass n * p121.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p121_check rfl hn hc q hq hqt hqt1

#print axioms p121_pairs

def p122 : PairBlock :=
  ⟨.odd,
   ⟨(191602769611/250000000000), (777376134723/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (53323/1000000), (184214565033729957/250000000000000000), (49595144988756681/1000000000000000000), 1, 8197, (175319304372554133/1000000000000000000), 20, [((191602769611/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1690), 700, (21956343932129703/250000000000000000)⟩

theorem p122_check : p122.check envelope 565 = true := by decide +kernel

theorem p122_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p122.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p122.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p122.cut)) ≤
        envelope.unitMass n * p122.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p122_check rfl hn hc q hq hqt hqt1

#print axioms p122_pairs

def p123 : PairBlock :=
  ⟨.odd,
   ⟨(388688067361/500000000000), (788341191001/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (47841/1000000), (130381567457249223/250000000000000000), (67539477514250259/1000000000000000000), 1, 3245, (194271486427702791/1000000000000000000), 20, [((388688067361/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (131/1690), 700, (98451836650041489/1000000000000000000)⟩

theorem p123_check : p123.check envelope 565 = true := by decide +kernel

theorem p123_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p123.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p123.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p123.cut)) ≤
        envelope.unitMass n * p123.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p123_check rfl hn hc q hq hqt hqt1

#print axioms p123_pairs

def p124 : PairBlock :=
  ⟨.odd,
   ⟨(788341191/1000000000), (9991328091/12500000000), (1000000000000000001/1000000000000000000), (21/50), (43179/1000000), (34763543247494577/125000000000000000), (43912152250835141/500000000000000000), 1, 1476, (233834530536838647/1000000000000000000), 20, [((788341191/2000000000), (-346573590279972143/500000000000000000))]⟩,
   (27384890333333333333333383543/360934080000000000000000624000), 700, (95774637215923727/1000000000000000000)⟩

theorem p124_check : p124.check envelope 565 = true := by decide +kernel

theorem p124_pairs (pe : LegendreInputs.PrimeEstimates) :
    OnRow envelope fun n => ∀ q : ℕ, q.Prime → envelope.cut n p124.pq.t ≤ q →
      (q:ℝ) < envelope.cut n p124.pq.t1 →
      quotientTotal envelope n q (oddMarks (envelope.kernel n) q (envelope.cut n p124.cut)) ≤
        envelope.unitMass n * p124.claim / q :=
  fun _ hn hc q hq hqt hqt1 => oddPairs_le pe p124_check rfl hn hc q hq hqt hqt1

#print axioms p124_pairs
end
end K1Next.SmoothPrices.PairBank
