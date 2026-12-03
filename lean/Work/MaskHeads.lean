import MaskBasis
import LegendreP2.Proofs.H28.MeanPrefixData0
import LegendreP2.Proofs.H28.MeanPrefixData1
import LegendreP2.Proofs.H28.MeanPrefixData2
import LegendreP2.Proofs.H28.MeanPrefixData3

namespace ClosedCusp.Masked
open LegendreP2.Proofs.H28 Finset
set_option maxHeartbeats 0
set_option maxRecDepth 40000

/-- Numerators from the original rational mean-axis table, with denominator 2^35. -/
def capNum : ℕ → ℕ → ℚ
  | 1, 0 => 102005473280
  | 1, 1 => 277741218475
  | 1, 2 => 452999745082
  | 1, 3 => 657777422841
  | 2, 0 => 37223049899
  | 2, 1 => 77309411328
  | 2, 2 => 126224316644
  | 2, 3 => 170102179759
  | 3, 0 => 85899345920
  | 3, 1 => 137438953472
  | 3, 2 => 238251380281
  | 3, 3 => 332263442205
  | 5, 0 => 93057624747
  | 5, 1 => 277741218475
  | 5, 2 => 363163345807
  | 5, 3 => 461652513454
  | 6, 0 => 34359738368
  | 6, 1 => 34359738368
  | 6, 2 => 68958086031
  | 6, 3 => 87960930223
  | 7, 0 => 102005473280
  | 7, 1 => 277741218475
  | 7, 2 => 391915765760
  | 7, 3 => 545758312847
  | 10, 0 => 37223049899
  | 10, 1 => 77309411328
  | 10, 2 => 95443717689
  | 10, 3 => 117596204565
  | 14, 0 => 37223049899
  | 14, 1 => 77309411328
  | 14, 2 => 105226698752
  | 14, 3 => 145573144313
  | 15, 0 => 85899345920
  | 15, 1 => 137438953472
  | 15, 2 => 174184784783
  | 15, 3 => 234051856703
  | 21, 0 => 85899345920
  | 21, 1 => 137438953472
  | 21, 2 => 194347270144
  | 21, 3 => 264880177517
  | 30, 0 => 34359738368
  | 30, 1 => 34359738368
  | 30, 2 => 46767421668
  | 30, 3 => 62620623176
  | 35, 0 => 93057624747
  | 35, 1 => 277741218475
  | 35, 2 => 309237645312
  | 35, 3 => 368818386080
  | 42, 0 => 34359738368
  | 42, 1 => 34359738368
  | 42, 2 => 53687091200
  | 42, 3 => 70590173603
  | 70, 0 => 37223049899
  | 70, 1 => 77309411328
  | 70, 2 => 77309411328
  | 70, 3 => 97362136415
  | 105, 0 => 85899345920
  | 105, 1 => 137438953472
  | 105, 2 => 137438953472
  | 105, 3 => 178121838137
  | 210, 0 => 34359738368
  | 210, 1 => 34359738368
  | 210, 2 => 34359738368
  | 210, 3 => 48113178087
  | _, _ => 0

private theorem paid1b0 : AxisReceipt 1 2 (102005473280/axisScale) :=
  axisReceiptOfClass axisClass1Bin0 102005473280 1 2 (by norm_num)
    (by decide +kernel) axisClass1Bin0_bound (by decide +kernel)

private theorem paid1b1 : AxisReceipt 1 4 (277741218475/axisScale) :=
  axisReceiptOfClass axisClass1Bin1 277741218475 1 4 (by norm_num)
    (by decide +kernel) axisClass1Bin1_bound (by decide +kernel)

private theorem paid1b2 : AxisReceipt 1 8 (452999745082/axisScale) :=
  axisReceiptOfClass axisClass1Bin2 452999745082 1 8 (by norm_num)
    (by decide +kernel) axisClass1Bin2_bound (by decide +kernel)

private theorem paid1b3 : AxisReceipt 1 16 (657777422841/axisScale) :=
  axisReceiptOfClass axisClass1Bin3 657777422841 1 16 (by norm_num)
    (by decide +kernel) axisClass1Bin3_bound (by decide +kernel)

private theorem paid2b0 : AxisReceipt 2 2 (37223049899/axisScale) :=
  axisReceiptOfClass axisClass2Bin0 37223049899 2 2 (by norm_num)
    (by decide +kernel) axisClass2Bin0_bound (by decide +kernel)

private theorem paid2b1 : AxisReceipt 2 4 (77309411328/axisScale) :=
  axisReceiptOfClass axisClass2Bin1 77309411328 2 4 (by norm_num)
    (by decide +kernel) axisClass2Bin1_bound (by decide +kernel)

private theorem paid2b2 : AxisReceipt 2 8 (126224316644/axisScale) :=
  axisReceiptOfClass axisClass2Bin2 126224316644 2 8 (by norm_num)
    (by decide +kernel) axisClass2Bin2_bound (by decide +kernel)

private theorem paid2b3 : AxisReceipt 2 16 (170102179759/axisScale) :=
  axisReceiptOfClass axisClass2Bin3 170102179759 2 16 (by norm_num)
    (by decide +kernel) axisClass2Bin3_bound (by decide +kernel)

private theorem paid3b0 : AxisReceipt 3 2 (85899345920/axisScale) :=
  axisReceiptOfClass axisClass3Bin0 85899345920 3 2 (by norm_num)
    (by decide +kernel) axisClass3Bin0_bound (by decide +kernel)

private theorem paid3b1 : AxisReceipt 3 4 (137438953472/axisScale) :=
  axisReceiptOfClass axisClass3Bin1 137438953472 3 4 (by norm_num)
    (by decide +kernel) axisClass3Bin1_bound (by decide +kernel)

private theorem paid3b2 : AxisReceipt 3 8 (238251380281/axisScale) :=
  axisReceiptOfClass axisClass3Bin2 238251380281 3 8 (by norm_num)
    (by decide +kernel) axisClass3Bin2_bound (by decide +kernel)

private theorem paid3b3 : AxisReceipt 3 16 (332263442205/axisScale) :=
  axisReceiptOfClass axisClass3Bin3 332263442205 3 16 (by norm_num)
    (by decide +kernel) axisClass3Bin3_bound (by decide +kernel)

private theorem paid5b0 : AxisReceipt 5 2 (93057624747/axisScale) :=
  axisReceiptOfClass axisClass5Bin0 93057624747 5 2 (by norm_num)
    (by decide +kernel) axisClass5Bin0_bound (by decide +kernel)

private theorem paid5b1 : AxisReceipt 5 4 (277741218475/axisScale) :=
  axisReceiptOfClass axisClass5Bin1 277741218475 5 4 (by norm_num)
    (by decide +kernel) axisClass5Bin1_bound (by decide +kernel)

private theorem paid5b2 : AxisReceipt 5 8 (363163345807/axisScale) :=
  axisReceiptOfClass axisClass5Bin2 363163345807 5 8 (by norm_num)
    (by decide +kernel) axisClass5Bin2_bound (by decide +kernel)

private theorem paid5b3 : AxisReceipt 5 16 (461652513454/axisScale) :=
  axisReceiptOfClass axisClass5Bin3 461652513454 5 16 (by norm_num)
    (by decide +kernel) axisClass5Bin3_bound (by decide +kernel)

private theorem paid6b0 : AxisReceipt 6 2 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass6Bin0 34359738368 6 2 (by norm_num)
    (by decide +kernel) axisClass6Bin0_bound (by decide +kernel)

private theorem paid6b1 : AxisReceipt 6 4 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass6Bin1 34359738368 6 4 (by norm_num)
    (by decide +kernel) axisClass6Bin1_bound (by decide +kernel)

private theorem paid6b2 : AxisReceipt 6 8 (68958086031/axisScale) :=
  axisReceiptOfClass axisClass6Bin2 68958086031 6 8 (by norm_num)
    (by decide +kernel) axisClass6Bin2_bound (by decide +kernel)

private theorem paid6b3 : AxisReceipt 6 16 (87960930223/axisScale) :=
  axisReceiptOfClass axisClass6Bin3 87960930223 6 16 (by norm_num)
    (by decide +kernel) axisClass6Bin3_bound (by decide +kernel)

private theorem paid7b0 : AxisReceipt 7 2 (102005473280/axisScale) :=
  axisReceiptOfClass axisClass7Bin0 102005473280 7 2 (by norm_num)
    (by decide +kernel) axisClass7Bin0_bound (by decide +kernel)

private theorem paid7b1 : AxisReceipt 7 4 (277741218475/axisScale) :=
  axisReceiptOfClass axisClass7Bin1 277741218475 7 4 (by norm_num)
    (by decide +kernel) axisClass7Bin1_bound (by decide +kernel)

private theorem paid7b2 : AxisReceipt 7 8 (391915765760/axisScale) :=
  axisReceiptOfClass axisClass7Bin2 391915765760 7 8 (by norm_num)
    (by decide +kernel) axisClass7Bin2_bound (by decide +kernel)

private theorem paid7b3 : AxisReceipt 7 16 (545758312847/axisScale) :=
  axisReceiptOfClass axisClass7Bin3 545758312847 7 16 (by norm_num)
    (by decide +kernel) axisClass7Bin3_bound (by decide +kernel)

private theorem paid10b0 : AxisReceipt 10 2 (37223049899/axisScale) :=
  axisReceiptOfClass axisClass10Bin0 37223049899 10 2 (by norm_num)
    (by decide +kernel) axisClass10Bin0_bound (by decide +kernel)

private theorem paid10b1 : AxisReceipt 10 4 (77309411328/axisScale) :=
  axisReceiptOfClass axisClass10Bin1 77309411328 10 4 (by norm_num)
    (by decide +kernel) axisClass10Bin1_bound (by decide +kernel)

private theorem paid10b2 : AxisReceipt 10 8 (95443717689/axisScale) :=
  axisReceiptOfClass axisClass10Bin2 95443717689 10 8 (by norm_num)
    (by decide +kernel) axisClass10Bin2_bound (by decide +kernel)

private theorem paid10b3 : AxisReceipt 10 16 (117596204565/axisScale) :=
  axisReceiptOfClass axisClass10Bin3 117596204565 10 16 (by norm_num)
    (by decide +kernel) axisClass10Bin3_bound (by decide +kernel)

private theorem paid14b0 : AxisReceipt 14 2 (37223049899/axisScale) :=
  axisReceiptOfClass axisClass14Bin0 37223049899 14 2 (by norm_num)
    (by decide +kernel) axisClass14Bin0_bound (by decide +kernel)

private theorem paid14b1 : AxisReceipt 14 4 (77309411328/axisScale) :=
  axisReceiptOfClass axisClass14Bin1 77309411328 14 4 (by norm_num)
    (by decide +kernel) axisClass14Bin1_bound (by decide +kernel)

private theorem paid14b2 : AxisReceipt 14 8 (105226698752/axisScale) :=
  axisReceiptOfClass axisClass14Bin2 105226698752 14 8 (by norm_num)
    (by decide +kernel) axisClass14Bin2_bound (by decide +kernel)

private theorem paid14b3 : AxisReceipt 14 16 (145573144313/axisScale) :=
  axisReceiptOfClass axisClass14Bin3 145573144313 14 16 (by norm_num)
    (by decide +kernel) axisClass14Bin3_bound (by decide +kernel)

private theorem paid15b0 : AxisReceipt 15 2 (85899345920/axisScale) :=
  axisReceiptOfClass axisClass15Bin0 85899345920 15 2 (by norm_num)
    (by decide +kernel) axisClass15Bin0_bound (by decide +kernel)

private theorem paid15b1 : AxisReceipt 15 4 (137438953472/axisScale) :=
  axisReceiptOfClass axisClass15Bin1 137438953472 15 4 (by norm_num)
    (by decide +kernel) axisClass15Bin1_bound (by decide +kernel)

private theorem paid15b2 : AxisReceipt 15 8 (174184784783/axisScale) :=
  axisReceiptOfClass axisClass15Bin2 174184784783 15 8 (by norm_num)
    (by decide +kernel) axisClass15Bin2_bound (by decide +kernel)

private theorem paid15b3 : AxisReceipt 15 16 (234051856703/axisScale) :=
  axisReceiptOfClass axisClass15Bin3 234051856703 15 16 (by norm_num)
    (by decide +kernel) axisClass15Bin3_bound (by decide +kernel)

private theorem paid21b0 : AxisReceipt 21 2 (85899345920/axisScale) :=
  axisReceiptOfClass axisClass21Bin0 85899345920 21 2 (by norm_num)
    (by decide +kernel) axisClass21Bin0_bound (by decide +kernel)

private theorem paid21b1 : AxisReceipt 21 4 (137438953472/axisScale) :=
  axisReceiptOfClass axisClass21Bin1 137438953472 21 4 (by norm_num)
    (by decide +kernel) axisClass21Bin1_bound (by decide +kernel)

private theorem paid21b2 : AxisReceipt 21 8 (194347270144/axisScale) :=
  axisReceiptOfClass axisClass21Bin2 194347270144 21 8 (by norm_num)
    (by decide +kernel) axisClass21Bin2_bound (by decide +kernel)

private theorem paid21b3 : AxisReceipt 21 16 (264880177517/axisScale) :=
  axisReceiptOfClass axisClass21Bin3 264880177517 21 16 (by norm_num)
    (by decide +kernel) axisClass21Bin3_bound (by decide +kernel)

private theorem paid30b0 : AxisReceipt 30 2 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass30Bin0 34359738368 30 2 (by norm_num)
    (by decide +kernel) axisClass30Bin0_bound (by decide +kernel)

private theorem paid30b1 : AxisReceipt 30 4 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass30Bin1 34359738368 30 4 (by norm_num)
    (by decide +kernel) axisClass30Bin1_bound (by decide +kernel)

private theorem paid30b2 : AxisReceipt 30 8 (46767421668/axisScale) :=
  axisReceiptOfClass axisClass30Bin2 46767421668 30 8 (by norm_num)
    (by decide +kernel) axisClass30Bin2_bound (by decide +kernel)

private theorem paid30b3 : AxisReceipt 30 16 (62620623176/axisScale) :=
  axisReceiptOfClass axisClass30Bin3 62620623176 30 16 (by norm_num)
    (by decide +kernel) axisClass30Bin3_bound (by decide +kernel)

private theorem paid35b0 : AxisReceipt 35 2 (93057624747/axisScale) :=
  axisReceiptOfClass axisClass35Bin0 93057624747 35 2 (by norm_num)
    (by decide +kernel) axisClass35Bin0_bound (by decide +kernel)

private theorem paid35b1 : AxisReceipt 35 4 (277741218475/axisScale) :=
  axisReceiptOfClass axisClass35Bin1 277741218475 35 4 (by norm_num)
    (by decide +kernel) axisClass35Bin1_bound (by decide +kernel)

private theorem paid35b2 : AxisReceipt 35 8 (309237645312/axisScale) :=
  axisReceiptOfClass axisClass35Bin2 309237645312 35 8 (by norm_num)
    (by decide +kernel) axisClass35Bin2_bound (by decide +kernel)

private theorem paid35b3 : AxisReceipt 35 16 (368818386080/axisScale) :=
  axisReceiptOfClass axisClass35Bin3 368818386080 35 16 (by norm_num)
    (by decide +kernel) axisClass35Bin3_bound (by decide +kernel)

private theorem paid42b0 : AxisReceipt 42 2 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass42Bin0 34359738368 42 2 (by norm_num)
    (by decide +kernel) axisClass42Bin0_bound (by decide +kernel)

private theorem paid42b1 : AxisReceipt 42 4 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass42Bin1 34359738368 42 4 (by norm_num)
    (by decide +kernel) axisClass42Bin1_bound (by decide +kernel)

private theorem paid42b2 : AxisReceipt 42 8 (53687091200/axisScale) :=
  axisReceiptOfClass axisClass42Bin2 53687091200 42 8 (by norm_num)
    (by decide +kernel) axisClass42Bin2_bound (by decide +kernel)

private theorem paid42b3 : AxisReceipt 42 16 (70590173603/axisScale) :=
  axisReceiptOfClass axisClass42Bin3 70590173603 42 16 (by norm_num)
    (by decide +kernel) axisClass42Bin3_bound (by decide +kernel)

private theorem paid70b0 : AxisReceipt 70 2 (37223049899/axisScale) :=
  axisReceiptOfClass axisClass70Bin0 37223049899 70 2 (by norm_num)
    (by decide +kernel) axisClass70Bin0_bound (by decide +kernel)

private theorem paid70b1 : AxisReceipt 70 4 (77309411328/axisScale) :=
  axisReceiptOfClass axisClass70Bin1 77309411328 70 4 (by norm_num)
    (by decide +kernel) axisClass70Bin1_bound (by decide +kernel)

private theorem paid70b2 : AxisReceipt 70 8 (77309411328/axisScale) :=
  axisReceiptOfClass axisClass70Bin2 77309411328 70 8 (by norm_num)
    (by decide +kernel) axisClass70Bin2_bound (by decide +kernel)

private theorem paid70b3 : AxisReceipt 70 16 (97362136415/axisScale) :=
  axisReceiptOfClass axisClass70Bin3 97362136415 70 16 (by norm_num)
    (by decide +kernel) axisClass70Bin3_bound (by decide +kernel)

private theorem paid105b0 : AxisReceipt 105 2 (85899345920/axisScale) :=
  axisReceiptOfClass axisClass105Bin0 85899345920 105 2 (by norm_num)
    (by decide +kernel) axisClass105Bin0_bound (by decide +kernel)

private theorem paid105b1 : AxisReceipt 105 4 (137438953472/axisScale) :=
  axisReceiptOfClass axisClass105Bin1 137438953472 105 4 (by norm_num)
    (by decide +kernel) axisClass105Bin1_bound (by decide +kernel)

private theorem paid105b2 : AxisReceipt 105 8 (137438953472/axisScale) :=
  axisReceiptOfClass axisClass105Bin2 137438953472 105 8 (by norm_num)
    (by decide +kernel) axisClass105Bin2_bound (by decide +kernel)

private theorem paid105b3 : AxisReceipt 105 16 (178121838137/axisScale) :=
  axisReceiptOfClass axisClass105Bin3 178121838137 105 16 (by norm_num)
    (by decide +kernel) axisClass105Bin3_bound (by decide +kernel)

private theorem paid210b0 : AxisReceipt 210 2 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass210Bin0 34359738368 210 2 (by norm_num)
    (by decide +kernel) axisClass210Bin0_bound (by decide +kernel)

private theorem paid210b1 : AxisReceipt 210 4 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass210Bin1 34359738368 210 4 (by norm_num)
    (by decide +kernel) axisClass210Bin1_bound (by decide +kernel)

private theorem paid210b2 : AxisReceipt 210 8 (34359738368/axisScale) :=
  axisReceiptOfClass axisClass210Bin2 34359738368 210 8 (by norm_num)
    (by decide +kernel) axisClass210Bin2_bound (by decide +kernel)

private theorem paid210b3 : AxisReceipt 210 16 (48113178087/axisScale) :=
  axisReceiptOfClass axisClass210Bin3 48113178087 210 16 (by norm_num)
    (by decide +kernel) axisClass210Bin3_bound (by decide +kernel)

theorem receipt (d j : ℕ) (hd : d ∣ 210) (hj : j < 4) :
    AxisReceipt d (2^(j+1)) (capNum d j / axisScale) := by
  have mem : d ∈ (210:ℕ).divisors := Nat.mem_divisors.mpr ⟨hd,by decide⟩
  have ds := (by decide +kernel : ∀ d ∈ (210:ℕ).divisors, d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 14 ∨ d = 15 ∨ d = 21 ∨ d = 30 ∨ d = 35 ∨ d = 42 ∨ d = 70 ∨ d = 105 ∨ d = 210) d mem
  rcases ds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · interval_cases j
    · exact paid1b0
    · exact paid1b1
    · exact paid1b2
    · exact paid1b3
  · interval_cases j
    · exact paid2b0
    · exact paid2b1
    · exact paid2b2
    · exact paid2b3
  · interval_cases j
    · exact paid3b0
    · exact paid3b1
    · exact paid3b2
    · exact paid3b3
  · interval_cases j
    · exact paid5b0
    · exact paid5b1
    · exact paid5b2
    · exact paid5b3
  · interval_cases j
    · exact paid6b0
    · exact paid6b1
    · exact paid6b2
    · exact paid6b3
  · interval_cases j
    · exact paid7b0
    · exact paid7b1
    · exact paid7b2
    · exact paid7b3
  · interval_cases j
    · exact paid10b0
    · exact paid10b1
    · exact paid10b2
    · exact paid10b3
  · interval_cases j
    · exact paid14b0
    · exact paid14b1
    · exact paid14b2
    · exact paid14b3
  · interval_cases j
    · exact paid15b0
    · exact paid15b1
    · exact paid15b2
    · exact paid15b3
  · interval_cases j
    · exact paid21b0
    · exact paid21b1
    · exact paid21b2
    · exact paid21b3
  · interval_cases j
    · exact paid30b0
    · exact paid30b1
    · exact paid30b2
    · exact paid30b3
  · interval_cases j
    · exact paid35b0
    · exact paid35b1
    · exact paid35b2
    · exact paid35b3
  · interval_cases j
    · exact paid42b0
    · exact paid42b1
    · exact paid42b2
    · exact paid42b3
  · interval_cases j
    · exact paid70b0
    · exact paid70b1
    · exact paid70b2
    · exact paid70b3
  · interval_cases j
    · exact paid105b0
    · exact paid105b1
    · exact paid105b2
    · exact paid105b3
  · interval_cases j
    · exact paid210b0
    · exact paid210b1
    · exact paid210b2
    · exact paid210b3

#print axioms receipt
end ClosedCusp.Masked
