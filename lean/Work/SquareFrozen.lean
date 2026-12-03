import SquareMain
namespace K1Square
open LegendreP2.Skeleton LegendreP2.Proofs Q7 Q7.Row00 H25 G28
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
theorem delta_ok : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by
  rw [show r.delta = (19/100:ℚ) by decide +kernel]
  norm_num
def s33_0 := Q4.job00_33.block.steps[0]'(by decide +kernel)
theorem s33_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_33 s33_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (708685129666666666666667894069/1924981760000000000000003328000:ℚ) b033_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b033_0_check (708685129666666666666667894069/1924981760000000000000003328000:ℚ) (13693688596517741/40000000000000000:ℚ) (740964503790262561/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b033_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s33_0 (s33_0.height - b033_0.claim) (by decide +kernel)
  · exact main_price (g := (13693688596517741/40000000000000000:ℚ)) (d := (740964503790262561/1000000000000000000:ℚ)) (by decide +kernel) (b033_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s34_0 := Q4.job00_34.block.steps[0]'(by decide +kernel)
theorem s34_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_34 s34_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1414731817666666666666669117013/3849963520000000000000006656000:ℚ) b034_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b034_0_check (1414731817666666666666669117013/3849963520000000000000006656000:ℚ) (171296641152677251/500000000000000000:ℚ) (150382829456061429/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b034_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s34_0 (s34_0.height - b034_0.claim) (by decide +kernel)
  · exact main_price (g := (171296641152677251/500000000000000000:ℚ)) (d := (150382829456061429/200000000000000000:ℚ)) (by decide +kernel) (b034_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s35_0 := Q4.job00_35.block.steps[0]'(by decide +kernel)
theorem s35_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_35 s35_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (7354653000000000000000012739/20051893333333333333333368000:ℚ) b035_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b035_0_check (7354653000000000000000012739/20051893333333333333333368000:ℚ) (171412154588278521/500000000000000000:ℚ) (762823842192318637/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b035_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s35_0 (s35_0.height - b035_0.claim) (by decide +kernel)
  · exact main_price (g := (171412154588278521/500000000000000000:ℚ)) (d := (762823842192318637/1000000000000000000:ℚ)) (by decide +kernel) (b035_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s35_1 := Q4.job00_35.block.steps[1]'(by decide +kernel)
theorem s35_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_35 s35_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (7354653000000000000000012739/20051893333333333333333368000:ℚ) b035_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b035_0_check (7354653000000000000000012739/20051893333333333333333368000:ℚ) (171412154588278521/500000000000000000:ℚ) (762823842192318637/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b035_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s35_1 (s35_1.height - b035_0.claim) (by decide +kernel)
  · exact main_price (g := (171412154588278521/500000000000000000:ℚ)) (d := (762823842192318637/1000000000000000000:ℚ)) (by decide +kernel) (b035_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s36_0 := Q4.job00_36.block.steps[0]'(by decide +kernel)
theorem s36_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_36 s36_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1409454934333333333333335774763/3849963520000000000000006656000:ℚ) b036_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b036_0_check (1409454934333333333333335774763/3849963520000000000000006656000:ℚ) (343035477926647319/1000000000000000000:ℚ) (15473882031623423/20000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b036_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s36_0 (s36_0.height - b036_0.claim) (by decide +kernel)
  · exact main_price (g := (343035477926647319/1000000000000000000:ℚ)) (d := (15473882031623423/20000000000000000:ℚ)) (by decide +kernel) (b036_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s37_0 := Q4.job00_37.block.steps[0]'(by decide +kernel)
theorem s37_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_37 s37_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (703408246333333333333334551819/1924981760000000000000003328000:ℚ) b037_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b037_0_check (703408246333333333333334551819/1924981760000000000000003328000:ℚ) (171613484020666243/500000000000000000:ℚ) (392262715273040883/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b037_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s37_0 (s37_0.height - b037_0.claim) (by decide +kernel)
  · exact main_price (g := (171613484020666243/500000000000000000:ℚ)) (d := (392262715273040883/500000000000000000:ℚ)) (by decide +kernel) (b037_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s38_0 := Q4.job00_38.block.steps[0]'(by decide +kernel)
theorem s38_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_38 s38_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (468059350333333333333334144171/1283321173333333333333335552000:ℚ) b038_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b038_0_check (468059350333333333333334144171/1283321173333333333333335552000:ℚ) (343398956152403537/1000000000000000000:ℚ) (198829581600318609/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b038_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s38_0 (s38_0.height - b038_0.claim) (by decide +kernel)
  · exact main_price (g := (343398956152403537/1000000000000000000:ℚ)) (d := (198829581600318609/250000000000000000:ℚ)) (by decide +kernel) (b038_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s38_1 := Q4.job00_38.block.steps[1]'(by decide +kernel)
theorem s38_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_38 s38_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (468059350333333333333334144171/1283321173333333333333335552000:ℚ) b038_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b038_0_check (468059350333333333333334144171/1283321173333333333333335552000:ℚ) (343398956152403537/1000000000000000000:ℚ) (198829581600318609/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b038_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s38_1 (s38_1.height - b038_0.claim) (by decide +kernel)
  · exact main_price (g := (343398956152403537/1000000000000000000:ℚ)) (d := (198829581600318609/250000000000000000:ℚ)) (by decide +kernel) (b038_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s39_0 := Q4.job00_39.block.steps[0]'(by decide +kernel)
theorem s39_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_39 s39_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (9469862225225225225225241631/26013267027027027027027072000:ℚ) b039_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b039_0_check (9469862225225225225225241631/26013267027027027027027072000:ℚ) (171775808049582879/500000000000000000:ℚ) (80607327885246393/100000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b039_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s39_0 (s39_0.height - b039_0.claim) (by decide +kernel)
  · exact main_price (g := (171775808049582879/500000000000000000:ℚ)) (d := (80607327885246393/100000000000000000:ℚ)) (by decide +kernel) (b039_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s40_0 := Q4.job00_40.block.steps[0]'(by decide +kernel)
theorem s40_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_40 s40_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1398901167666666666666669090263/3849963520000000000000006656000:ℚ) b040_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b040_0_check (1398901167666666666666669090263/3849963520000000000000006656000:ℚ) (42960639873076171/125000000000000000:ℚ) (163358154030782457/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b040_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s40_0 (s40_0.height - b040_0.claim) (by decide +kernel)
  · exact main_price (g := (42960639873076171/125000000000000000:ℚ)) (d := (163358154030782457/200000000000000000:ℚ)) (by decide +kernel) (b040_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s41_0 := Q4.job00_41.block.steps[0]'(by decide +kernel)
theorem s41_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_41 s41_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (8618905716049382716049397649/23765206913580246913580288000:ℚ) b041_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b041_0_check (8618905716049382716049397649/23765206913580246913580288000:ℚ) (10743738538577339/31250000000000000:ℚ) (413735637639539067/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b041_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s41_0 (s41_0.height - b041_0.claim) (by decide +kernel)
  · exact main_price (g := (10743738538577339/31250000000000000:ℚ)) (d := (413735637639539067/500000000000000000:ℚ)) (by decide +kernel) (b041_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s42_0 := Q4.job00_42.block.steps[0]'(by decide +kernel)
theorem s42_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_42 s42_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) b042_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b042_0_check (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) (343895324651874081/1000000000000000000:ℚ) (419057631037516717/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b042_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s42_0 (s42_0.height - b042_0.claim) (by decide +kernel)
  · exact main_price (g := (343895324651874081/1000000000000000000:ℚ)) (d := (419057631037516717/500000000000000000:ℚ)) (by decide +kernel) (b042_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s42_1 := Q4.job00_42.block.steps[1]'(by decide +kernel)
theorem s42_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_42 s42_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) b042_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b042_0_check (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) (343895324651874081/1000000000000000000:ℚ) (419057631037516717/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b042_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s42_1 (s42_1.height - b042_0.claim) (by decide +kernel)
  · exact main_price (g := (343895324651874081/1000000000000000000:ℚ)) (d := (419057631037516717/500000000000000000:ℚ)) (by decide +kernel) (b042_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s43_0 := Q4.job00_43.block.steps[0]'(by decide +kernel)
theorem s43_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_43 s43_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (13374863871794871794871818047/37018880000000000000000064000:ℚ) b043_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b043_0_check (13374863871794871794871818047/37018880000000000000000064000:ℚ) (171986178235479791/500000000000000000:ℚ) (169744638282947539/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b043_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s43_0 (s43_0.height - b043_0.claim) (by decide +kernel)
  · exact main_price (g := (171986178235479791/500000000000000000:ℚ)) (d := (169744638282947539/200000000000000000:ℚ)) (by decide +kernel) (b043_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s44_0 := Q4.job00_44.block.steps[0]'(by decide +kernel)
theorem s44_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_44 s44_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (462782467000000000000000801921/1283321173333333333333335552000:ℚ) b044_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b044_0_check (462782467000000000000000801921/1283321173333333333333335552000:ℚ) (344030889409971577/1000000000000000000:ℚ) (85929551734849457/100000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b044_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s44_0 (s44_0.height - b044_0.claim) (by decide +kernel)
  · exact main_price (g := (344030889409971577/1000000000000000000:ℚ)) (d := (85929551734849457/100000000000000000:ℚ)) (by decide +kernel) (b044_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s45_0 := Q4.job00_45.block.steps[0]'(by decide +kernel)
theorem s45_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_45 s45_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (692854479666666666666667867319/1924981760000000000000003328000:ℚ) b045_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b045_0_check (692854479666666666666667867319/1924981760000000000000003328000:ℚ) (172035540861181669/500000000000000000:ℚ) (173966537449847221/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b045_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s45_0 (s45_0.height - b045_0.claim) (by decide +kernel)
  · exact main_price (g := (172035540861181669/500000000000000000:ℚ)) (d := (173966537449847221/200000000000000000:ℚ)) (by decide +kernel) (b045_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s46_0 := Q4.job00_46.block.steps[0]'(by decide +kernel)
theorem s46_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_46 s46_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) b046_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b046_0_check (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) (344093089246412877/1000000000000000000:ℚ) (880335141953233487/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b046_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s46_0 (s46_0.height - b046_0.claim) (by decide +kernel)
  · exact main_price (g := (344093089246412877/1000000000000000000:ℚ)) (d := (880335141953233487/1000000000000000000:ℚ)) (by decide +kernel) (b046_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s46_1 := Q4.job00_46.block.steps[1]'(by decide +kernel)
theorem s46_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_46 s46_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) b046_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b046_0_check (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) (344093089246412877/1000000000000000000:ℚ) (880335141953233487/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b046_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s46_1 (s46_1.height - b046_0.claim) (by decide +kernel)
  · exact main_price (g := (344093089246412877/1000000000000000000:ℚ)) (d := (880335141953233487/1000000000000000000:ℚ)) (by decide +kernel) (b046_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s47_0 := Q4.job00_47.block.steps[0]'(by decide +kernel)
theorem s47_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_47 s47_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (115036006333333333333333532699/320830293333333333333333888000:ℚ) b047_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b047_0_check (115036006333333333333333532699/320830293333333333333333888000:ℚ) (43012133181836997/125000000000000000:ℚ) (445401657950924333/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b047_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s47_0 (s47_0.height - b047_0.claim) (by decide +kernel)
  · exact main_price (g := (43012133181836997/125000000000000000:ℚ)) (d := (445401657950924333/500000000000000000:ℚ)) (by decide +kernel) (b047_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s48_0 := Q4.job00_48.block.steps[0]'(by decide +kernel)
theorem s48_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_48 s48_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (85617394333333333333333481743/240622720000000000000000416000:ℚ) b048_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b048_0_check (85617394333333333333333481743/240622720000000000000000416000:ℚ) (342619691754913943/1000000000000000000:ℚ) (909764646378923357/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b048_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s48_0 (s48_0.height - b048_0.claim) (by decide +kernel)
  · exact main_price (g := (342619691754913943/1000000000000000000:ℚ)) (d := (909764646378923357/1000000000000000000:ℚ)) (by decide +kernel) (b048_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s48_1 := Q4.job00_48.block.steps[1]'(by decide +kernel)
theorem s48_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_48 s48_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (85617394333333333333333481743/240622720000000000000000416000:ℚ) b048_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b048_0_check (85617394333333333333333481743/240622720000000000000000416000:ℚ) (342619691754913943/1000000000000000000:ℚ) (909764646378923357/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b048_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s48_1 (s48_1.height - b048_0.claim) (by decide +kernel)
  · exact main_price (g := (342619691754913943/1000000000000000000:ℚ)) (d := (909764646378923357/1000000000000000000:ℚ)) (by decide +kernel) (b048_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s49_0 := Q4.job00_49.block.steps[0]'(by decide +kernel)
theorem s49_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_49 s49_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (332427359666666666666667243047/962490880000000000000001664000:ℚ) b049_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b049_0_check (332427359666666666666667243047/962490880000000000000001664000:ℚ) (336532948073019579/1000000000000000000:ℚ) (983838411221647071/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b049_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s49_0 (s49_0.height - b049_0.claim) (by decide +kernel)
  · exact main_price (g := (336532948073019579/1000000000000000000:ℚ)) (d := (983838411221647071/1000000000000000000:ℚ)) (by decide +kernel) (b049_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s49_1 := Q4.job00_49.block.steps[1]'(by decide +kernel)
theorem s49_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_49 s49_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (332427359666666666666667243047/962490880000000000000001664000:ℚ) b049_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b049_0_check (332427359666666666666667243047/962490880000000000000001664000:ℚ) (336532948073019579/1000000000000000000:ℚ) (983838411221647071/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b049_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s49_1 (s49_1.height - b049_0.claim) (by decide +kernel)
  · exact main_price (g := (336532948073019579/1000000000000000000:ℚ)) (d := (983838411221647071/1000000000000000000:ℚ)) (by decide +kernel) (b049_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s52_0 := Q4.job00_52.block.steps[0]'(by decide +kernel)
theorem s52_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_52 s52_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s52_0 (s52_0.height - b052_0.claim) (by decide +kernel)
  · exact main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s52_1 := Q4.job00_52.block.steps[1]'(by decide +kernel)
theorem s52_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_52 s52_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s52_1 (s52_1.height - b052_0.claim) (by decide +kernel)
  · exact main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s52_2 := Q4.job00_52.block.steps[2]'(by decide +kernel)
theorem s52_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_52 s52_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s52_2 (s52_2.height - b052_0.claim) (by decide +kernel)
  · exact main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s52_3 := Q4.job00_52.block.steps[3]'(by decide +kernel)
theorem s52_3Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_52 s52_3 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s52_3 (s52_3.height - b052_0.claim) (by decide +kernel)
  · exact main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s53_0 := Q4.job00_53.block.steps[0]'(by decide +kernel)
theorem s53_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_53 s53_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (26780170333333333333333379831/80207573333333333333333472000:ℚ) b053_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b053_0_check (26780170333333333333333379831/80207573333333333333333472000:ℚ) (332640963952532179/1000000000000000000:ℚ) (601166323825221869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b053_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s53_0 (s53_0.height - b053_0.claim) (by decide +kernel)
  · exact main_price (g := (332640963952532179/1000000000000000000:ℚ)) (d := (601166323825221869/500000000000000000:ℚ)) (by decide +kernel) (b053_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s53_1 := Q4.job00_53.block.steps[1]'(by decide +kernel)
theorem s53_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_53 s53_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (26780170333333333333333379831/80207573333333333333333472000:ℚ) b053_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b053_0_check (26780170333333333333333379831/80207573333333333333333472000:ℚ) (332640963952532179/1000000000000000000:ℚ) (601166323825221869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b053_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s53_1 (s53_1.height - b053_0.claim) (by decide +kernel)
  · exact main_price (g := (332640963952532179/1000000000000000000:ℚ)) (d := (601166323825221869/500000000000000000:ℚ)) (by decide +kernel) (b053_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s53_2 := Q4.job00_53.block.steps[2]'(by decide +kernel)
theorem s53_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_53 s53_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (26780170333333333333333379831/80207573333333333333333472000:ℚ) b053_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b053_0_check (26780170333333333333333379831/80207573333333333333333472000:ℚ) (332640963952532179/1000000000000000000:ℚ) (601166323825221869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b053_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s53_2 (s53_2.height - b053_0.claim) (by decide +kernel)
  · exact main_price (g := (332640963952532179/1000000000000000000:ℚ)) (d := (601166323825221869/500000000000000000:ℚ)) (by decide +kernel) (b053_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s54_0 := Q4.job00_54.block.steps[0]'(by decide +kernel)
theorem s54_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_54 s54_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (158042580333333333333333607861/481245440000000000000000832000:ℚ) b054_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b054_0_check (158042580333333333333333607861/481245440000000000000000832000:ℚ) (164097452420552463/500000000000000000:ℚ) (51158509453008841/40000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b054_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s54_0 (s54_0.height - b054_0.claim) (by decide +kernel)
  · exact main_price (g := (164097452420552463/500000000000000000:ℚ)) (d := (51158509453008841/40000000000000000:ℚ)) (by decide +kernel) (b054_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s54_1 := Q4.job00_54.block.steps[1]'(by decide +kernel)
theorem s54_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_54 s54_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (158042580333333333333333607861/481245440000000000000000832000:ℚ) b054_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b054_0_check (158042580333333333333333607861/481245440000000000000000832000:ℚ) (164097452420552463/500000000000000000:ℚ) (51158509453008841/40000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b054_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s54_1 (s54_1.height - b054_0.claim) (by decide +kernel)
  · exact main_price (g := (164097452420552463/500000000000000000:ℚ)) (d := (51158509453008841/40000000000000000:ℚ)) (by decide +kernel) (b054_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s54_2 := Q4.job00_54.block.steps[2]'(by decide +kernel)
theorem s54_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_54 s54_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (158042580333333333333333607861/481245440000000000000000832000:ℚ) b054_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b054_0_check (158042580333333333333333607861/481245440000000000000000832000:ℚ) (164097452420552463/500000000000000000:ℚ) (51158509453008841/40000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b054_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s54_2 (s54_2.height - b054_0.claim) (by decide +kernel)
  · exact main_price (g := (164097452420552463/500000000000000000:ℚ)) (d := (51158509453008841/40000000000000000:ℚ)) (by decide +kernel) (b054_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s55_0 := Q4.job00_55.block.steps[0]'(by decide +kernel)
theorem s55_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_55 s55_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (4856379333333333333333341773/15038920000000000000000026000:ℚ) b055_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b055_0_check (4856379333333333333333341773/15038920000000000000000026000:ℚ) (322920750514886263/1000000000000000000:ℚ) (41624997845382349/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b055_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s55_0 (s55_0.height - b055_0.claim) (by decide +kernel)
  · exact main_price (g := (322920750514886263/1000000000000000000:ℚ)) (d := (41624997845382349/31250000000000000:ℚ)) (by decide +kernel) (b055_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s55_1 := Q4.job00_55.block.steps[1]'(by decide +kernel)
theorem s55_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_55 s55_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (4856379333333333333333341773/15038920000000000000000026000:ℚ) b055_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b055_0_check (4856379333333333333333341773/15038920000000000000000026000:ℚ) (322920750514886263/1000000000000000000:ℚ) (41624997845382349/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b055_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s55_1 (s55_1.height - b055_0.claim) (by decide +kernel)
  · exact main_price (g := (322920750514886263/1000000000000000000:ℚ)) (d := (41624997845382349/31250000000000000:ℚ)) (by decide +kernel) (b055_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s55_2 := Q4.job00_55.block.steps[2]'(by decide +kernel)
theorem s55_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_55 s55_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (4856379333333333333333341773/15038920000000000000000026000:ℚ) b055_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b055_0_check (4856379333333333333333341773/15038920000000000000000026000:ℚ) (322920750514886263/1000000000000000000:ℚ) (41624997845382349/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b055_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s55_2 (s55_2.height - b055_0.claim) (by decide +kernel)
  · exact main_price (g := (322920750514886263/1000000000000000000:ℚ)) (d := (41624997845382349/31250000000000000:ℚ)) (by decide +kernel) (b055_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s56_0 := Q4.job00_56.block.steps[0]'(by decide +kernel)
theorem s56_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_56 s56_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (52155861666666666666666757337/160415146666666666666666944000:ℚ) b056_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b056_0_check (52155861666666666666666757337/160415146666666666666666944000:ℚ) (65026106013596721/200000000000000000:ℚ) (1331999939447997581/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b056_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s56_0 (s56_0.height - b056_0.claim) (by decide +kernel)
  · exact main_price (g := (65026106013596721/200000000000000000:ℚ)) (d := (1331999939447997581/1000000000000000000:ℚ)) (by decide +kernel) (b056_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s56_1 := Q4.job00_56.block.steps[1]'(by decide +kernel)
theorem s56_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_56 s56_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (52155861666666666666666757337/160415146666666666666666944000:ℚ) b056_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b056_0_check (52155861666666666666666757337/160415146666666666666666944000:ℚ) (65026106013596721/200000000000000000:ℚ) (1331999939447997581/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b056_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s56_1 (s56_1.height - b056_0.claim) (by decide +kernel)
  · exact main_price (g := (65026106013596721/200000000000000000:ℚ)) (d := (1331999939447997581/1000000000000000000:ℚ)) (by decide +kernel) (b056_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s56_2 := Q4.job00_56.block.steps[2]'(by decide +kernel)
theorem s56_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_56 s56_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (52155861666666666666666757337/160415146666666666666666944000:ℚ) b056_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b056_0_check (52155861666666666666666757337/160415146666666666666666944000:ℚ) (65026106013596721/200000000000000000:ℚ) (1331999939447997581/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b056_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s56_2 (s56_2.height - b056_0.claim) (by decide +kernel)
  · exact main_price (g := (65026106013596721/200000000000000000:ℚ)) (d := (1331999939447997581/1000000000000000000:ℚ)) (by decide +kernel) (b056_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s57_0 := Q4.job00_57.block.steps[0]'(by decide +kernel)
theorem s57_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_57 s57_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s57_0 (s57_0.height - b057_0.claim) (by decide +kernel)
  · exact main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s57_1 := Q4.job00_57.block.steps[1]'(by decide +kernel)
theorem s57_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_57 s57_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s57_1 (s57_1.height - b057_0.claim) (by decide +kernel)
  · exact main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s57_2 := Q4.job00_57.block.steps[2]'(by decide +kernel)
theorem s57_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_57 s57_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s57_2 (s57_2.height - b057_0.claim) (by decide +kernel)
  · exact main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s57_3 := Q4.job00_57.block.steps[3]'(by decide +kernel)
theorem s57_3Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_57 s57_3 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s57_3 (s57_3.height - b057_0.claim) (by decide +kernel)
  · exact main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s58_0 := Q4.job00_58.block.steps[0]'(by decide +kernel)
theorem s58_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_58 s58_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (151190701666666666666666929761/481245440000000000000000832000:ℚ) b058_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b058_0_check (151190701666666666666666929761/481245440000000000000000832000:ℚ) (314165473789562903/1000000000000000000:ℚ) (1331999884668654941/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b058_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s58_0 (s58_0.height - b058_0.claim) (by decide +kernel)
  · exact main_price (g := (314165473789562903/1000000000000000000:ℚ)) (d := (1331999884668654941/1000000000000000000:ℚ)) (by decide +kernel) (b058_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s58_1 := Q4.job00_58.block.steps[1]'(by decide +kernel)
theorem s58_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_58 s58_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (151190701666666666666666929761/481245440000000000000000832000:ℚ) b058_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b058_0_check (151190701666666666666666929761/481245440000000000000000832000:ℚ) (314165473789562903/1000000000000000000:ℚ) (1331999884668654941/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b058_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s58_1 (s58_1.height - b058_0.claim) (by decide +kernel)
  · exact main_price (g := (314165473789562903/1000000000000000000:ℚ)) (d := (1331999884668654941/1000000000000000000:ℚ)) (by decide +kernel) (b058_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s58_2 := Q4.job00_58.block.steps[2]'(by decide +kernel)
theorem s58_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_58 s58_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (151190701666666666666666929761/481245440000000000000000832000:ℚ) b058_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b058_0_check (151190701666666666666666929761/481245440000000000000000832000:ℚ) (314165473789562903/1000000000000000000:ℚ) (1331999884668654941/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b058_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s58_2 (s58_2.height - b058_0.claim) (by decide +kernel)
  · exact main_price (g := (314165473789562903/1000000000000000000:ℚ)) (d := (1331999884668654941/1000000000000000000:ℚ)) (by decide +kernel) (b058_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s59_0 := Q4.job00_59.block.steps[0]'(by decide +kernel)
theorem s59_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_59 s59_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (4126451666666666666666673851/13367928888888888888888912000:ℚ) b059_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b059_0_check (4126451666666666666666673851/13367928888888888888888912000:ℚ) (308682945650352551/1000000000000000000:ℚ) (665999920415812807/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b059_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s59_0 (s59_0.height - b059_0.claim) (by decide +kernel)
  · exact main_price (g := (308682945650352551/1000000000000000000:ℚ)) (d := (665999920415812807/500000000000000000:ℚ)) (by decide +kernel) (b059_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s59_1 := Q4.job00_59.block.steps[1]'(by decide +kernel)
theorem s59_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_59 s59_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (4126451666666666666666673851/13367928888888888888888912000:ℚ) b059_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b059_0_check (4126451666666666666666673851/13367928888888888888888912000:ℚ) (308682945650352551/1000000000000000000:ℚ) (665999920415812807/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b059_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s59_1 (s59_1.height - b059_0.claim) (by decide +kernel)
  · exact main_price (g := (308682945650352551/1000000000000000000:ℚ)) (d := (665999920415812807/500000000000000000:ℚ)) (by decide +kernel) (b059_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s59_2 := Q4.job00_59.block.steps[2]'(by decide +kernel)
theorem s59_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_59 s59_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (4126451666666666666666673851/13367928888888888888888912000:ℚ) b059_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b059_0_check (4126451666666666666666673851/13367928888888888888888912000:ℚ) (308682945650352551/1000000000000000000:ℚ) (665999920415812807/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b059_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s59_2 (s59_2.height - b059_0.claim) (by decide +kernel)
  · exact main_price (g := (308682945650352551/1000000000000000000:ℚ)) (d := (665999920415812807/500000000000000000:ℚ)) (by decide +kernel) (b059_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s60_0 := Q4.job00_60.block.steps[0]'(by decide +kernel)
theorem s60_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_60 s60_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (145913818333333333333333587511/481245440000000000000000832000:ℚ) b060_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b060_0_check (145913818333333333333333587511/481245440000000000000000832000:ℚ) (1516002087555711/5000000000000000:ℚ) (83249986270768697/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b060_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s60_0 (s60_0.height - b060_0.claim) (by decide +kernel)
  · exact main_price (g := (1516002087555711/5000000000000000:ℚ)) (d := (83249986270768697/62500000000000000:ℚ)) (by decide +kernel) (b060_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s60_1 := Q4.job00_60.block.steps[1]'(by decide +kernel)
theorem s60_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_60 s60_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (145913818333333333333333587511/481245440000000000000000832000:ℚ) b060_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b060_0_check (145913818333333333333333587511/481245440000000000000000832000:ℚ) (1516002087555711/5000000000000000:ℚ) (83249986270768697/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b060_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s60_1 (s60_1.height - b060_0.claim) (by decide +kernel)
  · exact main_price (g := (1516002087555711/5000000000000000:ℚ)) (d := (83249986270768697/62500000000000000:ℚ)) (by decide +kernel) (b060_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s60_2 := Q4.job00_60.block.steps[2]'(by decide +kernel)
theorem s60_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_60 s60_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (145913818333333333333333587511/481245440000000000000000832000:ℚ) b060_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b060_0_check (145913818333333333333333587511/481245440000000000000000832000:ℚ) (1516002087555711/5000000000000000:ℚ) (83249986270768697/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b060_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s60_2 (s60_2.height - b060_0.claim) (by decide +kernel)
  · exact main_price (g := (1516002087555711/5000000000000000:ℚ)) (d := (83249986270768697/62500000000000000:ℚ)) (by decide +kernel) (b060_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s61_0 := Q4.job00_61.block.steps[0]'(by decide +kernel)
theorem s61_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_61 s61_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (73488632333333333333333461393/240622720000000000000000416000:ℚ) b061_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b061_0_check (73488632333333333333333461393/240622720000000000000000416000:ℚ) (152655822208521637/500000000000000000:ℚ) (323560390112606661/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b061_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s61_0 (s61_0.height - b061_0.claim) (by decide +kernel)
  · exact main_price (g := (152655822208521637/500000000000000000:ℚ)) (d := (323560390112606661/250000000000000000:ℚ)) (by decide +kernel) (b061_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s61_1 := Q4.job00_61.block.steps[1]'(by decide +kernel)
theorem s61_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_61 s61_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (73488632333333333333333461393/240622720000000000000000416000:ℚ) b061_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b061_0_check (73488632333333333333333461393/240622720000000000000000416000:ℚ) (152655822208521637/500000000000000000:ℚ) (323560390112606661/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b061_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s61_1 (s61_1.height - b061_0.claim) (by decide +kernel)
  · exact main_price (g := (152655822208521637/500000000000000000:ℚ)) (d := (323560390112606661/250000000000000000:ℚ)) (by decide +kernel) (b061_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s61_2 := Q4.job00_61.block.steps[2]'(by decide +kernel)
theorem s61_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_61 s61_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (73488632333333333333333461393/240622720000000000000000416000:ℚ) b061_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b061_0_check (73488632333333333333333461393/240622720000000000000000416000:ℚ) (152655822208521637/500000000000000000:ℚ) (323560390112606661/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b061_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s61_2 (s61_2.height - b061_0.claim) (by decide +kernel)
  · exact main_price (g := (152655822208521637/500000000000000000:ℚ)) (d := (323560390112606661/250000000000000000:ℚ)) (by decide +kernel) (b061_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s62_0 := Q4.job00_62.block.steps[0]'(by decide +kernel)
theorem s62_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_62 s62_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s62_0 (s62_0.height - b062_0.claim) (by decide +kernel)
  · exact main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s62_1 := Q4.job00_62.block.steps[1]'(by decide +kernel)
theorem s62_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_62 s62_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s62_1 (s62_1.height - b062_0.claim) (by decide +kernel)
  · exact main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s62_2 := Q4.job00_62.block.steps[2]'(by decide +kernel)
theorem s62_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_62 s62_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s62_2 (s62_2.height - b062_0.claim) (by decide +kernel)
  · exact main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s62_3 := Q4.job00_62.block.steps[3]'(by decide +kernel)
theorem s62_3Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_62 s62_3 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s62_3 (s62_3.height - b062_0.claim) (by decide +kernel)
  · exact main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s63_0 := Q4.job00_63.block.steps[0]'(by decide +kernel)
theorem s63_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_63 s63_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (17712547666666666666666697567/60155680000000000000000104000:ℚ) b063_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b063_0_check (17712547666666666666666697567/60155680000000000000000104000:ℚ) (73585712727394289/250000000000000000:ℚ) (80801009717231043/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b063_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s63_0 (s63_0.height - b063_0.claim) (by decide +kernel)
  · exact main_price (g := (73585712727394289/250000000000000000:ℚ)) (d := (80801009717231043/62500000000000000:ℚ)) (by decide +kernel) (b063_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s63_1 := Q4.job00_63.block.steps[1]'(by decide +kernel)
theorem s63_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_63 s63_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (17712547666666666666666697567/60155680000000000000000104000:ℚ) b063_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b063_0_check (17712547666666666666666697567/60155680000000000000000104000:ℚ) (73585712727394289/250000000000000000:ℚ) (80801009717231043/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b063_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s63_1 (s63_1.height - b063_0.claim) (by decide +kernel)
  · exact main_price (g := (73585712727394289/250000000000000000:ℚ)) (d := (80801009717231043/62500000000000000:ℚ)) (by decide +kernel) (b063_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s63_2 := Q4.job00_63.block.steps[2]'(by decide +kernel)
theorem s63_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_63 s63_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (17712547666666666666666697567/60155680000000000000000104000:ℚ) b063_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b063_0_check (17712547666666666666666697567/60155680000000000000000104000:ℚ) (73585712727394289/250000000000000000:ℚ) (80801009717231043/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b063_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s63_2 (s63_2.height - b063_0.claim) (by decide +kernel)
  · exact main_price (g := (73585712727394289/250000000000000000:ℚ)) (d := (80801009717231043/62500000000000000:ℚ)) (by decide +kernel) (b063_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s64_0 := Q4.job00_64.block.steps[0]'(by decide +kernel)
theorem s64_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_64 s64_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (139061939666666666666666909411/481245440000000000000000832000:ℚ) b064_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b064_0_check (139061939666666666666666909411/481245440000000000000000832000:ℚ) (288858345778273739/1000000000000000000:ℚ) (323015567129339463/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b064_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s64_0 (s64_0.height - b064_0.claim) (by decide +kernel)
  · exact main_price (g := (288858345778273739/1000000000000000000:ℚ)) (d := (323015567129339463/250000000000000000:ℚ)) (by decide +kernel) (b064_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s64_1 := Q4.job00_64.block.steps[1]'(by decide +kernel)
theorem s64_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_64 s64_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (139061939666666666666666909411/481245440000000000000000832000:ℚ) b064_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b064_0_check (139061939666666666666666909411/481245440000000000000000832000:ℚ) (288858345778273739/1000000000000000000:ℚ) (323015567129339463/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b064_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s64_1 (s64_1.height - b064_0.claim) (by decide +kernel)
  · exact main_price (g := (288858345778273739/1000000000000000000:ℚ)) (d := (323015567129339463/250000000000000000:ℚ)) (by decide +kernel) (b064_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s64_2 := Q4.job00_64.block.steps[2]'(by decide +kernel)
theorem s64_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_64 s64_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (139061939666666666666666909411/481245440000000000000000832000:ℚ) b064_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b064_0_check (139061939666666666666666909411/481245440000000000000000832000:ℚ) (288858345778273739/1000000000000000000:ℚ) (323015567129339463/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b064_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s64_2 (s64_2.height - b064_0.claim) (by decide +kernel)
  · exact main_price (g := (288858345778273739/1000000000000000000:ℚ)) (d := (323015567129339463/250000000000000000:ℚ)) (by decide +kernel) (b064_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s65_0 := Q4.job00_65.block.steps[0]'(by decide +kernel)
theorem s65_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_65 s65_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (22737249666666666666666706381/80207573333333333333333472000:ℚ) b065_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b065_0_check (22737249666666666666666706381/80207573333333333333333472000:ℚ) (283373762695882999/1000000000000000000:ℚ) (645639377446451733/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b065_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s65_0 (s65_0.height - b065_0.claim) (by decide +kernel)
  · exact main_price (g := (283373762695882999/1000000000000000000:ℚ)) (d := (645639377446451733/500000000000000000:ℚ)) (by decide +kernel) (b065_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s65_1 := Q4.job00_65.block.steps[1]'(by decide +kernel)
theorem s65_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_65 s65_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (22737249666666666666666706381/80207573333333333333333472000:ℚ) b065_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b065_0_check (22737249666666666666666706381/80207573333333333333333472000:ℚ) (283373762695882999/1000000000000000000:ℚ) (645639377446451733/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b065_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s65_1 (s65_1.height - b065_0.claim) (by decide +kernel)
  · exact main_price (g := (283373762695882999/1000000000000000000:ℚ)) (d := (645639377446451733/500000000000000000:ℚ)) (by decide +kernel) (b065_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s65_2 := Q4.job00_65.block.steps[2]'(by decide +kernel)
theorem s65_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_65 s65_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (22737249666666666666666706381/80207573333333333333333472000:ℚ) b065_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b065_0_check (22737249666666666666666706381/80207573333333333333333472000:ℚ) (283373762695882999/1000000000000000000:ℚ) (645639377446451733/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b065_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s65_2 (s65_2.height - b065_0.claim) (by decide +kernel)
  · exact main_price (g := (283373762695882999/1000000000000000000:ℚ)) (d := (645639377446451733/500000000000000000:ℚ)) (by decide +kernel) (b065_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s66_0 := Q4.job00_66.block.steps[0]'(by decide +kernel)
theorem s66_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_66 s66_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (3640825090090090090090096453/13006633513513513513513536000:ℚ) b066_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b066_0_check (3640825090090090090090096453/13006633513513513513513536000:ℚ) (69937891937271021/250000000000000000:ℚ) (256052223475106183/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b066_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s66_0 (s66_0.height - b066_0.claim) (by decide +kernel)
  · exact main_price (g := (69937891937271021/250000000000000000:ℚ)) (d := (256052223475106183/200000000000000000:ℚ)) (by decide +kernel) (b066_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s66_1 := Q4.job00_66.block.steps[1]'(by decide +kernel)
theorem s66_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_66 s66_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (3640825090090090090090096453/13006633513513513513513536000:ℚ) b066_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b066_0_check (3640825090090090090090096453/13006633513513513513513536000:ℚ) (69937891937271021/250000000000000000:ℚ) (256052223475106183/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b066_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s66_1 (s66_1.height - b066_0.claim) (by decide +kernel)
  · exact main_price (g := (69937891937271021/250000000000000000:ℚ)) (d := (256052223475106183/200000000000000000:ℚ)) (by decide +kernel) (b066_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s66_2 := Q4.job00_66.block.steps[2]'(by decide +kernel)
theorem s66_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_66 s66_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (3640825090090090090090096453/13006633513513513513513536000:ℚ) b066_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b066_0_check (3640825090090090090090096453/13006633513513513513513536000:ℚ) (69937891937271021/250000000000000000:ℚ) (256052223475106183/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b066_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s66_2 (s66_2.height - b066_0.claim) (by decide +kernel)
  · exact main_price (g := (69937891937271021/250000000000000000:ℚ)) (d := (256052223475106183/200000000000000000:ℚ)) (by decide +kernel) (b066_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s67_0 := Q4.job00_67.block.steps[0]'(by decide +kernel)
theorem s67_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_67 s67_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s67_0 (s67_0.height - b067_0.claim) (by decide +kernel)
  · exact main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s67_1 := Q4.job00_67.block.steps[1]'(by decide +kernel)
theorem s67_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_67 s67_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s67_1 (s67_1.height - b067_0.claim) (by decide +kernel)
  · exact main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s67_2 := Q4.job00_67.block.steps[2]'(by decide +kernel)
theorem s67_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_67 s67_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s67_2 (s67_2.height - b067_0.claim) (by decide +kernel)
  · exact main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s67_3 := Q4.job00_67.block.steps[3]'(by decide +kernel)
theorem s67_3Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_67 s67_3 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s67_3 (s67_3.height - b067_0.claim) (by decide +kernel)
  · exact main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s68_0 := Q4.job00_68.block.steps[0]'(by decide +kernel)
theorem s68_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_68 s68_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1620797395061728395061731231/5941301728395061728395072000:ℚ) b068_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b068_0_check (1620797395061728395061731231/5941301728395061728395072000:ℚ) (17028636955842997/62500000000000000:ℚ) (628548697602840743/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b068_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s68_0 (s68_0.height - b068_0.claim) (by decide +kernel)
  · exact main_price (g := (17028636955842997/62500000000000000:ℚ)) (d := (628548697602840743/500000000000000000:ℚ)) (by decide +kernel) (b068_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s68_1 := Q4.job00_68.block.steps[1]'(by decide +kernel)
theorem s68_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_68 s68_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1620797395061728395061731231/5941301728395061728395072000:ℚ) b068_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b068_0_check (1620797395061728395061731231/5941301728395061728395072000:ℚ) (17028636955842997/62500000000000000:ℚ) (628548697602840743/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b068_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s68_1 (s68_1.height - b068_0.claim) (by decide +kernel)
  · exact main_price (g := (17028636955842997/62500000000000000:ℚ)) (d := (628548697602840743/500000000000000000:ℚ)) (by decide +kernel) (b068_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s68_2 := Q4.job00_68.block.steps[2]'(by decide +kernel)
theorem s68_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_68 s68_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1620797395061728395061731231/5941301728395061728395072000:ℚ) b068_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b068_0_check (1620797395061728395061731231/5941301728395061728395072000:ℚ) (17028636955842997/62500000000000000:ℚ) (628548697602840743/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b068_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s68_2 (s68_2.height - b068_0.claim) (by decide +kernel)
  · exact main_price (g := (17028636955842997/62500000000000000:ℚ)) (d := (628548697602840743/500000000000000000:ℚ)) (by decide +kernel) (b068_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s69_0 := Q4.job00_69.block.steps[0]'(by decide +kernel)
theorem s69_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_69 s69_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (64554441666666666666666779693/240622720000000000000000416000:ℚ) b069_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b069_0_check (64554441666666666666666779693/240622720000000000000000416000:ℚ) (267878492112712447/1000000000000000000:ℚ) (156275774687974959/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b069_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s69_0 (s69_0.height - b069_0.claim) (by decide +kernel)
  · exact main_price (g := (267878492112712447/1000000000000000000:ℚ)) (d := (156275774687974959/125000000000000000:ℚ)) (by decide +kernel) (b069_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s69_1 := Q4.job00_69.block.steps[1]'(by decide +kernel)
theorem s69_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_69 s69_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (64554441666666666666666779693/240622720000000000000000416000:ℚ) b069_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b069_0_check (64554441666666666666666779693/240622720000000000000000416000:ℚ) (267878492112712447/1000000000000000000:ℚ) (156275774687974959/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b069_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s69_1 (s69_1.height - b069_0.claim) (by decide +kernel)
  · exact main_price (g := (267878492112712447/1000000000000000000:ℚ)) (d := (156275774687974959/125000000000000000:ℚ)) (by decide +kernel) (b069_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s69_2 := Q4.job00_69.block.steps[2]'(by decide +kernel)
theorem s69_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_69 s69_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (64554441666666666666666779693/240622720000000000000000416000:ℚ) b069_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b069_0_check (64554441666666666666666779693/240622720000000000000000416000:ℚ) (267878492112712447/1000000000000000000:ℚ) (156275774687974959/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b069_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s69_2 (s69_2.height - b069_0.claim) (by decide +kernel)
  · exact main_price (g := (267878492112712447/1000000000000000000:ℚ)) (d := (156275774687974959/125000000000000000:ℚ)) (by decide +kernel) (b069_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s70_0 := Q4.job00_70.block.steps[0]'(by decide +kernel)
theorem s70_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_70 s70_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s70_0 (s70_0.height - b070_0.claim) (by decide +kernel)
  · exact main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s70_1 := Q4.job00_70.block.steps[1]'(by decide +kernel)
theorem s70_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_70 s70_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s70_1 (s70_1.height - b070_0.claim) (by decide +kernel)
  · exact main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s70_2 := Q4.job00_70.block.steps[2]'(by decide +kernel)
theorem s70_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_70 s70_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s70_2 (s70_2.height - b070_0.claim) (by decide +kernel)
  · exact main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s70_3 := Q4.job00_70.block.steps[3]'(by decide +kernel)
theorem s70_3Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_70 s70_3 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s70_3 (s70_3.height - b070_0.claim) (by decide +kernel)
  · exact main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s71_0 := Q4.job00_71.block.steps[0]'(by decide +kernel)
theorem s71_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_71 s71_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (36809123666666666666666731219/142591241481481481481481728000:ℚ) b071_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b071_0_check (36809123666666666666666731219/142591241481481481481481728000:ℚ) (257536734295219829/1000000000000000000:ℚ) (614638395644111873/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b071_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s71_0 (s71_0.height - b071_0.claim) (by decide +kernel)
  · exact main_price (g := (257536734295219829/1000000000000000000:ℚ)) (d := (614638395644111873/500000000000000000:ℚ)) (by decide +kernel) (b071_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s71_1 := Q4.job00_71.block.steps[1]'(by decide +kernel)
theorem s71_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_71 s71_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (36809123666666666666666731219/142591241481481481481481728000:ℚ) b071_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b071_0_check (36809123666666666666666731219/142591241481481481481481728000:ℚ) (257536734295219829/1000000000000000000:ℚ) (614638395644111873/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b071_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s71_1 (s71_1.height - b071_0.claim) (by decide +kernel)
  · exact main_price (g := (257536734295219829/1000000000000000000:ℚ)) (d := (614638395644111873/500000000000000000:ℚ)) (by decide +kernel) (b071_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s71_2 := Q4.job00_71.block.steps[2]'(by decide +kernel)
theorem s71_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_71 s71_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (36809123666666666666666731219/142591241481481481481481728000:ℚ) b071_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b071_0_check (36809123666666666666666731219/142591241481481481481481728000:ℚ) (257536734295219829/1000000000000000000:ℚ) (614638395644111873/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b071_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s71_2 (s71_2.height - b071_0.claim) (by decide +kernel)
  · exact main_price (g := (257536734295219829/1000000000000000000:ℚ)) (d := (614638395644111873/500000000000000000:ℚ)) (by decide +kernel) (b071_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s105_0 := Q4.job00_105.block.steps[0]'(by decide +kernel)
theorem s105_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_105 s105_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (9946746128205128205128223119/74037760000000000000000128000:ℚ) b105_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b105_0_check (9946746128205128205128223119/74037760000000000000000128000:ℚ) (16786334198814147/125000000000000000:ℚ) (1284560405322167529/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b105_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s105_0 (s105_0.height - b105_0.claim) (by decide +kernel)
  · exact main_price (g := (16786334198814147/125000000000000000:ℚ)) (d := (1284560405322167529/1000000000000000000:ℚ)) (by decide +kernel) (b105_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s105_1 := Q4.job00_105.block.steps[1]'(by decide +kernel)
theorem s105_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_105 s105_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (9946746128205128205128223119/74037760000000000000000128000:ℚ) b105_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b105_0_check (9946746128205128205128223119/74037760000000000000000128000:ℚ) (16786334198814147/125000000000000000:ℚ) (1284560405322167529/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b105_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s105_1 (s105_1.height - b105_0.claim) (by decide +kernel)
  · exact main_price (g := (16786334198814147/125000000000000000:ℚ)) (d := (1284560405322167529/1000000000000000000:ℚ)) (by decide +kernel) (b105_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s105_2 := Q4.job00_105.block.steps[2]'(by decide +kernel)
theorem s105_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_105 s105_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (9946746128205128205128223119/74037760000000000000000128000:ℚ) b105_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b105_0_check (9946746128205128205128223119/74037760000000000000000128000:ℚ) (16786334198814147/125000000000000000:ℚ) (1284560405322167529/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b105_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s105_2 (s105_2.height - b105_0.claim) (by decide +kernel)
  · exact main_price (g := (16786334198814147/125000000000000000:ℚ)) (d := (1284560405322167529/1000000000000000000:ℚ)) (by decide +kernel) (b105_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s106_0 := Q4.job00_106.block.steps[0]'(by decide +kernel)
theorem s106_0Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_106 s106_0 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (124030816333333333333333558297/962490880000000000000001664000:ℚ) b106_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b106_0_check (124030816333333333333333558297/962490880000000000000001664000:ℚ) (128805122755414239/1000000000000000000:ℚ) (320619497560519997/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b106_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s106_0 (s106_0.height - b106_0.claim) (by decide +kernel)
  · exact main_price (g := (128805122755414239/1000000000000000000:ℚ)) (d := (320619497560519997/250000000000000000:ℚ)) (by decide +kernel) (b106_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s106_1 := Q4.job00_106.block.steps[1]'(by decide +kernel)
theorem s106_1Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_106 s106_1 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (124030816333333333333333558297/962490880000000000000001664000:ℚ) b106_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b106_0_check (124030816333333333333333558297/962490880000000000000001664000:ℚ) (128805122755414239/1000000000000000000:ℚ) (320619497560519997/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b106_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s106_1 (s106_1.height - b106_0.claim) (by decide +kernel)
  · exact main_price (g := (128805122755414239/1000000000000000000:ℚ)) (d := (320619497560519997/250000000000000000:ℚ)) (by decide +kernel) (b106_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def s106_2 := Q4.job00_106.block.steps[2]'(by decide +kernel)
theorem s106_2Paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r Q4.job00_106 s106_2 := by
  apply G28.squareCell_price H25.squareAPI r _ _ (124030816333333333333333558297/962490880000000000000001664000:ℚ) b106_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1)
    delta_ok
  apply Q7.squareTariff_of_pairs pe b106_0_check (124030816333333333333333558297/962490880000000000000001664000:ℚ) (128805122755414239/1000000000000000000:ℚ) (320619497560519997/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b106_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) s106_2 (s106_2.height - b106_0.claim) (by decide +kernel)
  · exact main_price (g := (128805122755414239/1000000000000000000:ℚ)) (d := (320619497560519997/250000000000000000:ℚ)) (by decide +kernel) (b106_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
def covered : List (ℕ × ℕ) := [(33,0), (34,0), (35,0), (35,1), (36,0), (37,0), (38,0), (38,1), (39,0), (40,0), (41,0), (42,0), (42,1), (43,0), (44,0), (45,0), (46,0), (46,1), (47,0), (48,0), (48,1), (49,0), (49,1), (52,0), (52,1), (52,2), (52,3), (53,0), (53,1), (53,2), (54,0), (54,1), (54,2), (55,0), (55,1), (55,2), (56,0), (56,1), (56,2), (57,0), (57,1), (57,2), (57,3), (58,0), (58,1), (58,2), (59,0), (59,1), (59,2), (60,0), (60,1), (60,2), (61,0), (61,1), (61,2), (62,0), (62,1), (62,2), (62,3), (63,0), (63,1), (63,2), (64,0), (64,1), (64,2), (65,0), (65,1), (65,2), (66,0), (66,1), (66,2), (67,0), (67,1), (67,2), (67,3), (68,0), (68,1), (68,2), (69,0), (69,1), (69,2), (70,0), (70,1), (70,2), (70,3), (71,0), (71,1), (71,2), (105,0), (105,1), (105,2), (106,0), (106,1), (106,2)]
theorem count : covered.length = 94 ∧ covered.Nodup := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (j k : ℕ) (h : (j,k) ∈ covered) :
    ∃ b e, Q4.plan00.jobs[j]? = some b ∧ b.block.steps[k]? = some e ∧ PrimeHeightJob r b e := by
  simp only [covered,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨Q4.job00_33, s33_0, rfl, rfl, s33_0Paid pe⟩
  · exact ⟨Q4.job00_34, s34_0, rfl, rfl, s34_0Paid pe⟩
  · exact ⟨Q4.job00_35, s35_0, rfl, rfl, s35_0Paid pe⟩
  · exact ⟨Q4.job00_35, s35_1, rfl, rfl, s35_1Paid pe⟩
  · exact ⟨Q4.job00_36, s36_0, rfl, rfl, s36_0Paid pe⟩
  · exact ⟨Q4.job00_37, s37_0, rfl, rfl, s37_0Paid pe⟩
  · exact ⟨Q4.job00_38, s38_0, rfl, rfl, s38_0Paid pe⟩
  · exact ⟨Q4.job00_38, s38_1, rfl, rfl, s38_1Paid pe⟩
  · exact ⟨Q4.job00_39, s39_0, rfl, rfl, s39_0Paid pe⟩
  · exact ⟨Q4.job00_40, s40_0, rfl, rfl, s40_0Paid pe⟩
  · exact ⟨Q4.job00_41, s41_0, rfl, rfl, s41_0Paid pe⟩
  · exact ⟨Q4.job00_42, s42_0, rfl, rfl, s42_0Paid pe⟩
  · exact ⟨Q4.job00_42, s42_1, rfl, rfl, s42_1Paid pe⟩
  · exact ⟨Q4.job00_43, s43_0, rfl, rfl, s43_0Paid pe⟩
  · exact ⟨Q4.job00_44, s44_0, rfl, rfl, s44_0Paid pe⟩
  · exact ⟨Q4.job00_45, s45_0, rfl, rfl, s45_0Paid pe⟩
  · exact ⟨Q4.job00_46, s46_0, rfl, rfl, s46_0Paid pe⟩
  · exact ⟨Q4.job00_46, s46_1, rfl, rfl, s46_1Paid pe⟩
  · exact ⟨Q4.job00_47, s47_0, rfl, rfl, s47_0Paid pe⟩
  · exact ⟨Q4.job00_48, s48_0, rfl, rfl, s48_0Paid pe⟩
  · exact ⟨Q4.job00_48, s48_1, rfl, rfl, s48_1Paid pe⟩
  · exact ⟨Q4.job00_49, s49_0, rfl, rfl, s49_0Paid pe⟩
  · exact ⟨Q4.job00_49, s49_1, rfl, rfl, s49_1Paid pe⟩
  · exact ⟨Q4.job00_52, s52_0, rfl, rfl, s52_0Paid pe⟩
  · exact ⟨Q4.job00_52, s52_1, rfl, rfl, s52_1Paid pe⟩
  · exact ⟨Q4.job00_52, s52_2, rfl, rfl, s52_2Paid pe⟩
  · exact ⟨Q4.job00_52, s52_3, rfl, rfl, s52_3Paid pe⟩
  · exact ⟨Q4.job00_53, s53_0, rfl, rfl, s53_0Paid pe⟩
  · exact ⟨Q4.job00_53, s53_1, rfl, rfl, s53_1Paid pe⟩
  · exact ⟨Q4.job00_53, s53_2, rfl, rfl, s53_2Paid pe⟩
  · exact ⟨Q4.job00_54, s54_0, rfl, rfl, s54_0Paid pe⟩
  · exact ⟨Q4.job00_54, s54_1, rfl, rfl, s54_1Paid pe⟩
  · exact ⟨Q4.job00_54, s54_2, rfl, rfl, s54_2Paid pe⟩
  · exact ⟨Q4.job00_55, s55_0, rfl, rfl, s55_0Paid pe⟩
  · exact ⟨Q4.job00_55, s55_1, rfl, rfl, s55_1Paid pe⟩
  · exact ⟨Q4.job00_55, s55_2, rfl, rfl, s55_2Paid pe⟩
  · exact ⟨Q4.job00_56, s56_0, rfl, rfl, s56_0Paid pe⟩
  · exact ⟨Q4.job00_56, s56_1, rfl, rfl, s56_1Paid pe⟩
  · exact ⟨Q4.job00_56, s56_2, rfl, rfl, s56_2Paid pe⟩
  · exact ⟨Q4.job00_57, s57_0, rfl, rfl, s57_0Paid pe⟩
  · exact ⟨Q4.job00_57, s57_1, rfl, rfl, s57_1Paid pe⟩
  · exact ⟨Q4.job00_57, s57_2, rfl, rfl, s57_2Paid pe⟩
  · exact ⟨Q4.job00_57, s57_3, rfl, rfl, s57_3Paid pe⟩
  · exact ⟨Q4.job00_58, s58_0, rfl, rfl, s58_0Paid pe⟩
  · exact ⟨Q4.job00_58, s58_1, rfl, rfl, s58_1Paid pe⟩
  · exact ⟨Q4.job00_58, s58_2, rfl, rfl, s58_2Paid pe⟩
  · exact ⟨Q4.job00_59, s59_0, rfl, rfl, s59_0Paid pe⟩
  · exact ⟨Q4.job00_59, s59_1, rfl, rfl, s59_1Paid pe⟩
  · exact ⟨Q4.job00_59, s59_2, rfl, rfl, s59_2Paid pe⟩
  · exact ⟨Q4.job00_60, s60_0, rfl, rfl, s60_0Paid pe⟩
  · exact ⟨Q4.job00_60, s60_1, rfl, rfl, s60_1Paid pe⟩
  · exact ⟨Q4.job00_60, s60_2, rfl, rfl, s60_2Paid pe⟩
  · exact ⟨Q4.job00_61, s61_0, rfl, rfl, s61_0Paid pe⟩
  · exact ⟨Q4.job00_61, s61_1, rfl, rfl, s61_1Paid pe⟩
  · exact ⟨Q4.job00_61, s61_2, rfl, rfl, s61_2Paid pe⟩
  · exact ⟨Q4.job00_62, s62_0, rfl, rfl, s62_0Paid pe⟩
  · exact ⟨Q4.job00_62, s62_1, rfl, rfl, s62_1Paid pe⟩
  · exact ⟨Q4.job00_62, s62_2, rfl, rfl, s62_2Paid pe⟩
  · exact ⟨Q4.job00_62, s62_3, rfl, rfl, s62_3Paid pe⟩
  · exact ⟨Q4.job00_63, s63_0, rfl, rfl, s63_0Paid pe⟩
  · exact ⟨Q4.job00_63, s63_1, rfl, rfl, s63_1Paid pe⟩
  · exact ⟨Q4.job00_63, s63_2, rfl, rfl, s63_2Paid pe⟩
  · exact ⟨Q4.job00_64, s64_0, rfl, rfl, s64_0Paid pe⟩
  · exact ⟨Q4.job00_64, s64_1, rfl, rfl, s64_1Paid pe⟩
  · exact ⟨Q4.job00_64, s64_2, rfl, rfl, s64_2Paid pe⟩
  · exact ⟨Q4.job00_65, s65_0, rfl, rfl, s65_0Paid pe⟩
  · exact ⟨Q4.job00_65, s65_1, rfl, rfl, s65_1Paid pe⟩
  · exact ⟨Q4.job00_65, s65_2, rfl, rfl, s65_2Paid pe⟩
  · exact ⟨Q4.job00_66, s66_0, rfl, rfl, s66_0Paid pe⟩
  · exact ⟨Q4.job00_66, s66_1, rfl, rfl, s66_1Paid pe⟩
  · exact ⟨Q4.job00_66, s66_2, rfl, rfl, s66_2Paid pe⟩
  · exact ⟨Q4.job00_67, s67_0, rfl, rfl, s67_0Paid pe⟩
  · exact ⟨Q4.job00_67, s67_1, rfl, rfl, s67_1Paid pe⟩
  · exact ⟨Q4.job00_67, s67_2, rfl, rfl, s67_2Paid pe⟩
  · exact ⟨Q4.job00_67, s67_3, rfl, rfl, s67_3Paid pe⟩
  · exact ⟨Q4.job00_68, s68_0, rfl, rfl, s68_0Paid pe⟩
  · exact ⟨Q4.job00_68, s68_1, rfl, rfl, s68_1Paid pe⟩
  · exact ⟨Q4.job00_68, s68_2, rfl, rfl, s68_2Paid pe⟩
  · exact ⟨Q4.job00_69, s69_0, rfl, rfl, s69_0Paid pe⟩
  · exact ⟨Q4.job00_69, s69_1, rfl, rfl, s69_1Paid pe⟩
  · exact ⟨Q4.job00_69, s69_2, rfl, rfl, s69_2Paid pe⟩
  · exact ⟨Q4.job00_70, s70_0, rfl, rfl, s70_0Paid pe⟩
  · exact ⟨Q4.job00_70, s70_1, rfl, rfl, s70_1Paid pe⟩
  · exact ⟨Q4.job00_70, s70_2, rfl, rfl, s70_2Paid pe⟩
  · exact ⟨Q4.job00_70, s70_3, rfl, rfl, s70_3Paid pe⟩
  · exact ⟨Q4.job00_71, s71_0, rfl, rfl, s71_0Paid pe⟩
  · exact ⟨Q4.job00_71, s71_1, rfl, rfl, s71_1Paid pe⟩
  · exact ⟨Q4.job00_71, s71_2, rfl, rfl, s71_2Paid pe⟩
  · exact ⟨Q4.job00_105, s105_0, rfl, rfl, s105_0Paid pe⟩
  · exact ⟨Q4.job00_105, s105_1, rfl, rfl, s105_1Paid pe⟩
  · exact ⟨Q4.job00_105, s105_2, rfl, rfl, s105_2Paid pe⟩
  · exact ⟨Q4.job00_106, s106_0, rfl, rfl, s106_0Paid pe⟩
  · exact ⟨Q4.job00_106, s106_1, rfl, rfl, s106_1Paid pe⟩
  · exact ⟨Q4.job00_106, s106_2, rfl, rfl, s106_2Paid pe⟩
#print axioms paid
end
end K1Square
