import RepricedData
namespace K1Repriced
open LegendreP2.Skeleton LegendreP2.Proofs Q7 Q7.Row00 H25 G28
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
theorem step15_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job15 step15_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (358811776333333333333333954297/962490880000000000000001664000:ℚ) b015_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b015_0_check (358811776333333333333333954297/962490880000000000000001664000:ℚ) (164799023573523921/500000000000000000:ℚ) (111494977587711233/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b015_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step15_0 (step15_0.height - b015_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164799023573523921/500000000000000000:ℚ)) (d := (111494977587711233/200000000000000000:ℚ)) (by decide +kernel) (b015_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices15 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job15.block.steps) : PrimeHeightJob K1Square.r job15 s := by
  change s ∈ [step15_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step15_0_paid pe
theorem step16_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job16 step16_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1432608663666666666666669146063/3849963520000000000000006656000:ℚ) b016_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b016_0_check (1432608663666666666666669146063/3849963520000000000000006656000:ℚ) (331118836628168489/1000000000000000000:ℚ) (578451598271182839/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b016_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step16_0 (step16_0.height - b016_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (331118836628168489/1000000000000000000:ℚ)) (d := (578451598271182839/1000000000000000000:ℚ)) (by decide +kernel) (b016_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step16_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job16 step16_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1432608663666666666666669146063/3849963520000000000000006656000:ℚ) b016_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b016_0_check (1432608663666666666666669146063/3849963520000000000000006656000:ℚ) (331118836628168489/1000000000000000000:ℚ) (578451598271182839/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b016_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step16_1 (step16_1.height - b016_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (331118836628168489/1000000000000000000:ℚ)) (d := (578451598271182839/1000000000000000000:ℚ)) (by decide +kernel) (b016_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices16 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job16.block.steps) : PrimeHeightJob K1Square.r job16 s := by
  change s ∈ [step16_0, step16_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step16_0_paid pe
  · exact step16_1_paid pe
theorem step17_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job17 step17_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (238328370333333333333333745823/641660586666666666666667776000:ℚ) b017_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b017_0_check (238328370333333333333333745823/641660586666666666666667776000:ℚ) (331680625416531873/1000000000000000000:ℚ) (590222842852026551/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b017_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step17_0 (step17_0.height - b017_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (331680625416531873/1000000000000000000:ℚ)) (d := (590222842852026551/1000000000000000000:ℚ)) (by decide +kernel) (b017_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices17 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job17.block.steps) : PrimeHeightJob K1Square.r job17 s := by
  change s ∈ [step17_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step17_0_paid pe
theorem step18_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job18 step18_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) b018_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b018_0_check (1427331780333333333333335803813/3849963520000000000000006656000:ℚ) (332219017664297481/1000000000000000000:ℚ) (601944205078029511/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b018_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step18_0 (step18_0.height - b018_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (332219017664297481/1000000000000000000:ℚ)) (d := (601944205078029511/1000000000000000000:ℚ)) (by decide +kernel) (b018_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices18 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job18.block.steps) : PrimeHeightJob K1Square.r job18 s := by
  change s ∈ [step18_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step18_0_paid pe
theorem step19_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job19 step19_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (6849487205128205128205140061/18509440000000000000000032000:ℚ) b019_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b019_0_check (6849487205128205128205140061/18509440000000000000000032000:ℚ) (83183563280361791/250000000000000000:ℚ) (613616366705156439/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b019_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step19_0 (step19_0.height - b019_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (83183563280361791/250000000000000000:ℚ)) (d := (613616366705156439/1000000000000000000:ℚ)) (by decide +kernel) (b019_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices19 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job19.block.steps) : PrimeHeightJob K1Square.r job19 s := by
  change s ∈ [step19_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step19_0_paid pe
theorem step20_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job20 step20_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (483890000333333333333334170921/1283321173333333333333335552000:ℚ) b020_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b020_0_check (483890000333333333333334170921/1283321173333333333333335552000:ℚ) (67433187643611579/200000000000000000:ℚ) (297367354660194367/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b020_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step20_0 (step20_0.height - b020_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (67433187643611579/200000000000000000:ℚ)) (d := (297367354660194367/500000000000000000:ℚ)) (by decide +kernel) (b020_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step20_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job20 step20_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (483890000333333333333334170921/1283321173333333333333335552000:ℚ) b020_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b020_0_check (483890000333333333333334170921/1283321173333333333333335552000:ℚ) (67433187643611579/200000000000000000:ℚ) (297367354660194367/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b020_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step20_1 (step20_1.height - b020_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (67433187643611579/200000000000000000:ℚ)) (d := (297367354660194367/500000000000000000:ℚ)) (by decide +kernel) (b020_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices20 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job20.block.steps) : PrimeHeightJob K1Square.r job20 s := by
  change s ∈ [step20_0, step20_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step20_0_paid pe
  · exact step20_1_paid pe
theorem step21_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job21 step21_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (724515779666666666666667920819/1924981760000000000000003328000:ℚ) b021_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b021_0_check (724515779666666666666667920819/1924981760000000000000003328000:ℚ) (168847790398981937/500000000000000000:ℚ) (606254345615439639/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b021_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step21_0 (step21_0.height - b021_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (168847790398981937/500000000000000000:ℚ)) (d := (606254345615439639/1000000000000000000:ℚ)) (by decide +kernel) (b021_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices21 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job21.block.steps) : PrimeHeightJob K1Square.r job21 s := by
  change s ∈ [step21_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step21_0_paid pe
theorem step22_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job22 step22_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1446393117666666666666669170513/3849963520000000000000006656000:ℚ) b022_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b022_0_check (1446393117666666666666669170513/3849963520000000000000006656000:ℚ) (338202514937539883/1000000000000000000:ℚ) (197672495944149/320000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b022_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step22_0 (step22_0.height - b022_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (338202514937539883/1000000000000000000:ℚ)) (d := (197672495944149/320000000000000:ℚ)) (by decide +kernel) (b022_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices22 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job22.block.steps) : PrimeHeightJob K1Square.r job22 s := by
  change s ∈ [step22_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step22_0_paid pe
theorem step23_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job23 step23_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (40104296555555555555555624983/106943431111111111111111296000:ℚ) b023_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b023_0_check (40104296555555555555555624983/106943431111111111111111296000:ℚ) (338686967407082019/1000000000000000000:ℚ) (31457597845478671/50000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b023_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step23_0 (step23_0.height - b023_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (338686967407082019/1000000000000000000:ℚ)) (d := (31457597845478671/50000000000000000:ℚ)) (by decide +kernel) (b023_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices23 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job23.block.steps) : PrimeHeightJob K1Square.r job23 s := by
  change s ∈ [step23_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step23_0_paid pe
theorem step24_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job24 step24_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1441116234333333333333335828263/3849963520000000000000006656000:ℚ) b024_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b024_0_check (1441116234333333333333335828263/3849963520000000000000006656000:ℚ) (84787290270268969/250000000000000000:ℚ) (640531191072630801/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b024_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step24_0 (step24_0.height - b024_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (84787290270268969/250000000000000000:ℚ)) (d := (640531191072630801/1000000000000000000:ℚ)) (by decide +kernel) (b024_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step24_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job24 step24_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1441116234333333333333335828263/3849963520000000000000006656000:ℚ) b024_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b024_0_check (1441116234333333333333335828263/3849963520000000000000006656000:ℚ) (84787290270268969/250000000000000000:ℚ) (640531191072630801/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b024_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step24_1 (step24_1.height - b024_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (84787290270268969/250000000000000000:ℚ)) (d := (640531191072630801/1000000000000000000:ℚ)) (by decide +kernel) (b024_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices24 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job24.block.steps) : PrimeHeightJob K1Square.r job24 s := by
  change s ∈ [step24_0, step24_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step24_0_paid pe
  · exact step24_1_paid pe
theorem step25_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job25 step25_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (719238896333333333333334578569/1924981760000000000000003328000:ℚ) b025_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b025_0_check (719238896333333333333334578569/1924981760000000000000003328000:ℚ) (84897328757038503/250000000000000000:ℚ) (20370777063218703/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b025_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step25_0 (step25_0.height - b025_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (84897328757038503/250000000000000000:ℚ)) (d := (20370777063218703/31250000000000000:ℚ)) (by decide +kernel) (b025_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices25 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job25.block.steps) : PrimeHeightJob K1Square.r job25 s := by
  change s ∈ [step25_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step25_0_paid pe
theorem step26_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job26 step26_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (478613117000000000000000828671/1283321173333333333333335552000:ℚ) b026_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b026_0_check (478613117000000000000000828671/1283321173333333333333335552000:ℚ) (42500955574686299/125000000000000000:ℚ) (132630717043792623/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b026_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step26_0 (step26_0.height - b026_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (42500955574686299/125000000000000000:ℚ)) (d := (132630717043792623/200000000000000000:ℚ)) (by decide +kernel) (b026_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices26 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job26.block.steps) : PrimeHeightJob K1Square.r job26 s := by
  change s ∈ [step26_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step26_0_paid pe
theorem step27_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job27 step27_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (179150113666666666666666976861/481245440000000000000000832000:ℚ) b027_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b027_0_check (179150113666666666666666976861/481245440000000000000000832000:ℚ) (68080872300507799/200000000000000000:ℚ) (168599485526833057/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b027_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step27_0 (step27_0.height - b027_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (68080872300507799/200000000000000000:ℚ)) (d := (168599485526833057/250000000000000000:ℚ)) (by decide +kernel) (b027_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step27_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job27 step27_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (179150113666666666666666976861/481245440000000000000000832000:ℚ) b027_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b027_0_check (179150113666666666666666976861/481245440000000000000000832000:ℚ) (68080872300507799/200000000000000000:ℚ) (168599485526833057/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b027_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step27_1 (step27_1.height - b027_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (68080872300507799/200000000000000000:ℚ)) (d := (168599485526833057/250000000000000000:ℚ)) (by decide +kernel) (b027_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices27 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job27.block.steps) : PrimeHeightJob K1Square.r job27 s := by
  change s ∈ [step27_0, step27_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step27_0_paid pe
  · exact step27_1_paid pe
theorem step28_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job28 step28_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1430562467666666666666669143763/3849963520000000000000006656000:ℚ) b028_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b028_0_check (1430562467666666666666669143763/3849963520000000000000006656000:ℚ) (170389836951282601/500000000000000000:ℚ) (4284990752224233/6250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b028_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step28_0 (step28_0.height - b028_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (170389836951282601/500000000000000000:ℚ)) (d := (4284990752224233/6250000000000000:ℚ)) (by decide +kernel) (b028_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices28 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job28.block.steps) : PrimeHeightJob K1Square.r job28 s := by
  change s ∈ [step28_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step28_0_paid pe
theorem step29_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job29 step29_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (237987337666666666666667078773/641660586666666666666667776000:ℚ) b029_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b029_0_check (237987337666666666666667078773/641660586666666666666667776000:ℚ) (85283446620505647/250000000000000000:ℚ) (696755894079754811/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b029_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step29_0 (step29_0.height - b029_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (85283446620505647/250000000000000000:ℚ)) (d := (696755894079754811/1000000000000000000:ℚ)) (by decide +kernel) (b029_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices29 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job29.block.steps) : PrimeHeightJob K1Square.r job29 s := by
  change s ∈ [step29_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step29_0_paid pe
theorem step30_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job30 step30_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (109637352641025641025641215501/296151040000000000000000512000:ℚ) b030_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b030_0_check (109637352641025641025641215501/296151040000000000000000512000:ℚ) (68293380105472483/200000000000000000:ℚ) (353935314030089069/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b030_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step30_0 (step30_0.height - b030_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (68293380105472483/200000000000000000:ℚ)) (d := (353935314030089069/500000000000000000:ℚ)) (by decide +kernel) (b030_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices30 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job30.block.steps) : PrimeHeightJob K1Square.r job30 s := by
  change s ∈ [step30_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step30_0_paid pe
theorem step31_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job31 step31_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (355661785666666666666667282597/962490880000000000000001664000:ℚ) b031_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b031_0_check (355661785666666666666667282597/962490880000000000000001664000:ℚ) (341779214002181041/1000000000000000000:ℚ) (718943277958864439/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b031_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step31_0 (step31_0.height - b031_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (341779214002181041/1000000000000000000:ℚ)) (d := (718943277958864439/1000000000000000000:ℚ)) (by decide +kernel) (b031_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step31_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job31 step31_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (355661785666666666666667282597/962490880000000000000001664000:ℚ) b031_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b031_0_check (355661785666666666666667282597/962490880000000000000001664000:ℚ) (341779214002181041/1000000000000000000:ℚ) (718943277958864439/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b031_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step31_1 (step31_1.height - b031_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (341779214002181041/1000000000000000000:ℚ)) (d := (718943277958864439/1000000000000000000:ℚ)) (by decide +kernel) (b031_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices31 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job31.block.steps) : PrimeHeightJob K1Square.r job31 s := by
  change s ∈ [step31_0, step31_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step31_0_paid pe
  · exact step31_1_paid pe
theorem step32_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job32 step32_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (157778744555555555555555828807/427773724444444444444445184000:ℚ) b032_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b032_0_check (157778744555555555555555828807/427773724444444444444445184000:ℚ) (171035460809721471/500000000000000000:ℚ) (729974390523137213/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b032_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step32_0 (step32_0.height - b032_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (171035460809721471/500000000000000000:ℚ)) (d := (729974390523137213/1000000000000000000:ℚ)) (by decide +kernel) (b032_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices32 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job32.block.steps) : PrimeHeightJob K1Square.r job32 s := by
  change s ∈ [step32_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step32_0_paid pe
theorem step33_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job33 step33_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (708685129666666666666667894069/1924981760000000000000003328000:ℚ) b033_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b033_0_check (708685129666666666666667894069/1924981760000000000000003328000:ℚ) (13693688596517741/40000000000000000:ℚ) (740964503790262561/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b033_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step33_0 (step33_0.height - b033_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (13693688596517741/40000000000000000:ℚ)) (d := (740964503790262561/1000000000000000000:ℚ)) (by decide +kernel) (b033_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices33 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job33.block.steps) : PrimeHeightJob K1Square.r job33 s := by
  change s ∈ [step33_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step33_0_paid pe
theorem step34_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job34 step34_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1414731817666666666666669117013/3849963520000000000000006656000:ℚ) b034_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b034_0_check (1414731817666666666666669117013/3849963520000000000000006656000:ℚ) (171296641152677251/500000000000000000:ℚ) (150382829456061429/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b034_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step34_0 (step34_0.height - b034_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (171296641152677251/500000000000000000:ℚ)) (d := (150382829456061429/200000000000000000:ℚ)) (by decide +kernel) (b034_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices34 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job34.block.steps) : PrimeHeightJob K1Square.r job34 s := by
  change s ∈ [step34_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step34_0_paid pe
theorem step35_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job35 step35_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (7354653000000000000000012739/20051893333333333333333368000:ℚ) b035_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b035_0_check (7354653000000000000000012739/20051893333333333333333368000:ℚ) (171412154588278521/500000000000000000:ℚ) (762823842192318637/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b035_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step35_0 (step35_0.height - b035_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (171412154588278521/500000000000000000:ℚ)) (d := (762823842192318637/1000000000000000000:ℚ)) (by decide +kernel) (b035_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step35_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job35 step35_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (7354653000000000000000012739/20051893333333333333333368000:ℚ) b035_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b035_0_check (7354653000000000000000012739/20051893333333333333333368000:ℚ) (171412154588278521/500000000000000000:ℚ) (762823842192318637/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b035_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step35_1 (step35_1.height - b035_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (171412154588278521/500000000000000000:ℚ)) (d := (762823842192318637/1000000000000000000:ℚ)) (by decide +kernel) (b035_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices35 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job35.block.steps) : PrimeHeightJob K1Square.r job35 s := by
  change s ∈ [step35_0, step35_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step35_0_paid pe
  · exact step35_1_paid pe
theorem step36_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job36 step36_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1409454934333333333333335774763/3849963520000000000000006656000:ℚ) b036_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b036_0_check (1409454934333333333333335774763/3849963520000000000000006656000:ℚ) (343035477926647319/1000000000000000000:ℚ) (15473882031623423/20000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b036_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step36_0 (step36_0.height - b036_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (343035477926647319/1000000000000000000:ℚ)) (d := (15473882031623423/20000000000000000:ℚ)) (by decide +kernel) (b036_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices36 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job36.block.steps) : PrimeHeightJob K1Square.r job36 s := by
  change s ∈ [step36_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step36_0_paid pe
theorem step37_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job37 step37_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (703408246333333333333334551819/1924981760000000000000003328000:ℚ) b037_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b037_0_check (703408246333333333333334551819/1924981760000000000000003328000:ℚ) (171613484020666243/500000000000000000:ℚ) (392262715273040883/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b037_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step37_0 (step37_0.height - b037_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (171613484020666243/500000000000000000:ℚ)) (d := (392262715273040883/500000000000000000:ℚ)) (by decide +kernel) (b037_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices37 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job37.block.steps) : PrimeHeightJob K1Square.r job37 s := by
  change s ∈ [step37_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step37_0_paid pe
theorem step38_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job38 step38_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (468059350333333333333334144171/1283321173333333333333335552000:ℚ) b038_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b038_0_check (468059350333333333333334144171/1283321173333333333333335552000:ℚ) (343398956152403537/1000000000000000000:ℚ) (198829581600318609/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b038_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step38_0 (step38_0.height - b038_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (343398956152403537/1000000000000000000:ℚ)) (d := (198829581600318609/250000000000000000:ℚ)) (by decide +kernel) (b038_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step38_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job38 step38_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (468059350333333333333334144171/1283321173333333333333335552000:ℚ) b038_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b038_0_check (468059350333333333333334144171/1283321173333333333333335552000:ℚ) (343398956152403537/1000000000000000000:ℚ) (198829581600318609/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b038_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step38_1 (step38_1.height - b038_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (343398956152403537/1000000000000000000:ℚ)) (d := (198829581600318609/250000000000000000:ℚ)) (by decide +kernel) (b038_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices38 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job38.block.steps) : PrimeHeightJob K1Square.r job38 s := by
  change s ∈ [step38_0, step38_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step38_0_paid pe
  · exact step38_1_paid pe
theorem step39_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job39 step39_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (9469862225225225225225241631/26013267027027027027027072000:ℚ) b039_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b039_0_check (9469862225225225225225241631/26013267027027027027027072000:ℚ) (171775808049582879/500000000000000000:ℚ) (80607327885246393/100000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b039_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step39_0 (step39_0.height - b039_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (171775808049582879/500000000000000000:ℚ)) (d := (80607327885246393/100000000000000000:ℚ)) (by decide +kernel) (b039_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices39 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job39.block.steps) : PrimeHeightJob K1Square.r job39 s := by
  change s ∈ [step39_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step39_0_paid pe
theorem step40_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job40 step40_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1398901167666666666666669090263/3849963520000000000000006656000:ℚ) b040_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b040_0_check (1398901167666666666666669090263/3849963520000000000000006656000:ℚ) (42960639873076171/125000000000000000:ℚ) (163358154030782457/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b040_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step40_0 (step40_0.height - b040_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (42960639873076171/125000000000000000:ℚ)) (d := (163358154030782457/200000000000000000:ℚ)) (by decide +kernel) (b040_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices40 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job40.block.steps) : PrimeHeightJob K1Square.r job40 s := by
  change s ∈ [step40_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step40_0_paid pe
theorem step41_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job41 step41_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (8618905716049382716049397649/23765206913580246913580288000:ℚ) b041_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b041_0_check (8618905716049382716049397649/23765206913580246913580288000:ℚ) (10743738538577339/31250000000000000:ℚ) (413735637639539067/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b041_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step41_0 (step41_0.height - b041_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (10743738538577339/31250000000000000:ℚ)) (d := (413735637639539067/500000000000000000:ℚ)) (by decide +kernel) (b041_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices41 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job41.block.steps) : PrimeHeightJob K1Square.r job41 s := by
  change s ∈ [step41_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step41_0_paid pe
theorem step42_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job42 step42_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) b042_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b042_0_check (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) (343895324651874081/1000000000000000000:ℚ) (419057631037516717/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b042_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step42_0 (step42_0.height - b042_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (343895324651874081/1000000000000000000:ℚ)) (d := (419057631037516717/500000000000000000:ℚ)) (by decide +kernel) (b042_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step42_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job42 step42_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) b042_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b042_0_check (1393624284333333333333335748013/3849963520000000000000006656000:ℚ) (343895324651874081/1000000000000000000:ℚ) (419057631037516717/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b042_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step42_1 (step42_1.height - b042_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (343895324651874081/1000000000000000000:ℚ)) (d := (419057631037516717/500000000000000000:ℚ)) (by decide +kernel) (b042_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices42 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job42.block.steps) : PrimeHeightJob K1Square.r job42 s := by
  change s ∈ [step42_0, step42_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step42_0_paid pe
  · exact step42_1_paid pe
theorem step43_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job43 step43_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (13374863871794871794871818047/37018880000000000000000064000:ℚ) b043_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b043_0_check (13374863871794871794871818047/37018880000000000000000064000:ℚ) (171986178235479791/500000000000000000:ℚ) (169744638282947539/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b043_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step43_0 (step43_0.height - b043_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (171986178235479791/500000000000000000:ℚ)) (d := (169744638282947539/200000000000000000:ℚ)) (by decide +kernel) (b043_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices43 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job43.block.steps) : PrimeHeightJob K1Square.r job43 s := by
  change s ∈ [step43_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step43_0_paid pe
theorem step44_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job44 step44_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (462782467000000000000000801921/1283321173333333333333335552000:ℚ) b044_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b044_0_check (462782467000000000000000801921/1283321173333333333333335552000:ℚ) (344030889409971577/1000000000000000000:ℚ) (85929551734849457/100000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b044_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step44_0 (step44_0.height - b044_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (344030889409971577/1000000000000000000:ℚ)) (d := (85929551734849457/100000000000000000:ℚ)) (by decide +kernel) (b044_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices44 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job44.block.steps) : PrimeHeightJob K1Square.r job44 s := by
  change s ∈ [step44_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step44_0_paid pe
theorem step45_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job45 step45_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (692854479666666666666667867319/1924981760000000000000003328000:ℚ) b045_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b045_0_check (692854479666666666666667867319/1924981760000000000000003328000:ℚ) (172035540861181669/500000000000000000:ℚ) (173966537449847221/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b045_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step45_0 (step45_0.height - b045_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (172035540861181669/500000000000000000:ℚ)) (d := (173966537449847221/200000000000000000:ℚ)) (by decide +kernel) (b045_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices45 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job45.block.steps) : PrimeHeightJob K1Square.r job45 s := by
  change s ∈ [step45_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step45_0_paid pe
theorem step46_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job46 step46_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) b046_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b046_0_check (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) (344093089246412877/1000000000000000000:ℚ) (880335141953233487/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b046_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step46_0 (step46_0.height - b046_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (344093089246412877/1000000000000000000:ℚ)) (d := (880335141953233487/1000000000000000000:ℚ)) (by decide +kernel) (b046_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step46_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job46 step46_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) b046_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b046_0_check (1383070517666666666666669063513/3849963520000000000000006656000:ℚ) (344093089246412877/1000000000000000000:ℚ) (880335141953233487/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b046_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step46_1 (step46_1.height - b046_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (344093089246412877/1000000000000000000:ℚ)) (d := (880335141953233487/1000000000000000000:ℚ)) (by decide +kernel) (b046_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices46 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job46.block.steps) : PrimeHeightJob K1Square.r job46 s := by
  change s ∈ [step46_0, step46_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step46_0_paid pe
  · exact step46_1_paid pe
theorem step47_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job47 step47_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (115036006333333333333333532699/320830293333333333333333888000:ℚ) b047_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b047_0_check (115036006333333333333333532699/320830293333333333333333888000:ℚ) (43012133181836997/125000000000000000:ℚ) (445401657950924333/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b047_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step47_0 (step47_0.height - b047_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (43012133181836997/125000000000000000:ℚ)) (d := (445401657950924333/500000000000000000:ℚ)) (by decide +kernel) (b047_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices47 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job47.block.steps) : PrimeHeightJob K1Square.r job47 s := by
  change s ∈ [step47_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step47_0_paid pe
theorem step48_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job48 step48_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (85617394333333333333333481743/240622720000000000000000416000:ℚ) b048_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b048_0_check (85617394333333333333333481743/240622720000000000000000416000:ℚ) (342619691754913943/1000000000000000000:ℚ) (909764646378923357/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b048_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step48_0 (step48_0.height - b048_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (342619691754913943/1000000000000000000:ℚ)) (d := (909764646378923357/1000000000000000000:ℚ)) (by decide +kernel) (b048_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step48_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job48 step48_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (85617394333333333333333481743/240622720000000000000000416000:ℚ) b048_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b048_0_check (85617394333333333333333481743/240622720000000000000000416000:ℚ) (342619691754913943/1000000000000000000:ℚ) (909764646378923357/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b048_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step48_1 (step48_1.height - b048_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (342619691754913943/1000000000000000000:ℚ)) (d := (909764646378923357/1000000000000000000:ℚ)) (by decide +kernel) (b048_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices48 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job48.block.steps) : PrimeHeightJob K1Square.r job48 s := by
  change s ∈ [step48_0, step48_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step48_0_paid pe
  · exact step48_1_paid pe
theorem step49_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job49 step49_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (332427359666666666666667243047/962490880000000000000001664000:ℚ) b049_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b049_0_check (332427359666666666666667243047/962490880000000000000001664000:ℚ) (336532948073019579/1000000000000000000:ℚ) (983838411221647071/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b049_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step49_0 (step49_0.height - b049_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (336532948073019579/1000000000000000000:ℚ)) (d := (983838411221647071/1000000000000000000:ℚ)) (by decide +kernel) (b049_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step49_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job49 step49_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (332427359666666666666667243047/962490880000000000000001664000:ℚ) b049_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b049_0_check (332427359666666666666667243047/962490880000000000000001664000:ℚ) (336532948073019579/1000000000000000000:ℚ) (983838411221647071/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b049_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step49_1 (step49_1.height - b049_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (336532948073019579/1000000000000000000:ℚ)) (d := (983838411221647071/1000000000000000000:ℚ)) (by decide +kernel) (b049_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices49 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job49.block.steps) : PrimeHeightJob K1Square.r job49 s := by
  change s ∈ [step49_0, step49_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step49_0_paid pe
  · exact step49_1_paid pe
theorem step52_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job52 step52_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step52_0 (step52_0.height - b052_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step52_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job52 step52_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step52_1 (step52_1.height - b052_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step52_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job52 step52_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step52_2 (step52_2.height - b052_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step52_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job52 step52_3 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (159617575666666666666666943711/481245440000000000000000832000:ℚ) b052_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b052_0_check (159617575666666666666666943711/481245440000000000000000832000:ℚ) (164737149842513309/500000000000000000:ℚ) (1158130994711549747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b052_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step52_3 (step52_3.height - b052_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164737149842513309/500000000000000000:ℚ)) (d := (1158130994711549747/1000000000000000000:ℚ)) (by decide +kernel) (b052_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices52 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job52.block.steps) : PrimeHeightJob K1Square.r job52 s := by
  change s ∈ [step52_0, step52_1, step52_2, step52_3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact step52_0_paid pe
  · exact step52_1_paid pe
  · exact step52_2_paid pe
  · exact step52_3_paid pe
theorem step53_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job53 step53_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (26780170333333333333333379831/80207573333333333333333472000:ℚ) b053_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b053_0_check (26780170333333333333333379831/80207573333333333333333472000:ℚ) (332640963952532179/1000000000000000000:ℚ) (601166323825221869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b053_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step53_0 (step53_0.height - b053_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (332640963952532179/1000000000000000000:ℚ)) (d := (601166323825221869/500000000000000000:ℚ)) (by decide +kernel) (b053_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step53_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job53 step53_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (26780170333333333333333379831/80207573333333333333333472000:ℚ) b053_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b053_0_check (26780170333333333333333379831/80207573333333333333333472000:ℚ) (332640963952532179/1000000000000000000:ℚ) (601166323825221869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b053_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step53_1 (step53_1.height - b053_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (332640963952532179/1000000000000000000:ℚ)) (d := (601166323825221869/500000000000000000:ℚ)) (by decide +kernel) (b053_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step53_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job53 step53_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (26780170333333333333333379831/80207573333333333333333472000:ℚ) b053_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b053_0_check (26780170333333333333333379831/80207573333333333333333472000:ℚ) (332640963952532179/1000000000000000000:ℚ) (601166323825221869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b053_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step53_2 (step53_2.height - b053_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (332640963952532179/1000000000000000000:ℚ)) (d := (601166323825221869/500000000000000000:ℚ)) (by decide +kernel) (b053_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices53 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job53.block.steps) : PrimeHeightJob K1Square.r job53 s := by
  change s ∈ [step53_0, step53_1, step53_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step53_0_paid pe
  · exact step53_1_paid pe
  · exact step53_2_paid pe
theorem step54_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job54 step54_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (158042580333333333333333607861/481245440000000000000000832000:ℚ) b054_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b054_0_check (158042580333333333333333607861/481245440000000000000000832000:ℚ) (164097452420552463/500000000000000000:ℚ) (51158509453008841/40000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b054_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step54_0 (step54_0.height - b054_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164097452420552463/500000000000000000:ℚ)) (d := (51158509453008841/40000000000000000:ℚ)) (by decide +kernel) (b054_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step54_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job54 step54_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (158042580333333333333333607861/481245440000000000000000832000:ℚ) b054_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b054_0_check (158042580333333333333333607861/481245440000000000000000832000:ℚ) (164097452420552463/500000000000000000:ℚ) (51158509453008841/40000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b054_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step54_1 (step54_1.height - b054_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164097452420552463/500000000000000000:ℚ)) (d := (51158509453008841/40000000000000000:ℚ)) (by decide +kernel) (b054_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step54_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job54 step54_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (158042580333333333333333607861/481245440000000000000000832000:ℚ) b054_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b054_0_check (158042580333333333333333607861/481245440000000000000000832000:ℚ) (164097452420552463/500000000000000000:ℚ) (51158509453008841/40000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b054_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step54_2 (step54_2.height - b054_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (164097452420552463/500000000000000000:ℚ)) (d := (51158509453008841/40000000000000000:ℚ)) (by decide +kernel) (b054_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices54 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job54.block.steps) : PrimeHeightJob K1Square.r job54 s := by
  change s ∈ [step54_0, step54_1, step54_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step54_0_paid pe
  · exact step54_1_paid pe
  · exact step54_2_paid pe
theorem step55_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job55 step55_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (4856379333333333333333341773/15038920000000000000000026000:ℚ) b055_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b055_0_check (4856379333333333333333341773/15038920000000000000000026000:ℚ) (322920750514886263/1000000000000000000:ℚ) (41624997845382349/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b055_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step55_0 (step55_0.height - b055_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (322920750514886263/1000000000000000000:ℚ)) (d := (41624997845382349/31250000000000000:ℚ)) (by decide +kernel) (b055_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step55_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job55 step55_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (4856379333333333333333341773/15038920000000000000000026000:ℚ) b055_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b055_0_check (4856379333333333333333341773/15038920000000000000000026000:ℚ) (322920750514886263/1000000000000000000:ℚ) (41624997845382349/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b055_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step55_1 (step55_1.height - b055_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (322920750514886263/1000000000000000000:ℚ)) (d := (41624997845382349/31250000000000000:ℚ)) (by decide +kernel) (b055_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step55_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job55 step55_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (4856379333333333333333341773/15038920000000000000000026000:ℚ) b055_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b055_0_check (4856379333333333333333341773/15038920000000000000000026000:ℚ) (322920750514886263/1000000000000000000:ℚ) (41624997845382349/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b055_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step55_2 (step55_2.height - b055_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (322920750514886263/1000000000000000000:ℚ)) (d := (41624997845382349/31250000000000000:ℚ)) (by decide +kernel) (b055_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices55 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job55.block.steps) : PrimeHeightJob K1Square.r job55 s := by
  change s ∈ [step55_0, step55_1, step55_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step55_0_paid pe
  · exact step55_1_paid pe
  · exact step55_2_paid pe
theorem step56_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job56 step56_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (52155861666666666666666757337/160415146666666666666666944000:ℚ) b056_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b056_0_check (52155861666666666666666757337/160415146666666666666666944000:ℚ) (65026106013596721/200000000000000000:ℚ) (1331999939447997581/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b056_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step56_0 (step56_0.height - b056_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (65026106013596721/200000000000000000:ℚ)) (d := (1331999939447997581/1000000000000000000:ℚ)) (by decide +kernel) (b056_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step56_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job56 step56_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (52155861666666666666666757337/160415146666666666666666944000:ℚ) b056_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b056_0_check (52155861666666666666666757337/160415146666666666666666944000:ℚ) (65026106013596721/200000000000000000:ℚ) (1331999939447997581/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b056_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step56_1 (step56_1.height - b056_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (65026106013596721/200000000000000000:ℚ)) (d := (1331999939447997581/1000000000000000000:ℚ)) (by decide +kernel) (b056_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step56_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job56 step56_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (52155861666666666666666757337/160415146666666666666666944000:ℚ) b056_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b056_0_check (52155861666666666666666757337/160415146666666666666666944000:ℚ) (65026106013596721/200000000000000000:ℚ) (1331999939447997581/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b056_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step56_2 (step56_2.height - b056_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (65026106013596721/200000000000000000:ℚ)) (d := (1331999939447997581/1000000000000000000:ℚ)) (by decide +kernel) (b056_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices56 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job56.block.steps) : PrimeHeightJob K1Square.r job56 s := by
  change s ∈ [step56_0, step56_1, step56_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step56_0_paid pe
  · exact step56_1_paid pe
  · exact step56_2_paid pe
theorem step57_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job57 step57_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step57_0 (step57_0.height - b057_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step57_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job57 step57_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step57_1 (step57_1.height - b057_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step57_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job57 step57_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step57_2 (step57_2.height - b057_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step57_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job57 step57_3 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (76914571666666666666666800443/240622720000000000000000416000:ℚ) b057_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b057_0_check (76914571666666666666666800443/240622720000000000000000416000:ℚ) (159824000964386627/500000000000000000:ℚ) (1331999916432399311/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b057_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step57_3 (step57_3.height - b057_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (159824000964386627/500000000000000000:ℚ)) (d := (1331999916432399311/1000000000000000000:ℚ)) (by decide +kernel) (b057_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices57 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job57.block.steps) : PrimeHeightJob K1Square.r job57 s := by
  change s ∈ [step57_0, step57_1, step57_2, step57_3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact step57_0_paid pe
  · exact step57_1_paid pe
  · exact step57_2_paid pe
  · exact step57_3_paid pe
theorem step58_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job58 step58_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (151190701666666666666666929761/481245440000000000000000832000:ℚ) b058_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b058_0_check (151190701666666666666666929761/481245440000000000000000832000:ℚ) (314165473789562903/1000000000000000000:ℚ) (1331999884668654941/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b058_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step58_0 (step58_0.height - b058_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (314165473789562903/1000000000000000000:ℚ)) (d := (1331999884668654941/1000000000000000000:ℚ)) (by decide +kernel) (b058_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step58_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job58 step58_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (151190701666666666666666929761/481245440000000000000000832000:ℚ) b058_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b058_0_check (151190701666666666666666929761/481245440000000000000000832000:ℚ) (314165473789562903/1000000000000000000:ℚ) (1331999884668654941/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b058_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step58_1 (step58_1.height - b058_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (314165473789562903/1000000000000000000:ℚ)) (d := (1331999884668654941/1000000000000000000:ℚ)) (by decide +kernel) (b058_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step58_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job58 step58_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (151190701666666666666666929761/481245440000000000000000832000:ℚ) b058_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b058_0_check (151190701666666666666666929761/481245440000000000000000832000:ℚ) (314165473789562903/1000000000000000000:ℚ) (1331999884668654941/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b058_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step58_2 (step58_2.height - b058_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (314165473789562903/1000000000000000000:ℚ)) (d := (1331999884668654941/1000000000000000000:ℚ)) (by decide +kernel) (b058_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices58 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job58.block.steps) : PrimeHeightJob K1Square.r job58 s := by
  change s ∈ [step58_0, step58_1, step58_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step58_0_paid pe
  · exact step58_1_paid pe
  · exact step58_2_paid pe
theorem step59_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job59 step59_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (4126451666666666666666673851/13367928888888888888888912000:ℚ) b059_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b059_0_check (4126451666666666666666673851/13367928888888888888888912000:ℚ) (308682945650352551/1000000000000000000:ℚ) (665999920415812807/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b059_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step59_0 (step59_0.height - b059_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (308682945650352551/1000000000000000000:ℚ)) (d := (665999920415812807/500000000000000000:ℚ)) (by decide +kernel) (b059_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step59_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job59 step59_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (4126451666666666666666673851/13367928888888888888888912000:ℚ) b059_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b059_0_check (4126451666666666666666673851/13367928888888888888888912000:ℚ) (308682945650352551/1000000000000000000:ℚ) (665999920415812807/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b059_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step59_1 (step59_1.height - b059_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (308682945650352551/1000000000000000000:ℚ)) (d := (665999920415812807/500000000000000000:ℚ)) (by decide +kernel) (b059_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step59_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job59 step59_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (4126451666666666666666673851/13367928888888888888888912000:ℚ) b059_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b059_0_check (4126451666666666666666673851/13367928888888888888888912000:ℚ) (308682945650352551/1000000000000000000:ℚ) (665999920415812807/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b059_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step59_2 (step59_2.height - b059_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (308682945650352551/1000000000000000000:ℚ)) (d := (665999920415812807/500000000000000000:ℚ)) (by decide +kernel) (b059_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices59 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job59.block.steps) : PrimeHeightJob K1Square.r job59 s := by
  change s ∈ [step59_0, step59_1, step59_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step59_0_paid pe
  · exact step59_1_paid pe
  · exact step59_2_paid pe
theorem step60_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job60 step60_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (145913818333333333333333587511/481245440000000000000000832000:ℚ) b060_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b060_0_check (145913818333333333333333587511/481245440000000000000000832000:ℚ) (1516002087555711/5000000000000000:ℚ) (83249986270768697/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b060_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step60_0 (step60_0.height - b060_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (1516002087555711/5000000000000000:ℚ)) (d := (83249986270768697/62500000000000000:ℚ)) (by decide +kernel) (b060_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step60_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job60 step60_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (145913818333333333333333587511/481245440000000000000000832000:ℚ) b060_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b060_0_check (145913818333333333333333587511/481245440000000000000000832000:ℚ) (1516002087555711/5000000000000000:ℚ) (83249986270768697/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b060_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step60_1 (step60_1.height - b060_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (1516002087555711/5000000000000000:ℚ)) (d := (83249986270768697/62500000000000000:ℚ)) (by decide +kernel) (b060_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step60_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job60 step60_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (145913818333333333333333587511/481245440000000000000000832000:ℚ) b060_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b060_0_check (145913818333333333333333587511/481245440000000000000000832000:ℚ) (1516002087555711/5000000000000000:ℚ) (83249986270768697/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b060_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step60_2 (step60_2.height - b060_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (1516002087555711/5000000000000000:ℚ)) (d := (83249986270768697/62500000000000000:ℚ)) (by decide +kernel) (b060_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices60 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job60.block.steps) : PrimeHeightJob K1Square.r job60 s := by
  change s ∈ [step60_0, step60_1, step60_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step60_0_paid pe
  · exact step60_1_paid pe
  · exact step60_2_paid pe
theorem step61_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job61 step61_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (73488632333333333333333461393/240622720000000000000000416000:ℚ) b061_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b061_0_check (73488632333333333333333461393/240622720000000000000000416000:ℚ) (152655822208521637/500000000000000000:ℚ) (323560390112606661/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b061_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step61_0 (step61_0.height - b061_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (152655822208521637/500000000000000000:ℚ)) (d := (323560390112606661/250000000000000000:ℚ)) (by decide +kernel) (b061_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step61_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job61 step61_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (73488632333333333333333461393/240622720000000000000000416000:ℚ) b061_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b061_0_check (73488632333333333333333461393/240622720000000000000000416000:ℚ) (152655822208521637/500000000000000000:ℚ) (323560390112606661/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b061_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step61_1 (step61_1.height - b061_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (152655822208521637/500000000000000000:ℚ)) (d := (323560390112606661/250000000000000000:ℚ)) (by decide +kernel) (b061_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step61_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job61 step61_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (73488632333333333333333461393/240622720000000000000000416000:ℚ) b061_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b061_0_check (73488632333333333333333461393/240622720000000000000000416000:ℚ) (152655822208521637/500000000000000000:ℚ) (323560390112606661/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b061_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step61_2 (step61_2.height - b061_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (152655822208521637/500000000000000000:ℚ)) (d := (323560390112606661/250000000000000000:ℚ)) (by decide +kernel) (b061_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices61 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job61.block.steps) : PrimeHeightJob K1Square.r job61 s := by
  change s ∈ [step61_0, step61_1, step61_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step61_0_paid pe
  · exact step61_1_paid pe
  · exact step61_2_paid pe
theorem step62_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job62 step62_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step62_0 (step62_0.height - b062_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step62_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job62 step62_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step62_1 (step62_1.height - b062_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step62_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job62 step62_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step62_2 (step62_2.height - b062_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step62_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job62 step62_3 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (48112941000000000000000083887/160415146666666666666666944000:ℚ) b062_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b062_0_check (48112941000000000000000083887/160415146666666666666666944000:ℚ) (299827282443937873/1000000000000000000:ℚ) (40423189826747073/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b062_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step62_3 (step62_3.height - b062_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (299827282443937873/1000000000000000000:ℚ)) (d := (40423189826747073/31250000000000000:ℚ)) (by decide +kernel) (b062_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices62 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job62.block.steps) : PrimeHeightJob K1Square.r job62 s := by
  change s ∈ [step62_0, step62_1, step62_2, step62_3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact step62_0_paid pe
  · exact step62_1_paid pe
  · exact step62_2_paid pe
  · exact step62_3_paid pe
theorem step63_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job63 step63_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (17712547666666666666666697567/60155680000000000000000104000:ℚ) b063_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b063_0_check (17712547666666666666666697567/60155680000000000000000104000:ℚ) (73585712727394289/250000000000000000:ℚ) (80801009717231043/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b063_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step63_0 (step63_0.height - b063_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (73585712727394289/250000000000000000:ℚ)) (d := (80801009717231043/62500000000000000:ℚ)) (by decide +kernel) (b063_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step63_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job63 step63_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (17712547666666666666666697567/60155680000000000000000104000:ℚ) b063_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b063_0_check (17712547666666666666666697567/60155680000000000000000104000:ℚ) (73585712727394289/250000000000000000:ℚ) (80801009717231043/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b063_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step63_1 (step63_1.height - b063_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (73585712727394289/250000000000000000:ℚ)) (d := (80801009717231043/62500000000000000:ℚ)) (by decide +kernel) (b063_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step63_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job63 step63_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (17712547666666666666666697567/60155680000000000000000104000:ℚ) b063_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b063_0_check (17712547666666666666666697567/60155680000000000000000104000:ℚ) (73585712727394289/250000000000000000:ℚ) (80801009717231043/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b063_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step63_2 (step63_2.height - b063_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (73585712727394289/250000000000000000:ℚ)) (d := (80801009717231043/62500000000000000:ℚ)) (by decide +kernel) (b063_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices63 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job63.block.steps) : PrimeHeightJob K1Square.r job63 s := by
  change s ∈ [step63_0, step63_1, step63_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step63_0_paid pe
  · exact step63_1_paid pe
  · exact step63_2_paid pe
theorem step64_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job64 step64_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (139061939666666666666666909411/481245440000000000000000832000:ℚ) b064_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b064_0_check (139061939666666666666666909411/481245440000000000000000832000:ℚ) (288858345778273739/1000000000000000000:ℚ) (323015567129339463/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b064_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step64_0 (step64_0.height - b064_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (288858345778273739/1000000000000000000:ℚ)) (d := (323015567129339463/250000000000000000:ℚ)) (by decide +kernel) (b064_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step64_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job64 step64_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (139061939666666666666666909411/481245440000000000000000832000:ℚ) b064_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b064_0_check (139061939666666666666666909411/481245440000000000000000832000:ℚ) (288858345778273739/1000000000000000000:ℚ) (323015567129339463/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b064_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step64_1 (step64_1.height - b064_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (288858345778273739/1000000000000000000:ℚ)) (d := (323015567129339463/250000000000000000:ℚ)) (by decide +kernel) (b064_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step64_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job64 step64_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (139061939666666666666666909411/481245440000000000000000832000:ℚ) b064_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b064_0_check (139061939666666666666666909411/481245440000000000000000832000:ℚ) (288858345778273739/1000000000000000000:ℚ) (323015567129339463/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b064_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step64_2 (step64_2.height - b064_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (288858345778273739/1000000000000000000:ℚ)) (d := (323015567129339463/250000000000000000:ℚ)) (by decide +kernel) (b064_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices64 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job64.block.steps) : PrimeHeightJob K1Square.r job64 s := by
  change s ∈ [step64_0, step64_1, step64_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step64_0_paid pe
  · exact step64_1_paid pe
  · exact step64_2_paid pe
theorem step65_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job65 step65_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (22737249666666666666666706381/80207573333333333333333472000:ℚ) b065_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b065_0_check (22737249666666666666666706381/80207573333333333333333472000:ℚ) (283373762695882999/1000000000000000000:ℚ) (645639377446451733/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b065_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step65_0 (step65_0.height - b065_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (283373762695882999/1000000000000000000:ℚ)) (d := (645639377446451733/500000000000000000:ℚ)) (by decide +kernel) (b065_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step65_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job65 step65_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (22737249666666666666666706381/80207573333333333333333472000:ℚ) b065_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b065_0_check (22737249666666666666666706381/80207573333333333333333472000:ℚ) (283373762695882999/1000000000000000000:ℚ) (645639377446451733/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b065_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step65_1 (step65_1.height - b065_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (283373762695882999/1000000000000000000:ℚ)) (d := (645639377446451733/500000000000000000:ℚ)) (by decide +kernel) (b065_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step65_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job65 step65_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (22737249666666666666666706381/80207573333333333333333472000:ℚ) b065_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b065_0_check (22737249666666666666666706381/80207573333333333333333472000:ℚ) (283373762695882999/1000000000000000000:ℚ) (645639377446451733/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b065_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step65_2 (step65_2.height - b065_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (283373762695882999/1000000000000000000:ℚ)) (d := (645639377446451733/500000000000000000:ℚ)) (by decide +kernel) (b065_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices65 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job65.block.steps) : PrimeHeightJob K1Square.r job65 s := by
  change s ∈ [step65_0, step65_1, step65_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step65_0_paid pe
  · exact step65_1_paid pe
  · exact step65_2_paid pe
theorem step66_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job66 step66_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (3640825090090090090090096453/13006633513513513513513536000:ℚ) b066_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b066_0_check (3640825090090090090090096453/13006633513513513513513536000:ℚ) (69937891937271021/250000000000000000:ℚ) (256052223475106183/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b066_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step66_0 (step66_0.height - b066_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69937891937271021/250000000000000000:ℚ)) (d := (256052223475106183/200000000000000000:ℚ)) (by decide +kernel) (b066_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step66_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job66 step66_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (3640825090090090090090096453/13006633513513513513513536000:ℚ) b066_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b066_0_check (3640825090090090090090096453/13006633513513513513513536000:ℚ) (69937891937271021/250000000000000000:ℚ) (256052223475106183/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b066_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step66_1 (step66_1.height - b066_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69937891937271021/250000000000000000:ℚ)) (d := (256052223475106183/200000000000000000:ℚ)) (by decide +kernel) (b066_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step66_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job66 step66_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (3640825090090090090090096453/13006633513513513513513536000:ℚ) b066_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b066_0_check (3640825090090090090090096453/13006633513513513513513536000:ℚ) (69937891937271021/250000000000000000:ℚ) (256052223475106183/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b066_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step66_2 (step66_2.height - b066_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69937891937271021/250000000000000000:ℚ)) (d := (256052223475106183/200000000000000000:ℚ)) (by decide +kernel) (b066_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices66 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job66.block.steps) : PrimeHeightJob K1Square.r job66 s := by
  change s ∈ [step66_0, step66_1, step66_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step66_0_paid pe
  · exact step66_1_paid pe
  · exact step66_2_paid pe
theorem step67_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job67 step67_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step67_0 (step67_0.height - b067_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step67_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job67 step67_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step67_1 (step67_1.height - b067_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step67_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job67 step67_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step67_2 (step67_2.height - b067_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step67_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job67 step67_3 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (33249389666666666666666724809/120311360000000000000000208000:ℚ) b067_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b067_0_check (33249389666666666666666724809/120311360000000000000000208000:ℚ) (69028334834729563/250000000000000000:ℚ) (1268873760218216841/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b067_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step67_3 (step67_3.height - b067_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69028334834729563/250000000000000000:ℚ)) (d := (1268873760218216841/1000000000000000000:ℚ)) (by decide +kernel) (b067_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices67 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job67.block.steps) : PrimeHeightJob K1Square.r job67 s := by
  change s ∈ [step67_0, step67_1, step67_2, step67_3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact step67_0_paid pe
  · exact step67_1_paid pe
  · exact step67_2_paid pe
  · exact step67_3_paid pe
theorem step68_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job68 step68_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1620797395061728395061731231/5941301728395061728395072000:ℚ) b068_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b068_0_check (1620797395061728395061731231/5941301728395061728395072000:ℚ) (17028636955842997/62500000000000000:ℚ) (628548697602840743/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b068_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step68_0 (step68_0.height - b068_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (17028636955842997/62500000000000000:ℚ)) (d := (628548697602840743/500000000000000000:ℚ)) (by decide +kernel) (b068_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step68_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job68 step68_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1620797395061728395061731231/5941301728395061728395072000:ℚ) b068_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b068_0_check (1620797395061728395061731231/5941301728395061728395072000:ℚ) (17028636955842997/62500000000000000:ℚ) (628548697602840743/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b068_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step68_1 (step68_1.height - b068_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (17028636955842997/62500000000000000:ℚ)) (d := (628548697602840743/500000000000000000:ℚ)) (by decide +kernel) (b068_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step68_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job68 step68_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1620797395061728395061731231/5941301728395061728395072000:ℚ) b068_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b068_0_check (1620797395061728395061731231/5941301728395061728395072000:ℚ) (17028636955842997/62500000000000000:ℚ) (628548697602840743/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b068_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step68_2 (step68_2.height - b068_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (17028636955842997/62500000000000000:ℚ)) (d := (628548697602840743/500000000000000000:ℚ)) (by decide +kernel) (b068_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices68 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job68.block.steps) : PrimeHeightJob K1Square.r job68 s := by
  change s ∈ [step68_0, step68_1, step68_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step68_0_paid pe
  · exact step68_1_paid pe
  · exact step68_2_paid pe
theorem step69_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job69 step69_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (64554441666666666666666779693/240622720000000000000000416000:ℚ) b069_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b069_0_check (64554441666666666666666779693/240622720000000000000000416000:ℚ) (267878492112712447/1000000000000000000:ℚ) (156275774687974959/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b069_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step69_0 (step69_0.height - b069_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (267878492112712447/1000000000000000000:ℚ)) (d := (156275774687974959/125000000000000000:ℚ)) (by decide +kernel) (b069_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step69_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job69 step69_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (64554441666666666666666779693/240622720000000000000000416000:ℚ) b069_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b069_0_check (64554441666666666666666779693/240622720000000000000000416000:ℚ) (267878492112712447/1000000000000000000:ℚ) (156275774687974959/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b069_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step69_1 (step69_1.height - b069_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (267878492112712447/1000000000000000000:ℚ)) (d := (156275774687974959/125000000000000000:ℚ)) (by decide +kernel) (b069_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step69_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job69 step69_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (64554441666666666666666779693/240622720000000000000000416000:ℚ) b069_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b069_0_check (64554441666666666666666779693/240622720000000000000000416000:ℚ) (267878492112712447/1000000000000000000:ℚ) (156275774687974959/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b069_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step69_2 (step69_2.height - b069_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (267878492112712447/1000000000000000000:ℚ)) (d := (156275774687974959/125000000000000000:ℚ)) (by decide +kernel) (b069_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices69 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job69.block.steps) : PrimeHeightJob K1Square.r job69 s := by
  change s ∈ [step69_0, step69_1, step69_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step69_0_paid pe
  · exact step69_1_paid pe
  · exact step69_2_paid pe
theorem step70_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job70 step70_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step70_0 (step70_0.height - b070_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step70_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job70 step70_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step70_1 (step70_1.height - b070_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step70_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job70 step70_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step70_2 (step70_2.height - b070_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step70_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job70 step70_3 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) b070_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b070_0_check (1018655760333333333333335118313/3849963520000000000000006656000:ℚ) (131963487784089233/500000000000000000:ℚ) (1226100316624539471/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b070_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step70_3 (step70_3.height - b070_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (131963487784089233/500000000000000000:ℚ)) (d := (1226100316624539471/1000000000000000000:ℚ)) (by decide +kernel) (b070_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices70 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job70.block.steps) : PrimeHeightJob K1Square.r job70 s := by
  change s ∈ [step70_0, step70_1, step70_2, step70_3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact step70_0_paid pe
  · exact step70_1_paid pe
  · exact step70_2_paid pe
  · exact step70_3_paid pe
theorem step71_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job71 step71_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (36809123666666666666666731219/142591241481481481481481728000:ℚ) b071_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b071_0_check (36809123666666666666666731219/142591241481481481481481728000:ℚ) (257536734295219829/1000000000000000000:ℚ) (614638395644111873/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b071_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step71_0 (step71_0.height - b071_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (257536734295219829/1000000000000000000:ℚ)) (d := (614638395644111873/500000000000000000:ℚ)) (by decide +kernel) (b071_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step71_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job71 step71_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (36809123666666666666666731219/142591241481481481481481728000:ℚ) b071_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b071_0_check (36809123666666666666666731219/142591241481481481481481728000:ℚ) (257536734295219829/1000000000000000000:ℚ) (614638395644111873/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b071_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step71_1 (step71_1.height - b071_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (257536734295219829/1000000000000000000:ℚ)) (d := (614638395644111873/500000000000000000:ℚ)) (by decide +kernel) (b071_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step71_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job71 step71_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (36809123666666666666666731219/142591241481481481481481728000:ℚ) b071_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b071_0_check (36809123666666666666666731219/142591241481481481481481728000:ℚ) (257536734295219829/1000000000000000000:ℚ) (614638395644111873/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b071_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step71_2 (step71_2.height - b071_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (257536734295219829/1000000000000000000:ℚ)) (d := (614638395644111873/500000000000000000:ℚ)) (by decide +kernel) (b071_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices71 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job71.block.steps) : PrimeHeightJob K1Square.r job71 s := by
  change s ∈ [step71_0, step71_1, step71_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step71_0_paid pe
  · exact step71_1_paid pe
  · exact step71_2_paid pe
theorem step72_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job72 step72_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (979590684333333333333335052013/3849963520000000000000006656000:ℚ) b072_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b072_0_check (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (126946380738090001/500000000000000000:ℚ) (1233716142922811971/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b072_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step72_0 (step72_0.height - b072_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (126946380738090001/500000000000000000:ℚ)) (d := (1233716142922811971/1000000000000000000:ℚ)) (by decide +kernel) (b072_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step72_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job72 step72_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (979590684333333333333335052013/3849963520000000000000006656000:ℚ) b072_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b072_0_check (979590684333333333333335052013/3849963520000000000000006656000:ℚ) (126946380738090001/500000000000000000:ℚ) (1233716142922811971/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b072_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step72_1 (step72_1.height - b072_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (126946380738090001/500000000000000000:ℚ)) (d := (1233716142922811971/1000000000000000000:ℚ)) (by decide +kernel) (b072_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices72 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job72.block.steps) : PrimeHeightJob K1Square.r job72 s := by
  change s ∈ [step72_0, step72_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step72_0_paid pe
  · exact step72_1_paid pe
theorem step73_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job73 step73_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (965335029666666666666668361113/3849963520000000000000006656000:ℚ) b073_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b073_0_check (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (250246438054982407/1000000000000000000:ℚ) (619136284784974939/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b073_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step73_0 (step73_0.height - b073_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (250246438054982407/1000000000000000000:ℚ)) (d := (619136284784974939/500000000000000000:ℚ)) (by decide +kernel) (b073_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step73_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job73 step73_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (965335029666666666666668361113/3849963520000000000000006656000:ℚ) b073_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b073_0_check (965335029666666666666668361113/3849963520000000000000006656000:ℚ) (250246438054982407/1000000000000000000:ℚ) (619136284784974939/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b073_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step73_1 (step73_1.height - b073_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (250246438054982407/1000000000000000000:ℚ)) (d := (619136284784974939/500000000000000000:ℚ)) (by decide +kernel) (b073_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices73 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job73.block.steps) : PrimeHeightJob K1Square.r job73 s := by
  change s ∈ [step73_0, step73_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step73_0_paid pe
  · exact step73_1_paid pe
theorem step74_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job74 step74_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (315792495666666666666667221271/1283321173333333333333335552000:ℚ) b074_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b074_0_check (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (30711513950529191/125000000000000000:ℚ) (624361128476038869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b074_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step74_0 (step74_0.height - b074_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (30711513950529191/125000000000000000:ℚ)) (d := (624361128476038869/500000000000000000:ℚ)) (by decide +kernel) (b074_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step74_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job74 step74_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (315792495666666666666667221271/1283321173333333333333335552000:ℚ) b074_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b074_0_check (315792495666666666666667221271/1283321173333333333333335552000:ℚ) (30711513950529191/125000000000000000:ℚ) (624361128476038869/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b074_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step74_1 (step74_1.height - b074_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (30711513950529191/125000000000000000:ℚ)) (d := (624361128476038869/500000000000000000:ℚ)) (by decide +kernel) (b074_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices74 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job74.block.steps) : PrimeHeightJob K1Square.r job74 s := by
  change s ∈ [step74_0, step74_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step74_0_paid pe
  · exact step74_1_paid pe
theorem step75_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job75 step75_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (933121832333333333333334972913/3849963520000000000000006656000:ℚ) b075_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b075_0_check (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (12101882963680747/50000000000000000:ℚ) (1253615057302967857/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b075_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step75_0 (step75_0.height - b075_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (12101882963680747/50000000000000000:ℚ)) (d := (1253615057302967857/1000000000000000000:ℚ)) (by decide +kernel) (b075_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step75_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job75 step75_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (933121832333333333333334972913/3849963520000000000000006656000:ℚ) b075_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b075_0_check (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (12101882963680747/50000000000000000:ℚ) (1253615057302967857/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b075_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step75_1 (step75_1.height - b075_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (12101882963680747/50000000000000000:ℚ)) (d := (1253615057302967857/1000000000000000000:ℚ)) (by decide +kernel) (b075_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step75_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job75 step75_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (933121832333333333333334972913/3849963520000000000000006656000:ℚ) b075_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b075_0_check (933121832333333333333334972913/3849963520000000000000006656000:ℚ) (12101882963680747/50000000000000000:ℚ) (1253615057302967857/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b075_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step75_2 (step75_2.height - b075_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (12101882963680747/50000000000000000:ℚ)) (d := (1253615057302967857/1000000000000000000:ℚ)) (by decide +kernel) (b075_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices75 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job75.block.steps) : PrimeHeightJob K1Square.r job75 s := by
  change s ∈ [step75_0, step75_1, step75_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step75_0_paid pe
  · exact step75_1_paid pe
  · exact step75_2_paid pe
theorem step76_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job76 step76_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (918866177666666666666668282013/3849963520000000000000006656000:ℚ) b076_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b076_0_check (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (5959512080485371/25000000000000000:ℚ) (629321226417769809/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b076_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step76_0 (step76_0.height - b076_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (5959512080485371/25000000000000000:ℚ)) (d := (629321226417769809/500000000000000000:ℚ)) (by decide +kernel) (b076_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step76_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job76 step76_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (918866177666666666666668282013/3849963520000000000000006656000:ℚ) b076_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b076_0_check (918866177666666666666668282013/3849963520000000000000006656000:ℚ) (5959512080485371/25000000000000000:ℚ) (629321226417769809/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b076_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step76_1 (step76_1.height - b076_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (5959512080485371/25000000000000000:ℚ)) (d := (629321226417769809/500000000000000000:ℚ)) (by decide +kernel) (b076_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices76 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job76.block.steps) : PrimeHeightJob K1Square.r job76 s := by
  change s ∈ [step76_0, step76_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step76_0_paid pe
  · exact step76_1_paid pe
theorem step77_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job77 step77_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (301536841000000000000000530371/1283321173333333333333335552000:ℚ) b077_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b077_0_check (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (14670029625919217/62500000000000000:ℚ) (631905022105781937/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b077_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step77_0 (step77_0.height - b077_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (14670029625919217/62500000000000000:ℚ)) (d := (631905022105781937/500000000000000000:ℚ)) (by decide +kernel) (b077_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step77_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job77 step77_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (301536841000000000000000530371/1283321173333333333333335552000:ℚ) b077_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b077_0_check (301536841000000000000000530371/1283321173333333333333335552000:ℚ) (14670029625919217/62500000000000000:ℚ) (631905022105781937/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b077_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step77_1 (step77_1.height - b077_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (14670029625919217/62500000000000000:ℚ)) (d := (631905022105781937/500000000000000000:ℚ)) (by decide +kernel) (b077_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices77 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job77.block.steps) : PrimeHeightJob K1Square.r job77 s := by
  change s ∈ [step77_0, step77_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step77_0_paid pe
  · exact step77_1_paid pe
theorem step78_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job78 step78_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (890354868333333333333334900213/3849963520000000000000006656000:ℚ) b078_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b078_0_check (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (231057516267837501/1000000000000000000:ℚ) (634561868193174223/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b078_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step78_0 (step78_0.height - b078_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (231057516267837501/1000000000000000000:ℚ)) (d := (634561868193174223/500000000000000000:ℚ)) (by decide +kernel) (b078_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step78_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job78 step78_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (890354868333333333333334900213/3849963520000000000000006656000:ℚ) b078_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b078_0_check (890354868333333333333334900213/3849963520000000000000006656000:ℚ) (231057516267837501/1000000000000000000:ℚ) (634561868193174223/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b078_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step78_1 (step78_1.height - b078_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (231057516267837501/1000000000000000000:ℚ)) (d := (634561868193174223/500000000000000000:ℚ)) (by decide +kernel) (b078_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices78 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job78.block.steps) : PrimeHeightJob K1Square.r job78 s := by
  change s ∈ [step78_0, step78_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step78_0_paid pe
  · exact step78_1_paid pe
theorem step79_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job79 step79_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (883502989666666666666668222113/3849963520000000000000006656000:ℚ) b079_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b079_0_check (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (229231888915918377/1000000000000000000:ℚ) (1262137062490774359/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b079_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step79_0 (step79_0.height - b079_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (229231888915918377/1000000000000000000:ℚ)) (d := (1262137062490774359/1000000000000000000:ℚ)) (by decide +kernel) (b079_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step79_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job79 step79_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (883502989666666666666668222113/3849963520000000000000006656000:ℚ) b079_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b079_0_check (883502989666666666666668222113/3849963520000000000000006656000:ℚ) (229231888915918377/1000000000000000000:ℚ) (1262137062490774359/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b079_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step79_1 (step79_1.height - b079_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (229231888915918377/1000000000000000000:ℚ)) (d := (1262137062490774359/1000000000000000000:ℚ)) (by decide +kernel) (b079_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices79 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job79.block.steps) : PrimeHeightJob K1Square.r job79 s := by
  change s ∈ [step79_0, step79_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step79_0_paid pe
  · exact step79_1_paid pe
theorem step80_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job80 step80_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (867120442333333333333334860663/3849963520000000000000006656000:ℚ) b080_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b080_0_check (867120442333333333333334860663/3849963520000000000000006656000:ℚ) (56273434215424143/250000000000000000:ℚ) (640268576972422527/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b080_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step80_0 (step80_0.height - b080_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (56273434215424143/250000000000000000:ℚ)) (d := (640268576972422527/500000000000000000:ℚ)) (by decide +kernel) (b080_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices80 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job80.block.steps) : PrimeHeightJob K1Square.r job80 s := by
  change s ∈ [step80_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step80_0_paid pe
theorem step81_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job81 step81_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (860268563666666666666668182563/3849963520000000000000006656000:ℚ) b081_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b081_0_check (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (111638199237416189/500000000000000000:ℚ) (254701392674033377/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b081_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step81_0 (step81_0.height - b081_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (111638199237416189/500000000000000000:ℚ)) (d := (254701392674033377/200000000000000000:ℚ)) (by decide +kernel) (b081_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step81_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job81 step81_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (860268563666666666666668182563/3849963520000000000000006656000:ℚ) b081_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b081_0_check (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (111638199237416189/500000000000000000:ℚ) (254701392674033377/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b081_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step81_1 (step81_1.height - b081_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (111638199237416189/500000000000000000:ℚ)) (d := (254701392674033377/200000000000000000:ℚ)) (by decide +kernel) (b081_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step81_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job81 step81_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (860268563666666666666668182563/3849963520000000000000006656000:ℚ) b081_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b081_0_check (860268563666666666666668182563/3849963520000000000000006656000:ℚ) (111638199237416189/500000000000000000:ℚ) (254701392674033377/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b081_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step81_2 (step81_2.height - b081_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (111638199237416189/500000000000000000:ℚ)) (d := (254701392674033377/200000000000000000:ℚ)) (by decide +kernel) (b081_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices81 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job81.block.steps) : PrimeHeightJob K1Square.r job81 s := by
  change s ∈ [step81_0, step81_1, step81_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step81_0_paid pe
  · exact step81_1_paid pe
  · exact step81_2_paid pe
theorem step82_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job82 step82_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (282004303000000000000000497221/1283321173333333333333335552000:ℚ) b082_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b082_0_check (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (21960776961850317/100000000000000000:ℚ) (1279221831486565269/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b082_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step82_0 (step82_0.height - b082_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (21960776961850317/100000000000000000:ℚ)) (d := (1279221831486565269/1000000000000000000:ℚ)) (by decide +kernel) (b082_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step82_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job82 step82_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (282004303000000000000000497221/1283321173333333333333335552000:ℚ) b082_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b082_0_check (282004303000000000000000497221/1283321173333333333333335552000:ℚ) (21960776961850317/100000000000000000:ℚ) (1279221831486565269/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b082_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step82_1 (step82_1.height - b082_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (21960776961850317/100000000000000000:ℚ)) (d := (1279221831486565269/1000000000000000000:ℚ)) (by decide +kernel) (b082_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices82 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job82.block.steps) : PrimeHeightJob K1Square.r job82 s := by
  change s ∈ [step82_0, step82_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step82_0_paid pe
  · exact step82_1_paid pe
theorem step83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job83 step83_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (828055366333333333333334794363/3849963520000000000000006656000:ℚ) b083_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b083_0_check (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (53750629533217073/250000000000000000:ℚ) (1291707778202663337/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b083_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step83_0 (step83_0.height - b083_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (53750629533217073/250000000000000000:ℚ)) (d := (1291707778202663337/1000000000000000000:ℚ)) (by decide +kernel) (b083_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job83 step83_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (828055366333333333333334794363/3849963520000000000000006656000:ℚ) b083_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b083_0_check (828055366333333333333334794363/3849963520000000000000006656000:ℚ) (53750629533217073/250000000000000000:ℚ) (1291707778202663337/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b083_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step83_1 (step83_1.height - b083_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (53750629533217073/250000000000000000:ℚ)) (d := (1291707778202663337/1000000000000000000:ℚ)) (by decide +kernel) (b083_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices83 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job83.block.steps) : PrimeHeightJob K1Square.r job83 s := by
  change s ∈ [step83_0, step83_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step83_0_paid pe
  · exact step83_1_paid pe
theorem step84_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job84 step84_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (273025531666666666666667148571/1283321173333333333333335552000:ℚ) b084_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b084_0_check (273025531666666666666667148571/1283321173333333333333335552000:ℚ) (212693987940908759/1000000000000000000:ℚ) (81132130096082753/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b084_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step84_0 (step84_0.height - b084_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (212693987940908759/1000000000000000000:ℚ)) (d := (81132130096082753/62500000000000000:ℚ)) (by decide +kernel) (b084_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices84 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job84.block.steps) : PrimeHeightJob K1Square.r job84 s := by
  change s ∈ [step84_0] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact step84_0_paid pe
theorem step85_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job85 step85_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (812224716333333333333334767613/3849963520000000000000006656000:ℚ) b085_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b085_0_check (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (210889054815361877/1000000000000000000:ℚ) (64545054324992461/50000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b085_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step85_0 (step85_0.height - b085_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (210889054815361877/1000000000000000000:ℚ)) (d := (64545054324992461/50000000000000000:ℚ)) (by decide +kernel) (b085_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step85_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job85 step85_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (812224716333333333333334767613/3849963520000000000000006656000:ℚ) b085_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b085_0_check (812224716333333333333334767613/3849963520000000000000006656000:ℚ) (210889054815361877/1000000000000000000:ℚ) (64545054324992461/50000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b085_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step85_1 (step85_1.height - b085_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (210889054815361877/1000000000000000000:ℚ)) (d := (64545054324992461/50000000000000000:ℚ)) (by decide +kernel) (b085_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices85 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job85.block.steps) : PrimeHeightJob K1Square.r job85 s := by
  change s ∈ [step85_0, step85_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step85_0_paid pe
  · exact step85_1_paid pe
theorem step86_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job86 step86_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (794267173666666666666668070313/3849963520000000000000006656000:ℚ) b086_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b086_0_check (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (206268777352708483/1000000000000000000:ℚ) (652034481448826289/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b086_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step86_0 (step86_0.height - b086_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (206268777352708483/1000000000000000000:ℚ)) (d := (652034481448826289/500000000000000000:ℚ)) (by decide +kernel) (b086_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step86_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job86 step86_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (794267173666666666666668070313/3849963520000000000000006656000:ℚ) b086_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b086_0_check (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (206268777352708483/1000000000000000000:ℚ) (652034481448826289/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b086_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step86_1 (step86_1.height - b086_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (206268777352708483/1000000000000000000:ℚ)) (d := (652034481448826289/500000000000000000:ℚ)) (by decide +kernel) (b086_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step86_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job86 step86_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (794267173666666666666668070313/3849963520000000000000006656000:ℚ) b086_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b086_0_check (794267173666666666666668070313/3849963520000000000000006656000:ℚ) (206268777352708483/1000000000000000000:ℚ) (652034481448826289/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b086_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step86_2 (step86_2.height - b086_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (206268777352708483/1000000000000000000:ℚ)) (d := (652034481448826289/500000000000000000:ℚ)) (by decide +kernel) (b086_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices86 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job86.block.steps) : PrimeHeightJob K1Square.r job86 s := by
  change s ∈ [step86_0, step86_1, step86_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step86_0_paid pe
  · exact step86_1_paid pe
  · exact step86_2_paid pe
theorem step87_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job87 step87_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (261237802333333333333333795271/1283321173333333333333335552000:ℚ) b087_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b087_0_check (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (101763508330848591/500000000000000000:ℚ) (651839162346758827/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b087_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step87_0 (step87_0.height - b087_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (101763508330848591/500000000000000000:ℚ)) (d := (651839162346758827/500000000000000000:ℚ)) (by decide +kernel) (b087_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step87_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job87 step87_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (261237802333333333333333795271/1283321173333333333333335552000:ℚ) b087_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b087_0_check (261237802333333333333333795271/1283321173333333333333335552000:ℚ) (101763508330848591/500000000000000000:ℚ) (651839162346758827/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b087_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step87_1 (step87_1.height - b087_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (101763508330848591/500000000000000000:ℚ)) (d := (651839162346758827/500000000000000000:ℚ)) (by decide +kernel) (b087_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices87 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job87.block.steps) : PrimeHeightJob K1Square.r job87 s := by
  change s ∈ [step87_0, step87_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step87_0_paid pe
  · exact step87_1_paid pe
theorem step88_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job88 step88_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (769457752333333333333334694913/3849963520000000000000006656000:ℚ) b088_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b088_0_check (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (199840001786090229/1000000000000000000:ℚ) (163796656045355419/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b088_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step88_0 (step88_0.height - b088_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (199840001786090229/1000000000000000000:ℚ)) (d := (163796656045355419/125000000000000000:ℚ)) (by decide +kernel) (b088_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step88_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job88 step88_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (769457752333333333333334694913/3849963520000000000000006656000:ℚ) b088_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b088_0_check (769457752333333333333334694913/3849963520000000000000006656000:ℚ) (199840001786090229/1000000000000000000:ℚ) (163796656045355419/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b088_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step88_1 (step88_1.height - b088_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (199840001786090229/1000000000000000000:ℚ)) (d := (163796656045355419/125000000000000000:ℚ)) (by decide +kernel) (b088_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices88 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job88.block.steps) : PrimeHeightJob K1Square.r job88 s := by
  change s ∈ [step88_0, step88_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step88_0_paid pe
  · exact step88_1_paid pe
theorem step89_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job89 step89_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (20310816477477477477477513449/104053068108108108108108288000:ℚ) b089_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b089_0_check (20310816477477477477477513449/104053068108108108108108288000:ℚ) (97597161535562663/500000000000000000:ℚ) (41392210302597397/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b089_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step89_0 (step89_0.height - b089_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (97597161535562663/500000000000000000:ℚ)) (d := (41392210302597397/31250000000000000:ℚ)) (by decide +kernel) (b089_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step89_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job89 step89_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (20310816477477477477477513449/104053068108108108108108288000:ℚ) b089_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b089_0_check (20310816477477477477477513449/104053068108108108108108288000:ℚ) (97597161535562663/500000000000000000:ℚ) (41392210302597397/31250000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b089_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step89_1 (step89_1.height - b089_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (97597161535562663/500000000000000000:ℚ)) (d := (41392210302597397/31250000000000000:ℚ)) (by decide +kernel) (b089_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices89 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job89.block.steps) : PrimeHeightJob K1Square.r job89 s := by
  change s ∈ [step89_0, step89_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step89_0_paid pe
  · exact step89_1_paid pe
theorem step90_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job90 step90_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (82327382555555555555555701457/427773724444444444444445184000:ℚ) b090_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b090_0_check (82327382555555555555555701457/427773724444444444444445184000:ℚ) (48113256151532977/250000000000000000:ℚ) (331105949087034497/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b090_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step90_0 (step90_0.height - b090_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (48113256151532977/250000000000000000:ℚ)) (d := (331105949087034497/250000000000000000:ℚ)) (by decide +kernel) (b090_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step90_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job90 step90_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (82327382555555555555555701457/427773724444444444444445184000:ℚ) b090_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b090_0_check (82327382555555555555555701457/427773724444444444444445184000:ℚ) (48113256151532977/250000000000000000:ℚ) (331105949087034497/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b090_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step90_1 (step90_1.height - b090_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (48113256151532977/250000000000000000:ℚ)) (d := (331105949087034497/250000000000000000:ℚ)) (by decide +kernel) (b090_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices90 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job90.block.steps) : PrimeHeightJob K1Square.r job90 s := by
  change s ∈ [step90_0, step90_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step90_0_paid pe
  · exact step90_1_paid pe
theorem step91_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job91 step91_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (45253271666666666666666746943/240622720000000000000000416000:ℚ) b091_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b091_0_check (45253271666666666666666746943/240622720000000000000000416000:ℚ) (188067326587724827/1000000000000000000:ℚ) (665904756771758921/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b091_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step91_0 (step91_0.height - b091_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (188067326587724827/1000000000000000000:ℚ)) (d := (665904756771758921/500000000000000000:ℚ)) (by decide +kernel) (b091_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step91_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job91 step91_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (45253271666666666666666746943/240622720000000000000000416000:ℚ) b091_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b091_0_check (45253271666666666666666746943/240622720000000000000000416000:ℚ) (188067326587724827/1000000000000000000:ℚ) (665904756771758921/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b091_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step91_1 (step91_1.height - b091_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (188067326587724827/1000000000000000000:ℚ)) (d := (665904756771758921/500000000000000000:ℚ)) (by decide +kernel) (b091_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices91 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job91.block.steps) : PrimeHeightJob K1Square.r job91 s := by
  change s ∈ [step91_0, step91_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step91_0_paid pe
  · exact step91_1_paid pe
theorem step92_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job92 step92_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (703456362333333333333334582663/3849963520000000000000006656000:ℚ) b092_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b092_0_check (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (36543533915528287/200000000000000000:ℚ) (1331739154848138697/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b092_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step92_0 (step92_0.height - b092_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (36543533915528287/200000000000000000:ℚ)) (d := (1331739154848138697/1000000000000000000:ℚ)) (by decide +kernel) (b092_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job92 step92_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (703456362333333333333334582663/3849963520000000000000006656000:ℚ) b092_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b092_0_check (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (36543533915528287/200000000000000000:ℚ) (1331739154848138697/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b092_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step92_1 (step92_1.height - b092_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (36543533915528287/200000000000000000:ℚ)) (d := (1331739154848138697/1000000000000000000:ℚ)) (by decide +kernel) (b092_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job92 step92_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (703456362333333333333334582663/3849963520000000000000006656000:ℚ) b092_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b092_0_check (703456362333333333333334582663/3849963520000000000000006656000:ℚ) (36543533915528287/200000000000000000:ℚ) (1331739154848138697/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b092_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step92_2 (step92_2.height - b092_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (36543533915528287/200000000000000000:ℚ)) (d := (1331739154848138697/1000000000000000000:ℚ)) (by decide +kernel) (b092_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices92 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job92.block.steps) : PrimeHeightJob K1Square.r job92 s := by
  change s ∈ [step92_0, step92_1, step92_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step92_0_paid pe
  · exact step92_1_paid pe
  · exact step92_2_paid pe
theorem step93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job93 step93_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (692902595666666666666667898163/3849963520000000000000006656000:ℚ) b093_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b093_0_check (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (179976405508036259/1000000000000000000:ℚ) (166461695703179443/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b093_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step93_0 (step93_0.height - b093_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (179976405508036259/1000000000000000000:ℚ)) (d := (166461695703179443/125000000000000000:ℚ)) (by decide +kernel) (b093_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job93 step93_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (692902595666666666666667898163/3849963520000000000000006656000:ℚ) b093_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b093_0_check (692902595666666666666667898163/3849963520000000000000006656000:ℚ) (179976405508036259/1000000000000000000:ℚ) (166461695703179443/125000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b093_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step93_1 (step93_1.height - b093_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (179976405508036259/1000000000000000000:ℚ)) (d := (166461695703179443/125000000000000000:ℚ)) (by decide +kernel) (b093_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices93 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job93.block.steps) : PrimeHeightJob K1Square.r job93 s := by
  change s ∈ [step93_0, step93_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step93_0_paid pe
  · exact step93_1_paid pe
theorem step94_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job94 step94_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (169395873666666666666666967997/962490880000000000000001664000:ℚ) b094_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b094_0_check (169395873666666666666666967997/962490880000000000000001664000:ℚ) (87998690266377727/500000000000000000:ℚ) (1331612850420903509/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b094_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step94_0 (step94_0.height - b094_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (87998690266377727/500000000000000000:ℚ)) (d := (1331612850420903509/1000000000000000000:ℚ)) (by decide +kernel) (b094_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step94_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job94 step94_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (169395873666666666666666967997/962490880000000000000001664000:ℚ) b094_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b094_0_check (169395873666666666666666967997/962490880000000000000001664000:ℚ) (87998690266377727/500000000000000000:ℚ) (1331612850420903509/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b094_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step94_1 (step94_1.height - b094_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (87998690266377727/500000000000000000:ℚ)) (d := (1331612850420903509/1000000000000000000:ℚ)) (by decide +kernel) (b094_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices94 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job94.block.steps) : PrimeHeightJob K1Square.r job94 s := by
  change s ∈ [step94_0, step94_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step94_0_paid pe
  · exact step94_1_paid pe
theorem step95_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job95 step95_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (6948226333333333333333345703/40103786666666666666666736000:ℚ) b095_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b095_0_check (6948226333333333333333345703/40103786666666666666666736000:ℚ) (173256116463150279/1000000000000000000:ℚ) (1331545186336465219/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b095_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step95_0 (step95_0.height - b095_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (173256116463150279/1000000000000000000:ℚ)) (d := (1331545186336465219/1000000000000000000:ℚ)) (by decide +kernel) (b095_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step95_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job95 step95_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (6948226333333333333333345703/40103786666666666666666736000:ℚ) b095_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b095_0_check (6948226333333333333333345703/40103786666666666666666736000:ℚ) (173256116463150279/1000000000000000000:ℚ) (1331545186336465219/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b095_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step95_1 (step95_1.height - b095_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (173256116463150279/1000000000000000000:ℚ)) (d := (1331545186336465219/1000000000000000000:ℚ)) (by decide +kernel) (b095_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices95 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job95.block.steps) : PrimeHeightJob K1Square.r job95 s := by
  change s ∈ [step95_0, step95_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step95_0_paid pe
  · exact step95_1_paid pe
theorem step96_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job96 step96_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (36177726555555555555555620041/213886862222222222222222592000:ℚ) b096_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b096_0_check (36177726555555555555555620041/213886862222222222222222592000:ℚ) (42286055089685629/250000000000000000:ℚ) (1331420883990419747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b096_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step96_0 (step96_0.height - b096_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (42286055089685629/250000000000000000:ℚ)) (d := (1331420883990419747/1000000000000000000:ℚ)) (by decide +kernel) (b096_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step96_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job96 step96_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (36177726555555555555555620041/213886862222222222222222592000:ℚ) b096_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b096_0_check (36177726555555555555555620041/213886862222222222222222592000:ℚ) (42286055089685629/250000000000000000:ℚ) (1331420883990419747/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b096_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step96_1 (step96_1.height - b096_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (42286055089685629/250000000000000000:ℚ)) (d := (1331420883990419747/1000000000000000000:ℚ)) (by decide +kernel) (b096_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices96 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job96.block.steps) : PrimeHeightJob K1Square.r job96 s := by
  change s ∈ [step96_0, step96_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step96_0_paid pe
  · exact step96_1_paid pe
theorem step97_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job97 step97_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (314769823666666666666667228519/1924981760000000000000003328000:ℚ) b097_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b097_0_check (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (32703668180904391/200000000000000000:ℚ) (83199625213907113/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b097_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step97_0 (step97_0.height - b097_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (32703668180904391/200000000000000000:ℚ)) (d := (83199625213907113/62500000000000000:ℚ)) (by decide +kernel) (b097_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step97_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job97 step97_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (314769823666666666666667228519/1924981760000000000000003328000:ℚ) b097_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b097_0_check (314769823666666666666667228519/1924981760000000000000003328000:ℚ) (32703668180904391/200000000000000000:ℚ) (83199625213907113/62500000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b097_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step97_1 (step97_1.height - b097_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (32703668180904391/200000000000000000:ℚ)) (d := (83199625213907113/62500000000000000:ℚ)) (by decide +kernel) (b097_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices97 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job97.block.steps) : PrimeHeightJob K1Square.r job97 s := by
  change s ∈ [step97_0, step97_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step97_0_paid pe
  · exact step97_1_paid pe
theorem step98_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job98 step98_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (38356812333333333333333401893/240622720000000000000000416000:ℚ) b098_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b098_0_check (38356812333333333333333401893/240622720000000000000000416000:ℚ) (9962902800007137/62500000000000000:ℚ) (665486860708997313/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b098_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step98_0 (step98_0.height - b098_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (9962902800007137/62500000000000000:ℚ)) (d := (665486860708997313/500000000000000000:ℚ)) (by decide +kernel) (b098_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step98_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job98 step98_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (38356812333333333333333401893/240622720000000000000000416000:ℚ) b098_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b098_0_check (38356812333333333333333401893/240622720000000000000000416000:ℚ) (9962902800007137/62500000000000000:ℚ) (665486860708997313/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b098_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step98_1 (step98_1.height - b098_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (9962902800007137/62500000000000000:ℚ)) (d := (665486860708997313/500000000000000000:ℚ)) (by decide +kernel) (b098_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step98_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job98 step98_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (38356812333333333333333401893/240622720000000000000000416000:ℚ) b098_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b098_0_check (38356812333333333333333401893/240622720000000000000000416000:ℚ) (9962902800007137/62500000000000000:ℚ) (665486860708997313/500000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b098_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step98_2 (step98_2.height - b098_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (9962902800007137/62500000000000000:ℚ)) (d := (665486860708997313/500000000000000000:ℚ)) (by decide +kernel) (b098_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices98 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job98.block.steps) : PrimeHeightJob K1Square.r job98 s := by
  change s ∈ [step98_0, step98_1, step98_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step98_0_paid pe
  · exact step98_1_paid pe
  · exact step98_2_paid pe
theorem step99_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job99 step99_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (149863335666666666666666934847/962490880000000000000001664000:ℚ) b099_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b099_0_check (149863335666666666666666934847/962490880000000000000001664000:ℚ) (31140728453794111/200000000000000000:ℚ) (332681068346682033/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b099_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step99_0 (step99_0.height - b099_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (31140728453794111/200000000000000000:ℚ)) (d := (332681068346682033/250000000000000000:ℚ)) (by decide +kernel) (b099_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step99_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job99 step99_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (149863335666666666666666934847/962490880000000000000001664000:ℚ) b099_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b099_0_check (149863335666666666666666934847/962490880000000000000001664000:ℚ) (31140728453794111/200000000000000000:ℚ) (332681068346682033/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b099_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step99_1 (step99_1.height - b099_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (31140728453794111/200000000000000000:ℚ)) (d := (332681068346682033/250000000000000000:ℚ)) (by decide +kernel) (b099_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices99 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job99.block.steps) : PrimeHeightJob K1Square.r job99 s := by
  change s ∈ [step99_0, step99_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step99_0_paid pe
  · exact step99_1_paid pe
theorem step100_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job100 step100_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (2232398166666666666666670673/15038920000000000000000026000:ℚ) b100_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b100_0_check (2232398166666666666666670673/15038920000000000000000026000:ℚ) (14844138852169349/100000000000000000:ℚ) (1330045281996624627/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b100_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step100_0 (step100_0.height - b100_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (14844138852169349/100000000000000000:ℚ)) (d := (1330045281996624627/1000000000000000000:ℚ)) (by decide +kernel) (b100_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step100_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job100 step100_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (2232398166666666666666670673/15038920000000000000000026000:ℚ) b100_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b100_0_check (2232398166666666666666670673/15038920000000000000000026000:ℚ) (14844138852169349/100000000000000000:ℚ) (1330045281996624627/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b100_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step100_1 (step100_1.height - b100_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (14844138852169349/100000000000000000:ℚ)) (d := (1330045281996624627/1000000000000000000:ℚ)) (by decide +kernel) (b100_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step100_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job100 step100_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (2232398166666666666666670673/15038920000000000000000026000:ℚ) b100_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b100_0_check (2232398166666666666666670673/15038920000000000000000026000:ℚ) (14844138852169349/100000000000000000:ℚ) (1330045281996624627/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b100_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step100_2 (step100_2.height - b100_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (14844138852169349/100000000000000000:ℚ)) (d := (1330045281996624627/1000000000000000000:ℚ)) (by decide +kernel) (b100_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step100_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job100 step100_3 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (2232398166666666666666670673/15038920000000000000000026000:ℚ) b100_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b100_0_check (2232398166666666666666670673/15038920000000000000000026000:ℚ) (14844138852169349/100000000000000000:ℚ) (1330045281996624627/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b100_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step100_3 (step100_3.height - b100_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (14844138852169349/100000000000000000:ℚ)) (d := (1330045281996624627/1000000000000000000:ℚ)) (by decide +kernel) (b100_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices100 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job100.block.steps) : PrimeHeightJob K1Square.r job100 s := by
  change s ∈ [step100_0, step100_1, step100_2, step100_3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact step100_0_paid pe
  · exact step100_1_paid pe
  · exact step100_2_paid pe
  · exact step100_3_paid pe
theorem step101_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job101 step101_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (70186507666666666666666792811/481245440000000000000000832000:ℚ) b101_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b101_0_check (70186507666666666666666792811/481245440000000000000000832000:ℚ) (145843475767098523/1000000000000000000:ℚ) (26594458155336987/20000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b101_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step101_0 (step101_0.height - b101_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (145843475767098523/1000000000000000000:ℚ)) (d := (26594458155336987/20000000000000000:ℚ)) (by decide +kernel) (b101_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step101_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job101 step101_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (70186507666666666666666792811/481245440000000000000000832000:ℚ) b101_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b101_0_check (70186507666666666666666792811/481245440000000000000000832000:ℚ) (145843475767098523/1000000000000000000:ℚ) (26594458155336987/20000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b101_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step101_1 (step101_1.height - b101_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (145843475767098523/1000000000000000000:ℚ)) (d := (26594458155336987/20000000000000000:ℚ)) (by decide +kernel) (b101_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step101_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job101 step101_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (70186507666666666666666792811/481245440000000000000000832000:ℚ) b101_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b101_0_check (70186507666666666666666792811/481245440000000000000000832000:ℚ) (145843475767098523/1000000000000000000:ℚ) (26594458155336987/20000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b101_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step101_2 (step101_2.height - b101_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (145843475767098523/1000000000000000000:ℚ)) (d := (26594458155336987/20000000000000000:ℚ)) (by decide +kernel) (b101_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step101_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job101 step101_3 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (70186507666666666666666792811/481245440000000000000000832000:ℚ) b101_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b101_0_check (70186507666666666666666792811/481245440000000000000000832000:ℚ) (145843475767098523/1000000000000000000:ℚ) (26594458155336987/20000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b101_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step101_3 (step101_3.height - b101_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (145843475767098523/1000000000000000000:ℚ)) (d := (26594458155336987/20000000000000000:ℚ)) (by decide +kernel) (b101_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices101 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job101.block.steps) : PrimeHeightJob K1Square.r job101 s := by
  change s ∈ [step101_0, step101_1, step101_2, step101_3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact step101_0_paid pe
  · exact step101_1_paid pe
  · exact step101_2_paid pe
  · exact step101_3_paid pe
theorem step102_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job102 step102_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (11566501666666666666666687481/80207573333333333333333472000:ℚ) b102_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b102_0_check (11566501666666666666666687481/80207573333333333333333472000:ℚ) (72103550737021009/500000000000000000:ℚ) (1329493085670299149/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b102_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step102_0 (step102_0.height - b102_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (72103550737021009/500000000000000000:ℚ)) (d := (1329493085670299149/1000000000000000000:ℚ)) (by decide +kernel) (b102_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step102_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job102 step102_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (11566501666666666666666687481/80207573333333333333333472000:ℚ) b102_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b102_0_check (11566501666666666666666687481/80207573333333333333333472000:ℚ) (72103550737021009/500000000000000000:ℚ) (1329493085670299149/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b102_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step102_1 (step102_1.height - b102_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (72103550737021009/500000000000000000:ℚ)) (d := (1329493085670299149/1000000000000000000:ℚ)) (by decide +kernel) (b102_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step102_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job102 step102_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (11566501666666666666666687481/80207573333333333333333472000:ℚ) b102_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b102_0_check (11566501666666666666666687481/80207573333333333333333472000:ℚ) (72103550737021009/500000000000000000:ℚ) (1329493085670299149/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b102_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step102_2 (step102_2.height - b102_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (72103550737021009/500000000000000000:ℚ)) (d := (1329493085670299149/1000000000000000000:ℚ)) (by decide +kernel) (b102_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices102 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job102.block.steps) : PrimeHeightJob K1Square.r job102 s := by
  change s ∈ [step102_0, step102_1, step102_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step102_0_paid pe
  · exact step102_1_paid pe
  · exact step102_2_paid pe
theorem step103_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job103 step103_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (136159578333333333333333578647/962490880000000000000001664000:ℚ) b103_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b103_0_check (136159578333333333333333578647/962490880000000000000001664000:ℚ) (141465837404436843/1000000000000000000:ℚ) (265810987921970639/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b103_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step103_0 (step103_0.height - b103_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (141465837404436843/1000000000000000000:ℚ)) (d := (265810987921970639/200000000000000000:ℚ)) (by decide +kernel) (b103_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step103_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job103 step103_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (136159578333333333333333578647/962490880000000000000001664000:ℚ) b103_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b103_0_check (136159578333333333333333578647/962490880000000000000001664000:ℚ) (141465837404436843/1000000000000000000:ℚ) (265810987921970639/200000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b103_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step103_1 (step103_1.height - b103_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (141465837404436843/1000000000000000000:ℚ)) (d := (265810987921970639/200000000000000000:ℚ)) (by decide +kernel) (b103_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices103 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job103.block.steps) : PrimeHeightJob K1Square.r job103 s := by
  change s ∈ [step103_0, step103_1] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact step103_0_paid pe
  · exact step103_1_paid pe
theorem step104_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job104 step104_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (14851012333333333333333360133/106943431111111111111111296000:ℚ) b104_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b104_0_check (14851012333333333333333360133/106943431111111111111111296000:ℚ) (69418727540323737/500000000000000000:ℚ) (1297457211824381373/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b104_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step104_0 (step104_0.height - b104_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69418727540323737/500000000000000000:ℚ)) (d := (1297457211824381373/1000000000000000000:ℚ)) (by decide +kernel) (b104_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step104_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job104 step104_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (14851012333333333333333360133/106943431111111111111111296000:ℚ) b104_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b104_0_check (14851012333333333333333360133/106943431111111111111111296000:ℚ) (69418727540323737/500000000000000000:ℚ) (1297457211824381373/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b104_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step104_1 (step104_1.height - b104_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69418727540323737/500000000000000000:ℚ)) (d := (1297457211824381373/1000000000000000000:ℚ)) (by decide +kernel) (b104_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step104_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job104 step104_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (14851012333333333333333360133/106943431111111111111111296000:ℚ) b104_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b104_0_check (14851012333333333333333360133/106943431111111111111111296000:ℚ) (69418727540323737/500000000000000000:ℚ) (1297457211824381373/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b104_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step104_2 (step104_2.height - b104_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (69418727540323737/500000000000000000:ℚ)) (d := (1297457211824381373/1000000000000000000:ℚ)) (by decide +kernel) (b104_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices104 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job104.block.steps) : PrimeHeightJob K1Square.r job104 s := by
  change s ∈ [step104_0, step104_1, step104_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step104_0_paid pe
  · exact step104_1_paid pe
  · exact step104_2_paid pe
theorem step105_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job105 step105_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (9946746128205128205128223119/74037760000000000000000128000:ℚ) b105_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b105_0_check (9946746128205128205128223119/74037760000000000000000128000:ℚ) (16786334198814147/125000000000000000:ℚ) (1284560405322167529/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b105_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step105_0 (step105_0.height - b105_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (16786334198814147/125000000000000000:ℚ)) (d := (1284560405322167529/1000000000000000000:ℚ)) (by decide +kernel) (b105_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step105_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job105 step105_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (9946746128205128205128223119/74037760000000000000000128000:ℚ) b105_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b105_0_check (9946746128205128205128223119/74037760000000000000000128000:ℚ) (16786334198814147/125000000000000000:ℚ) (1284560405322167529/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b105_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step105_1 (step105_1.height - b105_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (16786334198814147/125000000000000000:ℚ)) (d := (1284560405322167529/1000000000000000000:ℚ)) (by decide +kernel) (b105_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step105_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job105 step105_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (9946746128205128205128223119/74037760000000000000000128000:ℚ) b105_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b105_0_check (9946746128205128205128223119/74037760000000000000000128000:ℚ) (16786334198814147/125000000000000000:ℚ) (1284560405322167529/1000000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b105_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step105_2 (step105_2.height - b105_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (16786334198814147/125000000000000000:ℚ)) (d := (1284560405322167529/1000000000000000000:ℚ)) (by decide +kernel) (b105_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices105 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job105.block.steps) : PrimeHeightJob K1Square.r job105 s := by
  change s ∈ [step105_0, step105_1, step105_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step105_0_paid pe
  · exact step105_1_paid pe
  · exact step105_2_paid pe
theorem step106_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job106 step106_0 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (124030816333333333333333558297/962490880000000000000001664000:ℚ) b106_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b106_0_check (124030816333333333333333558297/962490880000000000000001664000:ℚ) (128805122755414239/1000000000000000000:ℚ) (320619497560519997/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b106_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step106_0 (step106_0.height - b106_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (128805122755414239/1000000000000000000:ℚ)) (d := (320619497560519997/250000000000000000:ℚ)) (by decide +kernel) (b106_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step106_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job106 step106_1 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (124030816333333333333333558297/962490880000000000000001664000:ℚ) b106_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b106_0_check (124030816333333333333333558297/962490880000000000000001664000:ℚ) (128805122755414239/1000000000000000000:ℚ) (320619497560519997/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b106_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step106_1 (step106_1.height - b106_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (128805122755414239/1000000000000000000:ℚ)) (d := (320619497560519997/250000000000000000:ℚ)) (by decide +kernel) (b106_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem step106_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob K1Square.r job106 step106_2 := by
  apply G28.squareCell_price H25.squareAPI K1Square.r _ _ (124030816333333333333333558297/962490880000000000000001664000:ℚ) b106_0.cut rfl (by decide +kernel) (fun n hn hc => (K1Frozen.geometry n hn hc).1) K1Square.delta_ok
  apply Q7.squareTariff_of_pairs pe b106_0_check (124030816333333333333333558297/962490880000000000000001664000:ℚ) (128805122755414239/1000000000000000000:ℚ) (320619497560519997/250000000000000000:ℚ) (500005281308769247/500000000000000000:ℚ) rfl (b106_0_gram pe) (fun n hn hc => (K1Frozen.geometry n hn hc).1) step106_2 (step106_2.height - b106_0.claim) (by decide +kernel)
  · exact K1Square.main_price (g := (128805122755414239/1000000000000000000:ℚ)) (d := (320619497560519997/250000000000000000:ℚ)) (by decide +kernel) (b106_0_gram pe)
  · exact le_of_eq (sub_add_cancel _ _)
theorem prices106 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s ∈ job106.block.steps) : PrimeHeightJob K1Square.r job106 s := by
  change s ∈ [step106_0, step106_1, step106_2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact step106_0_paid pe
  · exact step106_1_paid pe
  · exact step106_2_paid pe
theorem all_square_prices (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j ∈ squareJobs) :
    ∃ b, newPlan.jobs[j]? = some b ∧ ∀ s ∈ b.block.steps, PrimeHeightJob K1Square.r b s := by
  simp only [squareJobs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨job15,rfl,prices15 pe⟩
  · exact ⟨job16,rfl,prices16 pe⟩
  · exact ⟨job17,rfl,prices17 pe⟩
  · exact ⟨job18,rfl,prices18 pe⟩
  · exact ⟨job19,rfl,prices19 pe⟩
  · exact ⟨job20,rfl,prices20 pe⟩
  · exact ⟨job21,rfl,prices21 pe⟩
  · exact ⟨job22,rfl,prices22 pe⟩
  · exact ⟨job23,rfl,prices23 pe⟩
  · exact ⟨job24,rfl,prices24 pe⟩
  · exact ⟨job25,rfl,prices25 pe⟩
  · exact ⟨job26,rfl,prices26 pe⟩
  · exact ⟨job27,rfl,prices27 pe⟩
  · exact ⟨job28,rfl,prices28 pe⟩
  · exact ⟨job29,rfl,prices29 pe⟩
  · exact ⟨job30,rfl,prices30 pe⟩
  · exact ⟨job31,rfl,prices31 pe⟩
  · exact ⟨job32,rfl,prices32 pe⟩
  · exact ⟨job33,rfl,prices33 pe⟩
  · exact ⟨job34,rfl,prices34 pe⟩
  · exact ⟨job35,rfl,prices35 pe⟩
  · exact ⟨job36,rfl,prices36 pe⟩
  · exact ⟨job37,rfl,prices37 pe⟩
  · exact ⟨job38,rfl,prices38 pe⟩
  · exact ⟨job39,rfl,prices39 pe⟩
  · exact ⟨job40,rfl,prices40 pe⟩
  · exact ⟨job41,rfl,prices41 pe⟩
  · exact ⟨job42,rfl,prices42 pe⟩
  · exact ⟨job43,rfl,prices43 pe⟩
  · exact ⟨job44,rfl,prices44 pe⟩
  · exact ⟨job45,rfl,prices45 pe⟩
  · exact ⟨job46,rfl,prices46 pe⟩
  · exact ⟨job47,rfl,prices47 pe⟩
  · exact ⟨job48,rfl,prices48 pe⟩
  · exact ⟨job49,rfl,prices49 pe⟩
  · exact ⟨job52,rfl,prices52 pe⟩
  · exact ⟨job53,rfl,prices53 pe⟩
  · exact ⟨job54,rfl,prices54 pe⟩
  · exact ⟨job55,rfl,prices55 pe⟩
  · exact ⟨job56,rfl,prices56 pe⟩
  · exact ⟨job57,rfl,prices57 pe⟩
  · exact ⟨job58,rfl,prices58 pe⟩
  · exact ⟨job59,rfl,prices59 pe⟩
  · exact ⟨job60,rfl,prices60 pe⟩
  · exact ⟨job61,rfl,prices61 pe⟩
  · exact ⟨job62,rfl,prices62 pe⟩
  · exact ⟨job63,rfl,prices63 pe⟩
  · exact ⟨job64,rfl,prices64 pe⟩
  · exact ⟨job65,rfl,prices65 pe⟩
  · exact ⟨job66,rfl,prices66 pe⟩
  · exact ⟨job67,rfl,prices67 pe⟩
  · exact ⟨job68,rfl,prices68 pe⟩
  · exact ⟨job69,rfl,prices69 pe⟩
  · exact ⟨job70,rfl,prices70 pe⟩
  · exact ⟨job71,rfl,prices71 pe⟩
  · exact ⟨job72,rfl,prices72 pe⟩
  · exact ⟨job73,rfl,prices73 pe⟩
  · exact ⟨job74,rfl,prices74 pe⟩
  · exact ⟨job75,rfl,prices75 pe⟩
  · exact ⟨job76,rfl,prices76 pe⟩
  · exact ⟨job77,rfl,prices77 pe⟩
  · exact ⟨job78,rfl,prices78 pe⟩
  · exact ⟨job79,rfl,prices79 pe⟩
  · exact ⟨job80,rfl,prices80 pe⟩
  · exact ⟨job81,rfl,prices81 pe⟩
  · exact ⟨job82,rfl,prices82 pe⟩
  · exact ⟨job83,rfl,prices83 pe⟩
  · exact ⟨job84,rfl,prices84 pe⟩
  · exact ⟨job85,rfl,prices85 pe⟩
  · exact ⟨job86,rfl,prices86 pe⟩
  · exact ⟨job87,rfl,prices87 pe⟩
  · exact ⟨job88,rfl,prices88 pe⟩
  · exact ⟨job89,rfl,prices89 pe⟩
  · exact ⟨job90,rfl,prices90 pe⟩
  · exact ⟨job91,rfl,prices91 pe⟩
  · exact ⟨job92,rfl,prices92 pe⟩
  · exact ⟨job93,rfl,prices93 pe⟩
  · exact ⟨job94,rfl,prices94 pe⟩
  · exact ⟨job95,rfl,prices95 pe⟩
  · exact ⟨job96,rfl,prices96 pe⟩
  · exact ⟨job97,rfl,prices97 pe⟩
  · exact ⟨job98,rfl,prices98 pe⟩
  · exact ⟨job99,rfl,prices99 pe⟩
  · exact ⟨job100,rfl,prices100 pe⟩
  · exact ⟨job101,rfl,prices101 pe⟩
  · exact ⟨job102,rfl,prices102 pe⟩
  · exact ⟨job103,rfl,prices103 pe⟩
  · exact ⟨job104,rfl,prices104 pe⟩
  · exact ⟨job105,rfl,prices105 pe⟩
  · exact ⟨job106,rfl,prices106 pe⟩
#print axioms all_square_prices
end
end K1Repriced
