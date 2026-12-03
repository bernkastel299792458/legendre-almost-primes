import SquareFrozen
namespace K1Repriced
open LegendreP2.Skeleton LegendreP2.Proofs Q7 Q7.Row00 H25 G28
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
def heightOnly (j : BlockJob) (es : List AbelStep) : BlockJob := {j with block := {j.block with steps := es}}
theorem same_osc (j : BlockJob) (es : List AbelStep) : OscillationJob K1Square.r (heightOnly j es) ↔ OscillationJob K1Square.r j := Iff.rfl
def step15_0 : AbelStep := {Q4.job00_15.block.steps[0]'(by decide +kernel) with height := (469687524247220457/200000000000000000:ℚ) }
def job15 : BlockJob := heightOnly Q4.job00_15 [step15_0]
def step16_0 : AbelStep := {Q4.job00_16.block.steps[0]'(by decide +kernel) with height := (1160830926501869921/500000000000000000:ℚ) }
def step16_1 : AbelStep := {Q4.job00_16.block.steps[1]'(by decide +kernel) with height := (1158796849876508523/500000000000000000:ℚ) }
def job16 : BlockJob := heightOnly Q4.job00_16 [step16_0, step16_1]
def step17_0 : AbelStep := {Q4.job00_17.block.steps[0]'(by decide +kernel) with height := (2309005157105134563/1000000000000000000:ℚ) }
def job17 : BlockJob := heightOnly Q4.job00_17 [step17_0]
def step18_0 : AbelStep := {Q4.job00_18.block.steps[0]'(by decide +kernel) with height := (2296630123410085403/1000000000000000000:ℚ) }
def job18 : BlockJob := heightOnly Q4.job00_18 [step18_0]
def step19_0 : AbelStep := {Q4.job00_19.block.steps[0]'(by decide +kernel) with height := (2284522720146051943/1000000000000000000:ℚ) }
def job19 : BlockJob := heightOnly Q4.job00_19 [step19_0]
def step20_0 : AbelStep := {Q4.job00_20.block.steps[0]'(by decide +kernel) with height := (2271831923508720621/1000000000000000000:ℚ) }
def step20_1 : AbelStep := {Q4.job00_20.block.steps[1]'(by decide +kernel) with height := (2269255277541805651/1000000000000000000:ℚ) }
def job20 : BlockJob := heightOnly Q4.job00_20 [step20_0, step20_1]
def step21_0 : AbelStep := {Q4.job00_21.block.steps[0]'(by decide +kernel) with height := (2259753641257212977/1000000000000000000:ℚ) }
def job21 : BlockJob := heightOnly Q4.job00_21 [step21_0]
def step22_0 : AbelStep := {Q4.job00_22.block.steps[0]'(by decide +kernel) with height := (280991675289784767/125000000000000000:ℚ) }
def job22 : BlockJob := heightOnly Q4.job00_22 [step22_0]
def step23_0 : AbelStep := {Q4.job00_23.block.steps[0]'(by decide +kernel) with height := (2236362648096738027/1000000000000000000:ℚ) }
def job23 : BlockJob := heightOnly Q4.job00_23 [step23_0]
def step24_0 : AbelStep := {Q4.job00_24.block.steps[0]'(by decide +kernel) with height := (111252211542237621/50000000000000000:ℚ) }
def step24_1 : AbelStep := {Q4.job00_24.block.steps[1]'(by decide +kernel) with height := (1111946645924538639/500000000000000000:ℚ) }
def job24 : BlockJob := heightOnly Q4.job00_24 [step24_0, step24_1]
def step25_0 : AbelStep := {Q4.job00_25.block.steps[0]'(by decide +kernel) with height := (2213969804998854761/1000000000000000000:ℚ) }
def job25 : BlockJob := heightOnly Q4.job00_25 [step25_0]
def step26_0 : AbelStep := {Q4.job00_26.block.steps[0]'(by decide +kernel) with height := (1101565562906991539/500000000000000000:ℚ) }
def job26 : BlockJob := heightOnly Q4.job00_26 [step26_0]
def step27_0 : AbelStep := {Q4.job00_27.block.steps[0]'(by decide +kernel) with height := (1096265637171869339/500000000000000000:ℚ) }
def step27_1 : AbelStep := {Q4.job00_27.block.steps[1]'(by decide +kernel) with height := (17100020346285609/7812500000000000:ℚ) }
def job27 : BlockJob := heightOnly Q4.job00_27 [step27_0, step27_1]
def step28_0 : AbelStep := {Q4.job00_28.block.steps[0]'(by decide +kernel) with height := (136385051738570111/62500000000000000:ℚ) }
def job28 : BlockJob := heightOnly Q4.job00_28 [step28_0]
def step29_0 : AbelStep := {Q4.job00_29.block.steps[0]'(by decide +kernel) with height := (2172001662452535073/1000000000000000000:ℚ) }
def job29 : BlockJob := heightOnly Q4.job00_29 [step29_0]
def step30_0 : AbelStep := {Q4.job00_30.block.steps[0]'(by decide +kernel) with height := (2162066014344158533/1000000000000000000:ℚ) }
def job30 : BlockJob := heightOnly Q4.job00_30 [step30_0]
def step31_0 : AbelStep := {Q4.job00_31.block.steps[0]'(by decide +kernel) with height := (1076174724110636921/500000000000000000:ℚ) }
def step31_1 : AbelStep := {Q4.job00_31.block.steps[1]'(by decide +kernel) with height := (215003472620899667/100000000000000000:ℚ) }
def job31 : BlockJob := heightOnly Q4.job00_31 [step31_0, step31_1]
def step32_0 : AbelStep := {Q4.job00_32.block.steps[0]'(by decide +kernel) with height := (1071424051753589837/500000000000000000:ℚ) }
def job32 : BlockJob := heightOnly Q4.job00_32 [step32_0]
def step33_0 : AbelStep := {Q4.job00_33.block.steps[0]'(by decide +kernel) with height := (85342092569476413/40000000000000000:ℚ) }
def job33 : BlockJob := heightOnly Q4.job00_33 [step33_0]
def step34_0 : AbelStep := {Q4.job00_34.block.steps[0]'(by decide +kernel) with height := (2124471697760548347/1000000000000000000:ℚ) }
def job34 : BlockJob := heightOnly Q4.job00_34 [step34_0]
def step35_0 : AbelStep := {Q4.job00_35.block.steps[0]'(by decide +kernel) with height := (2115595403030376861/1000000000000000000:ℚ) }
def step35_1 : AbelStep := {Q4.job00_35.block.steps[1]'(by decide +kernel) with height := (132167542102137571/62500000000000000:ℚ) }
def job35 : BlockJob := heightOnly Q4.job00_35 [step35_0, step35_1]
def step36_0 : AbelStep := {Q4.job00_36.block.steps[0]'(by decide +kernel) with height := (1053459705778049971/500000000000000000:ℚ) }
def job36 : BlockJob := heightOnly Q4.job00_36 [step36_0]
def step37_0 : AbelStep := {Q4.job00_37.block.steps[0]'(by decide +kernel) with height := (419688027502708909/200000000000000000:ℚ) }
def job37 : BlockJob := heightOnly Q4.job00_37 [step37_0]
def step38_0 : AbelStep := {Q4.job00_38.block.steps[0]'(by decide +kernel) with height := (1045077173990615751/500000000000000000:ℚ) }
def step38_1 : AbelStep := {Q4.job00_38.block.steps[1]'(by decide +kernel) with height := (1043342977602710659/500000000000000000:ℚ) }
def job38 : BlockJob := heightOnly Q4.job00_38 [step38_0, step38_1]
def step39_0 : AbelStep := {Q4.job00_39.block.steps[0]'(by decide +kernel) with height := (2082060535156648617/1000000000000000000:ℚ) }
def job39 : BlockJob := heightOnly Q4.job00_39 [step39_0]
def step40_0 : AbelStep := {Q4.job00_40.block.steps[0]'(by decide +kernel) with height := (1037076558384983209/500000000000000000:ℚ) }
def job40 : BlockJob := heightOnly Q4.job00_40 [step40_0]
def step41_0 : AbelStep := {Q4.job00_41.block.steps[0]'(by decide +kernel) with height := (2066427426989440467/1000000000000000000:ℚ) }
def job41 : BlockJob := heightOnly Q4.job00_41 [step41_0]
def step42_0 : AbelStep := {Q4.job00_42.block.steps[0]'(by decide +kernel) with height := (2058885095035639871/1000000000000000000:ℚ) }
def step42_1 : AbelStep := {Q4.job00_42.block.steps[1]'(by decide +kernel) with height := (205680951694986013/100000000000000000:ℚ) }
def job42 : BlockJob := heightOnly Q4.job00_42 [step42_0, step42_1]
def step43_0 : AbelStep := {Q4.job00_43.block.steps[0]'(by decide +kernel) with height := (512880198144425293/250000000000000000:ℚ) }
def job43 : BlockJob := heightOnly Q4.job00_43 [step43_0]
def step44_0 : AbelStep := {Q4.job00_44.block.steps[0]'(by decide +kernel) with height := (2044330202235871371/1000000000000000000:ℚ) }
def job44 : BlockJob := heightOnly Q4.job00_44 [step44_0]
def step45_0 : AbelStep := {Q4.job00_45.block.steps[0]'(by decide +kernel) with height := (2037312874188655777/1000000000000000000:ℚ) }
def job45 : BlockJob := heightOnly Q4.job00_45 [step45_0]
def step46_0 : AbelStep := {Q4.job00_46.block.steps[0]'(by decide +kernel) with height := (1015232130397782441/500000000000000000:ℚ) }
def step46_1 : AbelStep := {Q4.job00_46.block.steps[1]'(by decide +kernel) with height := (2029775173162008621/1000000000000000000:ℚ) }
def job46 : BlockJob := heightOnly Q4.job00_46 [step46_0, step46_1]
def step47_0 : AbelStep := {Q4.job00_47.block.steps[0]'(by decide +kernel) with height := (2023780980227573557/1000000000000000000:ℚ) }
def job47 : BlockJob := heightOnly Q4.job00_47 [step47_0]
def step48_0 : AbelStep := {Q4.job00_48.block.steps[0]'(by decide +kernel) with height := (202254972458922889/100000000000000000:ℚ) }
def step48_1 : AbelStep := {Q4.job00_48.block.steps[1]'(by decide +kernel) with height := (503838684854459531/250000000000000000:ℚ) }
def job48 : BlockJob := heightOnly Q4.job00_48 [step48_0, step48_1]
def step49_0 : AbelStep := {Q4.job00_49.block.steps[0]'(by decide +kernel) with height := (2015298075306583403/1000000000000000000:ℚ) }
def step49_1 : AbelStep := {Q4.job00_49.block.steps[1]'(by decide +kernel) with height := (251174429289354403/125000000000000000:ℚ) }
def job49 : BlockJob := heightOnly Q4.job00_49 [step49_0, step49_1]
def step52_0 : AbelStep := {Q4.job00_52.block.steps[0]'(by decide +kernel) with height := (490060857103971931/250000000000000000:ℚ) }
def step52_1 : AbelStep := {Q4.job00_52.block.steps[1]'(by decide +kernel) with height := (1959986046951772239/1000000000000000000:ℚ) }
def step52_2 : AbelStep := {Q4.job00_52.block.steps[2]'(by decide +kernel) with height := (1945081199315495353/1000000000000000000:ℚ) }
def step52_3 : AbelStep := {Q4.job00_52.block.steps[3]'(by decide +kernel) with height := (965088175839609233/500000000000000000:ℚ) }
def job52 : BlockJob := heightOnly Q4.job00_52 [step52_0, step52_1, step52_2, step52_3]
def step53_0 : AbelStep := {Q4.job00_53.block.steps[0]'(by decide +kernel) with height := (1911653602733041683/1000000000000000000:ℚ) }
def step53_1 : AbelStep := {Q4.job00_53.block.steps[1]'(by decide +kernel) with height := (1899491270624237297/1000000000000000000:ℚ) }
def step53_2 : AbelStep := {Q4.job00_53.block.steps[2]'(by decide +kernel) with height := (117795985117419399/62500000000000000:ℚ) }
def job53 : BlockJob := heightOnly Q4.job00_53 [step53_0, step53_1, step53_2]
def step54_0 : AbelStep := {Q4.job00_54.block.steps[0]'(by decide +kernel) with height := (29615366924971049/15625000000000000:ℚ) }
def step54_1 : AbelStep := {Q4.job00_54.block.steps[1]'(by decide +kernel) with height := (1885956461313088311/1000000000000000000:ℚ) }
def step54_2 : AbelStep := {Q4.job00_54.block.steps[2]'(by decide +kernel) with height := (1871022465758597373/1000000000000000000:ℚ) }
def job54 : BlockJob := heightOnly Q4.job00_54 [step54_0, step54_1, step54_2]
def step55_0 : AbelStep := {Q4.job00_55.block.steps[0]'(by decide +kernel) with height := (471654500651947113/250000000000000000:ℚ) }
def step55_1 : AbelStep := {Q4.job00_55.block.steps[1]'(by decide +kernel) with height := (1879974191806653949/1000000000000000000:ℚ) }
def step55_2 : AbelStep := {Q4.job00_55.block.steps[2]'(by decide +kernel) with height := (1864813792028627877/1000000000000000000:ℚ) }
def job55 : BlockJob := heightOnly Q4.job00_55 [step55_0, step55_1, step55_2]
def step56_0 : AbelStep := {Q4.job00_56.block.steps[0]'(by decide +kernel) with height := (923853792742993047/500000000000000000:ℚ) }
def step56_1 : AbelStep := {Q4.job00_56.block.steps[1]'(by decide +kernel) with height := (1844014646020644139/1000000000000000000:ℚ) }
def step56_2 : AbelStep := {Q4.job00_56.block.steps[2]'(by decide +kernel) with height := (11430969676982093/6250000000000000:ℚ) }
def job56 : BlockJob := heightOnly Q4.job00_56 [step56_0, step56_1, step56_2]
def step57_0 : AbelStep := {Q4.job00_57.block.steps[0]'(by decide +kernel) with height := (368400387002174387/200000000000000000:ℚ) }
def step57_1 : AbelStep := {Q4.job00_57.block.steps[1]'(by decide +kernel) with height := (36824048925809049/20000000000000000:ℚ) }
def step57_2 : AbelStep := {Q4.job00_57.block.steps[2]'(by decide +kernel) with height := (1825890098477228639/1000000000000000000:ℚ) }
def step57_3 : AbelStep := {Q4.job00_57.block.steps[3]'(by decide +kernel) with height := (1810577750664004827/1000000000000000000:ℚ) }
def job57 : BlockJob := heightOnly Q4.job00_57 [step57_0, step57_1, step57_2, step57_3]
def step58_0 : AbelStep := {Q4.job00_58.block.steps[0]'(by decide +kernel) with height := (229516066905792561/125000000000000000:ℚ) }
def step58_1 : AbelStep := {Q4.job00_58.block.steps[1]'(by decide +kernel) with height := (1822747485346071233/1000000000000000000:ℚ) }
def step58_2 : AbelStep := {Q4.job00_58.block.steps[2]'(by decide +kernel) with height := (56474176615035523/31250000000000000:ℚ) }
def job58 : BlockJob := heightOnly Q4.job00_58 [step58_0, step58_1, step58_2]
def step59_0 : AbelStep := {Q4.job00_59.block.steps[0]'(by decide +kernel) with height := (183008999530239481/100000000000000000:ℚ) }
def step59_1 : AbelStep := {Q4.job00_59.block.steps[1]'(by decide +kernel) with height := (56860456830256737/31250000000000000:ℚ) }
def step59_2 : AbelStep := {Q4.job00_59.block.steps[2]'(by decide +kernel) with height := (1803690213209921951/1000000000000000000:ℚ) }
def job59 : BlockJob := heightOnly Q4.job00_59 [step59_0, step59_1, step59_2]
def step60_0 : AbelStep := {Q4.job00_60.block.steps[0]'(by decide +kernel) with height := (45642984621954971/25000000000000000:ℚ) }
def step60_1 : AbelStep := {Q4.job00_60.block.steps[1]'(by decide +kernel) with height := (363617920162412093/200000000000000000:ℚ) }
def step60_2 : AbelStep := {Q4.job00_60.block.steps[2]'(by decide +kernel) with height := (1801965055986470889/1000000000000000000:ℚ) }
def job60 : BlockJob := heightOnly Q4.job00_60 [step60_0, step60_1, step60_2]
def step61_0 : AbelStep := {Q4.job00_61.block.steps[0]'(by decide +kernel) with height := (223224916950568029/125000000000000000:ℚ) }
def step61_1 : AbelStep := {Q4.job00_61.block.steps[1]'(by decide +kernel) with height := (1781309512947081547/1000000000000000000:ℚ) }
def step61_2 : AbelStep := {Q4.job00_61.block.steps[2]'(by decide +kernel) with height := (353056798072439757/200000000000000000:ℚ) }
def job61 : BlockJob := heightOnly Q4.job00_61 [step61_0, step61_1, step61_2]
def step62_0 : AbelStep := {Q4.job00_62.block.steps[0]'(by decide +kernel) with height := (444647413738726873/250000000000000000:ℚ) }
def step62_1 : AbelStep := {Q4.job00_62.block.steps[1]'(by decide +kernel) with height := (355433586212165597/200000000000000000:ℚ) }
def step62_2 : AbelStep := {Q4.job00_62.block.steps[2]'(by decide +kernel) with height := (880427739956661673/500000000000000000:ℚ) }
def step62_3 : AbelStep := {Q4.job00_62.block.steps[3]'(by decide +kernel) with height := (436135757191454677/250000000000000000:ℚ) }
def job62 : BlockJob := heightOnly Q4.job00_62 [step62_0, step62_1, step62_2, step62_3]
def step63_0 : AbelStep := {Q4.job00_63.block.steps[0]'(by decide +kernel) with height := (70879093990879049/40000000000000000:ℚ) }
def step63_1 : AbelStep := {Q4.job00_63.block.steps[1]'(by decide +kernel) with height := (1757125741168689467/1000000000000000000:ℚ) }
def step63_2 : AbelStep := {Q4.job00_63.block.steps[2]'(by decide +kernel) with height := (1740515888154904663/1000000000000000000:ℚ) }
def job63 : BlockJob := heightOnly Q4.job00_63 [step63_0, step63_1, step63_2]
def step64_0 : AbelStep := {Q4.job00_64.block.steps[0]'(by decide +kernel) with height := (883543492525083347/500000000000000000:ℚ) }
def step64_1 : AbelStep := {Q4.job00_64.block.steps[1]'(by decide +kernel) with height := (1755224993510014763/1000000000000000000:ℚ) }
def step64_2 : AbelStep := {Q4.job00_64.block.steps[2]'(by decide +kernel) with height := (869153340272807147/500000000000000000:ℚ) }
def job64 : BlockJob := heightOnly Q4.job00_64 [step64_0, step64_1, step64_2]
def step65_0 : AbelStep := {Q4.job00_65.block.steps[0]'(by decide +kernel) with height := (440665515680313551/250000000000000000:ℚ) }
def step65_1 : AbelStep := {Q4.job00_65.block.steps[1]'(by decide +kernel) with height := (876951411081901483/500000000000000000:ℚ) }
def step65_2 : AbelStep := {Q4.job00_65.block.steps[2]'(by decide +kernel) with height := (1736664361966124459/1000000000000000000:ℚ) }
def job65 : BlockJob := heightOnly Q4.job00_65 [step65_0, step65_1, step65_2]
def step66_0 : AbelStep := {Q4.job00_66.block.steps[0]'(by decide +kernel) with height := (1747018117704068169/1000000000000000000:ℚ) }
def step66_1 : AbelStep := {Q4.job00_66.block.steps[1]'(by decide +kernel) with height := (1741516305818801893/1000000000000000000:ℚ) }
def step66_2 : AbelStep := {Q4.job00_66.block.steps[2]'(by decide +kernel) with height := (86202818685195451/50000000000000000:ℚ) }
def job66 : BlockJob := heightOnly Q4.job00_66 [step66_0, step66_1, step66_2]
def step67_0 : AbelStep := {Q4.job00_67.block.steps[0]'(by decide +kernel) with height := (34621537088642323/20000000000000000:ℚ) }
def step67_1 : AbelStep := {Q4.job00_67.block.steps[1]'(by decide +kernel) with height := (432229280847215449/250000000000000000:ℚ) }
def step67_2 : AbelStep := {Q4.job00_67.block.steps[2]'(by decide +kernel) with height := (106951801982984253/62500000000000000:ℚ) }
def step67_3 : AbelStep := {Q4.job00_67.block.steps[3]'(by decide +kernel) with height := (1693540540066634299/1000000000000000000:ℚ) }
def job67 : BlockJob := heightOnly Q4.job00_67 [step67_0, step67_1, step67_2, step67_3]
def step68_0 : AbelStep := {Q4.job00_68.block.steps[0]'(by decide +kernel) with height := (1714829435704091557/1000000000000000000:ℚ) }
def step68_1 : AbelStep := {Q4.job00_68.block.steps[1]'(by decide +kernel) with height := (53068016649260177/31250000000000000:ℚ) }
def step68_2 : AbelStep := {Q4.job00_68.block.steps[2]'(by decide +kernel) with height := (420063153168487593/250000000000000000:ℚ) }
def job68 : BlockJob := heightOnly Q4.job00_68 [step68_0, step68_1, step68_2]
def step69_0 : AbelStep := {Q4.job00_69.block.steps[0]'(by decide +kernel) with height := (1703709851854841743/1000000000000000000:ℚ) }
def step69_1 : AbelStep := {Q4.job00_69.block.steps[1]'(by decide +kernel) with height := (1690294511268165749/1000000000000000000:ℚ) }
def step69_2 : AbelStep := {Q4.job00_69.block.steps[2]'(by decide +kernel) with height := (1672069052064555447/1000000000000000000:ℚ) }
def job69 : BlockJob := heightOnly Q4.job00_69 [step69_0, step69_1, step69_2]
def step70_0 : AbelStep := {Q4.job00_70.block.steps[0]'(by decide +kernel) with height := (1688856782979833523/1000000000000000000:ℚ) }
def step70_1 : AbelStep := {Q4.job00_70.block.steps[1]'(by decide +kernel) with height := (839404942778939927/500000000000000000:ℚ) }
def step70_2 : AbelStep := {Q4.job00_70.block.steps[2]'(by decide +kernel) with height := (1660309550587526063/1000000000000000000:ℚ) }
def step70_3 : AbelStep := {Q4.job00_70.block.steps[3]'(by decide +kernel) with height := (102613075976073267/62500000000000000:ℚ) }
def job70 : BlockJob := heightOnly Q4.job00_70 [step70_0, step70_1, step70_2, step70_3]
def step71_0 : AbelStep := {Q4.job00_71.block.steps[0]'(by decide +kernel) with height := (836245635979629341/500000000000000000:ℚ) }
def step71_1 : AbelStep := {Q4.job00_71.block.steps[1]'(by decide +kernel) with height := (1662493316096291133/1000000000000000000:ℚ) }
def step71_2 : AbelStep := {Q4.job00_71.block.steps[2]'(by decide +kernel) with height := (821773069601658811/500000000000000000:ℚ) }
def job71 : BlockJob := heightOnly Q4.job00_71 [step71_0, step71_1, step71_2]
def step72_0 : AbelStep := {Q4.job00_72.block.steps[0]'(by decide +kernel) with height := (1653630410814657783/1000000000000000000:ℚ) }
def step72_1 : AbelStep := {Q4.job00_72.block.steps[1]'(by decide +kernel) with height := (1647201254831004303/1000000000000000000:ℚ) }
def job72 : BlockJob := heightOnly Q4.job00_72 [step72_0, step72_1]
def step73_0 : AbelStep := {Q4.job00_73.block.steps[0]'(by decide +kernel) with height := (1655610526806882811/1000000000000000000:ℚ) }
def step73_1 : AbelStep := {Q4.job00_73.block.steps[1]'(by decide +kernel) with height := (165097073686447243/100000000000000000:ℚ) }
def job73 : BlockJob := heightOnly Q4.job00_73 [step73_0, step73_1]
def step74_0 : AbelStep := {Q4.job00_74.block.steps[0]'(by decide +kernel) with height := (831708190100983077/500000000000000000:ℚ) }
def step74_1 : AbelStep := {Q4.job00_74.block.steps[1]'(by decide +kernel) with height := (1660607454100875279/1000000000000000000:ℚ) }
def job74 : BlockJob := heightOnly Q4.job00_74 [step74_0, step74_1]
def step75_0 : AbelStep := {Q4.job00_75.block.steps[0]'(by decide +kernel) with height := (1665646694371512907/1000000000000000000:ℚ) }
def step75_1 : AbelStep := {Q4.job00_75.block.steps[1]'(by decide +kernel) with height := (83236918457878527/50000000000000000:ℚ) }
def step75_2 : AbelStep := {Q4.job00_75.block.steps[2]'(by decide +kernel) with height := (164461912639427793/100000000000000000:ℚ) }
def job75 : BlockJob := heightOnly Q4.job00_75 [step75_0, step75_1, step75_2]
def step76_0 : AbelStep := {Q4.job00_76.block.steps[0]'(by decide +kernel) with height := (1667956925602471593/1000000000000000000:ℚ) }
def step76_1 : AbelStep := {Q4.job00_76.block.steps[1]'(by decide +kernel) with height := (1648587971305553841/1000000000000000000:ℚ) }
def job76 : BlockJob := heightOnly Q4.job00_76 [step76_0, step76_1]
def step77_0 : AbelStep := {Q4.job00_77.block.steps[0]'(by decide +kernel) with height := (33407025957858679/20000000000000000:ℚ) }
def step77_1 : AbelStep := {Q4.job00_77.block.steps[1]'(by decide +kernel) with height := (413172682781376803/250000000000000000:ℚ) }
def job77 : BlockJob := heightOnly Q4.job00_77 [step77_0, step77_1]
def step78_0 : AbelStep := {Q4.job00_78.block.steps[0]'(by decide +kernel) with height := (1672834332099969047/1000000000000000000:ℚ) }
def step78_1 : AbelStep := {Q4.job00_78.block.steps[1]'(by decide +kernel) with height := (828467124851769881/500000000000000000:ℚ) }
def job78 : BlockJob := heightOnly Q4.job00_78 [step78_0, step78_1]
def step79_0 : AbelStep := {Q4.job00_79.block.steps[0]'(by decide +kernel) with height := (1662789494813209261/1000000000000000000:ℚ) }
def step79_1 : AbelStep := {Q4.job00_79.block.steps[1]'(by decide +kernel) with height := (1648810572903254249/1000000000000000000:ℚ) }
def job79 : BlockJob := heightOnly Q4.job00_79 [step79_0, step79_1]
def step80_0 : AbelStep := {Q4.job00_80.block.steps[0]'(by decide +kernel) with height := (26064714327754349/15625000000000000:ℚ) }
def job80 : BlockJob := heightOnly Q4.job00_80 [step80_0]
def step81_0 : AbelStep := {Q4.job00_81.block.steps[0]'(by decide +kernel) with height := (834834234856584019/500000000000000000:ℚ) }
def step81_1 : AbelStep := {Q4.job00_81.block.steps[1]'(by decide +kernel) with height := (104334748253300169/62500000000000000:ℚ) }
def step81_2 : AbelStep := {Q4.job00_81.block.steps[2]'(by decide +kernel) with height := (411900897213830537/250000000000000000:ℚ) }
def job81 : BlockJob := heightOnly Q4.job00_81 [step81_0, step81_1, step81_2]
def step82_0 : AbelStep := {Q4.job00_82.block.steps[0]'(by decide +kernel) with height := (1672292181614525107/1000000000000000000:ℚ) }
def step82_1 : AbelStep := {Q4.job00_82.block.steps[1]'(by decide +kernel) with height := (8260026760045991/5000000000000000:ℚ) }
def job82 : BlockJob := heightOnly Q4.job00_82 [step82_0, step82_1]
def step83_0 : AbelStep := {Q4.job00_83.block.steps[0]'(by decide +kernel) with height := (210226783389979537/125000000000000000:ℚ) }
def step83_1 : AbelStep := {Q4.job00_83.block.steps[1]'(by decide +kernel) with height := (831644293224041389/500000000000000000:ℚ) }
def job83 : BlockJob := heightOnly Q4.job00_83 [step83_0, step83_1]
def step84_0 : AbelStep := {Q4.job00_84.block.steps[0]'(by decide +kernel) with height := (418566976249624197/250000000000000000:ℚ) }
def job84 : BlockJob := heightOnly Q4.job00_84 [step84_0]
def step85_0 : AbelStep := {Q4.job00_85.block.steps[0]'(by decide +kernel) with height := (167584495874133721/100000000000000000:ℚ) }
def step85_1 : AbelStep := {Q4.job00_85.block.steps[1]'(by decide +kernel) with height := (167178643579882639/100000000000000000:ℚ) }
def job85 : BlockJob := heightOnly Q4.job00_85 [step85_0, step85_1]
def step86_0 : AbelStep := {Q4.job00_86.block.steps[0]'(by decide +kernel) with height := (1685920822537481753/1000000000000000000:ℚ) }
def step86_1 : AbelStep := {Q4.job00_86.block.steps[1]'(by decide +kernel) with height := (842020423497845857/500000000000000000:ℚ) }
def step86_2 : AbelStep := {Q4.job00_86.block.steps[2]'(by decide +kernel) with height := (830283898652807977/500000000000000000:ℚ) }
def job86 : BlockJob := heightOnly Q4.job00_86 [step86_0, step86_1, step86_2]
def step87_0 : AbelStep := {Q4.job00_87.block.steps[0]'(by decide +kernel) with height := (840923157930487221/500000000000000000:ℚ) }
def step87_1 : AbelStep := {Q4.job00_87.block.steps[1]'(by decide +kernel) with height := (829228649312006441/500000000000000000:ℚ) }
def job87 : BlockJob := heightOnly Q4.job00_87 [step87_0, step87_1]
def step88_0 : AbelStep := {Q4.job00_88.block.steps[0]'(by decide +kernel) with height := (1685041915697126583/1000000000000000000:ℚ) }
def step88_1 : AbelStep := {Q4.job00_88.block.steps[1]'(by decide +kernel) with height := (1663574848883614467/1000000000000000000:ℚ) }
def job88 : BlockJob := heightOnly Q4.job00_88 [step88_0, step88_1]
def step89_0 : AbelStep := {Q4.job00_89.block.steps[0]'(by decide +kernel) with height := (848020160578729511/500000000000000000:ℚ) }
def step89_1 : AbelStep := {Q4.job00_89.block.steps[1]'(by decide +kernel) with height := (1676475695533567471/1000000000000000000:ℚ) }
def job89 : BlockJob := heightOnly Q4.job00_89 [step89_0, step89_1]
def step90_0 : AbelStep := {Q4.job00_90.block.steps[0]'(by decide +kernel) with height := (1691865390521313563/1000000000000000000:ℚ) }
def step90_1 : AbelStep := {Q4.job00_90.block.steps[1]'(by decide +kernel) with height := (837226356949830309/500000000000000000:ℚ) }
def job90 : BlockJob := heightOnly Q4.job00_90 [step90_0, step90_1]
def step91_0 : AbelStep := {Q4.job00_91.block.steps[0]'(by decide +kernel) with height := (26585504483586069/15625000000000000:ℚ) }
def step91_1 : AbelStep := {Q4.job00_91.block.steps[1]'(by decide +kernel) with height := (1686146410241779553/1000000000000000000:ℚ) }
def job91 : BlockJob := heightOnly Q4.job00_91 [step91_0, step91_1]
def step92_0 : AbelStep := {Q4.job00_92.block.steps[0]'(by decide +kernel) with height := (1713337930436173417/1000000000000000000:ℚ) }
def step92_1 : AbelStep := {Q4.job00_92.block.steps[1]'(by decide +kernel) with height := (1707353541479283699/1000000000000000000:ℚ) }
def step92_2 : AbelStep := {Q4.job00_92.block.steps[2]'(by decide +kernel) with height := (1680982536284158129/1000000000000000000:ℚ) }
def job92 : BlockJob := heightOnly Q4.job00_92 [step92_0, step92_1, step92_2]
def step93_0 : AbelStep := {Q4.job00_93.block.steps[0]'(by decide +kernel) with height := (13295310025925137/7812500000000000:ℚ) }
def step93_1 : AbelStep := {Q4.job00_93.block.steps[1]'(by decide +kernel) with height := (52465216496613067/31250000000000000:ℚ) }
def job93 : BlockJob := heightOnly Q4.job00_93 [step93_0, step93_1]
def step94_0 : AbelStep := {Q4.job00_94.block.steps[0]'(by decide +kernel) with height := (427212930302415137/250000000000000000:ℚ) }
def step94_1 : AbelStep := {Q4.job00_94.block.steps[1]'(by decide +kernel) with height := (844039434524302187/500000000000000000:ℚ) }
def job94 : BlockJob := heightOnly Q4.job00_94 [step94_0, step94_1]
def step95_0 : AbelStep := {Q4.job00_95.block.steps[0]'(by decide +kernel) with height := (1712033228200755233/1000000000000000000:ℚ) }
def step95_1 : AbelStep := {Q4.job00_95.block.steps[1]'(by decide +kernel) with height := (210751767457446527/125000000000000000:ℚ) }
def job95 : BlockJob := heightOnly Q4.job00_95 [step95_0, step95_1]
def step96_0 : AbelStep := {Q4.job00_96.block.steps[0]'(by decide +kernel) with height := (430221424957923547/250000000000000000:ℚ) }
def step96_1 : AbelStep := {Q4.job00_96.block.steps[1]'(by decide +kernel) with height := (339399988001972451/200000000000000000:ℚ) }
def job96 : BlockJob := heightOnly Q4.job00_96 [step96_0, step96_1]
def step97_0 : AbelStep := {Q4.job00_97.block.steps[0]'(by decide +kernel) with height := (216181517506523373/125000000000000000:ℚ) }
def step97_1 : AbelStep := {Q4.job00_97.block.steps[1]'(by decide +kernel) with height := (1723696575291635693/1000000000000000000:ℚ) }
def job97 : BlockJob := heightOnly Q4.job00_97 [step97_0, step97_1]
def step98_0 : AbelStep := {Q4.job00_98.block.steps[0]'(by decide +kernel) with height := (1739259093427963587/1000000000000000000:ℚ) }
def step98_1 : AbelStep := {Q4.job00_98.block.steps[1]'(by decide +kernel) with height := (434065736625079397/250000000000000000:ℚ) }
def step98_2 : AbelStep := {Q4.job00_98.block.steps[2]'(by decide +kernel) with height := (68247777985882821/40000000000000000:ℚ) }
def job98 : BlockJob := heightOnly Q4.job00_98 [step98_0, step98_1, step98_2]
def step99_0 : AbelStep := {Q4.job00_99.block.steps[0]'(by decide +kernel) with height := (1728302120959202571/1000000000000000000:ℚ) }
def step99_1 : AbelStep := {Q4.job00_99.block.steps[1]'(by decide +kernel) with height := (342862555517842711/200000000000000000:ℚ) }
def job99 : BlockJob := heightOnly Q4.job00_99 [step99_0, step99_1]
def step100_0 : AbelStep := {Q4.job00_100.block.steps[0]'(by decide +kernel) with height := (27716460636854681/15625000000000000:ℚ) }
def step100_1 : AbelStep := {Q4.job00_100.block.steps[1]'(by decide +kernel) with height := (1762316441591197483/1000000000000000000:ℚ) }
def step100_2 : AbelStep := {Q4.job00_100.block.steps[2]'(by decide +kernel) with height := (173012424429749411/100000000000000000:ℚ) }
def step100_3 : AbelStep := {Q4.job00_100.block.steps[3]'(by decide +kernel) with height := (1697932047003790737/1000000000000000000:ℚ) }
def job100 : BlockJob := heightOnly Q4.job00_100 [step100_0, step100_1, step100_2, step100_3]
def step101_0 : AbelStep := {Q4.job00_101.block.steps[0]'(by decide +kernel) with height := (424087223092553177/250000000000000000:ℚ) }
def step101_1 : AbelStep := {Q4.job00_101.block.steps[1]'(by decide +kernel) with height := (1694094302234678053/1000000000000000000:ℚ) }
def step101_2 : AbelStep := {Q4.job00_101.block.steps[2]'(by decide +kernel) with height := (1661354124936782887/1000000000000000000:ℚ) }
def step101_3 : AbelStep := {Q4.job00_101.block.steps[3]'(by decide +kernel) with height := (814306973819443861/500000000000000000:ℚ) }
def job101 : BlockJob := heightOnly Q4.job00_101 [step101_0, step101_1, step101_2, step101_3]
def step102_0 : AbelStep := {Q4.job00_102.block.steps[0]'(by decide +kernel) with height := (1642157872545775211/1000000000000000000:ℚ) }
def step102_1 : AbelStep := {Q4.job00_102.block.steps[1]'(by decide +kernel) with height := (806585756211922201/500000000000000000:ℚ) }
def step102_2 : AbelStep := {Q4.job00_102.block.steps[2]'(by decide +kernel) with height := (1580076462984323133/1000000000000000000:ℚ) }
def job102 : BlockJob := heightOnly Q4.job00_102 [step102_0, step102_1, step102_2]
def step103_0 : AbelStep := {Q4.job00_103.block.steps[0]'(by decide +kernel) with height := (1598609927579509649/1000000000000000000:ℚ) }
def step103_1 : AbelStep := {Q4.job00_103.block.steps[1]'(by decide +kernel) with height := (787796657789847299/500000000000000000:ℚ) }
def job103 : BlockJob := heightOnly Q4.job00_103 [step103_0, step103_1]
def step104_0 : AbelStep := {Q4.job00_104.block.steps[0]'(by decide +kernel) with height := (1591604226897817691/1000000000000000000:ℚ) }
def step104_1 : AbelStep := {Q4.job00_104.block.steps[1]'(by decide +kernel) with height := (785730726440690949/500000000000000000:ℚ) }
def step104_2 : AbelStep := {Q4.job00_104.block.steps[2]'(by decide +kernel) with height := (1537107755200679043/1000000000000000000:ℚ) }
def job104 : BlockJob := heightOnly Q4.job00_104 [step104_0, step104_1, step104_2]
def step105_0 : AbelStep := {Q4.job00_105.block.steps[0]'(by decide +kernel) with height := (782950935711200167/500000000000000000:ℚ) }
def step105_1 : AbelStep := {Q4.job00_105.block.steps[1]'(by decide +kernel) with height := (1551947421976263983/1000000000000000000:ℚ) }
def step105_2 : AbelStep := {Q4.job00_105.block.steps[2]'(by decide +kernel) with height := (189558642470283709/125000000000000000:ℚ) }
def job105 : BlockJob := heightOnly Q4.job00_105 [step105_0, step105_1, step105_2]
def step106_0 : AbelStep := {Q4.job00_106.block.steps[0]'(by decide +kernel) with height := (309697721724731803/200000000000000000:ℚ) }
def step106_1 : AbelStep := {Q4.job00_106.block.steps[1]'(by decide +kernel) with height := (770546728127986883/500000000000000000:ℚ) }
def step106_2 : AbelStep := {Q4.job00_106.block.steps[2]'(by decide +kernel) with height := (37604384244329581/25000000000000000:ℚ) }
def job106 : BlockJob := heightOnly Q4.job00_106 [step106_0, step106_1, step106_2]
def newPlan : OuterPlan := { Q4.plan00 with jobs := [Q4.job00_0, Q4.job00_1, Q4.job00_2, Q4.job00_3, Q4.job00_4, Q4.job00_5, Q4.job00_6, Q4.job00_7, Q4.job00_8, Q4.job00_9, Q4.job00_10, Q4.job00_11, Q4.job00_12, Q4.job00_13, Q4.job00_14, job15, job16, job17, job18, job19, job20, job21, job22, job23, job24, job25, job26, job27, job28, job29, job30, job31, job32, job33, job34, job35, job36, job37, job38, job39, job40, job41, job42, job43, job44, job45, job46, job47, job48, job49, Q4.job00_50, Q4.job00_51, job52, job53, job54, job55, job56, job57, job58, job59, job60, job61, job62, job63, job64, job65, job66, job67, job68, job69, job70, job71, job72, job73, job74, job75, job76, job77, job78, job79, job80, job81, job82, job83, job84, job85, job86, job87, job88, job89, job90, job91, job92, job93, job94, job95, job96, job97, job98, job99, job100, job101, job102, job103, job104, job105, job106, Q4.job00_107, Q4.job00_108, Q4.job00_109, Q4.job00_110, Q4.job00_111, Q4.job00_112, Q4.job00_113, Q4.job00_114, Q4.job00_115, Q4.job00_116, Q4.job00_117, Q4.job00_118, Q4.job00_119, Q4.job00_120, Q4.job00_121, Q4.job00_122, Q4.job00_123, Q4.job00_124, Q4.job00_125, Q4.job00_126, Q4.job00_127, Q4.job00_128, Q4.job00_129, Q4.job00_130, Q4.job00_131, Q4.job00_132, Q4.job00_133, Q4.job00_134, Q4.job00_135, Q4.job00_136, Q4.job00_137, Q4.job00_138, Q4.job00_139, Q4.job00_140, Q4.job00_141, Q4.job00_142, Q4.job00_143, Q4.job00_144, Q4.job00_145, Q4.job00_146, Q4.job00_147, Q4.job00_148, Q4.job00_149, Q4.job00_150, Q4.job00_151, Q4.job00_152, Q4.job00_153, Q4.job00_154, Q4.job00_155, Q4.job00_156, Q4.job00_157, Q4.job00_158, Q4.job00_159, Q4.job00_160, Q4.job00_161, Q4.job00_162, Q4.job00_163, Q4.job00_164, Q4.job00_165, Q4.job00_166] }
def squareJobs : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106]
theorem square_count : squareJobs.length = 90 ∧ squareJobs.Nodup := by decide +kernel
theorem ledger : newPlan.check K1Square.r = true := by decide +kernel
theorem ledger_slack : (8596/10000000:ℚ) ≤ K1Square.r.cost - newPlan.receipt.amount := by decide +kernel
theorem cheaper : newPlan.receipt.amount + (8596/10000000:ℚ) ≤ Q4.plan00.receipt.amount := by decide +kernel
#print axioms ledger
#print axioms cheaper
end
end K1Repriced
