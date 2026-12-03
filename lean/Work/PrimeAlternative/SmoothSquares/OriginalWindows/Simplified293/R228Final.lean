import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R228Ledger
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R228Point00
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R228Point02
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R228Point48
import RowWheel
import S8.Medium293.R228Small
import S8.RealRows.HighGrid
import S8.SumWheel293
import SmoothPrices.Restore
import WindowUnion


namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[62, 63, 69, 70, 71, 72, 73, 74],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job62=b := Option.some.inj atJob
    exact e ▸ Point40.paid62 pe
  rcases listed with rfl | listed
  · have e : job63=b := Option.some.inj atJob
    exact e ▸ Point40.paid63 pe
  rcases listed with rfl | listed
  · have e : job69=b := Option.some.inj atJob
    exact e ▸ Point40.paid69 pe
  rcases listed with rfl | listed
  · have e : job70=b := Option.some.inj atJob
    exact e ▸ Point40.paid70 pe
  rcases listed with rfl | listed
  · have e : job71=b := Option.some.inj atJob
    exact e ▸ Point40.paid71 pe
  rcases listed with rfl | listed
  · have e : job72=b := Option.some.inj atJob
    exact e ▸ Point40.paid72 pe
  rcases listed with rfl | listed
  · have e : job73=b := Option.some.inj atJob
    exact e ▸ Point40.paid73 pe
  subst j
  have e : job74=b := Option.some.inj atJob
  exact e ▸ Point40.paid74 pe
end
end ClosedCusp.Simplified293Row228

namespace ClosedCusp.Simplified293Row228.Point56
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s83_0 := job83.block.steps[0]'(by decide +kernel)
def caps83_0 : List (ℕ×ℕ) := [(5102,817),(5118,820),(5130,823),(5138,825),(5176,827),(5178,828),(5180,829),(5184,830),(5196,833),(5216,834),(5218,835),(5222,835),(5228,836),(5234,837),(5242,839),(5258,840),(5262,841),(5266,842),(5270,842),(5280,843),(5286,845),(5290,847),(5292,847),(5296,848),(5310,850),(5312,851),(5314,852),(5324,852),(5328,853),(5338,854),(5344,854),(5348,855),(5352,856),(5362,857),(5364,857),(5366,858),(5370,859),(5376,860),(5386,861),(5394,861),(5396,862),(5410,864),(5420,864),(5426,865),(5434,866),(5438,866),(5446,867),(5450,868),(5460,870),(5462,870),(5468,872),(5484,873),(5490,873),(5496,875),(5502,876),(5508,877),(5534,878),(5544,879),(5546,880),(5558,882),(5584,884)]
theorem s83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_0 := by
  have sub : caps83_0 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps83_0.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_0 rfl (by decide +kernel) (by decide +kernel)
def s83_1 := job83.block.steps[1]'(by decide +kernel)
def caps83_1 : List (ℕ×ℕ) := [(4900,789),(4932,793),(4956,796),(4970,798),(4974,799),(4980,801),(4984,802),(4990,803),(5000,804),(5004,805),(5010,806),(5012,807),(5026,808),(5032,809),(5050,811),(5056,812),(5066,813),(5072,814),(5084,815),(5086,816),(5096,816),(5108,818),(5110,819),(5112,819),(5124,821),(5126,822),(5134,824),(5136,824),(5138,825),(5156,826),(5176,827),(5178,828),(5180,829),(5190,831),(5192,832),(5196,833),(5202,834),(5216,834),(5222,835),(5226,836),(5228,836),(5234,837),(5238,838),(5250,839),(5258,840),(5262,841),(5270,842),(5274,843),(5280,843),(5282,844),(5286,845),(5288,846),(5292,847),(5296,848),(5298,849),(5300,849),(5310,850),(5312,851),(5322,852),(5324,852),(5328,853),(5344,854),(5346,855),(5352,856),(5366,858),(5370,859),(5376,860),(5394,861),(5396,862),(5418,864),(5438,866),(5442,867)]
theorem s83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_1 := by
  have sub : caps83_1 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps83_1.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_1 rfl (by decide +kernel) (by decide +kernel)
def s83_2 := job83.block.steps[2]'(by decide +kernel)
def caps83_2 : List (ℕ×ℕ) := [(4736,764),(4754,767),(4772,769),(4780,772),(4790,773),(4800,775),(4802,776),(4806,777),(4832,779),(4838,780),(4846,782),(4866,783),(4878,784),(4890,785),(4892,786),(4896,787),(4900,789),(4902,790),(4908,791),(4924,792),(4932,793),(4946,794),(4950,795),(4956,796),(4960,797),(4968,798),(4970,798),(4976,800),(4980,801),(4984,802),(4990,803),(5000,804),(5004,805),(5010,806),(5012,807),(5014,808),(5026,808),(5032,809),(5036,810),(5040,810),(5050,811),(5056,812),(5058,813),(5066,813),(5072,814),(5082,815),(5084,815),(5096,816),(5102,817),(5104,818),(5108,818),(5112,819),(5126,822),(5130,823),(5136,824),(5138,825),(5150,826),(5174,827),(5176,827),(5178,828),(5196,833),(5220,835),(5222,835),(5244,839)]
theorem s83_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_2 := by
  have sub : caps83_2 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps83_2.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_2 rfl (by decide +kernel) (by decide +kernel)
def s83_3 := job83.block.steps[3]'(by decide +kernel)
def caps83_3 : List (ℕ×ℕ) := [(4580,739),(4606,742),(4626,745),(4632,747),(4636,748),(4642,750),(4652,753),(4668,754),(4670,755),(4686,756),(4704,757),(4712,759),(4716,760),(4724,762),(4728,762),(4740,765),(4744,766),(4746,766),(4754,767),(4766,768),(4772,769),(4776,771),(4788,773),(4790,773),(4794,774),(4802,776),(4806,777),(4808,778),(4822,778),(4830,779),(4832,779),(4838,780),(4842,781),(4852,783),(4866,783),(4874,784),(4878,784),(4890,785),(4896,787),(4900,789),(4904,790),(4918,792),(4924,792),(4932,793),(4940,794),(4946,794),(4960,797),(4962,798),(4974,799),(4980,801),(4984,802),(4990,803),(5006,806),(5010,806),(5026,808),(5028,809),(5040,810),(5050,811)]
theorem s83_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_3 := by
  have sub : caps83_3 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps83_3.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_3 rfl (by decide +kernel) (by decide +kernel)
def s83_4 := job83.block.steps[4]'(by decide +kernel)
def caps83_4 : List (ℕ×ℕ) := [(4452,722),(4464,725),(4482,727),(4494,728),(4504,731),(4508,732),(4512,733),(4536,734),(4548,736),(4552,737),(4566,737),(4572,739),(4580,739),(4592,742),(4606,742),(4612,743),(4620,743),(4626,745),(4628,746),(4634,748),(4636,748),(4640,749),(4642,750),(4646,752),(4652,753),(4654,754),(4668,754),(4670,755),(4674,756),(4686,756),(4696,757),(4704,757),(4710,758),(4712,759),(4716,760),(4720,761),(4734,763),(4736,764),(4738,765),(4740,765),(4746,766),(4754,767),(4758,768),(4766,768),(4772,769),(4780,772),(4790,773),(4802,776),(4806,777),(4822,778),(4842,781),(4844,782),(4866,783)]
theorem s83_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_4 := by
  have sub : caps83_4 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps83_4.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid83 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job83.block.steps, PrimeHeightJob r job83 s := by
  intro s hs
  change s∈[s83_0,s83_1,s83_2,s83_3,s83_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s83_0_paid pe
  · exact s83_1_paid pe
  · exact s83_2_paid pe
  · exact s83_3_paid pe
  · exact s83_4_paid pe
#print axioms paid83
def s84_0 := job84.block.steps[0]'(by decide +kernel)
def caps84_0 : List (ℕ×ℕ) := [(4396,713),(4416,716),(4426,717),(4430,719),(4442,721),(4446,722),(4452,722),(4458,724),(4464,725),(4466,726),(4478,726),(4482,727),(4486,728),(4500,730),(4504,731),(4512,733),(4524,734),(4536,734),(4542,735),(4546,736),(4548,736),(4566,737),(4570,738),(4580,739),(4584,741),(4586,742),(4606,742),(4622,744),(4626,745),(4632,747),(4642,750),(4646,752),(4652,753),(4668,754),(4670,755),(4686,756),(4688,757),(4704,757),(4710,758),(4712,759),(4730,763),(4736,764),(4752,767)]
theorem s84_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_0 := by
  have sub : caps84_0 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps84_0.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job84 s84_0 rfl (by decide +kernel) (by decide +kernel)
def s84_1 := job84.block.steps[1]'(by decide +kernel)
def caps84_1 : List (ℕ×ℕ) := [(4242,689),(4298,695),(4330,700),(4344,704),(4366,708),(4382,711),(4386,712),(4410,714),(4412,715),(4426,717),(4436,720),(4442,721),(4444,722),(4452,722),(4458,724),(4464,725),(4478,726),(4496,729),(4500,730),(4508,732),(4524,734),(4536,734),(4570,738),(4580,739),(4604,742),(4622,744),(4646,752),(4686,756),(4688,757)]
theorem s84_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_1 := by
  have sub : caps84_1 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps84_1.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job84 s84_1 rfl (by decide +kernel) (by decide +kernel)
def s84_2 := job84.block.steps[2]'(by decide +kernel)
def caps84_2 : List (ℕ×ℕ) := [(4066,665),(4074,667),(4082,668),(4086,669),(4104,670),(4106,671),(4122,673),(4130,674),(4146,675),(4156,676),(4164,678),(4170,679),(4176,681),(4200,682),(4202,683),(4206,684),(4208,685),(4224,686),(4226,687),(4232,687),(4238,688),(4242,689),(4246,690),(4260,691),(4264,692),(4276,692),(4280,693),(4282,694),(4296,694),(4298,695),(4302,696),(4310,697),(4320,699),(4326,699),(4334,701),(4338,702),(4340,703),(4346,705),(4356,706),(4358,707),(4360,707),(4366,708),(4374,709),(4378,710),(4380,710),(4382,711),(4386,712),(4396,713),(4398,714),(4410,714),(4412,715),(4416,716),(4426,717),(4430,719),(4436,720),(4442,721),(4452,722),(4456,724),(4464,725),(4476,726),(4482,727),(4496,729),(4500,730),(4512,733),(4516,734)]
theorem s84_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_2 := by
  have sub : caps84_2 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps84_2.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job84 s84_2 rfl (by decide +kernel) (by decide +kernel)
def s84_3 := job84.block.steps[3]'(by decide +kernel)
def caps84_3 : List (ℕ×ℕ) := [(3946,644),(3966,647),(3990,649),(3994,651),(4006,654),(4020,657),(4026,658),(4036,659),(4040,660),(4050,661),(4052,662),(4058,663),(4060,664),(4070,666),(4072,667),(4074,667),(4082,668),(4086,669),(4090,670),(4104,670),(4106,671),(4108,672),(4112,672),(4122,673),(4126,674),(4130,674),(4144,675),(4146,675),(4156,676),(4160,677),(4162,678),(4164,678),(4172,680),(4176,681),(4182,682),(4200,682),(4202,683),(4206,684),(4218,686),(4232,687),(4236,688),(4238,688),(4242,689),(4256,691),(4274,692),(4276,692),(4292,694),(4296,694),(4298,695),(4312,698),(4326,699),(4330,700),(4350,706)]
theorem s84_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_3 := by
  have sub : caps84_3 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps84_3.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job84 s84_3 rfl (by decide +kernel) (by decide +kernel)
def s84_4 := job84.block.steps[4]'(by decide +kernel)
def caps84_4 : List (ℕ×ℕ) := [(3792,622),(3830,626),(3878,632),(3916,639),(3920,640),(3932,642),(3960,645),(3962,646),(3966,647),(3976,649),(3994,651),(4010,655),(4016,656),(4026,658),(4040,660),(4046,661),(4058,663),(4060,664),(4070,666),(4074,667),(4082,668),(4104,670),(4118,673),(4122,673),(4156,676),(4190,682)]
theorem s84_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_4 := by
  have sub : caps84_4 ⊆ Medium293Row228Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps84_4.Sublist Medium293Row228Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U2.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job84 s84_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid84 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job84.block.steps, PrimeHeightJob r job84 s := by
  intro s hs
  change s∈[s84_0,s84_1,s84_2,s84_3,s84_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s84_0_paid pe
  · exact s84_1_paid pe
  · exact s84_2_paid pe
  · exact s84_3_paid pe
  · exact s84_4_paid pe
#print axioms paid84
def s85_0 := job85.block.steps[0]'(by decide +kernel)
def caps85_0 : List (ℕ×ℕ) := [(3787,621),(3803,624),(3820,626),(3837,628),(3853,630),(3870,631),(3887,634),(3904,637),(3921,641),(3938,643),(3955,645),(3972,649),(3976,651),(3990,652),(3998,654),(4007,655),(4016,656),(4024,658),(4032,659),(4040,661),(4042,662)]
theorem s85_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_0 := by
  have sub : caps85_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_0 rfl (by decide +kernel) (by decide +kernel)
def s85_1 := job85.block.steps[1]'(by decide +kernel)
def caps85_1 : List (ℕ×ℕ) := [(3648,600),(3660,602),(3668,604),(3674,605),(3684,607),(3700,608),(3704,609),(3714,611),(3716,612),(3736,613),(3744,614),(3752,616),(3766,617),(3780,618),(3781,619),(3782,619),(3788,621),(3792,622),(3796,623),(3798,624),(3804,624),(3812,625),(3814,626),(3820,626),(3831,627),(3834,627),(3840,628),(3842,629),(3848,630),(3862,630),(3864,631),(3872,631),(3878,632),(3881,633),(3882,633),(3890,634),(3894,635),(3898,637),(3908,637),(3912,638),(3915,639),(3916,639),(3920,640),(3932,642),(3940,643),(3946,644),(3949,645),(3962,646),(3966,647),(3972,649),(3976,651),(3984,652),(3995,652),(4001,655),(4016,656),(4018,657),(4032,659),(4036,660)]
theorem s85_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_1 := by
  have sub : caps85_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_1 rfl (by decide +kernel) (by decide +kernel)
def s85_2 := job85.block.steps[2]'(by decide +kernel)
def caps85_2 : List (ℕ×ℕ) := [(3518,581),(3526,583),(3542,585),(3546,586),(3558,588),(3566,589),(3572,590),(3576,591),(3578,592),(3586,593),(3612,594),(3618,595),(3620,596),(3630,597),(3638,599),(3644,600),(3648,600),(3656,601),(3659,602),(3660,602),(3666,603),(3674,605),(3675,606),(3680,606),(3691,608),(3700,608),(3704,609),(3707,610),(3710,610),(3714,611),(3716,612),(3723,613),(3736,613),(3739,614),(3744,614),(3750,615),(3752,616),(3756,617),(3766,617),(3772,618),(3780,618),(3782,619),(3786,620),(3788,621),(3792,622),(3796,623),(3804,624),(3805,625),(3812,625),(3820,626),(3821,627),(3838,628),(3840,628),(3854,630),(3862,630),(3871,631),(3888,634)]
theorem s85_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_2 := by
  have sub : caps85_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_2 rfl (by decide +kernel) (by decide +kernel)
def s85_3 := job85.block.steps[3]'(by decide +kernel)
def caps85_3 : List (ℕ×ℕ) := [(3390,563),(3400,565),(3410,566),(3416,567),(3422,568),(3428,569),(3438,570),(3444,571),(3446,572),(3456,573),(3458,574),(3462,575),(3500,576),(3504,577),(3510,578),(3511,579),(3516,580),(3520,582),(3526,583),(3532,584),(3541,585),(3542,585),(3546,586),(3552,587),(3557,588),(3558,588),(3566,589),(3572,590),(3576,591),(3578,592),(3586,593),(3587,594),(3603,594),(3612,594),(3618,595),(3620,596),(3634,599),(3638,599),(3648,600),(3650,601),(3656,601),(3666,603),(3674,605),(3680,606),(3681,607),(3684,607),(3697,608),(3700,608),(3704,609),(3710,610),(3713,611),(3729,613),(3745,615)]
theorem s85_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_3 := by
  have sub : caps85_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_3 rfl (by decide +kernel) (by decide +kernel)
def s85_4 := job85.block.steps[4]'(by decide +kernel)
def caps85_4 : List (ℕ×ℕ) := [(3278,545),(3288,547),(3312,549),(3320,550),(3324,551),(3334,553),(3342,555),(3347,556),(3348,558),(3354,559),(3360,560),(3372,561),(3376,562),(3383,563),(3390,563),(3394,564),(3398,565),(3400,565),(3410,566),(3412,567),(3416,567),(3422,568),(3427,569),(3428,569),(3438,570),(3442,571),(3444,571),(3446,572),(3456,573),(3457,574),(3458,574),(3462,575),(3471,576),(3486,576),(3500,576),(3501,577),(3504,577),(3510,578),(3516,580),(3520,582),(3526,583),(3531,584),(3532,584),(3546,586),(3547,587),(3552,587),(3558,588),(3562,589),(3572,590),(3576,591),(3577,592),(3592,594),(3608,594)]
theorem s85_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_4 := by
  have sub : caps85_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_4 rfl (by decide +kernel) (by decide +kernel)
def s85_5 := job85.block.steps[5]'(by decide +kernel)
def caps85_5 : List (ℕ×ℕ) := [(3236,539),(3246,541),(3260,542),(3264,543),(3274,544),(3278,545),(3288,547),(3302,549),(3312,549),(3316,550),(3324,551),(3330,552),(3334,553),(3345,556),(3347,556),(3348,558),(3354,559),(3359,560),(3360,560),(3372,561),(3373,562),(3376,562),(3388,563),(3390,563),(3394,564),(3402,566),(3410,566),(3417,568),(3422,568),(3428,569),(3431,570),(3438,570),(3446,572),(3456,573),(3461,575),(3476,576)]
theorem s85_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_5 := by
  have sub : caps85_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid85 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job85.block.steps, PrimeHeightJob r job85 s := by
  intro s hs
  change s∈[s85_0,s85_1,s85_2,s85_3,s85_4,s85_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s85_0_paid pe
  · exact s85_1_paid pe
  · exact s85_2_paid pe
  · exact s85_3_paid pe
  · exact s85_4_paid pe
  · exact s85_5_paid pe
#print axioms paid85
def s86_0 := job86.block.steps[0]'(by decide +kernel)
theorem s86_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_0 := by
  have src := PackedWheel228All.paid (86,0) (by decide +kernel) PackedActualS8Row228.job86 (PackedActualS8Row228.job86.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s86_1 := job86.block.steps[1]'(by decide +kernel)
def caps86_1 : List (ℕ×ℕ) := [(3056,509),(3072,511),(3086,513),(3092,514),(3108,516),(3116,518),(3131,520),(3136,522),(3142,524),(3150,524),(3152,526),(3155,527),(3156,527),(3158,528),(3162,529),(3168,530),(3170,530),(3180,531),(3182,532),(3195,534),(3204,534),(3209,535),(3210,535),(3212,536),(3216,537),(3222,538),(3223,539),(3236,539),(3240,540),(3246,541),(3250,542),(3260,542),(3264,543),(3278,545),(3282,546),(3288,547),(3292,549),(3306,549),(3320,550),(3324,551),(3334,553),(3347,556),(3348,558)]
theorem s86_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_1 := by
  have sub : caps86_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job86 s86_1 rfl (by decide +kernel) (by decide +kernel)
def s86_2 := job86.block.steps[2]'(by decide +kernel)
def caps86_2 : List (ℕ×ℕ) := [(2940,490),(2982,496),(3002,502),(3010,503),(3024,505),(3054,508),(3056,509),(3066,510),(3084,512),(3086,513),(3092,514),(3110,517),(3116,518),(3118,519),(3131,520),(3140,523),(3150,524),(3156,527),(3158,528),(3162,529),(3170,530),(3171,531),(3180,531),(3186,533),(3204,534),(3216,537),(3225,539)]
theorem s86_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_2 := by
  have sub : caps86_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job86 s86_2 rfl (by decide +kernel) (by decide +kernel)
def s86_3 := job86.block.steps[3]'(by decide +kernel)
def caps86_3 : List (ℕ×ℕ) := [(2816,473),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2870,480),(2874,481),(2880,482),(2882,483),(2892,484),(2906,485),(2910,486),(2917,487),(2924,487),(2928,488),(2929,489),(2934,489),(2940,490),(2942,491),(2946,491),(2948,492),(2952,493),(2954,494),(2960,494),(2967,495),(2972,495),(2979,496),(2982,496),(2986,498),(2990,499),(2992,500),(2994,500),(3000,501),(3002,502),(3004,503),(3010,503),(3014,504),(3017,505),(3024,505),(3030,506),(3034,506),(3042,507),(3048,507),(3055,509),(3056,509),(3068,511),(3072,511),(3081,512),(3094,515),(3102,515),(3107,516)]
theorem s86_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_3 := by
  have sub : caps86_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job86 s86_3 rfl (by decide +kernel) (by decide +kernel)
def s86_4 := job86.block.steps[4]'(by decide +kernel)
def caps86_4 : List (ℕ×ℕ) := [(2750,464),(2772,466),(2774,467),(2792,469),(2798,470),(2802,471),(2808,472),(2811,473),(2820,474),(2823,475),(2826,475),(2828,476),(2835,477),(2838,477),(2840,478),(2846,479),(2858,480),(2870,480),(2874,481),(2882,483),(2892,484),(2895,485),(2907,486),(2910,486),(2919,487),(2924,487),(2928,488),(2931,489),(2940,490),(2943,491),(2948,492),(2956,494),(2960,494),(2968,495),(2980,496),(2986,498),(2993,500)]
theorem s86_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_4 := by
  have sub : caps86_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job86 s86_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid86 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job86.block.steps, PrimeHeightJob r job86 s := by
  intro s hs
  change s∈[s86_0,s86_1,s86_2,s86_3,s86_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s86_0_paid pe
  · exact s86_1_paid pe
  · exact s86_2_paid pe
  · exact s86_3_paid pe
  · exact s86_4_paid pe
#print axioms paid86
def s87_0 := job87.block.steps[0]'(by decide +kernel)
def caps87_0 : List (ℕ×ℕ) := [(2712,458),(2722,460),(2736,461),(2740,462),(2746,463),(2749,464),(2750,464),(2760,465),(2762,465),(2772,466),(2780,468),(2783,469),(2792,469),(2795,470),(2798,470),(2802,471),(2807,472),(2816,473),(2818,474),(2820,474),(2826,475),(2828,476),(2830,477),(2838,477),(2840,478),(2842,479),(2846,479),(2854,480),(2866,480),(2870,480),(2878,482),(2880,482),(2882,483),(2890,484),(2892,484),(2902,485),(2906,485),(2914,487),(2926,488)]
theorem s87_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_0 := by
  have sub : caps87_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job87 s87_0 rfl (by decide +kernel) (by decide +kernel)
def s87_1 := job87.block.steps[1]'(by decide +kernel)
def caps87_1 : List (ℕ×ℕ) := [(2614,443),(2630,445),(2636,446),(2644,448),(2646,449),(2650,450),(2670,451),(2674,452),(2680,453),(2686,454),(2690,455),(2694,456),(2702,457),(2709,458),(2712,458),(2716,459),(2720,460),(2722,460),(2731,461),(2736,461),(2740,462),(2743,463),(2746,463),(2750,464),(2754,465),(2762,465),(2766,466),(2772,466),(2777,468),(2780,468),(2789,469),(2792,469),(2798,470),(2800,471),(2802,471),(2812,473),(2816,473),(2820,474),(2824,475),(2826,475),(2828,476),(2836,477),(2838,477),(2840,478),(2846,479),(2847,480),(2859,480),(2870,480),(2871,481),(2883,484)]
theorem s87_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_1 := by
  have sub : caps87_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job87 s87_1 rfl (by decide +kernel) (by decide +kernel)
def s87_2 := job87.block.steps[2]'(by decide +kernel)
def caps87_2 : List (ℕ×ℕ) := [(2528,429),(2536,431),(2552,432),(2556,433),(2562,434),(2568,435),(2586,437),(2590,438),(2594,439),(2598,440),(2604,442),(2610,443),(2614,443),(2618,444),(2621,445),(2630,445),(2632,446),(2636,446),(2640,447),(2643,448),(2644,448),(2646,449),(2650,450),(2654,451),(2665,451),(2670,451),(2674,452),(2676,453),(2680,453),(2686,454),(2687,455),(2690,455),(2694,456),(2698,457),(2702,457),(2709,458),(2712,458),(2716,459),(2721,460),(2722,460),(2732,461),(2736,461),(2740,462),(2743,463),(2746,463),(2755,465),(2762,465),(2766,466),(2777,468)]
theorem s87_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_2 := by
  have sub : caps87_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job87 s87_2 rfl (by decide +kernel) (by decide +kernel)
def s87_3 := job87.block.steps[3]'(by decide +kernel)
def caps87_3 : List (ℕ×ℕ) := [(2454,414),(2462,416),(2466,417),(2480,419),(2483,420),(2484,422),(2490,423),(2496,425),(2502,426),(2506,427),(2515,428),(2526,428),(2528,429),(2532,430),(2536,431),(2546,432),(2552,432),(2556,433),(2557,434),(2562,434),(2568,435),(2578,436),(2582,436),(2586,437),(2589,438),(2590,438),(2598,440),(2599,441),(2602,441),(2604,442),(2610,443),(2614,443),(2618,444),(2621,445),(2630,445),(2632,446),(2636,446),(2643,448),(2644,448),(2650,450),(2654,451),(2665,451),(2670,451),(2676,453)]
theorem s87_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_3 := by
  have sub : caps87_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job87 s87_3 rfl (by decide +kernel) (by decide +kernel)
def s87_4 := job87.block.steps[4]'(by decide +kernel)
def caps87_4 : List (ℕ×ℕ) := [(2366,401),(2390,406),(2406,407),(2436,410),(2444,412),(2454,414),(2476,418),(2490,423),(2492,424),(2494,425),(2496,425),(2502,426),(2506,427),(2526,428),(2536,431),(2556,433),(2577,436)]
theorem s87_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_4 := by
  have sub : caps87_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job87 s87_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid87 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job87.block.steps, PrimeHeightJob r job87 s := by
  intro s hs
  change s∈[s87_0,s87_1,s87_2,s87_3,s87_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s87_0_paid pe
  · exact s87_1_paid pe
  · exact s87_2_paid pe
  · exact s87_3_paid pe
  · exact s87_4_paid pe
#print axioms paid87
def s88_0 := job88.block.steps[0]'(by decide +kernel)
def caps88_0 : List (ℕ×ℕ) := [(2352,399),(2371,403),(2380,404),(2406,407),(2410,408),(2436,410),(2449,413),(2462,416),(2480,419),(2484,422),(2490,423)]
theorem s88_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_0 := by
  have sub : caps88_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job88 s88_0 rfl (by decide +kernel) (by decide +kernel)
def s88_1 := job88.block.steps[1]'(by decide +kernel)
def caps88_1 : List (ℕ×ℕ) := [(2252,384),(2260,386),(2274,387),(2288,389),(2296,390),(2310,391),(2318,393),(2326,395),(2336,397),(2342,398),(2352,399),(2360,400),(2364,401),(2366,401),(2376,403),(2380,404),(2386,405),(2390,406),(2403,407),(2406,407),(2410,408),(2436,410),(2440,411),(2443,412),(2456,415),(2476,418),(2483,420)]
theorem s88_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_1 := by
  have sub : caps88_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job88 s88_1 rfl (by decide +kernel) (by decide +kernel)
def s88_2 := job88.block.steps[2]'(by decide +kernel)
def caps88_2 : List (ℕ×ℕ) := [(2172,373),(2186,375),(2190,376),(2194,377),(2198,378),(2202,379),(2220,380),(2226,381),(2246,383),(2251,384),(2252,384),(2256,385),(2260,386),(2269,387),(2274,387),(2278,388),(2284,388),(2287,389),(2288,389),(2297,391),(2306,391),(2310,391),(2312,392),(2315,393),(2318,393),(2325,395),(2334,397),(2336,397),(2342,398),(2344,399),(2353,400),(2363,401),(2366,401),(2370,402),(2372,403),(2382,405),(2390,406),(2392,407)]
theorem s88_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_2 := by
  have sub : caps88_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job88 s88_2 rfl (by decide +kernel) (by decide +kernel)
def s88_3 := job88.block.steps[3]'(by decide +kernel)
def caps88_3 : List (ℕ×ℕ) := [(2100,362),(2102,363),(2116,364),(2120,365),(2126,366),(2132,367),(2136,368),(2148,369),(2154,370),(2160,371),(2168,372),(2169,373),(2172,373),(2177,374),(2178,374),(2186,375),(2190,376),(2194,377),(2195,378),(2198,378),(2202,379),(2204,380),(2213,380),(2220,380),(2222,381),(2226,381),(2231,382),(2240,383),(2246,383),(2249,384),(2252,384),(2258,386),(2267,387),(2274,387),(2276,388),(2284,388),(2286,389),(2295,390),(2304,391)]
theorem s88_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_3 := by
  have sub : caps88_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job88 s88_3 rfl (by decide +kernel) (by decide +kernel)
def s88_4 := job88.block.steps[4]'(by decide +kernel)
def caps88_4 : List (ℕ×ℕ) := [(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2060,357),(2064,358),(2072,359),(2076,360),(2086,361),(2090,362),(2098,362),(2100,362),(2102,363),(2107,364),(2115,364),(2116,364),(2120,365),(2124,366),(2126,366),(2132,367),(2136,368),(2141,369),(2148,369),(2149,370),(2154,370),(2158,371),(2160,371),(2167,372),(2175,374),(2178,374),(2184,375),(2186,375),(2190,376),(2193,377),(2198,378),(2202,379),(2211,380),(2220,380)]
theorem s88_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_4 := by
  have sub : caps88_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job88 s88_4 rfl (by decide +kernel) (by decide +kernel)
def s88_5 := job88.block.steps[5]'(by decide +kernel)
def caps88_5 : List (ℕ×ℕ) := [(2000,348),(2010,350),(2014,351),(2016,351),(2020,352),(2022,353),(2024,353),(2030,354),(2034,354),(2038,356),(2046,356),(2050,356),(2054,357),(2060,357),(2063,358),(2064,358),(2071,359),(2072,359),(2076,360),(2079,361),(2086,361),(2088,362),(2096,362),(2100,362),(2102,363),(2104,364),(2113,364),(2116,364),(2121,366),(2126,366),(2130,367),(2132,367),(2138,369)]
theorem s88_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_5 := by
  have sub : caps88_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job88 s88_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid88 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job88.block.steps, PrimeHeightJob r job88 s := by
  intro s hs
  change s∈[s88_0,s88_1,s88_2,s88_3,s88_4,s88_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s88_0_paid pe
  · exact s88_1_paid pe
  · exact s88_2_paid pe
  · exact s88_3_paid pe
  · exact s88_4_paid pe
  · exact s88_5_paid pe
#print axioms paid88
def s89_0 := job89.block.steps[0]'(by decide +kernel)
def caps89_0 : List (ℕ×ℕ) := [(1958,340),(1962,341),(1966,342),(1982,344),(1988,345),(1992,346),(1994,347),(1995,348),(2000,348),(2003,349),(2004,349),(2010,350),(2011,351),(2016,351),(2019,352),(2020,352),(2024,353),(2027,354),(2034,354),(2035,355),(2036,355),(2044,356),(2050,356),(2052,357),(2060,357),(2064,358),(2068,359),(2072,359),(2076,360),(2085,361),(2086,361),(2093,362),(2100,362),(2102,363),(2110,364),(2118,365)]
theorem s89_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_0 := by
  have sub : caps89_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_0 rfl (by decide +kernel) (by decide +kernel)
def s89_1 := job89.block.steps[1]'(by decide +kernel)
def caps89_1 : List (ℕ×ℕ) := [(1882,328),(1896,331),(1898,332),(1902,333),(1922,334),(1940,337),(1944,338),(1958,340),(1962,341),(1964,342),(1970,343),(1982,344),(1988,345),(1994,347),(1995,348),(2000,348),(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2027,354),(2034,354),(2050,356),(2060,357)]
theorem s89_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_1 := by
  have sub : caps89_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job89 s89_1 rfl (by decide +kernel) (by decide +kernel)
def s89_2 := job89.block.steps[2]'(by decide +kernel)
def caps89_2 : List (ℕ×ℕ) := [(1816,317),(1820,318),(1824,319),(1830,321),(1832,322),(1850,323),(1854,324),(1866,325),(1870,326),(1872,326),(1876,327),(1877,328),(1882,328),(1885,329),(1890,329),(1892,330),(1896,331),(1898,332),(1900,333),(1902,333),(1907,334),(1915,334),(1922,334),(1930,335),(1932,335),(1938,337),(1940,337),(1944,338),(1945,339),(1953,339),(1958,340),(1961,341),(1962,341),(1969,343),(1970,343),(1976,344),(1984,345)]
theorem s89_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_2 := by
  have sub : caps89_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_2 rfl (by decide +kernel) (by decide +kernel)
def s89_3 := job89.block.steps[3]'(by decide +kernel)
def caps89_3 : List (ℕ×ℕ) := [(1760,307),(1764,308),(1770,309),(1772,310),(1776,311),(1782,312),(1784,313),(1802,314),(1806,315),(1809,316),(1812,316),(1816,317),(1820,318),(1823,319),(1824,319),(1828,320),(1830,321),(1832,322),(1838,323),(1845,323),(1850,323),(1852,324),(1854,324),(1859,325),(1867,326),(1872,326),(1874,327),(1876,327),(1882,328),(1889,329),(1892,330),(1896,331),(1902,333),(1904,334),(1911,334)]
theorem s89_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_3 := by
  have sub : caps89_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_3 rfl (by decide +kernel) (by decide +kernel)
def s89_4 := job89.block.steps[4]'(by decide +kernel)
def caps89_4 : List (ℕ×ℕ) := [(1688,295),(1706,299),(1730,302),(1734,303),(1742,304),(1756,306),(1757,307),(1764,308),(1776,311),(1782,312),(1784,313),(1785,314),(1802,314),(1806,315),(1813,317),(1820,318),(1830,321),(1832,322),(1841,323)]
theorem s89_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_4 := by
  have sub : caps89_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job89 s89_4 rfl (by decide +kernel) (by decide +kernel)
def s89_5 := job89.block.steps[5]'(by decide +kernel)
def caps89_5 : List (ℕ×ℕ) := [(1610,285),(1622,286),(1630,287),(1636,288),(1650,289),(1652,290),(1662,291),(1672,292),(1673,293),(1680,293),(1682,294),(1686,295),(1688,295),(1692,296),(1693,297),(1696,297),(1699,298),(1700,298),(1706,299),(1713,300),(1719,300),(1722,300),(1726,301),(1733,303),(1734,303),(1740,304),(1742,304),(1746,305),(1750,305),(1753,306),(1760,307),(1764,308),(1767,309),(1774,311)]
theorem s89_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_5 := by
  have sub : caps89_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_5 rfl (by decide +kernel) (by decide +kernel)
def s89_6 := job89.block.steps[6]'(by decide +kernel)
def caps89_6 : List (ℕ×ℕ) := [(1562,276),(1566,277),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1612,286),(1618,286),(1622,286),(1625,287),(1630,287),(1631,288),(1636,288),(1637,289),(1644,289),(1650,289),(1652,290),(1657,291),(1662,291),(1663,292),(1669,292),(1672,292),(1676,293),(1680,293),(1682,294),(1689,296),(1692,296),(1696,297),(1700,298),(1702,299),(1709,300)]
theorem s89_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_6 := by
  have sub : caps89_6 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_6.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_6 rfl (by decide +kernel) (by decide +kernel)
def s89_7 := job89.block.steps[7]'(by decide +kernel)
def caps89_7 : List (ℕ×ℕ) := [(1535,267),(1538,272),(1542,273),(1546,274),(1552,275),(1554,276),(1560,276),(1562,276),(1566,277),(1568,278),(1572,279),(1578,280),(1580,280),(1584,281),(1590,282),(1596,283),(1602,283),(1606,284),(1608,285),(1610,285),(1615,286),(1621,286),(1622,286),(1627,287),(1630,287),(1633,288),(1640,289),(1646,289)]
theorem s89_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_7 := by
  have sub : caps89_7 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_7.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_7 rfl (by decide +kernel) (by decide +kernel)
def s89_8 := job89.block.steps[8]'(by decide +kernel)
def caps89_8 : List (ℕ×ℕ) := [(1482,258),(1500,262),(1514,265),(1526,265),(1535,267),(1538,272),(1542,273),(1546,274),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1586,282)]
theorem s89_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_8 := by
  have sub : caps89_8 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_8.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job89 s89_8 rfl (by decide +kernel) (by decide +kernel)
theorem paid89 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job89.block.steps, PrimeHeightJob r job89 s := by
  intro s hs
  change s∈[s89_0,s89_1,s89_2,s89_3,s89_4,s89_5,s89_6,s89_7,s89_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s89_0_paid pe
  · exact s89_1_paid pe
  · exact s89_2_paid pe
  · exact s89_3_paid pe
  · exact s89_4_paid pe
  · exact s89_5_paid pe
  · exact s89_6_paid pe
  · exact s89_7_paid pe
  · exact s89_8_paid pe
#print axioms paid89
def s90_0 := job90.block.steps[0]'(by decide +kernel)
def caps90_0 : List (ℕ×ℕ) := [(1448,252),(1454,253),(1459,255),(1465,256),(1471,257),(1476,257),(1482,258),(1487,259),(1493,261),(1496,261),(1499,262),(1500,262),(1502,263),(1505,264),(1510,264),(1512,264),(1516,265),(1522,265),(1528,266),(1534,267)]
theorem s90_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_0 := by
  have sub : caps90_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job90 s90_0 rfl (by decide +kernel) (by decide +kernel)
def s90_1 := job90.block.steps[1]'(by decide +kernel)
def caps90_1 : List (ℕ×ℕ) := [(1404,245),(1422,248),(1442,251),(1456,253),(1459,255),(1470,256),(1476,257),(1482,258),(1488,259),(1490,260),(1500,262),(1502,263),(1504,264),(1512,264),(1528,266)]
theorem s90_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_1 := by
  have sub : caps90_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job90 s90_1 rfl (by decide +kernel) (by decide +kernel)
def s90_2 := job90.block.steps[2]'(by decide +kernel)
def caps90_2 : List (ℕ×ℕ) := [(1356,236),(1364,239),(1370,240),(1376,241),(1386,242),(1392,243),(1398,244),(1404,245),(1406,246),(1410,246),(1412,247),(1422,248),(1428,249),(1436,250),(1448,252),(1449,253),(1456,253),(1460,255),(1470,256),(1472,257)]
theorem s90_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_2 := by
  have sub : caps90_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job90 s90_2 rfl (by decide +kernel) (by decide +kernel)
def s90_3 := job90.block.steps[3]'(by decide +kernel)
def caps90_3 : List (ℕ×ℕ) := [(1302,227),(1320,230),(1340,233),(1344,234),(1355,236),(1356,236),(1362,237),(1364,239),(1370,240),(1375,241),(1376,241),(1386,242),(1396,244),(1398,244),(1410,246),(1418,248)]
theorem s90_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_3 := by
  have sub : caps90_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job90 s90_3 rfl (by decide +kernel) (by decide +kernel)
def s90_4 := job90.block.steps[4]'(by decide +kernel)
def caps90_4 : List (ℕ×ℕ) := [(1254,220),(1262,221),(1266,222),(1268,223),(1278,224),(1284,225),(1286,226),(1291,227),(1296,227),(1301,227),(1302,227),(1304,228),(1305,229),(1310,229),(1314,229),(1315,230),(1320,230),(1322,231),(1325,232),(1330,232),(1332,232),(1335,233),(1340,233),(1344,234),(1345,235),(1346,235),(1350,236),(1355,236),(1356,236),(1360,237),(1362,237),(1366,240)]
theorem s90_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_4 := by
  have sub : caps90_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job90 s90_4 rfl (by decide +kernel) (by decide +kernel)
def s90_5 := job90.block.steps[5]'(by decide +kernel)
def caps90_5 : List (ℕ×ℕ) := [(1238,218),(1244,219),(1248,219),(1249,220),(1253,220),(1254,220),(1258,221),(1262,221),(1263,222),(1266,222),(1267,223),(1268,223),(1272,224),(1277,224),(1278,224),(1282,225),(1284,225),(1286,226),(1291,227),(1296,227),(1301,227),(1302,227),(1304,228),(1306,229),(1311,229),(1314,229),(1316,230)]
theorem s90_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_5 := by
  have sub : caps90_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job90 s90_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid90 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job90.block.steps, PrimeHeightJob r job90 s := by
  intro s hs
  change s∈[s90_0,s90_1,s90_2,s90_3,s90_4,s90_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s90_0_paid pe
  · exact s90_1_paid pe
  · exact s90_2_paid pe
  · exact s90_3_paid pe
  · exact s90_4_paid pe
  · exact s90_5_paid pe
#print axioms paid90
end
end ClosedCusp.Simplified293Row228.Point56

namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[83, 84, 85, 86, 87, 88, 89, 90],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job83=b := Option.some.inj atJob
    exact e ▸ Point56.paid83 pe
  rcases listed with rfl | listed
  · have e : job84=b := Option.some.inj atJob
    exact e ▸ Point56.paid84 pe
  rcases listed with rfl | listed
  · have e : job85=b := Option.some.inj atJob
    exact e ▸ Point56.paid85 pe
  rcases listed with rfl | listed
  · have e : job86=b := Option.some.inj atJob
    exact e ▸ Point56.paid86 pe
  rcases listed with rfl | listed
  · have e : job87=b := Option.some.inj atJob
    exact e ▸ Point56.paid87 pe
  rcases listed with rfl | listed
  · have e : job88=b := Option.some.inj atJob
    exact e ▸ Point56.paid88 pe
  rcases listed with rfl | listed
  · have e : job89=b := Option.some.inj atJob
    exact e ▸ Point56.paid89 pe
  subst j
  have e : job90=b := Option.some.inj atJob
  exact e ▸ Point56.paid90 pe
end
end ClosedCusp.Simplified293Row228

namespace ClosedCusp.Simplified293Row228.Point64
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s91_0 := job91.block.steps[0]'(by decide +kernel)
def caps91_0 : List (ℕ×ℕ) := [(1202,212),(1212,213),(1220,215),(1230,216),(1232,217),(1238,218),(1248,219),(1254,220),(1262,221),(1267,223),(1268,223),(1278,224),(1284,225),(1286,226),(1302,227),(1305,229)]
theorem s91_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_0 := by
  have sub : caps91_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_0 rfl (by decide +kernel) (by decide +kernel)
def s91_1 := job91.block.steps[1]'(by decide +kernel)
def caps91_1 : List (ℕ×ℕ) := [(1164,205),(1172,206),(1180,207),(1186,208),(1190,209),(1194,210),(1199,211),(1200,211),(1202,212),(1203,213),(1208,213),(1212,213),(1217,214),(1218,214),(1220,215),(1221,216),(1226,216),(1230,216),(1232,217),(1235,218),(1238,218),(1239,219),(1244,219),(1248,219),(1249,220),(1253,220),(1258,221),(1262,221),(1263,222),(1267,223)]
theorem s91_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_1 := by
  have sub : caps91_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job91 s91_1 rfl (by decide +kernel) (by decide +kernel)
def s91_2 := job91.block.steps[2]'(by decide +kernel)
def caps91_2 : List (ℕ×ℕ) := [(1122,198),(1124,199),(1130,200),(1134,201),(1136,202),(1148,203),(1152,204),(1155,205),(1159,205),(1164,205),(1168,206),(1172,206),(1177,207),(1180,207),(1181,208),(1185,208),(1186,208),(1190,209),(1194,210),(1198,211),(1200,211),(1202,212),(1203,213),(1207,213),(1212,213),(1216,214),(1220,215),(1221,216)]
theorem s91_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_2 := by
  have sub : caps91_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job91 s91_2 rfl (by decide +kernel) (by decide +kernel)
def s91_3 := job91.block.steps[3]'(by decide +kernel)
def caps91_3 : List (ℕ×ℕ) := [(1084,192),(1098,194),(1106,195),(1116,197),(1124,199),(1125,200),(1130,200),(1134,201),(1136,202),(1142,203),(1148,203),(1159,205),(1164,205),(1176,207)]
theorem s91_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_3 := by
  have sub : caps91_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_3 rfl (by decide +kernel) (by decide +kernel)
def s91_4 := job91.block.steps[4]'(by decide +kernel)
def caps91_4 : List (ℕ×ℕ) := [(1050,187),(1056,188),(1068,189),(1070,190),(1080,191),(1084,192),(1092,193),(1098,194),(1100,195),(1106,195),(1110,196),(1116,197),(1122,198),(1124,199),(1130,200),(1133,201)]
theorem s91_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_4 := by
  have sub : caps91_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid91 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job91.block.steps, PrimeHeightJob r job91 s := by
  intro s hs
  change s∈[s91_0,s91_1,s91_2,s91_3,s91_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s91_0_paid pe
  · exact s91_1_paid pe
  · exact s91_2_paid pe
  · exact s91_3_paid pe
  · exact s91_4_paid pe
#print axioms paid91
def s92_0 := job92.block.steps[0]'(by decide +kernel)
def caps92_0 : List (ℕ×ℕ) := [(1036,185),(1046,186),(1050,187),(1051,188),(1055,188),(1056,188),(1059,189),(1063,189),(1067,189),(1068,189),(1070,190),(1071,191),(1075,191),(1078,191),(1080,191),(1082,192),(1084,192),(1086,193),(1090,193),(1092,193),(1094,194),(1098,194),(1102,195),(1106,195),(1110,196)]
theorem s92_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_0 := by
  have sub : caps92_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_0 rfl (by decide +kernel) (by decide +kernel)
def s92_1 := job92.block.steps[1]'(by decide +kernel)
def caps92_1 : List (ℕ×ℕ) := [(1008,179),(1010,180),(1016,181),(1020,182),(1022,183),(1026,184),(1033,185),(1036,185),(1037,186),(1041,186),(1045,186),(1046,186),(1049,187),(1050,187),(1052,188),(1056,188),(1060,189),(1064,189),(1068,189),(1070,190),(1072,191),(1076,191),(1080,191),(1083,192),(1084,192),(1087,193),(1091,193)]
theorem s92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_1 := by
  have sub : caps92_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_1 rfl (by decide +kernel) (by decide +kernel)
def s92_2 := job92.block.steps[2]'(by decide +kernel)
def caps92_2 : List (ℕ×ℕ) := [(968,173),(980,175),(994,177),(998,178),(1007,179),(1008,179),(1010,180),(1020,182),(1021,183),(1026,184),(1036,185),(1046,186),(1051,188)]
theorem s92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_2 := by
  have sub : caps92_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_2 rfl (by decide +kernel) (by decide +kernel)
def s92_3 := job92.block.steps[3]'(by decide +kernel)
def caps92_3 : List (ℕ×ℕ) := [(930,166),(932,167),(936,168),(942,169),(952,170),(960,171),(963,172),(966,172),(967,173),(968,173),(970,174),(974,174),(976,174),(977,175),(980,175),(981,176),(984,176),(988,176),(990,176),(991,177),(994,177),(995,178),(998,178),(1002,179),(1006,179),(1008,179),(1009,180),(1013,181)]
theorem s92_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_3 := by
  have sub : caps92_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_3 rfl (by decide +kernel) (by decide +kernel)
def s92_4 := job92.block.steps[4]'(by decide +kernel)
def caps92_4 : List (ℕ×ℕ) := [(902,163),(908,164),(912,165),(925,166),(928,166),(930,166),(931,167),(932,167),(935,168),(936,168),(938,169),(941,169),(942,169),(945,170),(948,170),(952,170),(955,171),(958,171),(960,171),(962,172),(965,172),(966,172),(969,174),(972,174),(976,174)]
theorem s92_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_4 := by
  have sub : caps92_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid92 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job92.block.steps, PrimeHeightJob r job92 s := by
  intro s hs
  change s∈[s92_0,s92_1,s92_2,s92_3,s92_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s92_0_paid pe
  · exact s92_1_paid pe
  · exact s92_2_paid pe
  · exact s92_3_paid pe
  · exact s92_4_paid pe
#print axioms paid92
def s93_0 := job93.block.steps[0]'(by decide +kernel)
def caps93_0 : List (ℕ×ℕ) := [(896,162),(899,162),(902,163),(905,164),(908,164),(909,165),(912,165),(915,166),(918,166),(922,166),(925,166),(928,166),(931,167),(935,168),(936,168),(938,169),(941,169),(942,169),(945,170)]
theorem s93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_0 := by
  have sub : caps93_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_0 rfl (by decide +kernel) (by decide +kernel)
def s93_1 := job93.block.steps[1]'(by decide +kernel)
def caps93_1 : List (ℕ×ℕ) := [(860,156),(866,157),(872,158),(876,159),(886,160),(890,161),(900,162),(901,163),(902,163),(908,164),(912,165),(914,166),(927,166),(930,166),(940,169)]
theorem s93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_1 := by
  have sub : caps93_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job93 s93_1 rfl (by decide +kernel) (by decide +kernel)
def s93_2 := job93.block.steps[2]'(by decide +kernel)
def caps93_2 : List (ℕ×ℕ) := [(828,151),(838,152),(842,153),(848,154),(852,155),(859,156),(860,156),(862,157),(865,157),(866,157),(868,158),(871,158),(872,158),(874,159),(876,159),(877,160),(880,160),(883,160),(886,160),(890,161),(893,162),(896,162),(899,162),(900,162),(902,163),(905,164)]
theorem s93_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_2 := by
  have sub : caps93_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_2 rfl (by decide +kernel) (by decide +kernel)
def s93_3 := job93.block.steps[3]'(by decide +kernel)
def caps93_3 : List (ℕ×ℕ) := [(810,147),(812,148),(816,149),(818,150),(827,151),(828,151),(830,152),(833,152),(836,152),(838,152),(839,153),(842,153),(845,154),(848,154),(851,155),(852,155),(854,156),(857,156),(860,156),(863,157),(866,157),(869,158),(872,158)]
theorem s93_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_3 := by
  have sub : caps93_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_3 rfl (by decide +kernel) (by decide +kernel)
def s93_4 := job93.block.steps[4]'(by decide +kernel)
def caps93_4 : List (ℕ×ℕ) := [(776,142),(792,144),(800,145),(806,146),(810,147),(812,148),(816,149),(817,150),(818,150),(828,151),(829,152),(838,152),(840,153)]
theorem s93_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_4 := by
  have sub : caps93_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job93 s93_4 rfl (by decide +kernel) (by decide +kernel)
def s93_5 := job93.block.steps[5]'(by decide +kernel)
def caps93_5 : List (ℕ×ℕ) := [(768,140),(770,141),(771,142),(774,142),(776,142),(779,143),(782,143),(785,143),(787,143),(788,143),(790,144),(792,144),(793,145),(796,145),(798,145),(800,145),(801,146),(804,146),(806,146),(807,147),(809,147)]
theorem s93_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_5 := by
  have sub : caps93_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid93 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job93.block.steps, PrimeHeightJob r job93 s := by
  intro s hs
  change s∈[s93_0,s93_1,s93_2,s93_3,s93_4,s93_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s93_0_paid pe
  · exact s93_1_paid pe
  · exact s93_2_paid pe
  · exact s93_3_paid pe
  · exact s93_4_paid pe
  · exact s93_5_paid pe
#print axioms paid93
def s94_0 := job94.block.steps[0]'(by decide +kernel)
def caps94_0 : List (ℕ×ℕ) := [(750,137),(756,138),(762,139),(763,140),(766,140),(768,140),(770,141),(771,142),(774,142),(776,142),(777,143),(779,143),(782,143),(785,143),(787,143),(788,143),(790,144),(793,145),(796,145),(798,145),(800,145),(801,146),(804,146)]
theorem s94_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_0 := by
  have sub : caps94_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job94 s94_0 rfl (by decide +kernel) (by decide +kernel)
def s94_1 := job94.block.steps[1]'(by decide +kernel)
def caps94_1 : List (ℕ×ℕ) := [(720,132),(726,133),(732,134),(738,135),(744,136),(748,137),(750,137),(756,138),(759,139),(762,139),(768,140),(769,141),(770,141),(776,142),(780,143)]
theorem s94_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_1 := by
  have sub : caps94_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job94 s94_1 rfl (by decide +kernel) (by decide +kernel)
def s94_2 := job94.block.steps[2]'(by decide +kernel)
def caps94_2 : List (ℕ×ℕ) := [(686,127),(692,128),(702,129),(708,130),(714,131),(716,132),(718,132),(720,132),(721,133),(723,133),(726,133),(728,134),(731,134),(732,134),(733,135),(736,135),(738,135),(741,136),(743,136),(744,136),(746,137),(749,137),(750,137),(751,138)]
theorem s94_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_2 := by
  have sub : caps94_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job94 s94_2 rfl (by decide +kernel) (by decide +kernel)
def s94_3 := job94.block.steps[3]'(by decide +kernel)
def caps94_3 : List (ℕ×ℕ) := [(672,124),(678,125),(680,126),(686,127),(688,128),(690,128),(692,128),(695,129),(697,129),(699,129),(702,129),(704,130),(707,130),(708,130),(709,131),(711,131),(714,131),(716,132),(719,132),(720,132),(721,133),(724,133)]
theorem s94_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_3 := by
  have sub : caps94_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job94 s94_3 rfl (by decide +kernel) (by decide +kernel)
def s94_4 := job94.block.steps[4]'(by decide +kernel)
def caps94_4 : List (ℕ×ℕ) := [(656,121),(660,122),(662,123),(663,124),(665,124),(667,124),(669,124),(672,124),(674,125),(676,125),(678,125),(680,126),(681,127),(683,127),(685,127),(686,127),(688,128),(690,128),(692,128),(695,129),(697,129)]
theorem s94_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_4 := by
  have sub : caps94_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job94 s94_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid94 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job94.block.steps, PrimeHeightJob r job94 s := by
  intro s hs
  change s∈[s94_0,s94_1,s94_2,s94_3,s94_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s94_0_paid pe
  · exact s94_1_paid pe
  · exact s94_2_paid pe
  · exact s94_3_paid pe
  · exact s94_4_paid pe
#print axioms paid94
def s95_0 := job95.block.steps[0]'(by decide +kernel)
def caps95_0 : List (ℕ×ℕ) := [(648,119),(650,120),(652,121),(655,121),(656,121),(657,122),(659,122),(660,122),(661,123),(662,123),(664,124),(666,124),(668,124),(670,124),(672,124),(673,125),(675,125),(677,125),(678,125),(679,126),(680,126),(682,127),(684,127)]
theorem s95_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_0 := by
  have sub : caps95_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_0 rfl (by decide +kernel) (by decide +kernel)
def s95_1 := job95.block.steps[1]'(by decide +kernel)
def caps95_1 : List (ℕ×ℕ) := [(620,115),(630,116),(634,117),(642,118),(645,119),(648,119),(650,120),(654,121),(656,121),(660,122),(662,123),(663,124),(672,124)]
theorem s95_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_1 := by
  have sub : caps95_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job95 s95_1 rfl (by decide +kernel) (by decide +kernel)
def s95_2 := job95.block.steps[2]'(by decide +kernel)
def caps95_2 : List (ℕ×ℕ) := [(596,111),(600,112),(608,113),(612,114),(615,115),(617,115),(619,115),(620,115),(621,116),(624,116),(626,116),(628,116),(630,116),(632,117),(634,117),(636,118),(638,118),(640,118),(642,118),(643,119),(645,119),(647,119)]
theorem s95_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_2 := by
  have sub : caps95_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_2 rfl (by decide +kernel) (by decide +kernel)
def s95_3 := job95.block.steps[3]'(by decide +kernel)
def caps95_3 : List (ℕ×ℕ) := [(576,108),(586,109),(593,110),(594,110),(595,111),(596,111),(597,112),(599,112),(600,112),(601,113),(603,113),(605,113),(607,113),(608,113),(609,114),(611,114),(612,114),(613,115),(615,115),(617,115),(619,115),(620,115),(621,116),(623,116)]
theorem s95_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_3 := by
  have sub : caps95_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_3 rfl (by decide +kernel) (by decide +kernel)
def s95_4 := job95.block.steps[4]'(by decide +kernel)
def caps95_4 : List (ℕ×ℕ) := [(560,105),(564,106),(566,107),(571,108),(573,108),(575,108),(576,108),(577,109),(579,109),(581,109),(583,109),(585,109),(586,109),(587,110),(589,110),(591,110),(592,110),(594,110),(596,111),(598,112),(600,112)]
theorem s95_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_4 := by
  have sub : caps95_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid95 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job95.block.steps, PrimeHeightJob r job95 s := by
  intro s hs
  change s∈[s95_0,s95_1,s95_2,s95_3,s95_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s95_0_paid pe
  · exact s95_1_paid pe
  · exact s95_2_paid pe
  · exact s95_3_paid pe
  · exact s95_4_paid pe
#print axioms paid95
def s96_0 := job96.block.steps[0]'(by decide +kernel)
def caps96_0 : List (ℕ×ℕ) := [(554,104),(556,105),(558,105),(560,105),(561,106),(563,106),(564,106),(565,107),(566,107),(567,108),(569,108),(571,108),(573,108),(574,108),(576,108),(578,109),(580,109),(582,109)]
theorem s96_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_0 := by
  have sub : caps96_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_0 rfl (by decide +kernel) (by decide +kernel)
def s96_1 := job96.block.steps[1]'(by decide +kernel)
theorem s96_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_1 := by
  have src := PackedWheel228All.paid (96,1) (by decide +kernel) PackedActualS8Row228.job96 (PackedActualS8Row228.job96.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s96_2 := job96.block.steps[2]'(by decide +kernel)
def caps96_2 : List (ℕ×ℕ) := [(516,97),(518,98),(524,99),(531,100),(532,100),(534,100),(536,101),(538,101),(539,101),(540,101),(541,102),(543,102),(545,102),(546,102),(548,103),(550,103),(552,103),(554,104),(555,105),(557,105)]
theorem s96_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_2 := by
  have sub : caps96_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_2 rfl (by decide +kernel) (by decide +kernel)
def s96_3 := job96.block.steps[3]'(by decide +kernel)
theorem s96_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_3 := by
  have src := PackedWheel228All.paid (96,3) (by decide +kernel) PackedActualS8Row228.job96 (PackedActualS8Row228.job96.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s96_4 := job96.block.steps[4]'(by decide +kernel)
def caps96_4 : List (ℕ×ℕ) := [(480,91),(482,92),(492,93),(493,94),(494,94),(496,94),(497,94),(499,94),(501,94),(502,94),(504,94),(506,95),(507,96),(509,96),(510,96),(512,97),(514,97),(515,97),(516,97),(517,98)]
theorem s96_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_4 := by
  have sub : caps96_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_4 rfl (by decide +kernel) (by decide +kernel)
def s96_5 := job96.block.steps[5]'(by decide +kernel)
def caps96_5 : List (ℕ×ℕ) := [(475,90),(476,90),(478,91),(479,91),(481,92),(482,92),(484,93),(486,93),(487,93),(489,93),(490,93),(492,93),(493,94),(495,94),(497,94),(498,94)]
theorem s96_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_5 := by
  have sub : caps96_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid96 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job96.block.steps, PrimeHeightJob r job96 s := by
  intro s hs
  change s∈[s96_0,s96_1,s96_2,s96_3,s96_4,s96_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s96_0_paid pe
  · exact s96_1_paid pe
  · exact s96_2_paid pe
  · exact s96_3_paid pe
  · exact s96_4_paid pe
  · exact s96_5_paid pe
#print axioms paid96
def s97_0 := job97.block.steps[0]'(by decide +kernel)
def caps97_0 : List (ℕ×ℕ) := [(462,88),(470,89),(476,90),(477,91),(480,91),(482,92),(483,93),(489,93),(492,93),(495,94)]
theorem s97_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_0 := by
  have sub : caps97_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job97 s97_0 rfl (by decide +kernel) (by decide +kernel)
def s97_1 := job97.block.steps[1]'(by decide +kernel)
def caps97_1 : List (ℕ×ℕ) := [(446,85),(450,86),(452,87),(457,88),(459,88),(460,88),(462,88),(463,89),(465,89),(466,89),(468,89),(469,89),(470,89),(471,90),(472,90),(474,90),(475,90),(477,91),(478,91),(480,91)]
theorem s97_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_1 := by
  have sub : caps97_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job97 s97_1 rfl (by decide +kernel) (by decide +kernel)
def s97_2 := job97.block.steps[2]'(by decide +kernel)
theorem s97_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_2 := by
  have src := PackedWheel228All.paid (97,2) (by decide +kernel) PackedActualS8Row228.job97 (PackedActualS8Row228.job97.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s97_3 := job97.block.steps[3]'(by decide +kernel)
def caps97_3 : List (ℕ×ℕ) := [(420,79),(422,80),(426,81),(429,82),(432,82),(434,83),(438,83),(440,84),(445,85)]
theorem s97_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_3 := by
  have sub : caps97_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job97 s97_3 rfl (by decide +kernel) (by decide +kernel)
def s97_4 := job97.block.steps[4]'(by decide +kernel)
def caps97_4 : List (ℕ×ℕ) := [(409,78),(410,78),(411,79),(412,79),(413,79),(415,79),(416,79),(417,79),(418,79),(420,79),(421,80),(422,80),(424,81),(425,81),(426,81),(428,82),(429,82)]
theorem s97_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_4 := by
  have sub : caps97_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job97 s97_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid97 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job97.block.steps, PrimeHeightJob r job97 s := by
  intro s hs
  change s∈[s97_0,s97_1,s97_2,s97_3,s97_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s97_0_paid pe
  · exact s97_1_paid pe
  · exact s97_2_paid pe
  · exact s97_3_paid pe
  · exact s97_4_paid pe
#print axioms paid97
def s98_0 := job98.block.steps[0]'(by decide +kernel)
def caps98_0 : List (ℕ×ℕ) := [(398,77),(402,78),(404,78),(405,78),(406,78),(407,78),(409,78),(410,78),(411,79),(412,79),(414,79),(415,79),(416,79),(418,79),(419,79),(420,79),(422,80)]
theorem s98_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_0 := by
  have sub : caps98_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job98 s98_0 rfl (by decide +kernel) (by decide +kernel)
def s98_1 := job98.block.steps[1]'(by decide +kernel)
theorem s98_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_1 := by
  have src := PackedWheel228All.paid (98,1) (by decide +kernel) PackedActualS8Row228.job98 (PackedActualS8Row228.job98.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s98_2 := job98.block.steps[2]'(by decide +kernel)
def caps98_2 : List (ℕ×ℕ) := [(372,71),(378,72),(380,73),(381,74),(383,74),(384,74),(385,74),(386,74),(387,74),(388,74),(390,74),(391,75),(392,75),(393,76),(395,76),(396,76),(397,77),(398,77)]
theorem s98_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_2 := by
  have sub : caps98_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job98 s98_2 rfl (by decide +kernel) (by decide +kernel)
def s98_3 := job98.block.steps[3]'(by decide +kernel)
def caps98_3 : List (ℕ×ℕ) := [(354,68),(362,69),(366,70),(370,71),(372,71),(374,72),(378,72),(379,73),(380,73),(384,74)]
theorem s98_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_3 := by
  have sub : caps98_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job98 s98_3 rfl (by decide +kernel) (by decide +kernel)
def s98_4 := job98.block.steps[4]'(by decide +kernel)
def caps98_4 : List (ℕ×ℕ) := [(350,67),(353,68),(354,68),(355,69),(356,69),(357,69),(358,69),(360,69),(361,69),(362,69),(363,70),(364,70),(365,70),(366,70),(367,71),(368,71),(370,71)]
theorem s98_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_4 := by
  have sub : caps98_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job98 s98_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid98 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job98.block.steps, PrimeHeightJob r job98 s := by
  intro s hs
  change s∈[s98_0,s98_1,s98_2,s98_3,s98_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s98_0_paid pe
  · exact s98_1_paid pe
  · exact s98_2_paid pe
  · exact s98_3_paid pe
  · exact s98_4_paid pe
#print axioms paid98
end
end ClosedCusp.Simplified293Row228.Point64

namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point64Bank : Ledger.Prices r plan := by
  refine ⟨[91, 92, 93, 94, 95, 96, 97, 98],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job91=b := Option.some.inj atJob
    exact e ▸ Point64.paid91 pe
  rcases listed with rfl | listed
  · have e : job92=b := Option.some.inj atJob
    exact e ▸ Point64.paid92 pe
  rcases listed with rfl | listed
  · have e : job93=b := Option.some.inj atJob
    exact e ▸ Point64.paid93 pe
  rcases listed with rfl | listed
  · have e : job94=b := Option.some.inj atJob
    exact e ▸ Point64.paid94 pe
  rcases listed with rfl | listed
  · have e : job95=b := Option.some.inj atJob
    exact e ▸ Point64.paid95 pe
  rcases listed with rfl | listed
  · have e : job96=b := Option.some.inj atJob
    exact e ▸ Point64.paid96 pe
  rcases listed with rfl | listed
  · have e : job97=b := Option.some.inj atJob
    exact e ▸ Point64.paid97 pe
  subst j
  have e : job98=b := Option.some.inj atJob
  exact e ▸ Point64.paid98 pe
end
end ClosedCusp.Simplified293Row228

namespace ClosedCusp.Simplified293Row228.Point72
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s99_0 := job99.block.steps[0]'(by decide +kernel)
def caps99_0 : List (ℕ×ℕ) := [(343,66),(344,66),(345,66),(346,66),(347,67),(348,67),(349,67),(350,67),(351,68),(352,68),(353,68),(354,68),(355,69),(357,69),(358,69),(359,69)]
theorem s99_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_0 := by
  have sub : caps99_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_0 rfl (by decide +kernel) (by decide +kernel)
def s99_1 := job99.block.steps[1]'(by decide +kernel)
def caps99_1 : List (ℕ×ℕ) := [(330,64),(336,65),(340,66),(341,66),(342,66),(343,66),(344,66),(345,66),(346,66),(347,67),(349,67),(350,67),(351,68),(352,68),(353,68),(354,68),(355,69),(356,69)]
theorem s99_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_1 := by
  have sub : caps99_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_1 rfl (by decide +kernel) (by decide +kernel)
def s99_2 := job99.block.steps[2]'(by decide +kernel)
def caps99_2 : List (ℕ×ℕ) := [(318,62),(324,63),(328,64),(329,64),(330,64),(331,65),(332,65),(333,65),(334,65),(335,65),(336,65),(337,66),(338,66),(339,66),(340,66),(341,66),(342,66),(343,66)]
theorem s99_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_2 := by
  have sub : caps99_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_2 rfl (by decide +kernel) (by decide +kernel)
def s99_3 := job99.block.steps[3]'(by decide +kernel)
def caps99_3 : List (ℕ×ℕ) := [(304,60),(310,61),(316,62),(317,62),(318,62),(319,63),(320,63),(321,63),(322,63),(323,63),(324,63),(325,64),(326,64),(327,64),(328,64),(329,64),(330,64)]
theorem s99_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_3 := by
  have sub : caps99_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_3 rfl (by decide +kernel) (by decide +kernel)
def s99_4 := job99.block.steps[4]'(by decide +kernel)
def caps99_4 : List (ℕ×ℕ) := [(300,59),(304,60),(305,61),(306,61),(307,61),(308,61),(309,61),(310,61),(311,62),(312,62),(313,62),(314,62),(315,62),(316,62),(317,62),(318,62)]
theorem s99_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_4 := by
  have sub : caps99_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_4 rfl (by decide +kernel) (by decide +kernel)
def s99_5 := job99.block.steps[5]'(by decide +kernel)
theorem s99_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_5 := by
  have src := PackedWheel228All.paid (99,5) (by decide +kernel) PackedActualS8Row228.job99 (PackedActualS8Row228.job99.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid99 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job99.block.steps, PrimeHeightJob r job99 s := by
  intro s hs
  change s∈[s99_0,s99_1,s99_2,s99_3,s99_4,s99_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s99_0_paid pe
  · exact s99_1_paid pe
  · exact s99_2_paid pe
  · exact s99_3_paid pe
  · exact s99_4_paid pe
  · exact s99_5_paid pe
#print axioms paid99
def s100_0 := job100.block.steps[0]'(by decide +kernel)
def caps100_0 : List (ℕ×ℕ) := [(288,57),(292,58),(293,58),(294,58),(295,58),(296,58),(297,59),(298,59),(299,59),(300,59),(301,60),(302,60),(303,60),(304,60),(305,61)]
theorem s100_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_0 := by
  have sub : caps100_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job100 s100_0 rfl (by decide +kernel) (by decide +kernel)
def s100_1 := job100.block.steps[1]'(by decide +kernel)
def caps100_1 : List (ℕ×ℕ) := [(272,55),(278,56),(283,57),(284,57),(285,57),(286,57),(287,57),(288,57),(289,58),(290,58),(291,58),(292,58),(293,58),(294,58),(295,58)]
theorem s100_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_1 := by
  have sub : caps100_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job100 s100_1 rfl (by decide +kernel) (by decide +kernel)
def s100_2 := job100.block.steps[2]'(by decide +kernel)
theorem s100_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_2 := by
  have src := PackedWheel228All.paid (100,2) (by decide +kernel) PackedActualS8Row228.job100 (PackedActualS8Row228.job100.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s100_3 := job100.block.steps[3]'(by decide +kernel)
def caps100_3 : List (ℕ×ℕ) := [(260,52),(265,53),(266,53),(268,54),(270,54),(271,55),(272,55),(274,56)]
theorem s100_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_3 := by
  have sub : caps100_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job100 s100_3 rfl (by decide +kernel) (by decide +kernel)
def s100_4 := job100.block.steps[4]'(by decide +kernel)
def caps100_4 : List (ℕ×ℕ) := [(252,51),(253,52),(254,52),(255,52),(256,52),(257,52),(258,52),(259,52),(260,52),(261,53),(262,53),(263,53),(264,53)]
theorem s100_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_4 := by
  have sub : caps100_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job100 s100_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid100 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job100.block.steps, PrimeHeightJob r job100 s := by
  intro s hs
  change s∈[s100_0,s100_1,s100_2,s100_3,s100_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s100_0_paid pe
  · exact s100_1_paid pe
  · exact s100_2_paid pe
  · exact s100_3_paid pe
  · exact s100_4_paid pe
#print axioms paid100
def s101_0 := job101.block.steps[0]'(by decide +kernel)
def caps101_0 : List (ℕ×ℕ) := [(246,50),(249,51),(250,51),(251,51),(252,51),(253,52),(254,52),(255,52),(256,52),(257,52),(258,52),(259,52),(260,52)]
theorem s101_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_0 := by
  have sub : caps101_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_0 rfl (by decide +kernel) (by decide +kernel)
def s101_1 := job101.block.steps[1]'(by decide +kernel)
theorem s101_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_1 := by
  have src := PackedWheel228All.paid (101,1) (by decide +kernel) PackedActualS8Row228.job101 (PackedActualS8Row228.job101.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s101_2 := job101.block.steps[2]'(by decide +kernel)
def caps101_2 : List (ℕ×ℕ) := [(230,47),(235,48),(236,48),(237,48),(238,48),(239,48),(240,48),(241,49),(242,49),(243,50),(244,50),(245,50)]
theorem s101_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_2 := by
  have sub : caps101_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_2 rfl (by decide +kernel) (by decide +kernel)
def s101_3 := job101.block.steps[3]'(by decide +kernel)
def caps101_3 : List (ℕ×ℕ) := [(218,46),(226,47),(227,47),(228,47),(229,47),(230,47),(231,48),(232,48),(233,48),(234,48),(235,48),(236,48)]
theorem s101_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_3 := by
  have sub : caps101_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_3 rfl (by decide +kernel) (by decide +kernel)
def s101_4 := job101.block.steps[4]'(by decide +kernel)
def caps101_4 : List (ℕ×ℕ) := [(216,45),(218,46),(219,47),(220,47),(221,47),(222,47),(223,47),(224,47),(225,47),(226,47),(227,47),(228,47)]
theorem s101_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_4 := by
  have sub : caps101_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid101 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job101.block.steps, PrimeHeightJob r job101 s := by
  intro s hs
  change s∈[s101_0,s101_1,s101_2,s101_3,s101_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s101_0_paid pe
  · exact s101_1_paid pe
  · exact s101_2_paid pe
  · exact s101_3_paid pe
  · exact s101_4_paid pe
#print axioms paid101
def s102_0 := job102.block.steps[0]'(by decide +kernel)
theorem s102_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_0 := by
  have src := PackedWheel228All.paid (102,0) (by decide +kernel) PackedActualS8Row228.job102 (PackedActualS8Row228.job102.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s102_1 := job102.block.steps[1]'(by decide +kernel)
theorem s102_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_1 := by
  have src := PackedWheel228All.paid (102,1) (by decide +kernel) PackedActualS8Row228.job102 (PackedActualS8Row228.job102.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s102_2 := job102.block.steps[2]'(by decide +kernel)
def caps102_2 : List (ℕ×ℕ) := [(200,42),(203,43),(204,43),(205,43),(206,43),(207,43),(208,43),(209,43),(210,43),(211,44)]
theorem s102_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_2 := by
  have sub : caps102_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_2 rfl (by decide +kernel) (by decide +kernel)
def s102_3 := job102.block.steps[3]'(by decide +kernel)
def caps102_3 : List (ℕ×ℕ) := [(188,40),(195,41),(196,41),(197,42),(198,42),(199,42),(200,42),(201,43),(202,43),(203,43)]
theorem s102_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_3 := by
  have sub : caps102_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_3 rfl (by decide +kernel) (by decide +kernel)
def s102_4 := job102.block.steps[4]'(by decide +kernel)
theorem s102_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_4 := by
  have src := PackedWheel228All.paid (102,4) (by decide +kernel) PackedActualS8Row228.job102 (PackedActualS8Row228.job102.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s102_5 := job102.block.steps[5]'(by decide +kernel)
theorem s102_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_5 := by
  have src := PackedWheel228All.paid (102,5) (by decide +kernel) PackedActualS8Row228.job102 (PackedActualS8Row228.job102.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid102 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job102.block.steps, PrimeHeightJob r job102 s := by
  intro s hs
  change s∈[s102_0,s102_1,s102_2,s102_3,s102_4,s102_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s102_0_paid pe
  · exact s102_1_paid pe
  · exact s102_2_paid pe
  · exact s102_3_paid pe
  · exact s102_4_paid pe
  · exact s102_5_paid pe
#print axioms paid102
def s103_0 := job103.block.steps[0]'(by decide +kernel)
def caps103_0 : List (ℕ×ℕ) := [(176,37),(182,38),(184,39),(186,39),(188,40)]
theorem s103_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_0 := by
  have sub : caps103_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job103 s103_0 rfl (by decide +kernel) (by decide +kernel)
def s103_1 := job103.block.steps[1]'(by decide +kernel)
def caps103_1 : List (ℕ×ℕ) := [(168,36),(175,37),(176,37),(177,38),(178,38),(179,38),(180,38),(181,38),(182,38)]
theorem s103_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_1 := by
  have sub : caps103_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job103 s103_1 rfl (by decide +kernel) (by decide +kernel)
def s103_2 := job103.block.steps[2]'(by decide +kernel)
def caps103_2 : List (ℕ×ℕ) := [(162,35),(168,36),(169,37),(170,37),(171,37),(172,37),(173,37),(174,37),(175,37)]
theorem s103_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_2 := by
  have sub : caps103_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job103 s103_2 rfl (by decide +kernel) (by decide +kernel)
def s103_3 := job103.block.steps[3]'(by decide +kernel)
theorem s103_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_3 := by
  have src := PackedWheel228All.paid (103,3) (by decide +kernel) PackedActualS8Row228.job103 (PackedActualS8Row228.job103.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s103_4 := job103.block.steps[4]'(by decide +kernel)
theorem s103_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_4 := by
  have src := PackedWheel228All.paid (103,4) (by decide +kernel) PackedActualS8Row228.job103 (PackedActualS8Row228.job103.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid103 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job103.block.steps, PrimeHeightJob r job103 s := by
  intro s hs
  change s∈[s103_0,s103_1,s103_2,s103_3,s103_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s103_0_paid pe
  · exact s103_1_paid pe
  · exact s103_2_paid pe
  · exact s103_3_paid pe
  · exact s103_4_paid pe
#print axioms paid103
def s104_0 := job104.block.steps[0]'(by decide +kernel)
def caps104_0 : List (ℕ×ℕ) := [(155,33),(156,33),(157,34),(158,34),(159,35),(160,35)]
theorem s104_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_0 := by
  have sub : caps104_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job104 s104_0 rfl (by decide +kernel) (by decide +kernel)
def s104_1 := job104.block.steps[1]'(by decide +kernel)
def caps104_1 : List (ℕ×ℕ) := [(146,31),(151,32),(152,32),(153,33),(154,33),(155,33),(156,33),(157,34)]
theorem s104_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_1 := by
  have sub : caps104_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_1 rfl (by decide +kernel) (by decide +kernel)
def s104_2 := job104.block.steps[2]'(by decide +kernel)
def caps104_2 : List (ℕ×ℕ) := [(140,30),(145,31),(146,31),(147,32),(148,32),(149,32),(150,32),(151,32)]
theorem s104_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_2 := by
  have sub : caps104_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_2 rfl (by decide +kernel) (by decide +kernel)
def s104_3 := job104.block.steps[3]'(by decide +kernel)
def caps104_3 : List (ℕ×ℕ) := [(136,29),(140,30),(141,31),(143,31),(144,31),(145,31)]
theorem s104_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_3 := by
  have sub : caps104_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job104 s104_3 rfl (by decide +kernel) (by decide +kernel)
def s104_4 := job104.block.steps[4]'(by decide +kernel)
def caps104_4 : List (ℕ×ℕ) := [(135,29),(136,29),(137,30),(138,30),(139,30),(140,30)]
theorem s104_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_4 := by
  have sub : caps104_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid104 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job104.block.steps, PrimeHeightJob r job104 s := by
  intro s hs
  change s∈[s104_0,s104_1,s104_2,s104_3,s104_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s104_0_paid pe
  · exact s104_1_paid pe
  · exact s104_2_paid pe
  · exact s104_3_paid pe
  · exact s104_4_paid pe
#print axioms paid104
def s105_0 := job105.block.steps[0]'(by decide +kernel)
def caps105_0 : List (ℕ×ℕ) := [(130,28),(131,29),(132,29),(133,29),(134,29),(135,29),(136,29)]
theorem s105_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_0 := by
  have sub : caps105_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_0 rfl (by decide +kernel) (by decide +kernel)
def s105_1 := job105.block.steps[1]'(by decide +kernel)
theorem s105_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_1 := by
  have src := PackedWheel228All.paid (105,1) (by decide +kernel) PackedActualS8Row228.job105 (PackedActualS8Row228.job105.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s105_2 := job105.block.steps[2]'(by decide +kernel)
def caps105_2 : List (ℕ×ℕ) := [(125,27),(126,27),(127,28),(128,28),(129,28),(130,28)]
theorem s105_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_2 := by
  have sub : caps105_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_2 rfl (by decide +kernel) (by decide +kernel)
def s105_3 := job105.block.steps[3]'(by decide +kernel)
theorem s105_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_3 := by
  have src := PackedWheel228All.paid (105,3) (by decide +kernel) PackedActualS8Row228.job105 (PackedActualS8Row228.job105.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s105_4 := job105.block.steps[4]'(by decide +kernel)
def caps105_4 : List (ℕ×ℕ) := [(114,25),(116,26),(117,26),(118,26),(119,26),(120,26),(121,27)]
theorem s105_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_4 := by
  have sub : caps105_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_4 rfl (by decide +kernel) (by decide +kernel)
def s105_5 := job105.block.steps[5]'(by decide +kernel)
def caps105_5 : List (ℕ×ℕ) := [(112,25),(113,25),(114,25),(115,26),(116,26)]
theorem s105_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_5 := by
  have sub : caps105_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid105 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job105.block.steps, PrimeHeightJob r job105 s := by
  intro s hs
  change s∈[s105_0,s105_1,s105_2,s105_3,s105_4,s105_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s105_0_paid pe
  · exact s105_1_paid pe
  · exact s105_2_paid pe
  · exact s105_3_paid pe
  · exact s105_4_paid pe
  · exact s105_5_paid pe
#print axioms paid105
def s106_0 := job106.block.steps[0]'(by decide +kernel)
theorem s106_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_0 := by
  have src := PackedWheel228All.paid (106,0) (by decide +kernel) PackedActualS8Row228.job106 (PackedActualS8Row228.job106.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s106_1 := job106.block.steps[1]'(by decide +kernel)
def caps106_1 : List (ℕ×ℕ) := [(108,24),(109,24),(110,24),(111,25),(112,25)]
theorem s106_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_1 := by
  have sub : caps106_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job106 s106_1 rfl (by decide +kernel) (by decide +kernel)
def s106_2 := job106.block.steps[2]'(by decide +kernel)
def caps106_2 : List (ℕ×ℕ) := [(100,23),(104,24),(105,24),(106,24),(107,24),(108,24)]
theorem s106_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_2 := by
  have sub : caps106_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job106 s106_2 rfl (by decide +kernel) (by decide +kernel)
def s106_3 := job106.block.steps[3]'(by decide +kernel)
theorem s106_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_3 := by
  have src := PackedWheel228All.paid (106,3) (by decide +kernel) PackedActualS8Row228.job106 (PackedActualS8Row228.job106.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s106_4 := job106.block.steps[4]'(by decide +kernel)
def caps106_4 : List (ℕ×ℕ) := [(97,23),(98,23),(99,23),(100,23)]
theorem s106_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_4 := by
  have sub : caps106_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job106 s106_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid106 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job106.block.steps, PrimeHeightJob r job106 s := by
  intro s hs
  change s∈[s106_0,s106_1,s106_2,s106_3,s106_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s106_0_paid pe
  · exact s106_1_paid pe
  · exact s106_2_paid pe
  · exact s106_3_paid pe
  · exact s106_4_paid pe
#print axioms paid106
end
end ClosedCusp.Simplified293Row228.Point72

namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point72Bank : Ledger.Prices r plan := by
  refine ⟨[99, 100, 101, 102, 103, 104, 105, 106],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job99=b := Option.some.inj atJob
    exact e ▸ Point72.paid99 pe
  rcases listed with rfl | listed
  · have e : job100=b := Option.some.inj atJob
    exact e ▸ Point72.paid100 pe
  rcases listed with rfl | listed
  · have e : job101=b := Option.some.inj atJob
    exact e ▸ Point72.paid101 pe
  rcases listed with rfl | listed
  · have e : job102=b := Option.some.inj atJob
    exact e ▸ Point72.paid102 pe
  rcases listed with rfl | listed
  · have e : job103=b := Option.some.inj atJob
    exact e ▸ Point72.paid103 pe
  rcases listed with rfl | listed
  · have e : job104=b := Option.some.inj atJob
    exact e ▸ Point72.paid104 pe
  rcases listed with rfl | listed
  · have e : job105=b := Option.some.inj atJob
    exact e ▸ Point72.paid105 pe
  subst j
  have e : job106=b := Option.some.inj atJob
  exact e ▸ Point72.paid106 pe
end
end ClosedCusp.Simplified293Row228

namespace ClosedCusp.Simplified293Row228.Point80
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s107_0 := job107.block.steps[0]'(by decide +kernel)
def caps107_0 : List (ℕ×ℕ) := [(94,22),(95,23),(96,23),(97,23),(98,23),(99,23)]
theorem s107_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_0 := by
  have sub : caps107_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job107 s107_0 rfl (by decide +kernel) (by decide +kernel)
def s107_1 := job107.block.steps[1]'(by decide +kernel)
theorem s107_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_1 := by
  have src := PackedWheel228All.paid (107,1) (by decide +kernel) PackedActualS8Row228.job107 (PackedActualS8Row228.job107.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s107_2 := job107.block.steps[2]'(by decide +kernel)
theorem s107_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_2 := by
  have src := PackedWheel228All.paid (107,2) (by decide +kernel) PackedActualS8Row228.job107 (PackedActualS8Row228.job107.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s107_3 := job107.block.steps[3]'(by decide +kernel)
def caps107_3 : List (ℕ×ℕ) := [(84,20),(87,21),(88,21),(89,21),(90,21)]
theorem s107_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_3 := by
  have sub : caps107_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job107 s107_3 rfl (by decide +kernel) (by decide +kernel)
def s107_4 := job107.block.steps[4]'(by decide +kernel)
def caps107_4 : List (ℕ×ℕ) := [(84,20),(85,21),(86,21)]
theorem s107_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_4 := by
  have sub : caps107_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job107 s107_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid107 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job107.block.steps, PrimeHeightJob r job107 s := by
  intro s hs
  change s∈[s107_0,s107_1,s107_2,s107_3,s107_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s107_0_paid pe
  · exact s107_1_paid pe
  · exact s107_2_paid pe
  · exact s107_3_paid pe
  · exact s107_4_paid pe
#print axioms paid107
def s108_0 := job108.block.steps[0]'(by decide +kernel)
def caps108_0 : List (ℕ×ℕ) := [(80,19),(81,20),(82,20),(83,20),(84,20)]
theorem s108_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_0 := by
  have sub : caps108_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps108_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job108 s108_0 rfl (by decide +kernel) (by decide +kernel)
def s108_1 := job108.block.steps[1]'(by decide +kernel)
def caps108_1 : List (ℕ×ℕ) := [(80,19),(81,20),(82,20),(83,20)]
theorem s108_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_1 := by
  have sub : caps108_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps108_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job108 s108_1 rfl (by decide +kernel) (by decide +kernel)
def s108_2 := job108.block.steps[2]'(by decide +kernel)
def caps108_2 : List (ℕ×ℕ) := [(76,18),(78,19),(79,19),(80,19)]
theorem s108_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_2 := by
  have sub : caps108_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps108_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job108 s108_2 rfl (by decide +kernel) (by decide +kernel)
def s108_3 := job108.block.steps[3]'(by decide +kernel)
def caps108_3 : List (ℕ×ℕ) := [(75,18),(76,18),(77,19)]
theorem s108_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_3 := by
  have sub : caps108_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps108_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job108 s108_3 rfl (by decide +kernel) (by decide +kernel)
def s108_4 := job108.block.steps[4]'(by decide +kernel)
def caps108_4 : List (ℕ×ℕ) := [(70,17),(72,18),(73,18),(74,18)]
theorem s108_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_4 := by
  have sub : caps108_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps108_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job108 s108_4 rfl (by decide +kernel) (by decide +kernel)
def s108_5 := job108.block.steps[5]'(by decide +kernel)
def caps108_5 : List (ℕ×ℕ) := [(69,17),(70,17),(71,18),(72,18)]
theorem s108_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_5 := by
  have sub : caps108_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps108_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job108 s108_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid108 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job108.block.steps, PrimeHeightJob r job108 s := by
  intro s hs
  change s∈[s108_0,s108_1,s108_2,s108_3,s108_4,s108_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s108_0_paid pe
  · exact s108_1_paid pe
  · exact s108_2_paid pe
  · exact s108_3_paid pe
  · exact s108_4_paid pe
  · exact s108_5_paid pe
#print axioms paid108
def s109_0 := job109.block.steps[0]'(by decide +kernel)
def caps109_0 : List (ℕ×ℕ) := [(70,17),(71,18),(72,18)]
theorem s109_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_0 := by
  have sub : caps109_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps109_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job109 s109_0 rfl (by decide +kernel) (by decide +kernel)
def s109_1 := job109.block.steps[1]'(by decide +kernel)
def caps109_1 : List (ℕ×ℕ) := [(66,16),(67,17),(68,17),(69,17)]
theorem s109_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_1 := by
  have sub : caps109_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps109_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job109 s109_1 rfl (by decide +kernel) (by decide +kernel)
def s109_2 := job109.block.steps[2]'(by decide +kernel)
def caps109_2 : List (ℕ×ℕ) := [(65,16),(66,16),(67,17)]
theorem s109_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_2 := by
  have sub : caps109_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps109_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job109 s109_2 rfl (by decide +kernel) (by decide +kernel)
def s109_3 := job109.block.steps[3]'(by decide +kernel)
def caps109_3 : List (ℕ×ℕ) := [(60,15),(62,16),(63,16),(64,16)]
theorem s109_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_3 := by
  have sub : caps109_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps109_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job109 s109_3 rfl (by decide +kernel) (by decide +kernel)
def s109_4 := job109.block.steps[4]'(by decide +kernel)
def caps109_4 : List (ℕ×ℕ) := [(60,15),(61,16),(62,16)]
theorem s109_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_4 := by
  have sub : caps109_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps109_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job109 s109_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid109 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job109.block.steps, PrimeHeightJob r job109 s := by
  intro s hs
  change s∈[s109_0,s109_1,s109_2,s109_3,s109_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s109_0_paid pe
  · exact s109_1_paid pe
  · exact s109_2_paid pe
  · exact s109_3_paid pe
  · exact s109_4_paid pe
#print axioms paid109
def s110_0 := job110.block.steps[0]'(by decide +kernel)
def caps110_0 : List (ℕ×ℕ) := [(60,15),(61,16)]
theorem s110_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_0 := by
  have sub : caps110_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps110_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job110 s110_0 rfl (by decide +kernel) (by decide +kernel)
def s110_1 := job110.block.steps[1]'(by decide +kernel)
def caps110_1 : List (ℕ×ℕ) := [(56,14),(58,15),(59,15),(60,15)]
theorem s110_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_1 := by
  have sub : caps110_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps110_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job110 s110_1 rfl (by decide +kernel) (by decide +kernel)
def s110_2 := job110.block.steps[2]'(by decide +kernel)
def caps110_2 : List (ℕ×ℕ) := [(56,14),(57,15)]
theorem s110_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_2 := by
  have sub : caps110_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps110_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job110 s110_2 rfl (by decide +kernel) (by decide +kernel)
def s110_3 := job110.block.steps[3]'(by decide +kernel)
def caps110_3 : List (ℕ×ℕ) := [(54,14),(55,14)]
theorem s110_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_3 := by
  have sub : caps110_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps110_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job110 s110_3 rfl (by decide +kernel) (by decide +kernel)
def s110_4 := job110.block.steps[4]'(by decide +kernel)
def caps110_4 : List (ℕ×ℕ) := [(50,13),(52,14),(53,14)]
theorem s110_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_4 := by
  have sub : caps110_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps110_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job110 s110_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid110 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job110.block.steps, PrimeHeightJob r job110 s := by
  intro s hs
  change s∈[s110_0,s110_1,s110_2,s110_3,s110_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s110_0_paid pe
  · exact s110_1_paid pe
  · exact s110_2_paid pe
  · exact s110_3_paid pe
  · exact s110_4_paid pe
#print axioms paid110
def s111_0 := job111.block.steps[0]'(by decide +kernel)
def caps111_0 : List (ℕ×ℕ) := [(50,13),(51,14),(52,14)]
theorem s111_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_0 := by
  have sub : caps111_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps111_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job111 s111_0 rfl (by decide +kernel) (by decide +kernel)
def s111_1 := job111.block.steps[1]'(by decide +kernel)
def caps111_1 : List (ℕ×ℕ) := [(50,13),(51,14)]
theorem s111_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_1 := by
  have sub : caps111_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps111_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job111 s111_1 rfl (by decide +kernel) (by decide +kernel)
def s111_2 := job111.block.steps[2]'(by decide +kernel)
def caps111_2 : List (ℕ×ℕ) := [(48,12),(49,13),(50,13)]
theorem s111_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_2 := by
  have sub : caps111_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps111_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job111 s111_2 rfl (by decide +kernel) (by decide +kernel)
def s111_3 := job111.block.steps[3]'(by decide +kernel)
def caps111_3 : List (ℕ×ℕ) := [(46,12),(47,12),(48,12)]
theorem s111_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_3 := by
  have sub : caps111_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps111_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job111 s111_3 rfl (by decide +kernel) (by decide +kernel)
def s111_4 := job111.block.steps[4]'(by decide +kernel)
def caps111_4 : List (ℕ×ℕ) := [(45,12),(46,12)]
theorem s111_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_4 := by
  have sub : caps111_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps111_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job111 s111_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid111 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job111.block.steps, PrimeHeightJob r job111 s := by
  intro s hs
  change s∈[s111_0,s111_1,s111_2,s111_3,s111_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s111_0_paid pe
  · exact s111_1_paid pe
  · exact s111_2_paid pe
  · exact s111_3_paid pe
  · exact s111_4_paid pe
#print axioms paid111
def s112_0 := job112.block.steps[0]'(by decide +kernel)
def caps112_0 : List (ℕ×ℕ) := [(43,12),(44,12)]
theorem s112_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_0 := by
  have sub : caps112_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps112_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job112 s112_0 rfl (by decide +kernel) (by decide +kernel)
def s112_1 := job112.block.steps[1]'(by decide +kernel)
def caps112_1 : List (ℕ×ℕ) := [(42,11),(43,12),(44,12)]
theorem s112_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_1 := by
  have sub : caps112_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps112_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job112 s112_1 rfl (by decide +kernel) (by decide +kernel)
def s112_2 := job112.block.steps[2]'(by decide +kernel)
def caps112_2 : List (ℕ×ℕ) := [(42,11),(43,12)]
theorem s112_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_2 := by
  have sub : caps112_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps112_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job112 s112_2 rfl (by decide +kernel) (by decide +kernel)
def s112_3 := job112.block.steps[3]'(by decide +kernel)
def caps112_3 : List (ℕ×ℕ) := [(40,11),(41,11)]
theorem s112_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_3 := by
  have sub : caps112_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps112_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job112 s112_3 rfl (by decide +kernel) (by decide +kernel)
def s112_4 := job112.block.steps[4]'(by decide +kernel)
def caps112_4 : List (ℕ×ℕ) := [(39,11),(40,11)]
theorem s112_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_4 := by
  have sub : caps112_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps112_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job112 s112_4 rfl (by decide +kernel) (by decide +kernel)
def s112_5 := job112.block.steps[5]'(by decide +kernel)
def caps112_5 : List (ℕ×ℕ) := [(37,11),(38,11)]
theorem s112_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_5 := by
  have sub : caps112_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps112_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job112 s112_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job112.block.steps, PrimeHeightJob r job112 s := by
  intro s hs
  change s∈[s112_0,s112_1,s112_2,s112_3,s112_4,s112_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s112_0_paid pe
  · exact s112_1_paid pe
  · exact s112_2_paid pe
  · exact s112_3_paid pe
  · exact s112_4_paid pe
  · exact s112_5_paid pe
#print axioms paid112
def s113_0 := job113.block.steps[0]'(by decide +kernel)
def caps113_0 : List (ℕ×ℕ) := [(36,10),(37,11),(38,11)]
theorem s113_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_0 := by
  have sub : caps113_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps113_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job113 s113_0 rfl (by decide +kernel) (by decide +kernel)
def s113_1 := job113.block.steps[1]'(by decide +kernel)
def caps113_1 : List (ℕ×ℕ) := [(36,10),(37,11)]
theorem s113_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_1 := by
  have sub : caps113_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps113_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job113 s113_1 rfl (by decide +kernel) (by decide +kernel)
def s113_2 := job113.block.steps[2]'(by decide +kernel)
def caps113_2 : List (ℕ×ℕ) := [(35,10),(36,10)]
theorem s113_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_2 := by
  have sub : caps113_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps113_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job113 s113_2 rfl (by decide +kernel) (by decide +kernel)
def s113_3 := job113.block.steps[3]'(by decide +kernel)
def caps113_3 : List (ℕ×ℕ) := [(32,9),(33,10),(34,10)]
theorem s113_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_3 := by
  have sub : caps113_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps113_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job113 s113_3 rfl (by decide +kernel) (by decide +kernel)
def s113_4 := job113.block.steps[4]'(by decide +kernel)
def caps113_4 : List (ℕ×ℕ) := [(32,9),(33,10)]
theorem s113_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_4 := by
  have sub : caps113_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps113_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job113 s113_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid113 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job113.block.steps, PrimeHeightJob r job113 s := by
  intro s hs
  change s∈[s113_0,s113_1,s113_2,s113_3,s113_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s113_0_paid pe
  · exact s113_1_paid pe
  · exact s113_2_paid pe
  · exact s113_3_paid pe
  · exact s113_4_paid pe
#print axioms paid113
def s114_0 := job114.block.steps[0]'(by decide +kernel)
def caps114_0 : List (ℕ×ℕ) := [(31,9),(32,9)]
theorem s114_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_0 := by
  have sub : caps114_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps114_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job114 s114_0 rfl (by decide +kernel) (by decide +kernel)
def s114_1 := job114.block.steps[1]'(by decide +kernel)
def caps114_1 : List (ℕ×ℕ) := [(30,8),(31,9),(32,9)]
theorem s114_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_1 := by
  have sub : caps114_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps114_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job114 s114_1 rfl (by decide +kernel) (by decide +kernel)
def s114_2 := job114.block.steps[2]'(by decide +kernel)
def caps114_2 : List (ℕ×ℕ) := [(30,8),(31,9)]
theorem s114_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_2 := by
  have sub : caps114_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps114_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job114 s114_2 rfl (by decide +kernel) (by decide +kernel)
def s114_3 := job114.block.steps[3]'(by decide +kernel)
def caps114_3 : List (ℕ×ℕ) := [(29,8),(30,8)]
theorem s114_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_3 := by
  have sub : caps114_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps114_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job114 s114_3 rfl (by decide +kernel) (by decide +kernel)
def s114_4 := job114.block.steps[4]'(by decide +kernel)
def caps114_4 : List (ℕ×ℕ) := [(28,8)]
theorem s114_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_4 := by
  have sub : caps114_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps114_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job114 s114_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid114 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job114.block.steps, PrimeHeightJob r job114 s := by
  intro s hs
  change s∈[s114_0,s114_1,s114_2,s114_3,s114_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s114_0_paid pe
  · exact s114_1_paid pe
  · exact s114_2_paid pe
  · exact s114_3_paid pe
  · exact s114_4_paid pe
#print axioms paid114
end
end ClosedCusp.Simplified293Row228.Point80

namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point80Bank : Ledger.Prices r plan := by
  refine ⟨[107, 108, 109, 110, 111, 112, 113, 114],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ Point80.paid107 pe
  rcases listed with rfl | listed
  · have e : job108=b := Option.some.inj atJob
    exact e ▸ Point80.paid108 pe
  rcases listed with rfl | listed
  · have e : job109=b := Option.some.inj atJob
    exact e ▸ Point80.paid109 pe
  rcases listed with rfl | listed
  · have e : job110=b := Option.some.inj atJob
    exact e ▸ Point80.paid110 pe
  rcases listed with rfl | listed
  · have e : job111=b := Option.some.inj atJob
    exact e ▸ Point80.paid111 pe
  rcases listed with rfl | listed
  · have e : job112=b := Option.some.inj atJob
    exact e ▸ Point80.paid112 pe
  rcases listed with rfl | listed
  · have e : job113=b := Option.some.inj atJob
    exact e ▸ Point80.paid113 pe
  subst j
  have e : job114=b := Option.some.inj atJob
  exact e ▸ Point80.paid114 pe
end
end ClosedCusp.Simplified293Row228

namespace ClosedCusp.Simplified293Row228.Point88
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s115_0 := job115.block.steps[0]'(by decide +kernel)
def caps115_0 : List (ℕ×ℕ) := [(27,8),(28,8)]
theorem s115_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_0 := by
  have sub : caps115_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps115_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job115 s115_0 rfl (by decide +kernel) (by decide +kernel)
def s115_1 := job115.block.steps[1]'(by decide +kernel)
def caps115_1 : List (ℕ×ℕ) := [(26,7),(27,8)]
theorem s115_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_1 := by
  have sub : caps115_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps115_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job115 s115_1 rfl (by decide +kernel) (by decide +kernel)
def s115_2 := job115.block.steps[2]'(by decide +kernel)
def caps115_2 : List (ℕ×ℕ) := [(26,7)]
theorem s115_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_2 := by
  have sub : caps115_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps115_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job115 s115_2 rfl (by decide +kernel) (by decide +kernel)
def s115_3 := job115.block.steps[3]'(by decide +kernel)
def caps115_3 : List (ℕ×ℕ) := [(25,7),(26,7)]
theorem s115_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_3 := by
  have sub : caps115_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps115_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job115 s115_3 rfl (by decide +kernel) (by decide +kernel)
def s115_4 := job115.block.steps[4]'(by decide +kernel)
def caps115_4 : List (ℕ×ℕ) := [(24,7),(25,7)]
theorem s115_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_4 := by
  have sub : caps115_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps115_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job115 s115_4 rfl (by decide +kernel) (by decide +kernel)
def s115_5 := job115.block.steps[5]'(by decide +kernel)
def caps115_5 : List (ℕ×ℕ) := [(23,7),(24,7)]
theorem s115_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_5 := by
  have sub : caps115_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps115_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job115 s115_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job115.block.steps, PrimeHeightJob r job115 s := by
  intro s hs
  change s∈[s115_0,s115_1,s115_2,s115_3,s115_4,s115_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
  · exact s115_3_paid pe
  · exact s115_4_paid pe
  · exact s115_5_paid pe
#print axioms paid115
def s116_0 := job116.block.steps[0]'(by decide +kernel)
def caps116_0 : List (ℕ×ℕ) := [(23,7)]
theorem s116_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_0 := by
  have sub : caps116_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps116_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job116 s116_0 rfl (by decide +kernel) (by decide +kernel)
def s116_1 := job116.block.steps[1]'(by decide +kernel)
def caps116_1 : List (ℕ×ℕ) := [(22,7),(23,7)]
theorem s116_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_1 := by
  have sub : caps116_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps116_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job116 s116_1 rfl (by decide +kernel) (by decide +kernel)
def s116_2 := job116.block.steps[2]'(by decide +kernel)
def caps116_2 : List (ℕ×ℕ) := [(22,7)]
theorem s116_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_2 := by
  have sub : caps116_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps116_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job116 s116_2 rfl (by decide +kernel) (by decide +kernel)
def s116_3 := job116.block.steps[3]'(by decide +kernel)
def caps116_3 : List (ℕ×ℕ) := [(20,6),(21,7)]
theorem s116_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_3 := by
  have sub : caps116_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps116_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job116 s116_3 rfl (by decide +kernel) (by decide +kernel)
def s116_4 := job116.block.steps[4]'(by decide +kernel)
def caps116_4 : List (ℕ×ℕ) := [(20,6)]
theorem s116_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_4 := by
  have sub : caps116_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps116_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job116 s116_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job116.block.steps, PrimeHeightJob r job116 s := by
  intro s hs
  change s∈[s116_0,s116_1,s116_2,s116_3,s116_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
  · exact s116_3_paid pe
  · exact s116_4_paid pe
#print axioms paid116
def s117_0 := job117.block.steps[0]'(by decide +kernel)
def caps117_0 : List (ℕ×ℕ) := [(20,6)]
theorem s117_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 := by
  have sub : caps117_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps117_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job117 s117_0 rfl (by decide +kernel) (by decide +kernel)
def s117_1 := job117.block.steps[1]'(by decide +kernel)
def caps117_1 : List (ℕ×ℕ) := [(19,6),(20,6)]
theorem s117_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 := by
  have sub : caps117_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps117_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job117 s117_1 rfl (by decide +kernel) (by decide +kernel)
def s117_2 := job117.block.steps[2]'(by decide +kernel)
def caps117_2 : List (ℕ×ℕ) := [(19,6)]
theorem s117_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 := by
  have sub : caps117_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps117_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job117 s117_2 rfl (by decide +kernel) (by decide +kernel)
def s117_3 := job117.block.steps[3]'(by decide +kernel)
def caps117_3 : List (ℕ×ℕ) := [(18,6)]
theorem s117_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_3 := by
  have sub : caps117_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps117_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job117 s117_3 rfl (by decide +kernel) (by decide +kernel)
def s117_4 := job117.block.steps[4]'(by decide +kernel)
def caps117_4 : List (ℕ×ℕ) := [(17,6),(18,6)]
theorem s117_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_4 := by
  have sub : caps117_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps117_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job117 s117_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job117.block.steps, PrimeHeightJob r job117 s := by
  intro s hs
  change s∈[s117_0,s117_1,s117_2,s117_3,s117_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
  · exact s117_3_paid pe
  · exact s117_4_paid pe
#print axioms paid117
def s118_0 := job118.block.steps[0]'(by decide +kernel)
def caps118_0 : List (ℕ×ℕ) := [(17,6)]
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 := by
  have sub : caps118_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps118_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job118 s118_0 rfl (by decide +kernel) (by decide +kernel)
def s118_1 := job118.block.steps[1]'(by decide +kernel)
def caps118_1 : List (ℕ×ℕ) := [(16,5),(17,6)]
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := by
  have sub : caps118_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps118_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job118 s118_1 rfl (by decide +kernel) (by decide +kernel)
def s118_2 := job118.block.steps[2]'(by decide +kernel)
def caps118_2 : List (ℕ×ℕ) := [(16,5)]
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := by
  have sub : caps118_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps118_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job118 s118_2 rfl (by decide +kernel) (by decide +kernel)
def s118_3 := job118.block.steps[3]'(by decide +kernel)
def caps118_3 : List (ℕ×ℕ) := [(16,5)]
theorem s118_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_3 := by
  have sub : caps118_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps118_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job118 s118_3 rfl (by decide +kernel) (by decide +kernel)
def s118_4 := job118.block.steps[4]'(by decide +kernel)
def caps118_4 : List (ℕ×ℕ) := [(15,5)]
theorem s118_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_4 := by
  have sub : caps118_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps118_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job118 s118_4 rfl (by decide +kernel) (by decide +kernel)
def s118_5 := job118.block.steps[5]'(by decide +kernel)
def caps118_5 : List (ℕ×ℕ) := [(15,5)]
theorem s118_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_5 := by
  have sub : caps118_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps118_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job118 s118_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job118.block.steps, PrimeHeightJob r job118 s := by
  intro s hs
  change s∈[s118_0,s118_1,s118_2,s118_3,s118_4,s118_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
  · exact s118_3_paid pe
  · exact s118_4_paid pe
  · exact s118_5_paid pe
#print axioms paid118
def s119_0 := job119.block.steps[0]'(by decide +kernel)
def caps119_0 : List (ℕ×ℕ) := [(14,5),(15,5)]
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := by
  have sub : caps119_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps119_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job119 s119_0 rfl (by decide +kernel) (by decide +kernel)
def s119_1 := job119.block.steps[1]'(by decide +kernel)
def caps119_1 : List (ℕ×ℕ) := [(14,5)]
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := by
  have sub : caps119_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps119_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job119 s119_1 rfl (by decide +kernel) (by decide +kernel)
def s119_2 := job119.block.steps[2]'(by decide +kernel)
def caps119_2 : List (ℕ×ℕ) := [(14,5)]
theorem s119_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 := by
  have sub : caps119_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps119_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job119 s119_2 rfl (by decide +kernel) (by decide +kernel)
def s119_3 := job119.block.steps[3]'(by decide +kernel)
def caps119_3 : List (ℕ×ℕ) := [(13,5)]
theorem s119_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_3 := by
  have sub : caps119_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps119_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job119 s119_3 rfl (by decide +kernel) (by decide +kernel)
def s119_4 := job119.block.steps[4]'(by decide +kernel)
def caps119_4 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s119_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_4 := by
  have sub : caps119_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps119_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job119 s119_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job119.block.steps, PrimeHeightJob r job119 s := by
  intro s hs
  change s∈[s119_0,s119_1,s119_2,s119_3,s119_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
  · exact s119_3_paid pe
  · exact s119_4_paid pe
#print axioms paid119
def s120_0 := job120.block.steps[0]'(by decide +kernel)
def caps120_0 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := by
  have sub : caps120_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps120_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job120 s120_0 rfl (by decide +kernel) (by decide +kernel)
def s120_1 := job120.block.steps[1]'(by decide +kernel)
def caps120_1 : List (ℕ×ℕ) := [(12,4)]
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 := by
  have sub : caps120_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps120_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job120 s120_1 rfl (by decide +kernel) (by decide +kernel)
def s120_2 := job120.block.steps[2]'(by decide +kernel)
def caps120_2 : List (ℕ×ℕ) := [(12,4)]
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 := by
  have sub : caps120_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps120_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job120 s120_2 rfl (by decide +kernel) (by decide +kernel)
def s120_3 := job120.block.steps[3]'(by decide +kernel)
def caps120_3 : List (ℕ×ℕ) := [(11,4)]
theorem s120_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_3 := by
  have sub : caps120_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps120_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job120 s120_3 rfl (by decide +kernel) (by decide +kernel)
def s120_4 := job120.block.steps[4]'(by decide +kernel)
def caps120_4 : List (ℕ×ℕ) := [(11,4)]
theorem s120_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_4 := by
  have sub : caps120_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps120_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job120 s120_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job120.block.steps, PrimeHeightJob r job120 s := by
  intro s hs
  change s∈[s120_0,s120_1,s120_2,s120_3,s120_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
  · exact s120_3_paid pe
  · exact s120_4_paid pe
#print axioms paid120
def s121_0 := job121.block.steps[0]'(by decide +kernel)
def caps121_0 : List (ℕ×ℕ) := [(11,4)]
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 := by
  have sub : caps121_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps121_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job121 s121_0 rfl (by decide +kernel) (by decide +kernel)
def s121_1 := job121.block.steps[1]'(by decide +kernel)
def caps121_1 : List (ℕ×ℕ) := [(11,4)]
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := by
  have sub : caps121_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps121_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job121 s121_1 rfl (by decide +kernel) (by decide +kernel)
def s121_2 := job121.block.steps[2]'(by decide +kernel)
def caps121_2 : List (ℕ×ℕ) := [(10,4)]
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 := by
  have sub : caps121_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps121_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job121 s121_2 rfl (by decide +kernel) (by decide +kernel)
def s121_3 := job121.block.steps[3]'(by decide +kernel)
def caps121_3 : List (ℕ×ℕ) := [(10,4)]
theorem s121_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_3 := by
  have sub : caps121_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps121_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job121 s121_3 rfl (by decide +kernel) (by decide +kernel)
def s121_4 := job121.block.steps[4]'(by decide +kernel)
def caps121_4 : List (ℕ×ℕ) := [(9,4),(10,4)]
theorem s121_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_4 := by
  have sub : caps121_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps121_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job121 s121_4 rfl (by decide +kernel) (by decide +kernel)
def s121_5 := job121.block.steps[5]'(by decide +kernel)
def caps121_5 : List (ℕ×ℕ) := [(9,4)]
theorem s121_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_5 := by
  have sub : caps121_5 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps121_5.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job121 s121_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job121.block.steps, PrimeHeightJob r job121 s := by
  intro s hs
  change s∈[s121_0,s121_1,s121_2,s121_3,s121_4,s121_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
  · exact s121_3_paid pe
  · exact s121_4_paid pe
  · exact s121_5_paid pe
#print axioms paid121
def s122_0 := job122.block.steps[0]'(by decide +kernel)
def caps122_0 : List (ℕ×ℕ) := [(9,4)]
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 := by
  have sub : caps122_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps122_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job122 s122_0 rfl (by decide +kernel) (by decide +kernel)
def s122_1 := job122.block.steps[1]'(by decide +kernel)
def caps122_1 : List (ℕ×ℕ) := [(9,4)]
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 := by
  have sub : caps122_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps122_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job122 s122_1 rfl (by decide +kernel) (by decide +kernel)
def s122_2 := job122.block.steps[2]'(by decide +kernel)
def caps122_2 : List (ℕ×ℕ) := [(8,3),(9,4)]
theorem s122_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_2 := by
  have sub : caps122_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps122_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job122 s122_2 rfl (by decide +kernel) (by decide +kernel)
def s122_3 := job122.block.steps[3]'(by decide +kernel)
def caps122_3 : List (ℕ×ℕ) := [(8,3)]
theorem s122_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_3 := by
  have sub : caps122_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps122_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job122 s122_3 rfl (by decide +kernel) (by decide +kernel)
def s122_4 := job122.block.steps[4]'(by decide +kernel)
def caps122_4 : List (ℕ×ℕ) := [(8,3)]
theorem s122_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_4 := by
  have sub : caps122_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps122_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job122 s122_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job122.block.steps, PrimeHeightJob r job122 s := by
  intro s hs
  change s∈[s122_0,s122_1,s122_2,s122_3,s122_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
  · exact s122_2_paid pe
  · exact s122_3_paid pe
  · exact s122_4_paid pe
#print axioms paid122
end
end ClosedCusp.Simplified293Row228.Point88

namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point88Bank : Ledger.Prices r plan := by
  refine ⟨[115, 116, 117, 118, 119, 120, 121, 122],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job115=b := Option.some.inj atJob
    exact e ▸ Point88.paid115 pe
  rcases listed with rfl | listed
  · have e : job116=b := Option.some.inj atJob
    exact e ▸ Point88.paid116 pe
  rcases listed with rfl | listed
  · have e : job117=b := Option.some.inj atJob
    exact e ▸ Point88.paid117 pe
  rcases listed with rfl | listed
  · have e : job118=b := Option.some.inj atJob
    exact e ▸ Point88.paid118 pe
  rcases listed with rfl | listed
  · have e : job119=b := Option.some.inj atJob
    exact e ▸ Point88.paid119 pe
  rcases listed with rfl | listed
  · have e : job120=b := Option.some.inj atJob
    exact e ▸ Point88.paid120 pe
  rcases listed with rfl | listed
  · have e : job121=b := Option.some.inj atJob
    exact e ▸ Point88.paid121 pe
  subst j
  have e : job122=b := Option.some.inj atJob
  exact e ▸ Point88.paid122 pe
end
end ClosedCusp.Simplified293Row228

namespace ClosedCusp.Simplified293Row228.Point96
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s123_0 := job123.block.steps[0]'(by decide +kernel)
def caps123_0 : List (ℕ×ℕ) := [(8,3)]
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := by
  have sub : caps123_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps123_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job123 s123_0 rfl (by decide +kernel) (by decide +kernel)
def s123_1 := job123.block.steps[1]'(by decide +kernel)
def caps123_1 : List (ℕ×ℕ) := [(8,3)]
theorem s123_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_1 := by
  have sub : caps123_1 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps123_1.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job123 s123_1 rfl (by decide +kernel) (by decide +kernel)
def s123_2 := job123.block.steps[2]'(by decide +kernel)
def caps123_2 : List (ℕ×ℕ) := [(7,3),(8,3)]
theorem s123_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_2 := by
  have sub : caps123_2 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps123_2.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job123 s123_2 rfl (by decide +kernel) (by decide +kernel)
def s123_3 := job123.block.steps[3]'(by decide +kernel)
def caps123_3 : List (ℕ×ℕ) := [(7,3)]
theorem s123_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_3 := by
  have sub : caps123_3 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps123_3.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job123 s123_3 rfl (by decide +kernel) (by decide +kernel)
def s123_4 := job123.block.steps[4]'(by decide +kernel)
def caps123_4 : List (ℕ×ℕ) := [(7,3)]
theorem s123_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_4 := by
  have sub : caps123_4 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps123_4.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job123 s123_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job123.block.steps, PrimeHeightJob r job123 s := by
  intro s hs
  change s∈[s123_0,s123_1,s123_2,s123_3,s123_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s123_0_paid pe
  · exact s123_1_paid pe
  · exact s123_2_paid pe
  · exact s123_3_paid pe
  · exact s123_4_paid pe
#print axioms paid123
def s124_0 := job124.block.steps[0]'(by decide +kernel)
def caps124_0 : List (ℕ×ℕ) := [(7,3)]
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_0 := by
  have sub : caps124_0 ⊆ Medium293Row228Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps124_0.Sublist Medium293Row228Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row228Grid113U1.sound c (sub hc))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job124 s124_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s124_0_paid pe
#print axioms paid124
end
end ClosedCusp.Simplified293Row228.Point96

namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point96Bank : Ledger.Prices r plan := by
  refine ⟨[123, 124],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job123=b := Option.some.inj atJob
    exact e ▸ Point96.paid123 pe
  subst j
  have e : job124=b := Option.some.inj atJob
  exact e ▸ Point96.paid124 pe
end
end ClosedCusp.Simplified293Row228


namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def squares : List ℕ := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
def odds : List ℕ := [0, 64, 65, 66, 67, 68]
def Squares : Prop := ∀ j∈squares, ∀ b : BlockJob, plan.jobs[j]?=some b → OscillationJob r b
private theorem oddPaid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (listed : j∈odds)
    (b : BlockJob) (atJob : plan.jobs[j]?=some b) : OscillationJob r b := by
  unfold odds at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job0=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd228.paid pe 0 (by decide +kernel) PackedActualS8Row228.job0 rfl)
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd228.paid pe 64 (by decide +kernel) PackedActualS8Row228.job64 rfl)
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd228.paid pe 65 (by decide +kernel) PackedActualS8Row228.job65 rfl)
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd228.paid pe 66 (by decide +kernel) PackedActualS8Row228.job66 rfl)
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ (PackedS8Odd228.paid pe 67 (by decide +kernel) PackedActualS8Row228.job67 rfl)
  subst j
  have e : job68=b := Option.some.inj atJob
  exact e ▸ (PackedS8Odd228.paid pe 68 (by decide +kernel) PackedActualS8Row228.job68 rfl)
private def accounted (j : ℕ) : Bool := match plan.jobs[j]? with
  | none => false
  | some b => squares.contains j || odds.contains j || decide (b.model=.pointwise)
private theorem coverage : (List.range plan.jobs.length).all accounted=true := by decide +kernel
theorem allOsc (pe : LegendreInputs.PrimeEstimates) (square : Squares) (b : BlockJob) (h : b∈plan.jobs)
    (m : b.model ≠ .pointwise) : OscillationJob r b := by
  obtain ⟨j,atJob⟩ := List.mem_iff_getElem?.mp h
  by_cases sq : j∈squares
  · exact square j sq b atJob
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atJob
  have yes := List.all_eq_true.mp coverage j (List.mem_range.mpr bound)
  exact oddPaid pe j (by simpa [accounted,atJob,sq,m] using yes) b atJob
#print axioms allOsc
end
end ClosedCusp.Simplified293Row228

namespace ClosedCusp.Simplified293Row228
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def banks : List (Ledger.Prices r plan) := [Head0Bank,Head8Bank,Head16Bank,Head24Bank,Point0Bank,Point8Bank,Point16Bank,Point24Bank,Point32Bank,Point40Bank,Point48Bank,Point56Bank,Point64Bank,Point72Bank,Point80Bank,Point88Bank,Point96Bank]
theorem heights (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : b∈plan.jobs) :
    ∀s∈b.block.steps,PrimeHeightJob r b s := Ledger.assemble (families:=banks) (by decide +kernel) pe b h
theorem rowGoal (pe : LegendreInputs.PrimeEstimates) (square : Squares) : GrantRows.RowGoal r :=
  ⟨budget, affordable.1, plan, GrantRows.register r budget plan affordable.2 (heights pe) (allOsc pe square)⟩
#print axioms heights
#print axioms rowGoal
end
end ClosedCusp.Simplified293Row228

open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
noncomputable section
namespace ClosedCusp.Simplified293Row228.Closed
theorem paidSquare (pe : LegendreInputs.PrimeEstimates) : Squares := by
  intro j member b h
  unfold squares at member
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : job18=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job18.block.oscillation:ℝ)
    rw [show job18.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J18.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J18.full pe n hn hc
  · have eq : job19=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job19.block.oscillation:ℝ)
    rw [show job19.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J19.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J19.full pe n hn hc
  · have eq : job20=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job20.block.oscillation:ℝ)
    rw [show job20.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J20.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J20.full pe n hn hc
  · have eq : job21=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job21.block.oscillation:ℝ)
    rw [show job21.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J21.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J21.full pe n hn hc
  · have eq : job22=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job22.block.oscillation:ℝ)
    rw [show job22.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J22.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J22.full pe n hn hc
  · have eq : job23=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job23.block.oscillation:ℝ)
    rw [show job23.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J23.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J23.full pe n hn hc
  · have eq : job24=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job24.block.oscillation:ℝ)
    rw [show job24.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J24.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J24.full pe n hn hc
  · have eq : job25=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job25.block.oscillation:ℝ)
    rw [show job25.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J25.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J25.full pe n hn hc
  · have eq : job26=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job26.block.oscillation:ℝ)
    rw [show job26.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J26.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J26.full pe n hn hc
  · have eq : job27=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job27.block.oscillation:ℝ)
    rw [show job27.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J27.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J27.full pe n hn hc
  · have eq : job28=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job28.block.oscillation:ℝ)
    rw [show job28.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J28.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J28.full pe n hn hc
  · have eq : job29=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job29.block.oscillation:ℝ)
    rw [show job29.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J29.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J29.full pe n hn hc
  · have eq : job30=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job30.block.oscillation:ℝ)
    rw [show job30.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J30.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J30.full pe n hn hc
  · have eq : job31=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job31.block.oscillation:ℝ)
    rw [show job31.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J31.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J31.full pe n hn hc
  · have eq : job32=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job32.block.oscillation:ℝ)
    rw [show job32.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J32.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J32.full pe n hn hc
  · have eq : job33=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job33.block.oscillation:ℝ)
    rw [show job33.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J33.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J33.full pe n hn hc
  · have eq : job34=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job34.block.oscillation:ℝ)
    rw [show job34.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J34.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J34.full pe n hn hc
  · have eq : job35=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job35.block.oscillation:ℝ)
    rw [show job35.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J35.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J35.full pe n hn hc
  · have eq : job36=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job36.block.oscillation:ℝ)
    rw [show job36.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J36.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J36.full pe n hn hc
  · have eq : job37=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job37.block.oscillation:ℝ)
    rw [show job37.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J37.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J37.full pe n hn hc
  · have eq : job38=b := Option.some.inj h
    subst b;intro n hn hc
    change _ ≤ r.unitMass n*(job38.block.oscillation:ℝ)
    rw [show job38.block.oscillation=PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J38.fee from by decide +kernel]
    exact PrimeAlternative.SmoothSquares.Sharp32.PackedRow228.J38.full pe n hn hc
theorem filled (pe : LegendreInputs.PrimeEstimates) : GrantRows.RowGoal r := rowGoal pe (paidSquare pe)
theorem interval (pe : LegendreInputs.PrimeEstimates) : ConsecutiveSquares.WindowUnion.Paid 228 230 :=
  ConsecutiveSquares.WindowUnion.ofBand (r:=r) rfl rfl (GrantRows.good pe r (S8RowBasis.mem 35) (filled pe))
#print axioms interval
end ClosedCusp.Simplified293Row228.Closed
end
