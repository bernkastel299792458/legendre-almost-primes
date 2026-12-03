import Caps67u1
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R218Ledger
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R218Point03
import RowWheel
import S8.Medium293.R218Small
import SmoothPrices.Restore

namespace ClosedCusp.Simplified293Row218
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point40Bank : Ledger.Prices r plan := by
  refine ⟨[56, 57, 58, 59, 60, 61, 62, 63],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job56=b := Option.some.inj atJob
    exact e ▸ Point40.paid56 pe
  rcases listed with rfl | listed
  · have e : job57=b := Option.some.inj atJob
    exact e ▸ Point40.paid57 pe
  rcases listed with rfl | listed
  · have e : job58=b := Option.some.inj atJob
    exact e ▸ Point40.paid58 pe
  rcases listed with rfl | listed
  · have e : job59=b := Option.some.inj atJob
    exact e ▸ Point40.paid59 pe
  rcases listed with rfl | listed
  · have e : job60=b := Option.some.inj atJob
    exact e ▸ Point40.paid60 pe
  rcases listed with rfl | listed
  · have e : job61=b := Option.some.inj atJob
    exact e ▸ Point40.paid61 pe
  rcases listed with rfl | listed
  · have e : job62=b := Option.some.inj atJob
    exact e ▸ Point40.paid62 pe
  subst j
  have e : job63=b := Option.some.inj atJob
  exact e ▸ Point40.paid63 pe
end
end ClosedCusp.Simplified293Row218

namespace ClosedCusp.Simplified293Row218.Point48
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s64_0 := job64.block.steps[0]'(by decide +kernel)
def caps64_0 : List (ℕ×ℕ) := [(5646,893),(5678,897),(5690,900),(5696,901),(5720,904),(5730,906),(5732,907),(5738,908),(5754,910),(5756,911),(5762,912),(5766,914),(5782,916),(5784,916),(5790,917),(5796,918),(5800,919),(5806,920),(5810,921),(5830,922),(5836,923),(5838,924),(5856,925),(5866,927),(5868,927),(5876,928),(5886,931),(5894,932),(5900,932),(5910,933),(5912,934),(5922,935),(5940,935),(5948,937),(5950,938),(5952,938),(5958,939),(5970,942),(5972,943),(5976,944),(5978,945),(6006,946),(6008,947),(6010,947),(6018,948),(6024,950),(6036,953),(6046,953),(6050,954),(6062,957),(6066,958),(6082,958),(6090,959),(6094,961),(6102,963),(6114,964),(6124,965),(6140,966),(6144,967),(6152,968),(6182,971)]
theorem s64_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job64 s64_0 := by
  have sub : caps64_0 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps64_0.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job64 s64_0 rfl (by decide +kernel) (by decide +kernel)
def s64_1 := job64.block.steps[1]'(by decide +kernel)
def caps64_1 : List (ℕ×ℕ) := [(5426,865),(5450,868),(5454,869),(5468,872),(5490,873),(5496,875),(5502,876),(5544,879),(5546,880),(5570,883),(5598,886),(5600,887),(5612,888),(5616,889),(5622,890),(5650,894),(5652,894),(5664,895),(5670,896),(5676,897),(5678,897),(5682,898),(5696,901),(5704,902),(5710,902),(5716,903),(5726,905),(5730,906),(5732,907),(5738,908),(5756,911),(5758,912),(5762,912),(5764,913),(5766,914),(5768,915),(5784,916),(5786,917),(5790,917),(5796,918),(5800,919),(5806,920),(5810,921),(5814,922),(5830,922),(5836,923),(5842,924),(5844,924),(5862,926),(5868,927),(5870,928),(5880,929),(5882,930),(5886,931),(5898,932),(5910,933),(5912,934),(5926,935),(5940,935),(5954,939),(5958,939),(5976,944),(5982,945),(6006,946),(6012,948),(6040,953)]
theorem s64_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job64 s64_1 := by
  have sub : caps64_1 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps64_1.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job64 s64_1 rfl (by decide +kernel) (by decide +kernel)
def s64_2 := job64.block.steps[2]'(by decide +kernel)
def caps64_2 : List (ℕ×ℕ) := [(5238,838),(5270,842),(5286,845),(5292,847),(5296,848),(5300,849),(5312,851),(5324,852),(5328,853),(5344,854),(5348,855),(5352,856),(5364,857),(5366,858),(5370,859),(5376,860),(5394,861),(5396,862),(5402,863),(5420,864),(5426,865),(5428,866),(5438,866),(5446,867),(5450,868),(5452,869),(5454,869),(5462,870),(5466,871),(5468,872),(5478,873),(5490,873),(5492,874),(5496,875),(5502,876),(5504,877),(5532,877),(5534,878),(5544,879),(5546,880),(5556,881),(5558,882),(5584,884),(5588,884),(5592,885),(5600,887),(5610,888),(5612,888),(5616,889),(5638,892),(5642,892),(5646,893),(5652,894),(5664,895),(5670,896),(5690,900),(5692,901),(5696,901),(5710,902),(5716,903),(5718,904),(5726,905),(5732,907),(5738,908),(5746,910),(5766,914),(5772,916),(5800,919),(5828,922)]
theorem s64_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job64 s64_2 := by
  have sub : caps64_2 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps64_2.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job64 s64_2 rfl (by decide +kernel) (by decide +kernel)
def s64_3 := job64.block.steps[3]'(by decide +kernel)
def caps64_3 : List (ℕ×ℕ) := [(5066,813),(5096,816),(5108,818),(5112,819),(5130,823),(5138,825),(5156,826),(5176,827),(5178,828),(5180,829),(5184,830),(5190,831),(5196,833),(5222,835),(5228,836),(5234,837),(5238,838),(5258,840),(5262,841),(5270,842),(5280,843),(5286,845),(5288,846),(5292,847),(5296,848),(5300,849),(5310,850),(5312,851),(5324,852),(5328,853),(5338,854),(5344,854),(5348,855),(5352,856),(5364,857),(5366,858),(5370,859),(5376,860),(5388,861),(5394,861),(5396,862),(5402,863),(5414,864),(5420,864),(5426,865),(5438,866),(5440,867),(5446,867),(5450,868),(5454,869),(5462,870),(5466,871),(5468,872),(5490,873),(5492,874),(5502,876),(5518,877),(5532,877),(5544,879),(5546,880),(5558,882),(5570,883),(5596,886),(5612,888),(5624,891)]
theorem s64_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job64 s64_3 := by
  have sub : caps64_3 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps64_3.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job64 s64_3 rfl (by decide +kernel) (by decide +kernel)
def s64_4 := job64.block.steps[4]'(by decide +kernel)
def caps64_4 : List (ℕ×ℕ) := [(4950,795),(4970,798),(4980,801),(4984,802),(5000,804),(5004,805),(5010,806),(5026,808),(5032,809),(5040,810),(5050,811),(5056,812),(5072,814),(5080,815),(5084,815),(5096,816),(5102,817),(5104,818),(5108,818),(5118,820),(5126,822),(5128,823),(5130,823),(5138,825),(5152,826),(5156,826),(5176,827),(5180,829),(5190,831),(5192,832),(5196,833),(5200,834),(5216,834),(5222,835),(5226,836),(5228,836),(5234,837),(5250,839),(5258,840),(5270,842),(5274,843),(5280,843),(5282,844),(5286,845),(5288,846),(5296,848),(5300,849),(5310,850),(5312,851),(5324,852),(5328,853),(5344,854),(5348,855),(5350,856),(5352,856),(5364,857),(5370,859),(5374,860),(5394,861),(5396,862),(5400,863),(5426,865)]
theorem s64_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job64 s64_4 := by
  have sub : caps64_4 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps64_4.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job64 s64_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid64 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job64.block.steps, PrimeHeightJob r job64 s := by
  intro s hs
  change s∈[s64_0,s64_1,s64_2,s64_3,s64_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s64_0_paid pe
  · exact s64_1_paid pe
  · exact s64_2_paid pe
  · exact s64_3_paid pe
  · exact s64_4_paid pe
def s65_0 := job65.block.steps[0]'(by decide +kernel)
def caps65_0 : List (ℕ×ℕ) := [(4892,786),(4904,790),(4924,792),(4932,793),(4938,794),(4946,794),(4956,796),(4960,797),(4970,798),(4974,799),(4980,801),(4984,802),(4990,803),(5000,804),(5004,805),(5008,806),(5010,806),(5026,808),(5030,809),(5032,809),(5050,811),(5054,812),(5056,812),(5066,813),(5078,815),(5084,815),(5096,816),(5102,817),(5112,819),(5124,821),(5126,822),(5130,823),(5138,825),(5150,826),(5156,826),(5174,827),(5180,829),(5184,830),(5196,833),(5198,834),(5222,835),(5224,836),(5228,836),(5248,839),(5250,839),(5272,843),(5280,843),(5296,848),(5298,849)]
theorem s65_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job65 s65_0 := by
  have sub : caps65_0 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps65_0.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job65 s65_0 rfl (by decide +kernel) (by decide +kernel)
def s65_1 := job65.block.steps[1]'(by decide +kernel)
def caps65_1 : List (ℕ×ℕ) := [(4728,762),(4740,765),(4766,768),(4772,769),(4776,771),(4794,774),(4800,775),(4802,776),(4822,778),(4832,779),(4838,780),(4842,781),(4846,782),(4866,783),(4878,784),(4880,785),(4892,786),(4896,787),(4902,790),(4904,790),(4908,791),(4924,792),(4926,793),(4932,793),(4946,794),(4948,795),(4956,796),(4960,797),(4972,799),(4974,799),(4976,800),(4980,801),(4990,803),(4996,804),(5000,804),(5004,805),(5010,806),(5012,807),(5018,808),(5026,808),(5032,809),(5040,810),(5042,811),(5050,811),(5056,812),(5066,813),(5072,814),(5084,815),(5090,816),(5096,816),(5102,817),(5108,818),(5112,819),(5114,820),(5126,822),(5130,823),(5136,824),(5138,825),(5162,827),(5176,827),(5178,828),(5186,831),(5210,834),(5222,835),(5236,838)]
theorem s65_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job65 s65_1 := by
  have sub : caps65_1 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps65_1.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job65 s65_1 rfl (by decide +kernel) (by decide +kernel)
def s65_2 := job65.block.steps[2]'(by decide +kernel)
def caps65_2 : List (ℕ×ℕ) := [(4570,738),(4584,741),(4622,744),(4628,746),(4632,747),(4642,750),(4652,753),(4668,754),(4670,755),(4686,756),(4704,757),(4710,758),(4712,759),(4716,760),(4720,761),(4728,762),(4732,763),(4734,763),(4740,765),(4746,766),(4754,767),(4766,768),(4772,769),(4776,771),(4780,772),(4794,774),(4798,775),(4800,775),(4802,776),(4806,777),(4822,778),(4832,779),(4838,780),(4842,781),(4844,782),(4846,782),(4866,783),(4878,784),(4890,785),(4892,786),(4900,789),(4904,790),(4908,791),(4912,792),(4924,792),(4932,793),(4934,794),(4946,794),(4958,797),(4970,798),(4976,800),(4980,801),(4982,802),(5000,804),(5004,805),(5028,809),(5032,809),(5052,812)]
theorem s65_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job65 s65_2 := by
  have sub : caps65_2 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps65_2.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job65 s65_2 rfl (by decide +kernel) (by decide +kernel)
def s65_3 := job65.block.steps[3]'(by decide +kernel)
def caps65_3 : List (ℕ×ℕ) := [(4396,713),(4416,716),(4426,717),(4430,719),(4442,721),(4452,722),(4464,725),(4478,726),(4482,727),(4494,728),(4496,729),(4500,730),(4504,731),(4508,732),(4512,733),(4536,734),(4542,735),(4546,736),(4566,737),(4570,738),(4580,739),(4584,741),(4588,742),(4610,743),(4620,743),(4622,744),(4628,746),(4632,747),(4640,749),(4642,750),(4646,752),(4652,753),(4668,754),(4670,755),(4674,756),(4686,756),(4696,757),(4704,757),(4710,758),(4712,759),(4716,760),(4718,761),(4728,762),(4734,763),(4736,764),(4740,765),(4746,766),(4754,767),(4762,768),(4766,768),(4772,769),(4784,773),(4790,773),(4794,774),(4802,776),(4806,777),(4822,778),(4828,779),(4842,781),(4846,782),(4852,783),(4874,784)]
theorem s65_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job65 s65_3 := by
  have sub : caps65_3 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps65_3.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job65 s65_3 rfl (by decide +kernel) (by decide +kernel)
def s65_4 := job65.block.steps[4]'(by decide +kernel)
def caps65_4 : List (ℕ×ℕ) := [(4260,691),(4296,694),(4310,697),(4326,699),(4330,700),(4340,703),(4344,704),(4356,706),(4366,708),(4374,709),(4380,710),(4382,711),(4386,712),(4388,713),(4408,714),(4410,714),(4416,716),(4426,717),(4428,719),(4436,720),(4442,721),(4448,722),(4452,722),(4458,724),(4470,726),(4478,726),(4482,727),(4490,728),(4494,728),(4496,729),(4500,730),(4504,731),(4508,732),(4512,733),(4532,734),(4536,734),(4542,735),(4554,737),(4570,738),(4574,739),(4580,739),(4584,741),(4596,742),(4616,743),(4622,744),(4626,745),(4628,746),(4638,749),(4646,752),(4660,754),(4682,756),(4686,756),(4702,757)]
theorem s65_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job65 s65_4 := by
  have sub : caps65_4 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps65_4.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job65 s65_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid65 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job65.block.steps, PrimeHeightJob r job65 s := by
  intro s hs
  change s∈[s65_0,s65_1,s65_2,s65_3,s65_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s65_0_paid pe
  · exact s65_1_paid pe
  · exact s65_2_paid pe
  · exact s65_3_paid pe
  · exact s65_4_paid pe
def s66_0 := job66.block.steps[0]'(by decide +kernel)
def caps66_0 : List (ℕ×ℕ) := [(4236,688),(4256,691),(4276,692),(4294,694),(4314,698),(4334,701),(4354,706),(4374,709),(4394,713),(4416,716),(4436,720),(4452,722),(4456,724),(4476,726),(4496,729),(4498,730),(4504,731),(4512,733),(4518,734),(4536,734),(4540,735)]
theorem s66_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job66 s66_0 := by
  have sub : caps66_0 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps66_0.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job66 s66_0 rfl (by decide +kernel) (by decide +kernel)
def s66_1 := job66.block.steps[1]'(by decide +kernel)
def caps66_1 : List (ℕ×ℕ) := [(4082,668),(4104,670),(4122,673),(4130,674),(4156,676),(4164,678),(4176,681),(4200,682),(4202,683),(4206,684),(4208,685),(4232,687),(4234,688),(4238,688),(4242,689),(4246,690),(4254,691),(4274,692),(4276,692),(4280,693),(4294,694),(4296,694),(4298,695),(4314,698),(4326,699),(4330,700),(4334,701),(4340,703),(4344,704),(4354,706),(4356,706),(4360,707),(4366,708),(4374,709),(4380,710),(4386,712),(4394,713),(4410,714),(4412,715),(4414,716),(4416,716),(4426,717),(4430,719),(4434,720),(4436,720),(4442,721),(4452,722),(4454,724),(4458,724),(4464,725),(4476,726),(4478,726),(4482,727),(4496,729),(4500,730),(4508,732),(4512,733),(4516,734),(4536,734),(4538,735)]
theorem s66_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job66 s66_1 := by
  have sub : caps66_1 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps66_1.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job66 s66_1 rfl (by decide +kernel) (by decide +kernel)
def s66_2 := job66.block.steps[2]'(by decide +kernel)
def caps66_2 : List (ℕ×ℕ) := [(3966,647),(3990,649),(3994,651),(3998,653),(4010,655),(4020,657),(4036,659),(4040,660),(4050,661),(4052,662),(4058,663),(4060,664),(4066,665),(4070,666),(4074,667),(4082,668),(4086,669),(4088,670),(4104,670),(4106,671),(4112,672),(4122,673),(4124,674),(4130,674),(4144,675),(4146,675),(4156,676),(4164,678),(4170,679),(4172,680),(4176,681),(4182,682),(4200,682),(4202,683),(4206,684),(4208,685),(4220,686),(4232,687),(4238,688),(4240,689),(4246,690),(4260,691),(4276,692),(4280,693),(4296,694),(4298,695),(4302,696),(4318,699),(4326,699),(4330,700),(4338,702),(4340,703),(4358,707),(4374,709),(4378,710)]
theorem s66_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job66 s66_2 := by
  have sub : caps66_2 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps66_2.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job66 s66_2 rfl (by decide +kernel) (by decide +kernel)
def s66_3 := job66.block.steps[3]'(by decide +kernel)
def caps66_3 : List (ℕ×ℕ) := [(3830,626),(3878,632),(3908,636),(3920,640),(3946,644),(3962,646),(3966,647),(3992,650),(3994,651),(4000,654),(4016,656),(4020,657),(4026,658),(4036,659),(4050,661),(4052,662),(4058,663),(4066,665),(4070,666),(4074,667),(4082,668),(4086,669),(4104,670),(4112,672),(4122,673),(4148,676),(4156,676),(4200,682),(4224,686)]
theorem s66_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job66 s66_3 := by
  have sub : caps66_3 ⊆ Medium293Row218Grid113U2.caps := List.Sublist.subset ((by decide +kernel) : caps66_3.Sublist Medium293Row218Grid113U2.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U2.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job66 s66_3 rfl (by decide +kernel) (by decide +kernel)
def s66_4 := job66.block.steps[4]'(by decide +kernel)
def caps66_4 : List (ℕ×ℕ) := [(3674,605),(3684,607),(3700,608),(3704,609),(3710,610),(3716,612),(3736,613),(3744,614),(3750,615),(3766,617),(3780,618),(3782,619),(3786,620),(3788,621),(3792,622),(3804,624),(3807,625),(3812,625),(3825,627),(3834,627),(3840,628),(3842,629),(3859,630),(3872,631),(3877,632),(3878,632),(3882,633),(3890,634),(3895,637),(3908,637),(3912,638),(3916,639),(3920,640),(3930,642),(3932,642),(3940,643),(3948,645),(3960,645),(3962,646),(3966,647),(3970,648),(3972,649),(3976,651),(3984,652),(3995,652),(4002,655),(4010,655),(4016,656),(4021,658),(4026,658),(4032,659),(4036,660),(4039,661),(4044,662),(4052,663),(4057,664),(4066,665),(4074,667),(4076,668)]
theorem s66_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job66 s66_4 := by
  have sub : caps66_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps66_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job66 s66_4 rfl (by decide +kernel) (by decide +kernel)
def s66_5 := job66.block.steps[5]'(by decide +kernel)
def caps66_5 : List (ℕ×ℕ) := [(3638,599),(3656,601),(3660,602),(3666,603),(3674,605),(3675,606),(3680,606),(3691,608),(3700,608),(3708,610),(3714,611),(3725,613),(3736,613),(3742,614),(3752,616),(3759,617),(3776,618),(3780,618),(3782,619),(3786,620),(3793,623),(3796,623),(3804,624),(3810,625),(3812,625),(3827,627),(3834,627),(3840,628),(3845,630),(3862,630),(3872,631),(3880,633),(3882,633),(3894,635),(3897,637),(3912,638),(3915,639),(3916,639),(3933,643)]
theorem s66_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job66 s66_5 := by
  have sub : caps66_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps66_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job66 s66_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid66 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job66.block.steps, PrimeHeightJob r job66 s := by
  intro s hs
  change s∈[s66_0,s66_1,s66_2,s66_3,s66_4,s66_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s66_0_paid pe
  · exact s66_1_paid pe
  · exact s66_2_paid pe
  · exact s66_3_paid pe
  · exact s66_4_paid pe
  · exact s66_5_paid pe
def s67_0 := job67.block.steps[0]'(by decide +kernel)
def caps67_0 : List (ℕ×ℕ) := [(3546,586),(3558,588),(3566,589),(3572,590),(3576,591),(3578,592),(3586,593),(3612,594),(3618,595),(3632,598),(3634,599),(3638,599),(3648,600),(3650,601),(3656,601),(3666,603),(3667,604),(3668,604),(3674,605),(3680,606),(3683,607),(3684,607),(3700,608),(3704,609),(3710,610),(3716,612),(3717,613),(3734,613),(3736,613),(3744,614),(3750,615),(3751,616),(3752,616),(3766,617),(3768,618),(3780,618),(3782,619),(3785,620),(3788,621),(3792,622),(3796,623),(3802,624),(3804,624),(3812,625),(3819,626),(3820,626),(3834,627),(3836,628),(3840,628),(3842,629),(3854,630),(3871,631),(3878,632),(3889,634)]
theorem s67_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job67 s67_0 := by
  have sub : caps67_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps67_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job67 s67_0 rfl (by decide +kernel) (by decide +kernel)
def s67_1 := job67.block.steps[1]'(by decide +kernel)
def caps67_1 : List (ℕ×ℕ) := [(3422,568),(3438,570),(3444,571),(3456,573),(3458,574),(3462,575),(3500,576),(3504,577),(3512,579),(3520,582),(3526,583),(3532,584),(3542,585),(3546,586),(3547,587),(3552,587),(3558,588),(3563,589),(3566,589),(3572,590),(3576,591),(3578,592),(3579,593),(3586,593),(3595,594),(3611,594),(3612,594),(3618,595),(3620,596),(3627,597),(3632,598),(3638,599),(3644,600),(3648,600),(3656,601),(3660,602),(3666,603),(3668,604),(3674,605),(3677,606),(3680,606),(3684,607),(3693,608),(3700,608),(3704,609),(3710,610),(3716,612),(3727,613),(3736,613),(3744,614),(3750,615),(3761,617),(3778,618),(3782,619),(3795,623)]
theorem s67_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job67 s67_1 := by
  have sub : caps67_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps67_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job67 s67_1 rfl (by decide +kernel) (by decide +kernel)
def s67_2 := job67.block.steps[2]'(by decide +kernel)
def caps67_2 : List (ℕ×ℕ) := [(3324,551),(3334,553),(3342,555),(3347,556),(3348,558),(3354,559),(3360,560),(3372,561),(3376,562),(3390,563),(3394,564),(3400,565),(3410,566),(3416,567),(3422,568),(3423,569),(3428,569),(3438,570),(3439,571),(3444,571),(3446,572),(3454,573),(3456,573),(3458,574),(3462,575),(3470,576),(3485,576),(3500,576),(3501,577),(3504,577),(3510,578),(3512,579),(3517,581),(3520,582),(3526,583),(3532,584),(3542,585),(3546,586),(3548,587),(3552,587),(3558,588),(3564,589),(3566,589),(3572,590),(3576,591),(3578,592),(3580,593),(3596,594),(3612,594),(3613,595),(3629,597),(3645,600),(3648,600),(3661,603)]
theorem s67_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job67 s67_2 := by
  have sub : caps67_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps67_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job67 s67_2 rfl (by decide +kernel) (by decide +kernel)
def s67_3 := job67.block.steps[3]'(by decide +kernel)
def caps67_3 : List (ℕ×ℕ) := [(3204,534),(3212,536),(3222,538),(3236,539),(3240,540),(3246,541),(3260,542),(3276,544),(3278,545),(3282,546),(3288,547),(3290,548),(3304,549),(3312,549),(3319,550),(3320,550),(3324,551),(3332,552),(3334,553),(3342,555),(3347,556),(3348,558),(3349,559),(3354,559),(3360,560),(3364,561),(3372,561),(3376,562),(3379,563),(3390,563),(3394,564),(3400,565),(3409,566),(3410,566),(3416,567),(3422,568),(3424,569),(3428,569),(3438,570),(3439,571),(3444,571),(3446,572),(3455,573),(3456,573),(3458,574),(3462,575),(3470,576),(3486,576),(3500,576),(3501,577),(3517,581),(3526,583),(3533,585)]
theorem s67_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job67 s67_3 := by
  have sub : caps67_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps67_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job67 s67_3 rfl (by decide +kernel) (by decide +kernel)
def s67_4 := job67.block.steps[4]'(by decide +kernel)
theorem s67_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job67 s67_4 := by
  have src := PackedWheel218All.paid (67,4) (by decide +kernel) PackedActualS8Row218.job67 (PackedActualS8Row218.job67.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid67 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job67.block.steps, PrimeHeightJob r job67 s := by
  intro s hs
  change s∈[s67_0,s67_1,s67_2,s67_3,s67_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s67_0_paid pe
  · exact s67_1_paid pe
  · exact s67_2_paid pe
  · exact s67_3_paid pe
  · exact s67_4_paid pe
def s68_0 := job68.block.steps[0]'(by decide +kernel)
def caps68_0 : List (ℕ×ℕ) := [(3108,516),(3116,518),(3118,519),(3131,520),(3132,522),(3136,522),(3145,524),(3150,524),(3152,526),(3156,527),(3158,528),(3159,529),(3162,529),(3170,530),(3173,531),(3180,531),(3182,532),(3186,533),(3188,534),(3202,534),(3204,534),(3212,536),(3216,537),(3222,538),(3230,539),(3236,539),(3240,540),(3245,541),(3246,541),(3259,542),(3260,542),(3264,543),(3274,544),(3278,545),(3288,547),(3290,548),(3303,549),(3312,549),(3317,550),(3332,552)]
theorem s68_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job68 s68_0 := by
  have sub : caps68_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps68_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job68 s68_0 rfl (by decide +kernel) (by decide +kernel)
def s68_1 := job68.block.steps[1]'(by decide +kernel)
def caps68_1 : List (ℕ×ℕ) := [(2990,499),(3024,505),(3048,507),(3066,510),(3086,513),(3102,515),(3110,517),(3119,519),(3131,520),(3140,523),(3152,526),(3156,527),(3158,528),(3162,529),(3170,530),(3175,531),(3180,531),(3186,533),(3204,534),(3210,535),(3216,537),(3231,539),(3236,539),(3260,542),(3282,546),(3289,548)]
theorem s68_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job68 s68_1 := by
  have sub : caps68_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps68_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job68 s68_1 rfl (by decide +kernel) (by decide +kernel)
def s68_2 := job68.block.steps[2]'(by decide +kernel)
def caps68_2 : List (ℕ×ℕ) := [(2880,482),(2910,486),(2934,489),(2946,491),(2960,494),(2982,496),(2986,498),(3000,501),(3010,503),(3014,504),(3024,505),(3034,506),(3048,507),(3064,510),(3066,510),(3072,511),(3102,515),(3118,519),(3131,520),(3150,524),(3158,528),(3162,529),(3170,530),(3174,531)]
theorem s68_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job68 s68_2 := by
  have sub : caps68_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps68_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job68 s68_2 rfl (by decide +kernel) (by decide +kernel)
def s68_3 := job68.block.steps[3]'(by decide +kernel)
def caps68_3 : List (ℕ×ℕ) := [(2772,466),(2780,468),(2792,469),(2798,470),(2808,472),(2816,473),(2820,474),(2826,475),(2828,476),(2838,477),(2840,478),(2846,479),(2867,480),(2870,480),(2874,481),(2880,482),(2882,483),(2892,484),(2893,485),(2905,485),(2906,485),(2910,486),(2918,487),(2924,487),(2928,488),(2931,489),(2934,489),(2940,490),(2944,491),(2948,492),(2952,493),(2957,494),(2960,494),(2970,495),(2972,495),(2982,496),(2983,498),(2986,498),(2990,499),(2994,500),(2996,501),(3000,501),(3002,502),(3009,503),(3014,504),(3022,505),(3024,505),(3034,506),(3035,507),(3049,508),(3056,509),(3062,510)]
theorem s68_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job68 s68_3 := by
  have sub : caps68_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps68_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job68 s68_3 rfl (by decide +kernel) (by decide +kernel)
def s68_4 := job68.block.steps[4]'(by decide +kernel)
def caps68_4 : List (ℕ×ℕ) := [(2680,453),(2690,455),(2694,456),(2702,457),(2712,458),(2716,459),(2722,460),(2736,461),(2740,462),(2746,463),(2762,465),(2767,466),(2772,466),(2774,467),(2780,468),(2792,469),(2798,470),(2802,471),(2804,472),(2808,472),(2816,473),(2820,474),(2826,475),(2828,476),(2829,477),(2838,477),(2840,478),(2841,479),(2846,479),(2853,480),(2866,480),(2870,480),(2874,481),(2878,482),(2891,484),(2892,484),(2904,485),(2906,485),(2916,487),(2928,488),(2929,489),(2942,491),(2955,494)]
theorem s68_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job68 s68_4 := by
  have sub : caps68_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps68_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job68 s68_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid68 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job68.block.steps, PrimeHeightJob r job68 s := by
  intro s hs
  change s∈[s68_0,s68_1,s68_2,s68_3,s68_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s68_0_paid pe
  · exact s68_1_paid pe
  · exact s68_2_paid pe
  · exact s68_3_paid pe
  · exact s68_4_paid pe
def s69_0 := job69.block.steps[0]'(by decide +kernel)
def caps69_0 : List (ℕ×ℕ) := [(2674,452),(2675,453),(2686,454),(2687,455),(2694,456),(2698,457),(2702,457),(2710,458),(2716,459),(2722,460),(2734,461),(2746,463),(2750,464),(2758,465),(2770,466),(2780,468),(2782,469),(2794,470),(2802,471),(2806,472),(2816,473),(2818,474),(2826,475),(2830,477),(2838,477),(2843,479),(2846,479),(2855,480)]
theorem s69_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_0 := by
  have sub : caps69_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps69_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job69 s69_0 rfl (by decide +kernel) (by decide +kernel)
def s69_1 := job69.block.steps[1]'(by decide +kernel)
def caps69_1 : List (ℕ×ℕ) := [(2590,438),(2598,440),(2604,442),(2614,443),(2618,444),(2630,445),(2636,446),(2640,447),(2644,448),(2646,449),(2650,450),(2670,451),(2671,452),(2674,452),(2683,454),(2686,454),(2690,455),(2694,456),(2702,457),(2706,458),(2712,458),(2716,459),(2718,460),(2722,460),(2730,461),(2736,461),(2740,462),(2742,463),(2746,463),(2750,464),(2754,465),(2762,465),(2766,466),(2772,466),(2774,467),(2778,468),(2780,468),(2790,469),(2792,469),(2798,470),(2802,471),(2814,473),(2820,474),(2826,475),(2839,478),(2840,478),(2851,480)]
theorem s69_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_1 := by
  have sub : caps69_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps69_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job69 s69_1 rfl (by decide +kernel) (by decide +kernel)
def s69_2 := job69.block.steps[2]'(by decide +kernel)
def caps69_2 : List (ℕ×ℕ) := [(2492,424),(2506,427),(2528,429),(2536,431),(2556,433),(2562,434),(2586,437),(2590,438),(2602,441),(2612,443),(2614,443),(2618,444),(2630,445),(2640,447),(2644,448),(2650,450),(2657,451),(2670,451),(2674,452),(2686,454),(2694,456),(2702,457),(2704,458),(2722,460),(2746,463),(2751,465)]
theorem s69_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_2 := by
  have sub : caps69_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps69_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job69 s69_2 rfl (by decide +kernel) (by decide +kernel)
def s69_3 := job69.block.steps[3]'(by decide +kernel)
def caps69_3 : List (ℕ×ℕ) := [(2440,411),(2444,412),(2454,414),(2456,415),(2466,417),(2476,418),(2480,419),(2483,420),(2484,422),(2488,423),(2490,423),(2492,424),(2496,425),(2499,426),(2502,426),(2506,427),(2510,428),(2521,428),(2526,428),(2528,429),(2532,430),(2536,431),(2542,432),(2552,432),(2553,433),(2556,433),(2562,434),(2564,435),(2568,435),(2575,436),(2582,436),(2587,438),(2590,438),(2598,440),(2602,441),(2604,442),(2609,443),(2614,443),(2618,444),(2620,445),(2630,445),(2632,446),(2636,446),(2643,448),(2644,448),(2650,450),(2654,451)]
theorem s69_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_3 := by
  have sub : caps69_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps69_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job69 s69_3 rfl (by decide +kernel) (by decide +kernel)
def s69_4 := job69.block.steps[4]'(by decide +kernel)
def caps69_4 : List (ℕ×ℕ) := [(2336,397),(2370,402),(2376,403),(2406,407),(2410,408),(2430,409),(2433,410),(2450,413),(2456,415),(2462,416),(2475,418),(2480,419),(2483,420),(2490,423),(2496,425),(2502,426),(2506,427),(2518,428),(2526,428),(2536,431),(2556,433),(2561,434)]
theorem s69_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_4 := by
  have sub : caps69_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps69_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job69 s69_4 rfl (by decide +kernel) (by decide +kernel)
def s69_5 := job69.block.steps[5]'(by decide +kernel)
def caps69_5 : List (ℕ×ℕ) := [(2310,391),(2318,393),(2322,394),(2328,396),(2330,396),(2336,397),(2338,398),(2342,398),(2348,399),(2352,399),(2358,400),(2360,400),(2366,401),(2368,402),(2376,403),(2378,404),(2380,404),(2386,405),(2388,406),(2390,406),(2398,407),(2406,407),(2409,408),(2419,409),(2429,409),(2430,409),(2436,410),(2440,411),(2444,412),(2450,413),(2456,415),(2461,416),(2462,416),(2471,418)]
theorem s69_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_5 := by
  have sub : caps69_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps69_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job69 s69_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid69 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job69.block.steps, PrimeHeightJob r job69 s := by
  intro s hs
  change s∈[s69_0,s69_1,s69_2,s69_3,s69_4,s69_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s69_0_paid pe
  · exact s69_1_paid pe
  · exact s69_2_paid pe
  · exact s69_3_paid pe
  · exact s69_4_paid pe
  · exact s69_5_paid pe
def s70_0 := job70.block.steps[0]'(by decide +kernel)
def caps70_0 : List (ℕ×ℕ) := [(2238,382),(2252,384),(2256,385),(2260,386),(2274,387),(2284,388),(2295,390),(2296,390),(2305,391),(2310,391),(2312,392),(2315,393),(2318,393),(2322,394),(2325,395),(2326,395),(2330,396),(2334,397),(2336,397),(2342,398),(2344,399),(2352,399),(2354,400),(2360,400),(2364,401),(2366,401),(2370,402),(2375,403),(2376,403),(2380,404),(2385,405),(2386,405),(2390,406),(2395,407),(2405,407),(2406,407),(2410,408),(2415,409),(2426,409),(2436,410),(2446,413)]
theorem s70_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_0 := by
  have sub : caps70_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps70_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job70 s70_0 rfl (by decide +kernel) (by decide +kernel)
def s70_1 := job70.block.steps[1]'(by decide +kernel)
def caps70_1 : List (ℕ×ℕ) := [(2168,372),(2172,373),(2186,375),(2190,376),(2194,377),(2198,378),(2202,379),(2220,380),(2226,381),(2237,382),(2238,382),(2246,383),(2247,384),(2252,384),(2256,385),(2260,386),(2266,387),(2274,387),(2276,388),(2284,388),(2285,389),(2288,389),(2295,390),(2296,390),(2305,391),(2310,391),(2312,392),(2315,393),(2318,393),(2322,394),(2324,395),(2330,396),(2334,397),(2336,397),(2342,398),(2344,399),(2352,399),(2354,400),(2360,400),(2364,401),(2370,402),(2374,403),(2384,405)]
theorem s70_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_1 := by
  have sub : caps70_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps70_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job70 s70_1 rfl (by decide +kernel) (by decide +kernel)
def s70_2 := job70.block.steps[2]'(by decide +kernel)
def caps70_2 : List (ℕ×ℕ) := [(2086,361),(2100,362),(2102,363),(2120,365),(2126,366),(2132,367),(2136,368),(2148,369),(2154,370),(2159,371),(2160,371),(2168,372),(2169,373),(2172,373),(2178,374),(2186,375),(2187,376),(2190,376),(2194,377),(2196,378),(2198,378),(2202,379),(2206,380),(2215,380),(2220,380),(2224,381),(2226,381),(2234,382),(2243,383),(2246,383),(2252,384),(2253,385),(2262,387),(2272,387),(2274,387),(2281,388),(2284,388),(2291,390),(2301,391)]
theorem s70_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_2 := by
  have sub : caps70_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps70_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job70 s70_2 rfl (by decide +kernel) (by decide +kernel)
def s70_3 := job70.block.steps[3]'(by decide +kernel)
def caps70_3 : List (ℕ×ℕ) := [(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2060,357),(2064,358),(2072,359),(2076,360),(2084,361),(2086,361),(2093,362),(2100,362),(2102,363),(2111,364),(2116,364),(2120,365),(2126,366),(2129,367),(2132,367),(2136,368),(2137,369),(2146,369),(2148,369),(2154,370),(2156,371),(2160,371),(2165,372),(2168,372),(2172,373),(2174,374),(2178,374),(2183,375),(2186,375),(2190,376),(2192,377),(2194,377),(2198,378),(2201,379),(2211,380),(2220,380)]
theorem s70_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_3 := by
  have sub : caps70_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps70_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job70 s70_3 rfl (by decide +kernel) (by decide +kernel)
def s70_4 := job70.block.steps[4]'(by decide +kernel)
def caps70_4 : List (ℕ×ℕ) := [(1982,344),(1992,346),(1994,347),(2000,348),(2004,349),(2010,350),(2012,351),(2016,351),(2020,352),(2024,353),(2029,354),(2034,354),(2036,355),(2037,356),(2046,356),(2050,356),(2054,357),(2060,357),(2063,358),(2064,358),(2071,359),(2072,359),(2076,360),(2080,361),(2086,361),(2089,362),(2098,362),(2100,362),(2106,364),(2115,364),(2116,364),(2124,366),(2126,366),(2133,368),(2142,369)]
theorem s70_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_4 := by
  have sub : caps70_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps70_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job70 s70_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid70 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job70.block.steps, PrimeHeightJob r job70 s := by
  intro s hs
  change s∈[s70_0,s70_1,s70_2,s70_3,s70_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s70_0_paid pe
  · exact s70_1_paid pe
  · exact s70_2_paid pe
  · exact s70_3_paid pe
  · exact s70_4_paid pe
def s71_0 := job71.block.steps[0]'(by decide +kernel)
def caps71_0 : List (ℕ×ℕ) := [(1958,340),(1962,341),(1969,343),(1970,343),(1977,344),(1982,344),(1986,345),(1988,345),(1992,346),(1994,347),(2000,348),(2002,349),(2004,349),(2010,350),(2011,351),(2016,351),(2019,352),(2020,352),(2024,353),(2027,354),(2034,354),(2036,355),(2044,356),(2050,356),(2053,357),(2061,358),(2064,358),(2070,359),(2072,359),(2076,360),(2079,361),(2087,362),(2096,362)]
theorem s71_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_0 := by
  have sub : caps71_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps71_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_0 rfl (by decide +kernel) (by decide +kernel)
def s71_1 := job71.block.steps[1]'(by decide +kernel)
def caps71_1 : List (ℕ×ℕ) := [(1882,328),(1896,331),(1902,333),(1922,334),(1944,338),(1962,341),(1966,342),(1970,343),(1982,344),(1988,345),(1994,347),(1999,348),(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2033,354),(2034,354),(2050,356),(2064,358),(2067,359)]
theorem s71_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_1 := by
  have sub : caps71_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps71_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job71 s71_1 rfl (by decide +kernel) (by decide +kernel)
def s71_2 := job71.block.steps[2]'(by decide +kernel)
def caps71_2 : List (ℕ×ℕ) := [(1820,318),(1828,320),(1830,321),(1832,322),(1850,323),(1854,324),(1866,325),(1872,326),(1874,327),(1876,327),(1882,328),(1890,329),(1892,330),(1896,331),(1897,332),(1898,332),(1902,333),(1905,334),(1913,334),(1921,334),(1922,334),(1929,335),(1932,335),(1936,336),(1937,337),(1940,337),(1944,338),(1945,339),(1953,339),(1956,339),(1961,341),(1962,341),(1970,343),(1978,344),(1986,345),(1988,345),(1994,347)]
theorem s71_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_2 := by
  have sub : caps71_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps71_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_2 rfl (by decide +kernel) (by decide +kernel)
def s71_3 := job71.block.steps[3]'(by decide +kernel)
def caps71_3 : List (ℕ×ℕ) := [(1764,308),(1770,309),(1776,311),(1782,312),(1784,313),(1802,314),(1806,315),(1809,316),(1812,316),(1816,317),(1820,318),(1824,319),(1828,320),(1830,321),(1831,322),(1832,322),(1839,323),(1846,323),(1850,323),(1854,324),(1862,325),(1866,325),(1869,326),(1872,326),(1876,327),(1877,328),(1882,328),(1885,329),(1892,330),(1893,331),(1896,331),(1901,333),(1902,333),(1908,334),(1916,334),(1922,334),(1924,335)]
theorem s71_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_3 := by
  have sub : caps71_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps71_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_3 rfl (by decide +kernel) (by decide +kernel)
def s71_4 := job71.block.steps[4]'(by decide +kernel)
def caps71_4 : List (ℕ×ℕ) := [(1700,298),(1730,302),(1734,303),(1760,307),(1767,309),(1776,311),(1782,312),(1784,313),(1797,314),(1802,314),(1820,318),(1826,320),(1830,321),(1832,322),(1850,323),(1857,325)]
theorem s71_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_4 := by
  have sub : caps71_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps71_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job71 s71_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid71 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job71.block.steps, PrimeHeightJob r job71 s := by
  intro s hs
  change s∈[s71_0,s71_1,s71_2,s71_3,s71_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s71_0_paid pe
  · exact s71_1_paid pe
  · exact s71_2_paid pe
  · exact s71_3_paid pe
  · exact s71_4_paid pe
end
end ClosedCusp.Simplified293Row218.Point48

namespace ClosedCusp.Simplified293Row218
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point48Bank : Ledger.Prices r plan := by
  refine ⟨[64, 65, 66, 67, 68, 69, 70, 71],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job64=b := Option.some.inj atJob
    exact e ▸ Point48.paid64 pe
  rcases listed with rfl | listed
  · have e : job65=b := Option.some.inj atJob
    exact e ▸ Point48.paid65 pe
  rcases listed with rfl | listed
  · have e : job66=b := Option.some.inj atJob
    exact e ▸ Point48.paid66 pe
  rcases listed with rfl | listed
  · have e : job67=b := Option.some.inj atJob
    exact e ▸ Point48.paid67 pe
  rcases listed with rfl | listed
  · have e : job68=b := Option.some.inj atJob
    exact e ▸ Point48.paid68 pe
  rcases listed with rfl | listed
  · have e : job69=b := Option.some.inj atJob
    exact e ▸ Point48.paid69 pe
  rcases listed with rfl | listed
  · have e : job70=b := Option.some.inj atJob
    exact e ▸ Point48.paid70 pe
  subst j
  have e : job71=b := Option.some.inj atJob
  exact e ▸ Point48.paid71 pe
end
end ClosedCusp.Simplified293Row218

namespace ClosedCusp.Simplified293Row218.Point56
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s72_0 := job72.block.steps[0]'(by decide +kernel)
def caps72_0 : List (ℕ×ℕ) := [(1696,297),(1710,300),(1726,301),(1738,304),(1756,306),(1767,309),(1772,310),(1782,312),(1784,313),(1796,314)]
theorem s72_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job72 s72_0 := by
  have sub : caps72_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps72_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job72 s72_0 rfl (by decide +kernel) (by decide +kernel)
def s72_1 := job72.block.steps[1]'(by decide +kernel)
def caps72_1 : List (ℕ×ℕ) := [(1630,287),(1650,289),(1662,291),(1672,292),(1682,294),(1688,295),(1692,296),(1696,297),(1700,298),(1706,299),(1722,300),(1734,303),(1742,304),(1750,305),(1760,307),(1762,308),(1764,308),(1772,310),(1782,312),(1784,313),(1791,314)]
theorem s72_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job72 s72_1 := by
  have sub : caps72_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps72_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job72 s72_1 rfl (by decide +kernel) (by decide +kernel)
def s72_2 := job72.block.steps[2]'(by decide +kernel)
def caps72_2 : List (ℕ×ℕ) := [(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1626,287),(1630,287),(1633,288),(1636,288),(1640,289),(1646,289),(1650,289),(1652,290),(1653,291),(1660,291),(1662,291),(1667,292),(1672,292),(1673,293),(1680,293),(1682,294),(1687,295),(1692,296),(1694,297),(1696,297),(1700,298),(1701,299),(1706,299),(1708,300),(1715,300),(1722,300),(1729,302)]
theorem s72_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job72 s72_2 := by
  have sub : caps72_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps72_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job72 s72_2 rfl (by decide +kernel) (by decide +kernel)
def s72_3 := job72.block.steps[3]'(by decide +kernel)
def caps72_3 : List (ℕ×ℕ) := [(1535,267),(1538,272),(1542,273),(1546,274),(1552,275),(1562,276),(1566,277),(1568,278),(1570,279),(1572,279),(1576,280),(1580,280),(1583,281),(1584,281),(1589,282),(1590,282),(1595,283),(1602,283),(1606,284),(1608,285),(1610,285),(1615,286),(1621,286),(1622,286),(1628,287),(1630,287),(1634,288),(1636,288),(1641,289),(1648,289),(1654,291),(1661,291),(1662,291),(1668,292)]
theorem s72_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job72 s72_3 := by
  have sub : caps72_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps72_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job72 s72_3 rfl (by decide +kernel) (by decide +kernel)
def s72_4 := job72.block.steps[4]'(by decide +kernel)
def caps72_4 : List (ℕ×ℕ) := [(1496,261),(1512,264),(1534,267),(1535,267),(1538,272),(1546,274),(1552,275),(1558,276),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1609,285)]
theorem s72_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job72 s72_4 := by
  have sub : caps72_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps72_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job72 s72_4 rfl (by decide +kernel) (by decide +kernel)
def s72_5 := job72.block.steps[5]'(by decide +kernel)
def caps72_5 : List (ℕ×ℕ) := [(1480,258),(1500,262),(1504,264),(1526,265),(1528,266),(1535,267),(1542,273),(1546,274),(1552,275),(1553,276)]
theorem s72_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job72 s72_5 := by
  have sub : caps72_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps72_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job72 s72_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid72 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job72.block.steps, PrimeHeightJob r job72 s := by
  intro s hs
  change s∈[s72_0,s72_1,s72_2,s72_3,s72_4,s72_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s72_0_paid pe
  · exact s72_1_paid pe
  · exact s72_2_paid pe
  · exact s72_3_paid pe
  · exact s72_4_paid pe
  · exact s72_5_paid pe
def s73_0 := job73.block.steps[0]'(by decide +kernel)
def caps73_0 : List (ℕ×ℕ) := [(1442,251),(1456,253),(1467,256),(1482,258),(1488,259),(1491,261),(1496,261),(1502,263),(1515,265),(1526,265),(1535,267),(1538,272),(1539,273)]
theorem s73_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_0 := by
  have sub : caps73_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job73 s73_0 rfl (by decide +kernel) (by decide +kernel)
def s73_1 := job73.block.steps[1]'(by decide +kernel)
def caps73_1 : List (ℕ×ℕ) := [(1364,239),(1376,241),(1386,242),(1392,243),(1398,244),(1404,245),(1410,246),(1422,248),(1428,249),(1430,249),(1436,250),(1448,252),(1451,253),(1456,253),(1460,255),(1470,256),(1475,257),(1482,258),(1490,260),(1496,261),(1498,262)]
theorem s73_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_1 := by
  have sub : caps73_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job73 s73_1 rfl (by decide +kernel) (by decide +kernel)
def s73_2 := job73.block.steps[2]'(by decide +kernel)
def caps73_2 : List (ℕ×ℕ) := [(1332,232),(1340,233),(1344,234),(1346,235),(1356,236),(1362,237),(1364,239),(1368,240),(1370,240),(1373,241),(1376,241),(1379,242),(1384,242),(1386,242),(1390,243),(1392,243),(1395,244),(1398,244),(1401,245),(1404,245),(1406,246),(1410,246),(1412,247),(1417,248),(1422,248),(1423,249),(1429,249),(1434,250),(1436,250),(1440,251),(1446,252)]
theorem s73_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_2 := by
  have sub : caps73_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job73 s73_2 rfl (by decide +kernel) (by decide +kernel)
def s73_3 := job73.block.steps[3]'(by decide +kernel)
def caps73_3 : List (ℕ×ℕ) := [(1278,224),(1286,226),(1302,227),(1304,228),(1320,230),(1322,231),(1331,232),(1340,233),(1352,236),(1356,236),(1362,237),(1364,239),(1370,240),(1373,241),(1376,241),(1386,242),(1395,244)]
theorem s73_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_3 := by
  have sub : caps73_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job73 s73_3 rfl (by decide +kernel) (by decide +kernel)
def s73_4 := job73.block.steps[4]'(by decide +kernel)
def caps73_4 : List (ℕ×ℕ) := [(1232,217),(1238,218),(1248,219),(1254,220),(1262,221),(1266,222),(1268,223),(1269,224),(1274,224),(1278,224),(1279,225),(1284,225),(1286,226),(1289,227),(1294,227),(1299,227),(1302,227),(1304,228),(1310,229),(1314,229),(1315,230),(1320,230),(1325,232),(1330,232),(1332,232),(1335,233),(1341,234),(1346,235)]
theorem s73_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_4 := by
  have sub : caps73_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job73 s73_4 rfl (by decide +kernel) (by decide +kernel)
def s73_5 := job73.block.steps[5]'(by decide +kernel)
def caps73_5 : List (ℕ×ℕ) := [(1190,209),(1194,210),(1200,211),(1202,212),(1212,213),(1218,214),(1220,215),(1225,216),(1230,216),(1232,217),(1235,218),(1238,218),(1239,219),(1244,219),(1248,219),(1249,220),(1254,220),(1259,221),(1262,221),(1264,222),(1266,222),(1268,223),(1269,224),(1274,224),(1278,224),(1279,225),(1284,225),(1286,226),(1289,227),(1294,227),(1299,227)]
theorem s73_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_5 := by
  have sub : caps73_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job73 s73_5 rfl (by decide +kernel) (by decide +kernel)
def s73_6 := job73.block.steps[6]'(by decide +kernel)
def caps73_6 : List (ℕ×ℕ) := [(1148,203),(1152,204),(1164,205),(1172,206),(1180,207),(1182,208),(1186,208),(1187,209),(1190,209),(1192,210),(1194,210),(1196,211),(1200,211),(1201,212),(1202,212),(1205,213),(1210,213),(1212,213),(1215,214),(1218,214),(1220,215),(1224,216),(1229,216),(1230,216),(1234,218),(1238,218),(1239,219),(1243,219),(1248,219),(1253,220)]
theorem s73_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_6 := by
  have sub : caps73_6 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_6.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job73 s73_6 rfl (by decide +kernel) (by decide +kernel)
def s73_7 := job73.block.steps[7]'(by decide +kernel)
def caps73_7 : List (ℕ×ℕ) := [(1116,197),(1122,198),(1124,199),(1130,200),(1134,201),(1136,202),(1141,203),(1146,203),(1148,203),(1150,204),(1152,204),(1154,205),(1159,205),(1163,205),(1164,205),(1168,206),(1172,206),(1177,207),(1180,207),(1181,208),(1186,208),(1190,209),(1191,210),(1194,210),(1195,211),(1200,211),(1202,212),(1204,213),(1209,213)]
theorem s73_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_7 := by
  have sub : caps73_7 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_7.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job73 s73_7 rfl (by decide +kernel) (by decide +kernel)
def s73_8 := job73.block.steps[8]'(by decide +kernel)
def caps73_8 : List (ℕ×ℕ) := [(1080,191),(1092,193),(1098,194),(1110,196),(1114,197),(1122,198),(1124,199),(1130,200),(1131,201),(1134,201),(1136,202),(1148,203),(1149,204),(1164,205),(1167,206)]
theorem s73_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job73 s73_8 := by
  have sub : caps73_8 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps73_8.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job73 s73_8 rfl (by decide +kernel) (by decide +kernel)
theorem paid73 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job73.block.steps, PrimeHeightJob r job73 s := by
  intro s hs
  change s∈[s73_0,s73_1,s73_2,s73_3,s73_4,s73_5,s73_6,s73_7,s73_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s73_0_paid pe
  · exact s73_1_paid pe
  · exact s73_2_paid pe
  · exact s73_3_paid pe
  · exact s73_4_paid pe
  · exact s73_5_paid pe
  · exact s73_6_paid pe
  · exact s73_7_paid pe
  · exact s73_8_paid pe
def s74_0 := job74.block.steps[0]'(by decide +kernel)
def caps74_0 : List (ℕ×ℕ) := [(1068,189),(1079,191),(1084,192),(1092,193),(1096,194),(1098,194),(1110,196),(1113,197),(1116,197),(1122,198),(1124,199),(1130,200)]
theorem s74_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_0 := by
  have sub : caps74_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps74_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job74 s74_0 rfl (by decide +kernel) (by decide +kernel)
def s74_1 := job74.block.steps[1]'(by decide +kernel)
def caps74_1 : List (ℕ×ℕ) := [(1026,184),(1036,185),(1046,186),(1050,187),(1056,188),(1063,189),(1067,189),(1068,189),(1070,190),(1071,191),(1075,191),(1079,191),(1080,191),(1084,192),(1088,193),(1092,193),(1096,194),(1098,194),(1100,195),(1104,195),(1106,195),(1109,196),(1110,196),(1113,197),(1117,198),(1121,198),(1122,198),(1126,200)]
theorem s74_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_1 := by
  have sub : caps74_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps74_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job74 s74_1 rfl (by decide +kernel) (by decide +kernel)
def s74_2 := job74.block.steps[2]'(by decide +kernel)
def caps74_2 : List (ℕ×ℕ) := [(1008,179),(1010,180),(1016,181),(1020,182),(1022,183),(1026,184),(1030,185),(1034,185),(1036,185),(1038,186),(1042,186),(1046,186),(1050,187),(1054,188),(1056,188),(1058,189),(1062,189),(1066,189),(1068,189),(1070,190),(1074,191),(1078,191),(1082,192),(1084,192),(1086,193)]
theorem s74_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_2 := by
  have sub : caps74_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps74_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job74 s74_2 rfl (by decide +kernel) (by decide +kernel)
def s74_3 := job74.block.steps[3]'(by decide +kernel)
def caps74_3 : List (ℕ×ℕ) := [(966,172),(980,175),(994,177),(998,178),(1002,179),(1008,179),(1010,180),(1016,181),(1017,182),(1020,182),(1022,183),(1026,184),(1032,185),(1036,185),(1046,186),(1048,187)]
theorem s74_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_3 := by
  have sub : caps74_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps74_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job74 s74_3 rfl (by decide +kernel) (by decide +kernel)
def s74_4 := job74.block.steps[4]'(by decide +kernel)
def caps74_4 : List (ℕ×ℕ) := [(930,166),(932,167),(936,168),(942,169),(952,170),(956,171),(960,171),(963,172),(966,172),(967,173),(968,173),(970,174),(974,174),(976,174),(978,175),(980,175),(981,176),(985,176),(989,176),(990,176),(992,177),(996,178),(998,178),(1000,179),(1004,179),(1007,179),(1008,179),(1011,181)]
theorem s74_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_4 := by
  have sub : caps74_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps74_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job74 s74_4 rfl (by decide +kernel) (by decide +kernel)
def s74_5 := job74.block.steps[5]'(by decide +kernel)
def caps74_5 : List (ℕ×ℕ) := [(923,166),(926,166),(930,166),(932,167),(933,168),(936,168),(937,169),(940,169),(942,169),(944,170),(947,170),(951,170),(952,170),(954,171),(958,171),(960,171),(961,172),(965,172),(968,173),(969,174),(972,174),(976,174)]
theorem s74_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_5 := by
  have sub : caps74_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps74_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job74 s74_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid74 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job74.block.steps, PrimeHeightJob r job74 s := by
  intro s hs
  change s∈[s74_0,s74_1,s74_2,s74_3,s74_4,s74_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s74_0_paid pe
  · exact s74_1_paid pe
  · exact s74_2_paid pe
  · exact s74_3_paid pe
  · exact s74_4_paid pe
  · exact s74_5_paid pe
def s75_0 := job75.block.steps[0]'(by decide +kernel)
def caps75_0 : List (ℕ×ℕ) := [(900,162),(902,163),(908,164),(912,165),(916,166),(919,166),(922,166),(926,166),(929,166),(930,166),(932,167),(933,168),(936,168),(940,169),(942,169),(943,170),(947,170),(950,170),(952,170),(954,171),(957,171),(960,171),(961,172),(965,172),(966,172),(968,173)]
theorem s75_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_0 := by
  have sub : caps75_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps75_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job75 s75_0 rfl (by decide +kernel) (by decide +kernel)
def s75_1 := job75.block.steps[1]'(by decide +kernel)
def caps75_1 : List (ℕ×ℕ) := [(866,157),(872,158),(876,159),(886,160),(890,161),(900,162),(901,163),(902,163),(908,164),(912,165),(914,166),(928,166),(930,166),(942,169)]
theorem s75_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_1 := by
  have sub : caps75_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps75_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job75 s75_1 rfl (by decide +kernel) (by decide +kernel)
def s75_2 := job75.block.steps[2]'(by decide +kernel)
def caps75_2 : List (ℕ×ℕ) := [(838,152),(842,153),(848,154),(852,155),(860,156),(863,157),(866,157),(869,158),(872,158),(876,159),(879,160),(882,160),(885,160),(886,160),(889,161),(890,161),(892,162),(895,162),(898,162),(900,162),(902,163),(905,164),(908,164)]
theorem s75_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_2 := by
  have sub : caps75_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps75_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job75 s75_2 rfl (by decide +kernel) (by decide +kernel)
def s75_3 := job75.block.steps[3]'(by decide +kernel)
def caps75_3 : List (ℕ×ℕ) := [(810,147),(816,149),(818,150),(828,151),(838,152),(839,153),(842,153),(848,154),(851,155),(852,155),(860,156),(864,157),(872,158),(877,160)]
theorem s75_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_3 := by
  have sub : caps75_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps75_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job75 s75_3 rfl (by decide +kernel) (by decide +kernel)
def s75_4 := job75.block.steps[4]'(by decide +kernel)
def caps75_4 : List (ℕ×ℕ) := [(800,145),(801,146),(804,146),(806,146),(807,147),(810,147),(812,148),(813,149),(815,149),(816,149),(818,150),(821,151),(824,151),(828,151),(831,152),(834,152),(837,152),(838,152),(840,153),(843,154),(846,154)]
theorem s75_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_4 := by
  have sub : caps75_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps75_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job75 s75_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid75 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job75.block.steps, PrimeHeightJob r job75 s := by
  intro s hs
  change s∈[s75_0,s75_1,s75_2,s75_3,s75_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s75_0_paid pe
  · exact s75_1_paid pe
  · exact s75_2_paid pe
  · exact s75_3_paid pe
  · exact s75_4_paid pe
def s76_0 := job76.block.steps[0]'(by decide +kernel)
def caps76_0 : List (ℕ×ℕ) := [(788,143),(792,144),(794,145),(806,146),(812,148),(816,149),(818,150),(828,151),(830,152)]
theorem s76_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_0 := by
  have sub : caps76_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps76_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job76 s76_0 rfl (by decide +kernel) (by decide +kernel)
def s76_1 := job76.block.steps[1]'(by decide +kernel)
def caps76_1 : List (ℕ×ℕ) := [(750,137),(756,138),(762,139),(768,140),(770,141),(773,142),(776,142),(779,143),(781,143),(784,143),(787,143),(788,143),(790,144),(792,144),(793,145),(796,145),(799,145),(800,145),(801,146),(804,146),(807,147),(810,147),(813,149),(816,149)]
theorem s76_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_1 := by
  have sub : caps76_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps76_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job76 s76_1 rfl (by decide +kernel) (by decide +kernel)
def s76_2 := job76.block.steps[2]'(by decide +kernel)
def caps76_2 : List (ℕ×ℕ) := [(726,133),(732,134),(738,135),(744,136),(750,137),(754,138),(756,138),(762,139),(765,140),(768,140),(770,141),(776,142),(788,143)]
theorem s76_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_2 := by
  have sub : caps76_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps76_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job76 s76_2 rfl (by decide +kernel) (by decide +kernel)
def s76_3 := job76.block.steps[3]'(by decide +kernel)
def caps76_3 : List (ℕ×ℕ) := [(702,129),(708,130),(714,131),(720,132),(723,133),(725,133),(726,133),(728,134),(730,134),(732,134),(733,135),(736,135),(738,135),(741,136),(744,136),(746,137),(749,137),(750,137),(752,138),(754,138),(756,138),(757,139),(760,139)]
theorem s76_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_3 := by
  have sub : caps76_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps76_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job76 s76_3 rfl (by decide +kernel) (by decide +kernel)
def s76_4 := job76.block.steps[4]'(by decide +kernel)
def caps76_4 : List (ℕ×ℕ) := [(678,125),(680,126),(686,127),(692,128),(695,129),(697,129),(700,129),(702,129),(705,130),(707,130),(708,130),(710,131),(713,131),(714,131),(715,132),(718,132),(720,132),(723,133),(725,133),(726,133),(728,134),(731,134),(732,134),(733,135)]
theorem s76_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_4 := by
  have sub : caps76_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps76_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job76 s76_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid76 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job76.block.steps, PrimeHeightJob r job76 s := by
  intro s hs
  change s∈[s76_0,s76_1,s76_2,s76_3,s76_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s76_0_paid pe
  · exact s76_1_paid pe
  · exact s76_2_paid pe
  · exact s76_3_paid pe
  · exact s76_4_paid pe
def s77_0 := job77.block.steps[0]'(by decide +kernel)
def caps77_0 : List (ℕ×ℕ) := [(674,125),(676,125),(679,126),(680,126),(681,127),(684,127),(686,127),(689,128),(691,128),(692,128),(694,129),(696,129),(698,129),(701,129),(702,129),(703,130),(706,130),(708,130),(711,131)]
theorem s77_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_0 := by
  have sub : caps77_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps77_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job77 s77_0 rfl (by decide +kernel) (by decide +kernel)
def s77_1 := job77.block.steps[1]'(by decide +kernel)
def caps77_1 : List (ℕ×ℕ) := [(656,121),(660,122),(662,123),(672,124),(678,125),(680,126),(686,127),(688,128),(692,128),(697,129),(702,129),(707,130)]
theorem s77_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_1 := by
  have sub : caps77_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps77_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job77 s77_1 rfl (by decide +kernel) (by decide +kernel)
def s77_2 := job77.block.steps[2]'(by decide +kernel)
theorem s77_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_2 := by
  have src := PackedWheel218All.paid (77,2) (by decide +kernel) PackedActualS8Row218.job77 (PackedActualS8Row218.job77.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s77_3 := job77.block.steps[3]'(by decide +kernel)
def caps77_3 : List (ℕ×ℕ) := [(608,113),(612,114),(620,115),(625,116),(627,116),(629,116),(630,116),(632,117),(634,117),(636,118),(638,118),(640,118),(642,118),(643,119),(645,119),(647,119),(650,120),(652,121),(654,121),(656,121),(659,122)]
theorem s77_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_3 := by
  have sub : caps77_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps77_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job77 s77_3 rfl (by decide +kernel) (by decide +kernel)
def s77_4 := job77.block.steps[4]'(by decide +kernel)
def caps77_4 : List (ℕ×ℕ) := [(586,109),(594,110),(596,111),(600,112),(608,113),(610,114),(612,114),(618,115),(620,115),(627,116),(630,116),(636,118)]
theorem s77_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_4 := by
  have sub : caps77_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps77_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job77 s77_4 rfl (by decide +kernel) (by decide +kernel)
def s77_5 := job77.block.steps[5]'(by decide +kernel)
def caps77_5 : List (ℕ×ℕ) := [(582,109),(584,109),(586,109),(588,110),(590,110),(592,110),(594,110),(596,111),(599,112),(600,112),(601,113),(603,113),(605,113),(607,113),(608,113),(609,114),(611,114),(612,114),(613,115)]
theorem s77_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_5 := by
  have sub : caps77_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps77_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job77 s77_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid77 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job77.block.steps, PrimeHeightJob r job77 s := by
  intro s hs
  change s∈[s77_0,s77_1,s77_2,s77_3,s77_4,s77_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s77_0_paid pe
  · exact s77_1_paid pe
  · exact s77_2_paid pe
  · exact s77_3_paid pe
  · exact s77_4_paid pe
  · exact s77_5_paid pe
def s78_0 := job78.block.steps[0]'(by decide +kernel)
def caps78_0 : List (ℕ×ℕ) := [(566,107),(576,108),(578,109),(580,109),(582,109),(584,109),(586,109),(588,110),(591,110),(593,110),(594,110),(595,111),(596,111),(597,112),(599,112),(600,112),(601,113),(603,113),(605,113),(607,113),(608,113),(609,114)]
theorem s78_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_0 := by
  have sub : caps78_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps78_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job78 s78_0 rfl (by decide +kernel) (by decide +kernel)
def s78_1 := job78.block.steps[1]'(by decide +kernel)
def caps78_1 : List (ℕ×ℕ) := [(552,103),(554,104),(560,105),(562,106),(564,106),(566,107),(568,108),(570,108),(572,108),(574,108),(576,108),(578,109),(580,109),(582,109),(584,109),(586,109),(588,110),(590,110),(592,110)]
theorem s78_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_1 := by
  have sub : caps78_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps78_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job78 s78_1 rfl (by decide +kernel) (by decide +kernel)
def s78_2 := job78.block.steps[2]'(by decide +kernel)
theorem s78_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_2 := by
  have src := PackedWheel218All.paid (78,2) (by decide +kernel) PackedActualS8Row218.job78 (PackedActualS8Row218.job78.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s78_3 := job78.block.steps[3]'(by decide +kernel)
def caps78_3 : List (ℕ×ℕ) := [(510,96),(516,97),(518,98),(523,99),(524,99),(525,100),(527,100),(529,100),(531,100),(532,100),(534,100),(536,101),(538,101),(540,101),(542,102),(543,102),(545,102),(546,102),(547,103),(549,103),(551,103)]
theorem s78_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_3 := by
  have sub : caps78_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps78_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job78 s78_3 rfl (by decide +kernel) (by decide +kernel)
def s78_4 := job78.block.steps[4]'(by decide +kernel)
theorem s78_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_4 := by
  have src := PackedWheel218All.paid (78,4) (by decide +kernel) PackedActualS8Row218.job78 (PackedActualS8Row218.job78.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid78 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job78.block.steps, PrimeHeightJob r job78 s := by
  intro s hs
  change s∈[s78_0,s78_1,s78_2,s78_3,s78_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s78_0_paid pe
  · exact s78_1_paid pe
  · exact s78_2_paid pe
  · exact s78_3_paid pe
  · exact s78_4_paid pe
def s79_0 := job79.block.steps[0]'(by decide +kernel)
def caps79_0 : List (ℕ×ℕ) := [(492,93),(501,94),(504,94),(506,95),(508,96),(510,96),(515,97),(516,97),(518,98),(522,99)]
theorem s79_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_0 := by
  have sub : caps79_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps79_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job79 s79_0 rfl (by decide +kernel) (by decide +kernel)
def s79_1 := job79.block.steps[1]'(by decide +kernel)
def caps79_1 : List (ℕ×ℕ) := [(476,90),(480,91),(482,92),(488,93),(489,93),(491,93),(492,93),(493,94),(494,94),(496,94),(498,94),(499,94),(501,94),(503,94),(504,94),(506,95),(508,96),(510,96),(511,97),(513,97)]
theorem s79_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_1 := by
  have sub : caps79_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps79_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job79 s79_1 rfl (by decide +kernel) (by decide +kernel)
def s79_2 := job79.block.steps[2]'(by decide +kernel)
def caps79_2 : List (ℕ×ℕ) := [(462,88),(470,89),(471,90),(472,90),(474,90),(475,90),(476,90),(477,91),(479,91),(480,91),(482,92),(484,93),(485,93),(487,93),(488,93),(490,93),(492,93),(493,94),(495,94)]
theorem s79_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_2 := by
  have sub : caps79_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps79_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job79 s79_2 rfl (by decide +kernel) (by decide +kernel)
def s79_3 := job79.block.steps[3]'(by decide +kernel)
def caps79_3 : List (ℕ×ℕ) := [(446,85),(450,86),(452,87),(454,88),(456,88),(457,88),(459,88),(460,88),(462,88),(464,89),(465,89),(467,89),(468,89),(470,89),(471,90),(473,90),(474,90),(476,90),(478,91)]
theorem s79_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_3 := by
  have sub : caps79_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps79_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job79 s79_3 rfl (by decide +kernel) (by decide +kernel)
def s79_4 := job79.block.steps[4]'(by decide +kernel)
theorem s79_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_4 := by
  have src := PackedWheel218All.paid (79,4) (by decide +kernel) PackedActualS8Row218.job79 (PackedActualS8Row218.job79.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid79 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job79.block.steps, PrimeHeightJob r job79 s := by
  intro s hs
  change s∈[s79_0,s79_1,s79_2,s79_3,s79_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s79_0_paid pe
  · exact s79_1_paid pe
  · exact s79_2_paid pe
  · exact s79_3_paid pe
  · exact s79_4_paid pe
end
end ClosedCusp.Simplified293Row218.Point56

namespace ClosedCusp.Simplified293Row218
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point56Bank : Ledger.Prices r plan := by
  refine ⟨[72, 73, 74, 75, 76, 77, 78, 79],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job72=b := Option.some.inj atJob
    exact e ▸ Point56.paid72 pe
  rcases listed with rfl | listed
  · have e : job73=b := Option.some.inj atJob
    exact e ▸ Point56.paid73 pe
  rcases listed with rfl | listed
  · have e : job74=b := Option.some.inj atJob
    exact e ▸ Point56.paid74 pe
  rcases listed with rfl | listed
  · have e : job75=b := Option.some.inj atJob
    exact e ▸ Point56.paid75 pe
  rcases listed with rfl | listed
  · have e : job76=b := Option.some.inj atJob
    exact e ▸ Point56.paid76 pe
  rcases listed with rfl | listed
  · have e : job77=b := Option.some.inj atJob
    exact e ▸ Point56.paid77 pe
  rcases listed with rfl | listed
  · have e : job78=b := Option.some.inj atJob
    exact e ▸ Point56.paid78 pe
  subst j
  have e : job79=b := Option.some.inj atJob
  exact e ▸ Point56.paid79 pe
end
end ClosedCusp.Simplified293Row218

namespace ClosedCusp.Simplified293Row218.Point64
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s80_0 := job80.block.steps[0]'(by decide +kernel)
def caps80_0 : List (ℕ×ℕ) := [(426,81),(427,82),(429,82),(430,82),(432,82),(433,83),(434,83),(436,83),(437,83),(439,84),(440,84),(442,85),(443,85),(444,85),(446,85),(447,86)]
theorem s80_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_0 := by
  have sub : caps80_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps80_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job80 s80_0 rfl (by decide +kernel) (by decide +kernel)
def s80_1 := job80.block.steps[1]'(by decide +kernel)
def caps80_1 : List (ℕ×ℕ) := [(420,79),(422,80),(426,81),(427,82),(432,82),(433,83),(438,83),(439,84),(440,84),(445,85)]
theorem s80_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_1 := by
  have sub : caps80_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps80_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job80 s80_1 rfl (by decide +kernel) (by decide +kernel)
def s80_2 := job80.block.steps[2]'(by decide +kernel)
def caps80_2 : List (ℕ×ℕ) := [(398,77),(409,78),(410,78),(411,79),(413,79),(414,79),(415,79),(417,79),(418,79),(419,79),(420,79),(421,80),(422,80),(424,81),(425,81),(426,81),(428,82),(429,82)]
theorem s80_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_2 := by
  have sub : caps80_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps80_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job80 s80_2 rfl (by decide +kernel) (by decide +kernel)
def s80_3 := job80.block.steps[3]'(by decide +kernel)
theorem s80_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_3 := by
  have src := PackedWheel218All.paid (80,3) (by decide +kernel) PackedActualS8Row218.job80 (PackedActualS8Row218.job80.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s80_4 := job80.block.steps[4]'(by decide +kernel)
theorem s80_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_4 := by
  have src := PackedWheel218All.paid (80,4) (by decide +kernel) PackedActualS8Row218.job80 (PackedActualS8Row218.job80.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s80_5 := job80.block.steps[5]'(by decide +kernel)
def caps80_5 : List (ℕ×ℕ) := [(367,71),(369,71),(370,71),(371,71),(372,71),(373,72),(375,72),(376,72),(377,72),(378,72),(379,73),(380,73),(381,74),(382,74),(383,74),(384,74),(385,74)]
theorem s80_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_5 := by
  have sub : caps80_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps80_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job80 s80_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid80 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job80.block.steps, PrimeHeightJob r job80 s := by
  intro s hs
  change s∈[s80_0,s80_1,s80_2,s80_3,s80_4,s80_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s80_0_paid pe
  · exact s80_1_paid pe
  · exact s80_2_paid pe
  · exact s80_3_paid pe
  · exact s80_4_paid pe
  · exact s80_5_paid pe
def s81_0 := job81.block.steps[0]'(by decide +kernel)
def caps81_0 : List (ℕ×ℕ) := [(362,69),(366,70),(369,71),(372,71),(374,72),(378,72),(379,73),(380,73),(383,74)]
theorem s81_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_0 := by
  have sub : caps81_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps81_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job81 s81_0 rfl (by decide +kernel) (by decide +kernel)
def s81_1 := job81.block.steps[1]'(by decide +kernel)
def caps81_1 : List (ℕ×ℕ) := [(346,66),(350,67),(354,68),(355,69),(356,69),(357,69),(358,69),(359,69),(360,69),(361,69),(362,69),(363,70),(364,70),(365,70),(366,70),(367,71),(368,71),(370,71),(371,71),(372,71)]
theorem s81_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_1 := by
  have sub : caps81_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps81_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job81 s81_1 rfl (by decide +kernel) (by decide +kernel)
def s81_2 := job81.block.steps[2]'(by decide +kernel)
def caps81_2 : List (ℕ×ℕ) := [(330,64),(336,65),(342,66),(343,66),(344,66),(346,66),(347,67),(348,67),(349,67),(350,67),(351,68),(352,68),(353,68),(354,68),(356,69),(357,69),(358,69),(359,69)]
theorem s81_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_2 := by
  have sub : caps81_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps81_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job81 s81_2 rfl (by decide +kernel) (by decide +kernel)
def s81_3 := job81.block.steps[3]'(by decide +kernel)
def caps81_3 : List (ℕ×ℕ) := [(324,63),(330,64),(331,65),(332,65),(334,65),(335,65),(336,65),(337,66),(338,66),(339,66),(340,66),(341,66),(342,66),(343,66),(344,66),(345,66),(346,66)]
theorem s81_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_3 := by
  have sub : caps81_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps81_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job81 s81_3 rfl (by decide +kernel) (by decide +kernel)
def s81_4 := job81.block.steps[4]'(by decide +kernel)
def caps81_4 : List (ℕ×ℕ) := [(318,62),(319,63),(320,63),(321,63),(322,63),(323,63),(324,63),(325,64),(326,64),(327,64),(328,64),(329,64),(330,64),(331,65),(332,65),(333,65),(334,65)]
theorem s81_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_4 := by
  have sub : caps81_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps81_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job81 s81_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid81 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job81.block.steps, PrimeHeightJob r job81 s := by
  intro s hs
  change s∈[s81_0,s81_1,s81_2,s81_3,s81_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s81_0_paid pe
  · exact s81_1_paid pe
  · exact s81_2_paid pe
  · exact s81_3_paid pe
  · exact s81_4_paid pe
def s82_0 := job82.block.steps[0]'(by decide +kernel)
def caps82_0 : List (ℕ×ℕ) := [(310,61),(314,62),(315,62),(316,62),(317,62),(318,62),(319,63),(320,63),(321,63),(322,63),(323,63),(324,63),(325,64),(326,64),(327,64),(328,64),(329,64)]
theorem s82_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_0 := by
  have sub : caps82_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps82_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job82 s82_0 rfl (by decide +kernel) (by decide +kernel)
def s82_1 := job82.block.steps[1]'(by decide +kernel)
def caps82_1 : List (ℕ×ℕ) := [(300,59),(304,60),(308,61),(309,61),(310,61),(311,62),(312,62),(313,62),(314,62),(315,62),(316,62),(317,62),(318,62),(319,63),(320,63),(321,63),(322,63)]
theorem s82_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_1 := by
  have sub : caps82_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps82_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job82 s82_1 rfl (by decide +kernel) (by decide +kernel)
def s82_2 := job82.block.steps[2]'(by decide +kernel)
def caps82_2 : List (ℕ×ℕ) := [(288,57),(296,58),(300,59),(304,60),(307,61),(310,61),(311,62)]
theorem s82_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_2 := by
  have sub : caps82_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps82_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job82 s82_2 rfl (by decide +kernel) (by decide +kernel)
def s82_3 := job82.block.steps[3]'(by decide +kernel)
def caps82_3 : List (ℕ×ℕ) := [(278,56),(287,57),(288,57),(289,58),(290,58),(291,58),(292,58),(293,58),(294,58),(295,58),(296,58),(297,59),(298,59),(299,59),(300,59)]
theorem s82_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_3 := by
  have sub : caps82_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps82_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job82 s82_3 rfl (by decide +kernel) (by decide +kernel)
def s82_4 := job82.block.steps[4]'(by decide +kernel)
def caps82_4 : List (ℕ×ℕ) := [(272,55),(277,56),(278,56),(279,57),(280,57),(281,57),(282,57),(283,57),(284,57),(285,57),(286,57),(287,57),(288,57),(289,58),(290,58)]
theorem s82_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_4 := by
  have sub : caps82_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps82_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job82 s82_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid82 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job82.block.steps, PrimeHeightJob r job82 s := by
  intro s hs
  change s∈[s82_0,s82_1,s82_2,s82_3,s82_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s82_0_paid pe
  · exact s82_1_paid pe
  · exact s82_2_paid pe
  · exact s82_3_paid pe
  · exact s82_4_paid pe
def s83_0 := job83.block.steps[0]'(by decide +kernel)
def caps83_0 : List (ℕ×ℕ) := [(269,54),(270,54),(271,55),(272,55),(273,56),(274,56),(275,56),(276,56),(277,56),(278,56),(279,57),(280,57),(281,57),(282,57)]
theorem s83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_0 := by
  have sub : caps83_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps83_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_0 rfl (by decide +kernel) (by decide +kernel)
def s83_1 := job83.block.steps[1]'(by decide +kernel)
theorem s83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_1 := by
  have src := PackedWheel218All.paid (83,1) (by decide +kernel) PackedActualS8Row218.job83 (PackedActualS8Row218.job83.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s83_2 := job83.block.steps[2]'(by decide +kernel)
def caps83_2 : List (ℕ×ℕ) := [(252,51),(258,52),(259,52),(260,52),(261,53),(262,53),(263,53),(264,53),(265,53),(266,53),(267,54),(268,54),(269,54),(270,54)]
theorem s83_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_2 := by
  have sub : caps83_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps83_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_2 rfl (by decide +kernel) (by decide +kernel)
def s83_3 := job83.block.steps[3]'(by decide +kernel)
def caps83_3 : List (ℕ×ℕ) := [(242,49),(246,50),(249,51),(250,51),(251,51),(252,51),(253,52),(254,52),(255,52),(256,52),(257,52),(258,52),(259,52),(260,52)]
theorem s83_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_3 := by
  have sub : caps83_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps83_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_3 rfl (by decide +kernel) (by decide +kernel)
def s83_4 := job83.block.steps[4]'(by decide +kernel)
def caps83_4 : List (ℕ×ℕ) := [(240,48),(242,49),(245,50),(246,50),(248,51),(251,51)]
theorem s83_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_4 := by
  have sub : caps83_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps83_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job83 s83_4 rfl (by decide +kernel) (by decide +kernel)
def s83_5 := job83.block.steps[5]'(by decide +kernel)
def caps83_5 : List (ℕ×ℕ) := [(232,48),(233,48),(234,48),(235,48),(236,48),(237,48),(238,48),(239,48),(240,48),(241,49),(242,49)]
theorem s83_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_5 := by
  have sub : caps83_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps83_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job83 s83_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid83 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job83.block.steps, PrimeHeightJob r job83 s := by
  intro s hs
  change s∈[s83_0,s83_1,s83_2,s83_3,s83_4,s83_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s83_0_paid pe
  · exact s83_1_paid pe
  · exact s83_2_paid pe
  · exact s83_3_paid pe
  · exact s83_4_paid pe
  · exact s83_5_paid pe
def s84_0 := job84.block.steps[0]'(by decide +kernel)
def caps84_0 : List (ℕ×ℕ) := [(230,47),(231,48),(232,48),(233,48),(234,48),(235,48),(236,48),(237,48),(238,48),(239,48),(240,48),(241,49)]
theorem s84_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_0 := by
  have sub : caps84_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps84_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job84 s84_0 rfl (by decide +kernel) (by decide +kernel)
def s84_1 := job84.block.steps[1]'(by decide +kernel)
def caps84_1 : List (ℕ×ℕ) := [(218,46),(224,47),(225,47),(226,47),(227,47),(228,47),(229,47),(230,47),(231,48),(232,48),(233,48),(234,48)]
theorem s84_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_1 := by
  have sub : caps84_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps84_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job84 s84_1 rfl (by decide +kernel) (by decide +kernel)
def s84_2 := job84.block.steps[2]'(by decide +kernel)
theorem s84_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_2 := by
  have src := PackedWheel218All.paid (84,2) (by decide +kernel) PackedActualS8Row218.job84 (PackedActualS8Row218.job84.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s84_3 := job84.block.steps[3]'(by decide +kernel)
def caps84_3 : List (ℕ×ℕ) := [(209,43),(210,43),(211,44),(212,44),(213,45),(214,45),(215,45),(216,45),(217,46),(218,46)]
theorem s84_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_3 := by
  have sub : caps84_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps84_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job84 s84_3 rfl (by decide +kernel) (by decide +kernel)
def s84_4 := job84.block.steps[4]'(by decide +kernel)
def caps84_4 : List (ℕ×ℕ) := [(200,42),(201,43),(202,43),(203,43),(204,43),(205,43),(206,43),(207,43),(208,43),(209,43),(210,43)]
theorem s84_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_4 := by
  have sub : caps84_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps84_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job84 s84_4 rfl (by decide +kernel) (by decide +kernel)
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
def s85_0 := job85.block.steps[0]'(by decide +kernel)
def caps85_0 : List (ℕ×ℕ) := [(196,41),(198,42),(199,42),(200,42),(201,43),(202,43),(203,43),(204,43),(205,43),(206,43),(207,43)]
theorem s85_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_0 := by
  have sub : caps85_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_0 rfl (by decide +kernel) (by decide +kernel)
def s85_1 := job85.block.steps[1]'(by decide +kernel)
def caps85_1 : List (ℕ×ℕ) := [(188,40),(194,41),(195,41),(196,41),(197,42),(198,42),(199,42),(200,42),(201,43),(202,43),(203,43)]
theorem s85_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_1 := by
  have sub : caps85_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_1 rfl (by decide +kernel) (by decide +kernel)
def s85_2 := job85.block.steps[2]'(by decide +kernel)
theorem s85_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_2 := by
  have src := PackedWheel218All.paid (85,2) (by decide +kernel) PackedActualS8Row218.job85 (PackedActualS8Row218.job85.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s85_3 := job85.block.steps[3]'(by decide +kernel)
theorem s85_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_3 := by
  have src := PackedWheel218All.paid (85,3) (by decide +kernel) PackedActualS8Row218.job85 (PackedActualS8Row218.job85.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s85_4 := job85.block.steps[4]'(by decide +kernel)
def caps85_4 : List (ℕ×ℕ) := [(175,37),(176,37),(177,38),(178,38),(179,38),(180,38),(181,38),(182,38)]
theorem s85_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_4 := by
  have sub : caps85_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps85_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job85 s85_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid85 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job85.block.steps, PrimeHeightJob r job85 s := by
  intro s hs
  change s∈[s85_0,s85_1,s85_2,s85_3,s85_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s85_0_paid pe
  · exact s85_1_paid pe
  · exact s85_2_paid pe
  · exact s85_3_paid pe
  · exact s85_4_paid pe
def s86_0 := job86.block.steps[0]'(by decide +kernel)
def caps86_0 : List (ℕ×ℕ) := [(168,36),(170,37),(171,37),(172,37),(173,37),(174,37),(175,37),(176,37),(177,38)]
theorem s86_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_0 := by
  have sub : caps86_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job86 s86_0 rfl (by decide +kernel) (by decide +kernel)
def s86_1 := job86.block.steps[1]'(by decide +kernel)
def caps86_1 : List (ℕ×ℕ) := [(168,36),(169,37),(170,37),(171,37),(172,37),(173,37),(174,37),(175,37),(176,37)]
theorem s86_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_1 := by
  have sub : caps86_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job86 s86_1 rfl (by decide +kernel) (by decide +kernel)
def s86_2 := job86.block.steps[2]'(by decide +kernel)
def caps86_2 : List (ℕ×ℕ) := [(162,35),(163,36),(164,36),(165,36),(166,36),(167,36),(168,36),(169,37),(170,37)]
theorem s86_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_2 := by
  have sub : caps86_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job86 s86_2 rfl (by decide +kernel) (by decide +kernel)
def s86_3 := job86.block.steps[3]'(by decide +kernel)
theorem s86_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_3 := by
  have src := PackedWheel218All.paid (86,3) (by decide +kernel) PackedActualS8Row218.job86 (PackedActualS8Row218.job86.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s86_4 := job86.block.steps[4]'(by decide +kernel)
def caps86_4 : List (ℕ×ℕ) := [(146,31),(152,32),(153,33),(155,33),(156,33),(158,34)]
theorem s86_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_4 := by
  have sub : caps86_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job86 s86_4 rfl (by decide +kernel) (by decide +kernel)
def s86_5 := job86.block.steps[5]'(by decide +kernel)
def caps86_5 : List (ℕ×ℕ) := [(146,31),(147,32),(148,32),(149,32),(150,32),(151,32),(152,32)]
theorem s86_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_5 := by
  have sub : caps86_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps86_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job86 s86_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid86 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job86.block.steps, PrimeHeightJob r job86 s := by
  intro s hs
  change s∈[s86_0,s86_1,s86_2,s86_3,s86_4,s86_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s86_0_paid pe
  · exact s86_1_paid pe
  · exact s86_2_paid pe
  · exact s86_3_paid pe
  · exact s86_4_paid pe
  · exact s86_5_paid pe
def s87_0 := job87.block.steps[0]'(by decide +kernel)
def caps87_0 : List (ℕ×ℕ) := [(146,31),(147,32),(148,32),(149,32),(150,32),(151,32),(152,32)]
theorem s87_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_0 := by
  have sub : caps87_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job87 s87_0 rfl (by decide +kernel) (by decide +kernel)
def s87_1 := job87.block.steps[1]'(by decide +kernel)
def caps87_1 : List (ℕ×ℕ) := [(140,30),(141,31),(142,31),(143,31),(144,31),(145,31),(146,31),(147,32)]
theorem s87_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_1 := by
  have sub : caps87_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job87 s87_1 rfl (by decide +kernel) (by decide +kernel)
def s87_2 := job87.block.steps[2]'(by decide +kernel)
def caps87_2 : List (ℕ×ℕ) := [(136,29),(138,30),(139,30),(140,30),(141,31),(142,31)]
theorem s87_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_2 := by
  have sub : caps87_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job87 s87_2 rfl (by decide +kernel) (by decide +kernel)
def s87_3 := job87.block.steps[3]'(by decide +kernel)
def caps87_3 : List (ℕ×ℕ) := [(130,28),(132,29),(133,29),(134,29),(135,29),(136,29),(137,30)]
theorem s87_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_3 := by
  have sub : caps87_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps87_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job87 s87_3 rfl (by decide +kernel) (by decide +kernel)
def s87_4 := job87.block.steps[4]'(by decide +kernel)
theorem s87_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_4 := by
  have src := PackedWheel218All.paid (87,4) (by decide +kernel) PackedActualS8Row218.job87 (PackedActualS8Row218.job87.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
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
end
end ClosedCusp.Simplified293Row218.Point64

namespace ClosedCusp.Simplified293Row218
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point64Bank : Ledger.Prices r plan := by
  refine ⟨[80, 81, 82, 83, 84, 85, 86, 87],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job80=b := Option.some.inj atJob
    exact e ▸ Point64.paid80 pe
  rcases listed with rfl | listed
  · have e : job81=b := Option.some.inj atJob
    exact e ▸ Point64.paid81 pe
  rcases listed with rfl | listed
  · have e : job82=b := Option.some.inj atJob
    exact e ▸ Point64.paid82 pe
  rcases listed with rfl | listed
  · have e : job83=b := Option.some.inj atJob
    exact e ▸ Point64.paid83 pe
  rcases listed with rfl | listed
  · have e : job84=b := Option.some.inj atJob
    exact e ▸ Point64.paid84 pe
  rcases listed with rfl | listed
  · have e : job85=b := Option.some.inj atJob
    exact e ▸ Point64.paid85 pe
  rcases listed with rfl | listed
  · have e : job86=b := Option.some.inj atJob
    exact e ▸ Point64.paid86 pe
  subst j
  have e : job87=b := Option.some.inj atJob
  exact e ▸ Point64.paid87 pe
end
end ClosedCusp.Simplified293Row218

namespace ClosedCusp.Simplified293Row218.Point72
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s88_0 := job88.block.steps[0]'(by decide +kernel)
def caps88_0 : List (ℕ×ℕ) := [(125,27),(126,27),(127,28),(128,28),(129,28),(130,28)]
theorem s88_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_0 := by
  have sub : caps88_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job88 s88_0 rfl (by decide +kernel) (by decide +kernel)
def s88_1 := job88.block.steps[1]'(by decide +kernel)
def caps88_1 : List (ℕ×ℕ) := [(120,26),(123,27),(124,27),(125,27),(126,27),(127,28),(128,28)]
theorem s88_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_1 := by
  have sub : caps88_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job88 s88_1 rfl (by decide +kernel) (by decide +kernel)
def s88_2 := job88.block.steps[2]'(by decide +kernel)
def caps88_2 : List (ℕ×ℕ) := [(114,25),(119,26),(120,26),(121,27),(122,27),(123,27)]
theorem s88_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_2 := by
  have sub : caps88_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps88_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job88 s88_2 rfl (by decide +kernel) (by decide +kernel)
def s88_3 := job88.block.steps[3]'(by decide +kernel)
theorem s88_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_3 := by
  have src := PackedWheel218All.paid (88,3) (by decide +kernel) PackedActualS8Row218.job88 (PackedActualS8Row218.job88.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s88_4 := job88.block.steps[4]'(by decide +kernel)
theorem s88_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_4 := by
  have src := PackedWheel218All.paid (88,4) (by decide +kernel) PackedActualS8Row218.job88 (PackedActualS8Row218.job88.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid88 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job88.block.steps, PrimeHeightJob r job88 s := by
  intro s hs
  change s∈[s88_0,s88_1,s88_2,s88_3,s88_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s88_0_paid pe
  · exact s88_1_paid pe
  · exact s88_2_paid pe
  · exact s88_3_paid pe
  · exact s88_4_paid pe
def s89_0 := job89.block.steps[0]'(by decide +kernel)
def caps89_0 : List (ℕ×ℕ) := [(108,24),(110,24),(111,25),(112,25)]
theorem s89_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_0 := by
  have sub : caps89_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job89 s89_0 rfl (by decide +kernel) (by decide +kernel)
def s89_1 := job89.block.steps[1]'(by decide +kernel)
def caps89_1 : List (ℕ×ℕ) := [(107,24),(108,24),(109,24),(110,24),(111,25)]
theorem s89_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_1 := by
  have sub : caps89_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_1 rfl (by decide +kernel) (by decide +kernel)
def s89_2 := job89.block.steps[2]'(by decide +kernel)
def caps89_2 : List (ℕ×ℕ) := [(100,23),(103,24),(104,24),(105,24),(106,24),(107,24)]
theorem s89_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_2 := by
  have sub : caps89_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_2 rfl (by decide +kernel) (by decide +kernel)
def s89_3 := job89.block.steps[3]'(by decide +kernel)
def caps89_3 : List (ℕ×ℕ) := [(99,23),(100,23),(101,24),(102,24),(103,24)]
theorem s89_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_3 := by
  have sub : caps89_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_3 rfl (by decide +kernel) (by decide +kernel)
def s89_4 := job89.block.steps[4]'(by decide +kernel)
def caps89_4 : List (ℕ×ℕ) := [(94,22),(96,23),(97,23),(98,23),(99,23)]
theorem s89_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_4 := by
  have sub : caps89_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_4 rfl (by decide +kernel) (by decide +kernel)
def s89_5 := job89.block.steps[5]'(by decide +kernel)
def caps89_5 : List (ℕ×ℕ) := [(93,22),(94,22),(95,23),(96,23)]
theorem s89_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_5 := by
  have sub : caps89_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps89_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job89 s89_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid89 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job89.block.steps, PrimeHeightJob r job89 s := by
  intro s hs
  change s∈[s89_0,s89_1,s89_2,s89_3,s89_4,s89_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s89_0_paid pe
  · exact s89_1_paid pe
  · exact s89_2_paid pe
  · exact s89_3_paid pe
  · exact s89_4_paid pe
  · exact s89_5_paid pe
def s90_0 := job90.block.steps[0]'(by decide +kernel)
theorem s90_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_0 := by
  have src := PackedWheel218All.paid (90,0) (by decide +kernel) PackedActualS8Row218.job90 (PackedActualS8Row218.job90.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s90_1 := job90.block.steps[1]'(by decide +kernel)
def caps90_1 : List (ℕ×ℕ) := [(90,21),(91,22),(92,22),(93,22)]
theorem s90_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_1 := by
  have sub : caps90_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job90 s90_1 rfl (by decide +kernel) (by decide +kernel)
def s90_2 := job90.block.steps[2]'(by decide +kernel)
def caps90_2 : List (ℕ×ℕ) := [(84,20),(86,21),(87,21),(88,21),(89,21)]
theorem s90_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_2 := by
  have sub : caps90_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job90 s90_2 rfl (by decide +kernel) (by decide +kernel)
def s90_3 := job90.block.steps[3]'(by decide +kernel)
def caps90_3 : List (ℕ×ℕ) := [(84,20),(85,21),(86,21)]
theorem s90_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_3 := by
  have sub : caps90_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job90 s90_3 rfl (by decide +kernel) (by decide +kernel)
def s90_4 := job90.block.steps[4]'(by decide +kernel)
def caps90_4 : List (ℕ×ℕ) := [(80,19),(81,20),(82,20),(83,20)]
theorem s90_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_4 := by
  have sub : caps90_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps90_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job90 s90_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid90 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job90.block.steps, PrimeHeightJob r job90 s := by
  intro s hs
  change s∈[s90_0,s90_1,s90_2,s90_3,s90_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s90_0_paid pe
  · exact s90_1_paid pe
  · exact s90_2_paid pe
  · exact s90_3_paid pe
  · exact s90_4_paid pe
def s91_0 := job91.block.steps[0]'(by decide +kernel)
def caps91_0 : List (ℕ×ℕ) := [(80,19),(81,20),(82,20)]
theorem s91_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_0 := by
  have sub : caps91_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_0 rfl (by decide +kernel) (by decide +kernel)
def s91_1 := job91.block.steps[1]'(by decide +kernel)
def caps91_1 : List (ℕ×ℕ) := [(76,18),(78,19),(79,19),(80,19)]
theorem s91_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_1 := by
  have sub : caps91_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job91 s91_1 rfl (by decide +kernel) (by decide +kernel)
def s91_2 := job91.block.steps[2]'(by decide +kernel)
def caps91_2 : List (ℕ×ℕ) := [(75,18),(76,18),(77,19),(78,19)]
theorem s91_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_2 := by
  have sub : caps91_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_2 rfl (by decide +kernel) (by decide +kernel)
def s91_3 := job91.block.steps[3]'(by decide +kernel)
def caps91_3 : List (ℕ×ℕ) := [(70,17),(72,18),(73,18),(74,18),(75,18)]
theorem s91_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_3 := by
  have sub : caps91_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job91 s91_3 rfl (by decide +kernel) (by decide +kernel)
def s91_4 := job91.block.steps[4]'(by decide +kernel)
def caps91_4 : List (ℕ×ℕ) := [(70,17),(71,18),(72,18)]
theorem s91_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_4 := by
  have sub : caps91_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps91_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_4 rfl (by decide +kernel) (by decide +kernel)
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
def s92_0 := job92.block.steps[0]'(by decide +kernel)
def caps92_0 : List (ℕ×ℕ) := [(68,17),(69,17),(70,17)]
theorem s92_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_0 := by
  have sub : caps92_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_0 rfl (by decide +kernel) (by decide +kernel)
def s92_1 := job92.block.steps[1]'(by decide +kernel)
def caps92_1 : List (ℕ×ℕ) := [(66,16),(67,17),(68,17),(69,17),(70,17)]
theorem s92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_1 := by
  have sub : caps92_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_1 rfl (by decide +kernel) (by decide +kernel)
def s92_2 := job92.block.steps[2]'(by decide +kernel)
def caps92_2 : List (ℕ×ℕ) := [(66,16),(67,17)]
theorem s92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_2 := by
  have sub : caps92_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_2 rfl (by decide +kernel) (by decide +kernel)
def s92_3 := job92.block.steps[3]'(by decide +kernel)
def caps92_3 : List (ℕ×ℕ) := [(63,16),(64,16),(65,16)]
theorem s92_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_3 := by
  have sub : caps92_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_3 rfl (by decide +kernel) (by decide +kernel)
def s92_4 := job92.block.steps[4]'(by decide +kernel)
def caps92_4 : List (ℕ×ℕ) := [(60,15),(61,16),(62,16),(63,16)]
theorem s92_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_4 := by
  have sub : caps92_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_4 rfl (by decide +kernel) (by decide +kernel)
def s92_5 := job92.block.steps[5]'(by decide +kernel)
def caps92_5 : List (ℕ×ℕ) := [(59,15),(60,15)]
theorem s92_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_5 := by
  have sub : caps92_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps92_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job92 s92_5 rfl (by decide +kernel) (by decide +kernel)
theorem paid92 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job92.block.steps, PrimeHeightJob r job92 s := by
  intro s hs
  change s∈[s92_0,s92_1,s92_2,s92_3,s92_4,s92_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s92_0_paid pe
  · exact s92_1_paid pe
  · exact s92_2_paid pe
  · exact s92_3_paid pe
  · exact s92_4_paid pe
  · exact s92_5_paid pe
def s93_0 := job93.block.steps[0]'(by decide +kernel)
def caps93_0 : List (ℕ×ℕ) := [(59,15),(60,15)]
theorem s93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_0 := by
  have sub : caps93_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_0 rfl (by decide +kernel) (by decide +kernel)
def s93_1 := job93.block.steps[1]'(by decide +kernel)
def caps93_1 : List (ℕ×ℕ) := [(56,14),(57,15),(58,15)]
theorem s93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_1 := by
  have sub : caps93_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job93 s93_1 rfl (by decide +kernel) (by decide +kernel)
def s93_2 := job93.block.steps[2]'(by decide +kernel)
def caps93_2 : List (ℕ×ℕ) := [(55,14),(56,14)]
theorem s93_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_2 := by
  have sub : caps93_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_2 rfl (by decide +kernel) (by decide +kernel)
def s93_3 := job93.block.steps[3]'(by decide +kernel)
def caps93_3 : List (ℕ×ℕ) := [(53,14),(54,14)]
theorem s93_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_3 := by
  have sub : caps93_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_3 rfl (by decide +kernel) (by decide +kernel)
def s93_4 := job93.block.steps[4]'(by decide +kernel)
def caps93_4 : List (ℕ×ℕ) := [(50,13),(51,14),(52,14)]
theorem s93_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_4 := by
  have sub : caps93_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps93_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job93 s93_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid93 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job93.block.steps, PrimeHeightJob r job93 s := by
  intro s hs
  change s∈[s93_0,s93_1,s93_2,s93_3,s93_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s93_0_paid pe
  · exact s93_1_paid pe
  · exact s93_2_paid pe
  · exact s93_3_paid pe
  · exact s93_4_paid pe
def s94_0 := job94.block.steps[0]'(by decide +kernel)
def caps94_0 : List (ℕ×ℕ) := [(50,13),(51,14),(52,14)]
theorem s94_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_0 := by
  have sub : caps94_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job94 s94_0 rfl (by decide +kernel) (by decide +kernel)
def s94_1 := job94.block.steps[1]'(by decide +kernel)
def caps94_1 : List (ℕ×ℕ) := [(49,13),(50,13),(51,14)]
theorem s94_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_1 := by
  have sub : caps94_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job94 s94_1 rfl (by decide +kernel) (by decide +kernel)
def s94_2 := job94.block.steps[2]'(by decide +kernel)
def caps94_2 : List (ℕ×ℕ) := [(48,12),(49,13)]
theorem s94_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_2 := by
  have sub : caps94_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job94 s94_2 rfl (by decide +kernel) (by decide +kernel)
def s94_3 := job94.block.steps[3]'(by decide +kernel)
def caps94_3 : List (ℕ×ℕ) := [(46,12),(47,12)]
theorem s94_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_3 := by
  have sub : caps94_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job94 s94_3 rfl (by decide +kernel) (by decide +kernel)
def s94_4 := job94.block.steps[4]'(by decide +kernel)
def caps94_4 : List (ℕ×ℕ) := [(44,12),(45,12),(46,12)]
theorem s94_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_4 := by
  have sub : caps94_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps94_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job94 s94_4 rfl (by decide +kernel) (by decide +kernel)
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
def s95_0 := job95.block.steps[0]'(by decide +kernel)
def caps95_0 : List (ℕ×ℕ) := [(43,12),(44,12),(45,12)]
theorem s95_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_0 := by
  have sub : caps95_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_0 rfl (by decide +kernel) (by decide +kernel)
def s95_1 := job95.block.steps[1]'(by decide +kernel)
def caps95_1 : List (ℕ×ℕ) := [(42,11),(43,12),(44,12)]
theorem s95_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_1 := by
  have sub : caps95_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job95 s95_1 rfl (by decide +kernel) (by decide +kernel)
def s95_2 := job95.block.steps[2]'(by decide +kernel)
def caps95_2 : List (ℕ×ℕ) := [(41,11),(42,11)]
theorem s95_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_2 := by
  have sub : caps95_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_2 rfl (by decide +kernel) (by decide +kernel)
def s95_3 := job95.block.steps[3]'(by decide +kernel)
def caps95_3 : List (ℕ×ℕ) := [(40,11),(41,11)]
theorem s95_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_3 := by
  have sub : caps95_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_3 rfl (by decide +kernel) (by decide +kernel)
def s95_4 := job95.block.steps[4]'(by decide +kernel)
def caps95_4 : List (ℕ×ℕ) := [(38,11),(39,11),(40,11)]
theorem s95_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_4 := by
  have sub : caps95_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps95_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job95 s95_4 rfl (by decide +kernel) (by decide +kernel)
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
end
end ClosedCusp.Simplified293Row218.Point72

namespace ClosedCusp.Simplified293Row218
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point72Bank : Ledger.Prices r plan := by
  refine ⟨[88, 89, 90, 91, 92, 93, 94, 95],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job88=b := Option.some.inj atJob
    exact e ▸ Point72.paid88 pe
  rcases listed with rfl | listed
  · have e : job89=b := Option.some.inj atJob
    exact e ▸ Point72.paid89 pe
  rcases listed with rfl | listed
  · have e : job90=b := Option.some.inj atJob
    exact e ▸ Point72.paid90 pe
  rcases listed with rfl | listed
  · have e : job91=b := Option.some.inj atJob
    exact e ▸ Point72.paid91 pe
  rcases listed with rfl | listed
  · have e : job92=b := Option.some.inj atJob
    exact e ▸ Point72.paid92 pe
  rcases listed with rfl | listed
  · have e : job93=b := Option.some.inj atJob
    exact e ▸ Point72.paid93 pe
  rcases listed with rfl | listed
  · have e : job94=b := Option.some.inj atJob
    exact e ▸ Point72.paid94 pe
  subst j
  have e : job95=b := Option.some.inj atJob
  exact e ▸ Point72.paid95 pe
end
end ClosedCusp.Simplified293Row218

namespace ClosedCusp.Simplified293Row218.Point80
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s96_0 := job96.block.steps[0]'(by decide +kernel)
def caps96_0 : List (ℕ×ℕ) := [(37,11),(38,11)]
theorem s96_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_0 := by
  have sub : caps96_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_0 rfl (by decide +kernel) (by decide +kernel)
def s96_1 := job96.block.steps[1]'(by decide +kernel)
def caps96_1 : List (ℕ×ℕ) := [(36,10),(37,11),(38,11)]
theorem s96_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_1 := by
  have sub : caps96_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_1 rfl (by decide +kernel) (by decide +kernel)
def s96_2 := job96.block.steps[2]'(by decide +kernel)
def caps96_2 : List (ℕ×ℕ) := [(36,10),(37,11)]
theorem s96_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_2 := by
  have sub : caps96_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job96 s96_2 rfl (by decide +kernel) (by decide +kernel)
def s96_3 := job96.block.steps[3]'(by decide +kernel)
def caps96_3 : List (ℕ×ℕ) := [(35,10),(36,10)]
theorem s96_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_3 := by
  have sub : caps96_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_3 rfl (by decide +kernel) (by decide +kernel)
def s96_4 := job96.block.steps[4]'(by decide +kernel)
def caps96_4 : List (ℕ×ℕ) := [(32,9),(33,10),(34,10)]
theorem s96_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_4 := by
  have sub : caps96_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_4 rfl (by decide +kernel) (by decide +kernel)
def s96_5 := job96.block.steps[5]'(by decide +kernel)
def caps96_5 : List (ℕ×ℕ) := [(32,9),(33,10)]
theorem s96_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_5 := by
  have sub : caps96_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps96_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job96 s96_5 rfl (by decide +kernel) (by decide +kernel)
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
def s97_0 := job97.block.steps[0]'(by decide +kernel)
def caps97_0 : List (ℕ×ℕ) := [(32,9),(33,10)]
theorem s97_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_0 := by
  have sub : caps97_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job97 s97_0 rfl (by decide +kernel) (by decide +kernel)
def s97_1 := job97.block.steps[1]'(by decide +kernel)
def caps97_1 : List (ℕ×ℕ) := [(30,8),(31,9),(32,9)]
theorem s97_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_1 := by
  have sub : caps97_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job97 s97_1 rfl (by decide +kernel) (by decide +kernel)
def s97_2 := job97.block.steps[2]'(by decide +kernel)
def caps97_2 : List (ℕ×ℕ) := [(30,8),(31,9)]
theorem s97_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_2 := by
  have sub : caps97_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job97 s97_2 rfl (by decide +kernel) (by decide +kernel)
def s97_3 := job97.block.steps[3]'(by decide +kernel)
def caps97_3 : List (ℕ×ℕ) := [(29,8),(30,8)]
theorem s97_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_3 := by
  have sub : caps97_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job97 s97_3 rfl (by decide +kernel) (by decide +kernel)
def s97_4 := job97.block.steps[4]'(by decide +kernel)
def caps97_4 : List (ℕ×ℕ) := [(28,8),(29,8)]
theorem s97_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_4 := by
  have sub : caps97_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps97_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job97 s97_4 rfl (by decide +kernel) (by decide +kernel)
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
def s98_0 := job98.block.steps[0]'(by decide +kernel)
def caps98_0 : List (ℕ×ℕ) := [(27,8),(28,8)]
theorem s98_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_0 := by
  have sub : caps98_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job98 s98_0 rfl (by decide +kernel) (by decide +kernel)
def s98_1 := job98.block.steps[1]'(by decide +kernel)
def caps98_1 : List (ℕ×ℕ) := [(26,7),(27,8),(28,8)]
theorem s98_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_1 := by
  have sub : caps98_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job98 s98_1 rfl (by decide +kernel) (by decide +kernel)
def s98_2 := job98.block.steps[2]'(by decide +kernel)
def caps98_2 : List (ℕ×ℕ) := [(26,7),(27,8)]
theorem s98_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_2 := by
  have sub : caps98_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job98 s98_2 rfl (by decide +kernel) (by decide +kernel)
def s98_3 := job98.block.steps[3]'(by decide +kernel)
def caps98_3 : List (ℕ×ℕ) := [(25,7),(26,7)]
theorem s98_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_3 := by
  have sub : caps98_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job98 s98_3 rfl (by decide +kernel) (by decide +kernel)
def s98_4 := job98.block.steps[4]'(by decide +kernel)
def caps98_4 : List (ℕ×ℕ) := [(24,7),(25,7)]
theorem s98_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_4 := by
  have sub : caps98_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps98_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job98 s98_4 rfl (by decide +kernel) (by decide +kernel)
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
def s99_0 := job99.block.steps[0]'(by decide +kernel)
def caps99_0 : List (ℕ×ℕ) := [(24,7)]
theorem s99_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_0 := by
  have sub : caps99_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_0 rfl (by decide +kernel) (by decide +kernel)
def s99_1 := job99.block.steps[1]'(by decide +kernel)
def caps99_1 : List (ℕ×ℕ) := [(24,7)]
theorem s99_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_1 := by
  have sub : caps99_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_1 rfl (by decide +kernel) (by decide +kernel)
def s99_2 := job99.block.steps[2]'(by decide +kernel)
def caps99_2 : List (ℕ×ℕ) := [(23,7)]
theorem s99_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_2 := by
  have sub : caps99_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_2 rfl (by decide +kernel) (by decide +kernel)
def s99_3 := job99.block.steps[3]'(by decide +kernel)
def caps99_3 : List (ℕ×ℕ) := [(22,7),(23,7)]
theorem s99_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_3 := by
  have sub : caps99_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_3 rfl (by decide +kernel) (by decide +kernel)
def s99_4 := job99.block.steps[4]'(by decide +kernel)
def caps99_4 : List (ℕ×ℕ) := [(21,7),(22,7)]
theorem s99_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_4 := by
  have sub : caps99_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_4 rfl (by decide +kernel) (by decide +kernel)
def s99_5 := job99.block.steps[5]'(by decide +kernel)
def caps99_5 : List (ℕ×ℕ) := [(20,6),(21,7)]
theorem s99_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_5 := by
  have sub : caps99_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps99_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job99 s99_5 rfl (by decide +kernel) (by decide +kernel)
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
def s100_0 := job100.block.steps[0]'(by decide +kernel)
def caps100_0 : List (ℕ×ℕ) := [(20,6),(21,7)]
theorem s100_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_0 := by
  have sub : caps100_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job100 s100_0 rfl (by decide +kernel) (by decide +kernel)
def s100_1 := job100.block.steps[1]'(by decide +kernel)
def caps100_1 : List (ℕ×ℕ) := [(20,6)]
theorem s100_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_1 := by
  have sub : caps100_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job100 s100_1 rfl (by decide +kernel) (by decide +kernel)
def s100_2 := job100.block.steps[2]'(by decide +kernel)
def caps100_2 : List (ℕ×ℕ) := [(19,6),(20,6)]
theorem s100_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_2 := by
  have sub : caps100_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job100 s100_2 rfl (by decide +kernel) (by decide +kernel)
def s100_3 := job100.block.steps[3]'(by decide +kernel)
def caps100_3 : List (ℕ×ℕ) := [(19,6)]
theorem s100_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_3 := by
  have sub : caps100_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job100 s100_3 rfl (by decide +kernel) (by decide +kernel)
def s100_4 := job100.block.steps[4]'(by decide +kernel)
def caps100_4 : List (ℕ×ℕ) := [(18,6)]
theorem s100_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_4 := by
  have sub : caps100_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps100_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job100 s100_4 rfl (by decide +kernel) (by decide +kernel)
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
def s101_0 := job101.block.steps[0]'(by decide +kernel)
def caps101_0 : List (ℕ×ℕ) := [(18,6)]
theorem s101_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_0 := by
  have sub : caps101_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_0 rfl (by decide +kernel) (by decide +kernel)
def s101_1 := job101.block.steps[1]'(by decide +kernel)
def caps101_1 : List (ℕ×ℕ) := [(17,6),(18,6)]
theorem s101_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_1 := by
  have sub : caps101_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_1 rfl (by decide +kernel) (by decide +kernel)
def s101_2 := job101.block.steps[2]'(by decide +kernel)
def caps101_2 : List (ℕ×ℕ) := [(16,5),(17,6)]
theorem s101_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_2 := by
  have sub : caps101_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job101 s101_2 rfl (by decide +kernel) (by decide +kernel)
def s101_3 := job101.block.steps[3]'(by decide +kernel)
def caps101_3 : List (ℕ×ℕ) := [(16,5)]
theorem s101_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_3 := by
  have sub : caps101_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_3 rfl (by decide +kernel) (by decide +kernel)
def s101_4 := job101.block.steps[4]'(by decide +kernel)
def caps101_4 : List (ℕ×ℕ) := [(16,5)]
theorem s101_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_4 := by
  have sub : caps101_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps101_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job101 s101_4 rfl (by decide +kernel) (by decide +kernel)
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
def s102_0 := job102.block.steps[0]'(by decide +kernel)
def caps102_0 : List (ℕ×ℕ) := [(15,5)]
theorem s102_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_0 := by
  have sub : caps102_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_0 rfl (by decide +kernel) (by decide +kernel)
def s102_1 := job102.block.steps[1]'(by decide +kernel)
def caps102_1 : List (ℕ×ℕ) := [(15,5)]
theorem s102_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_1 := by
  have sub : caps102_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_1 rfl (by decide +kernel) (by decide +kernel)
def s102_2 := job102.block.steps[2]'(by decide +kernel)
def caps102_2 : List (ℕ×ℕ) := [(15,5)]
theorem s102_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_2 := by
  have sub : caps102_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_2 rfl (by decide +kernel) (by decide +kernel)
def s102_3 := job102.block.steps[3]'(by decide +kernel)
def caps102_3 : List (ℕ×ℕ) := [(14,5)]
theorem s102_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_3 := by
  have sub : caps102_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_3 rfl (by decide +kernel) (by decide +kernel)
def s102_4 := job102.block.steps[4]'(by decide +kernel)
def caps102_4 : List (ℕ×ℕ) := [(14,5)]
theorem s102_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_4 := by
  have sub : caps102_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_4 rfl (by decide +kernel) (by decide +kernel)
def s102_5 := job102.block.steps[5]'(by decide +kernel)
def caps102_5 : List (ℕ×ℕ) := [(13,5)]
theorem s102_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_5 := by
  have sub : caps102_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps102_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job102 s102_5 rfl (by decide +kernel) (by decide +kernel)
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
def s103_0 := job103.block.steps[0]'(by decide +kernel)
def caps103_0 : List (ℕ×ℕ) := [(13,5)]
theorem s103_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_0 := by
  have sub : caps103_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job103 s103_0 rfl (by decide +kernel) (by decide +kernel)
def s103_1 := job103.block.steps[1]'(by decide +kernel)
def caps103_1 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s103_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_1 := by
  have sub : caps103_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job103 s103_1 rfl (by decide +kernel) (by decide +kernel)
def s103_2 := job103.block.steps[2]'(by decide +kernel)
def caps103_2 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s103_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_2 := by
  have sub : caps103_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job103 s103_2 rfl (by decide +kernel) (by decide +kernel)
def s103_3 := job103.block.steps[3]'(by decide +kernel)
def caps103_3 : List (ℕ×ℕ) := [(12,4)]
theorem s103_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_3 := by
  have sub : caps103_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job103 s103_3 rfl (by decide +kernel) (by decide +kernel)
def s103_4 := job103.block.steps[4]'(by decide +kernel)
def caps103_4 : List (ℕ×ℕ) := [(11,4),(12,4)]
theorem s103_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_4 := by
  have sub : caps103_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps103_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job103 s103_4 rfl (by decide +kernel) (by decide +kernel)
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
end
end ClosedCusp.Simplified293Row218.Point80

namespace ClosedCusp.Simplified293Row218
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point80Bank : Ledger.Prices r plan := by
  refine ⟨[96, 97, 98, 99, 100, 101, 102, 103],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job96=b := Option.some.inj atJob
    exact e ▸ Point80.paid96 pe
  rcases listed with rfl | listed
  · have e : job97=b := Option.some.inj atJob
    exact e ▸ Point80.paid97 pe
  rcases listed with rfl | listed
  · have e : job98=b := Option.some.inj atJob
    exact e ▸ Point80.paid98 pe
  rcases listed with rfl | listed
  · have e : job99=b := Option.some.inj atJob
    exact e ▸ Point80.paid99 pe
  rcases listed with rfl | listed
  · have e : job100=b := Option.some.inj atJob
    exact e ▸ Point80.paid100 pe
  rcases listed with rfl | listed
  · have e : job101=b := Option.some.inj atJob
    exact e ▸ Point80.paid101 pe
  rcases listed with rfl | listed
  · have e : job102=b := Option.some.inj atJob
    exact e ▸ Point80.paid102 pe
  subst j
  have e : job103=b := Option.some.inj atJob
  exact e ▸ Point80.paid103 pe
end
end ClosedCusp.Simplified293Row218

namespace ClosedCusp.Simplified293Row218.Point88
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s104_0 := job104.block.steps[0]'(by decide +kernel)
def caps104_0 : List (ℕ×ℕ) := [(11,4)]
theorem s104_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_0 := by
  have sub : caps104_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_0 rfl (by decide +kernel) (by decide +kernel)
def s104_1 := job104.block.steps[1]'(by decide +kernel)
def caps104_1 : List (ℕ×ℕ) := [(11,4)]
theorem s104_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_1 := by
  have sub : caps104_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_1 rfl (by decide +kernel) (by decide +kernel)
def s104_2 := job104.block.steps[2]'(by decide +kernel)
def caps104_2 : List (ℕ×ℕ) := [(11,4)]
theorem s104_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_2 := by
  have sub : caps104_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_2 rfl (by decide +kernel) (by decide +kernel)
def s104_3 := job104.block.steps[3]'(by decide +kernel)
def caps104_3 : List (ℕ×ℕ) := [(10,4),(11,4)]
theorem s104_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_3 := by
  have sub : caps104_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_3 rfl (by decide +kernel) (by decide +kernel)
def s104_4 := job104.block.steps[4]'(by decide +kernel)
def caps104_4 : List (ℕ×ℕ) := [(10,4)]
theorem s104_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_4 := by
  have sub : caps104_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps104_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job104 s104_4 rfl (by decide +kernel) (by decide +kernel)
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
def s105_0 := job105.block.steps[0]'(by decide +kernel)
def caps105_0 : List (ℕ×ℕ) := [(10,4)]
theorem s105_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_0 := by
  have sub : caps105_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps105_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job105 s105_0 rfl (by decide +kernel) (by decide +kernel)
def s105_1 := job105.block.steps[1]'(by decide +kernel)
def caps105_1 : List (ℕ×ℕ) := [(10,4)]
theorem s105_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_1 := by
  have sub : caps105_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_1 rfl (by decide +kernel) (by decide +kernel)
def s105_2 := job105.block.steps[2]'(by decide +kernel)
def caps105_2 : List (ℕ×ℕ) := [(9,4),(10,4)]
theorem s105_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_2 := by
  have sub : caps105_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_2 rfl (by decide +kernel) (by decide +kernel)
def s105_3 := job105.block.steps[3]'(by decide +kernel)
def caps105_3 : List (ℕ×ℕ) := [(9,4)]
theorem s105_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_3 := by
  have sub : caps105_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_3 rfl (by decide +kernel) (by decide +kernel)
def s105_4 := job105.block.steps[4]'(by decide +kernel)
def caps105_4 : List (ℕ×ℕ) := [(8,3),(9,4)]
theorem s105_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_4 := by
  have sub : caps105_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_4 rfl (by decide +kernel) (by decide +kernel)
def s105_5 := job105.block.steps[5]'(by decide +kernel)
def caps105_5 : List (ℕ×ℕ) := [(8,3),(9,4)]
theorem s105_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_5 := by
  have sub : caps105_5 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps105_5.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job105 s105_5 rfl (by decide +kernel) (by decide +kernel)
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
def s106_0 := job106.block.steps[0]'(by decide +kernel)
def caps106_0 : List (ℕ×ℕ) := [(8,3),(9,4)]
theorem s106_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_0 := by
  have sub : caps106_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job106 s106_0 rfl (by decide +kernel) (by decide +kernel)
def s106_1 := job106.block.steps[1]'(by decide +kernel)
def caps106_1 : List (ℕ×ℕ) := [(8,3)]
theorem s106_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_1 := by
  have sub : caps106_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job106 s106_1 rfl (by decide +kernel) (by decide +kernel)
def s106_2 := job106.block.steps[2]'(by decide +kernel)
def caps106_2 : List (ℕ×ℕ) := [(8,3)]
theorem s106_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_2 := by
  have sub : caps106_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job106 s106_2 rfl (by decide +kernel) (by decide +kernel)
def s106_3 := job106.block.steps[3]'(by decide +kernel)
def caps106_3 : List (ℕ×ℕ) := [(8,3)]
theorem s106_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_3 := by
  have sub : caps106_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job106 s106_3 rfl (by decide +kernel) (by decide +kernel)
def s106_4 := job106.block.steps[4]'(by decide +kernel)
def caps106_4 : List (ℕ×ℕ) := [(7,3),(8,3)]
theorem s106_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_4 := by
  have sub : caps106_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps106_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job106 s106_4 rfl (by decide +kernel) (by decide +kernel)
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
def s107_0 := job107.block.steps[0]'(by decide +kernel)
def caps107_0 : List (ℕ×ℕ) := [(7,3)]
theorem s107_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_0 := by
  have sub : caps107_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job107 s107_0 rfl (by decide +kernel) (by decide +kernel)
def s107_1 := job107.block.steps[1]'(by decide +kernel)
def caps107_1 : List (ℕ×ℕ) := [(7,3)]
theorem s107_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_1 := by
  have sub : caps107_1 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_1.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job107 s107_1 rfl (by decide +kernel) (by decide +kernel)
def s107_2 := job107.block.steps[2]'(by decide +kernel)
def caps107_2 : List (ℕ×ℕ) := [(7,3)]
theorem s107_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_2 := by
  have sub : caps107_2 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_2.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job107 s107_2 rfl (by decide +kernel) (by decide +kernel)
def s107_3 := job107.block.steps[3]'(by decide +kernel)
def caps107_3 : List (ℕ×ℕ) := [(7,3)]
theorem s107_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_3 := by
  have sub : caps107_3 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_3.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job107 s107_3 rfl (by decide +kernel) (by decide +kernel)
def s107_4 := job107.block.steps[4]'(by decide +kernel)
def caps107_4 : List (ℕ×ℕ) := [(6,2),(7,3)]
theorem s107_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_4 := by
  have sub : caps107_4 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps107_4.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job107 s107_4 rfl (by decide +kernel) (by decide +kernel)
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
def s108_0 := job108.block.steps[0]'(by decide +kernel)
def caps108_0 : List (ℕ×ℕ) := [(6,2)]
theorem s108_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_0 := by
  have sub : caps108_0 ⊆ Medium293Row218Grid113U1.caps := List.Sublist.subset ((by decide +kernel) : caps108_0.Sublist Medium293Row218Grid113U1.caps)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Medium293Row218Grid113U1.sound c (sub hc))
    r context.adm context.deg 220 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job108 s108_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid108 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job108.block.steps, PrimeHeightJob r job108 s := by
  intro s hs
  change s∈[s108_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s108_0_paid pe
end
end ClosedCusp.Simplified293Row218.Point88

namespace ClosedCusp.Simplified293Row218
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point88Bank : Ledger.Prices r plan := by
  refine ⟨[104, 105, 106, 107, 108],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job104=b := Option.some.inj atJob
    exact e ▸ Point88.paid104 pe
  rcases listed with rfl | listed
  · have e : job105=b := Option.some.inj atJob
    exact e ▸ Point88.paid105 pe
  rcases listed with rfl | listed
  · have e : job106=b := Option.some.inj atJob
    exact e ▸ Point88.paid106 pe
  rcases listed with rfl | listed
  · have e : job107=b := Option.some.inj atJob
    exact e ▸ Point88.paid107 pe
  subst j
  have e : job108=b := Option.some.inj atJob
  exact e ▸ Point88.paid108 pe
end
end ClosedCusp.Simplified293Row218
