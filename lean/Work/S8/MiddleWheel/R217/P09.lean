import S8.MiddleWheel.R217.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel217
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window217To218Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1213194224175000000 221325000000 745057546000000
private def c2064g0Quotes : List (ℕ×ℕ) := [(29,4861),(12,4872),(26,4874),(7,4881),(15,4883),(16,4887),(11,4892),(15,4895),(13,4900),(6,4901),(14,4903),(24,4906),(0,4913),(10,4914),(16,4916),(0,4922)]
private def c2064g0 := absTableU 2 17655 c2064g0Quotes
private theorem c2064g0OK : p97.wheel.CapTable c2064g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17655 c2064g0Quotes (by decide +kernel)
private def c2064g1Quotes : List (ℕ×ℕ) := [(1,4925),(7,4926),(4,4930),(22,4931),(15,4935),(2,4938),(0,4939),(13,4940),(16,4945),(3,4948),(8,4950),(17,4952),(1,4953),(17,4954),(0,4956),(0,4957)]
private def c2064g1 := absTableU 2 17905 c2064g1Quotes
private theorem c2064g1OK : p97.wheel.CapTable c2064g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17905 c2064g1Quotes (by decide +kernel)
private def c2064g2Quotes : List (ℕ×ℕ) := [(6,4959),(8,4961),(10,4965),(22,4968),(1,4971),(0,4972),(7,4973),(6,4976),(5,4978),(19,4979),(10,4983),(3,4985),(5,4986),(3,4988),(4,4989),(0,4992)]
private def c2064g2 := absTableU 2 18056 c2064g2Quotes
private theorem c2064g2OK : p97.wheel.CapTable c2064g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18056 c2064g2Quotes (by decide +kernel)
private def c2064g3Quotes : List (ℕ×ℕ) := [(14,4994),(0,4998),(4,4999),(5,5002),(20,5003),(11,5005),(7,5007),(7,5012),(4,5014),(9,5016),(2,5017),(3,5018),(1,5019),(14,5020),(14,5024),(0,5028)]
private def c2064g3 := absTableU 2 18195 c2064g3Quotes
private theorem c2064g3OK : p97.wheel.CapTable c2064g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18195 c2064g3Quotes (by decide +kernel)
private def c2064g4Quotes : List (ℕ×ℕ) := [(2,5029),(2,5030),(2,5031),(10,5032),(5,5035),(12,5038),(1,5040),(2,5043),(1,5044),(4,5045),(13,5047),(2,5052),(0,5053),(11,5054),(1,5057),(0,5058)]
private def c2064g4 := absTableU 2 18337 c2064g4Quotes
private theorem c2064g4OK : p97.wheel.CapTable c2064g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18337 c2064g4Quotes (by decide +kernel)
private def c2064g5Quotes : List (ℕ×ℕ) := [(1,5059),(2,5060),(2,5061),(16,5062),(6,5064),(0,5066),(0,5067),(12,5068),(0,5069),(1,5070),(0,5071),(4,5072),(0,5073),(2,5074),(2,5075),(0,5076)]
private def c2064g5 := absTableU 2 18433 c2064g5Quotes
private theorem c2064g5OK : p97.wheel.CapTable c2064g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18433 c2064g5Quotes (by decide +kernel)
private def c2064g6Quotes : List (ℕ×ℕ) := [(5,5077),(3,5078),(1,5080),(7,5082),(1,5083),(1,5084),(22,5085),(1,5086),(5,5087),(2,5089),(3,5090),(6,5091),(2,5092),(0,5093),(4,5094),(0,5095)]
private def c2064g6 := absTableU 2 18498 c2064g6Quotes
private theorem c2064g6OK : p97.wheel.CapTable c2064g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18498 c2064g6Quotes (by decide +kernel)
private def c2064g7Quotes : List (ℕ×ℕ) := [(7,5096),(14,5097),(1,5100),(5,5101),(2,5102),(11,5103),(7,5105),(1,5107),(5,5108),(2,5110),(6,5111),(2,5113),(24,5114),(7,5115),(8,5118),(0,5122)]
private def c2064g7 := absTableU 2 18578 c2064g7Quotes
private theorem c2064g7OK : p97.wheel.CapTable c2064g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18578 c2064g7Quotes (by decide +kernel)
private def c2064g8Quotes : List (ℕ×ℕ) := [(10,5124),(9,5126),(2,5128),(4,5129),(5,5131),(0,5134),(2,5135),(7,5137),(23,5138),(17,5143),(0,5147),(4,5148),(2,5149),(0,5150),(1,5151),(0,5152)]
private def c2064g8 := absTableU 2 18700 c2064g8Quotes
private theorem c2064g8OK : p97.wheel.CapTable c2064g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18700 c2064g8Quotes (by decide +kernel)
private def c2064g9Quotes : List (ℕ×ℕ) := [(21,5154),(17,5159),(1,5161),(11,5162),(2,5163),(3,5164),(2,5165),(14,5166),(2,5169),(1,5170),(4,5171),(1,5173),(4,5174),(0,5175),(11,5176),(0,5181)]
private def c2064g9 := absTableU 2 18804 c2064g9Quotes
private theorem c2064g9OK : p97.wheel.CapTable c2064g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18804 c2064g9Quotes (by decide +kernel)
private def c2064g10Quotes : List (ℕ×ℕ) := [(12,5182),(25,5183),(5,5190),(6,5192),(2,5195),(2,5196),(1,5197),(14,5198),(2,5200),(12,5201),(1,5202),(3,5203),(14,5206),(13,5210),(2,5213),(0,5214)]
private def c2064g10 := absTableU 2 18918 c2064g10Quotes
private theorem c2064g10OK : p97.wheel.CapTable c2064g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18918 c2064g10Quotes (by decide +kernel)
private def c2064g11Quotes : List (ℕ×ℕ) := [(19,5215),(6,5219),(12,5221),(15,5226),(3,5228),(22,5230),(3,5233),(5,5234),(7,5235),(5,5237),(24,5238),(12,5246),(22,5250),(1,5253),(3,5254),(0,5255)]
private def c2064g11 := absTableU 2 19048 c2064g11Quotes
private theorem c2064g11OK : p97.wheel.CapTable c2064g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19048 c2064g11Quotes (by decide +kernel)
private def c2064g12Quotes : List (ℕ×ℕ) := [(7,5258),(5,5261),(10,5263),(0,5265),(13,5266),(17,5269),(17,5273),(29,5276),(5,5285),(2,5286),(0,5287),(16,5289),(5,5293),(23,5295),(19,5301),(0,5307)]
private def c2064g12 := absTableU 2 19235 c2064g12Quotes
private theorem c2064g12OK : p97.wheel.CapTable c2064g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19235 c2064g12Quotes (by decide +kernel)
private def c2064g13Quotes : List (ℕ×ℕ) := [(5,5312),(18,5315),(2,5319),(22,5321),(6,5325),(17,5326),(38,5335),(19,5345),(9,5350),(10,5352),(12,5356),(65,5362),(40,5375),(21,5385),(44,5393),(0,5408)]
private def c2064g13 := absTableU 2 19446 c2064g13Quotes
private theorem c2064g13OK : p97.wheel.CapTable c2064g13 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19446 c2064g13Quotes (by decide +kernel)
private def c2064g14Quotes : List (ℕ×ℕ) := [(58,5412),(0,5429)]
private def c2064g14 := absTableU 2 19812 c2064g14Quotes
private theorem c2064g14OK : p97.wheel.CapTable c2064g14 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 19812 c2064g14Quotes (by decide +kernel)
def box2064 := (((c2064g0 ++ (c2064g1 ++ c2064g2)) ++ ((c2064g3 ++ c2064g4) ++ (c2064g5 ++ c2064g6))) ++ (((c2064g7 ++ c2064g8) ++ (c2064g9 ++ c2064g10)) ++ ((c2064g11 ++ c2064g12) ++ (c2064g13 ++ c2064g14))))
theorem paid2064 : PrimeHeightJob row job step2064 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2064g0OK (PhysicalCap.append c2064g1OK c2064g2OK)) (PhysicalCap.append (PhysicalCap.append c2064g3OK c2064g4OK) (PhysicalCap.append c2064g5OK c2064g6OK))) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2064g7OK c2064g8OK) (PhysicalCap.append c2064g9OK c2064g10OK)) (PhysicalCap.append (PhysicalCap.append c2064g11OK c2064g12OK) (PhysicalCap.append c2064g13OK c2064g14OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1209018704991000000 220831000000 744502848000000
private def c2066g0Quotes : List (ℕ×ℕ) := [(58,4540),(11,4552),(27,4555),(25,4564),(9,4570),(8,4573),(5,4576),(29,4579),(16,4588),(0,4591),(6,4592),(24,4594),(0,4599),(13,4600),(11,4603),(0,4605)]
private def c2066g0 := absTableU 2 16423 c2066g0Quotes
private theorem c2066g0OK : p97.wheel.CapTable c2066g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16423 c2066g0Quotes (by decide +kernel)
private def c2066g1Quotes : List (ℕ×ℕ) := [(9,4609),(1,4612),(23,4613),(11,4621),(0,4622),(4,4623),(6,4624),(14,4626),(19,4628),(14,4634),(0,4637),(2,4638),(13,4640),(6,4643),(0,4646),(0,4648)]
private def c2066g1 := absTableU 2 16689 c2066g1Quotes
private theorem c2066g1OK : p97.wheel.CapTable c2066g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16689 c2066g1Quotes (by decide +kernel)
private def c2066g2Quotes : List (ℕ×ℕ) := [(13,4649),(11,4652),(0,4655),(3,4656),(4,4657),(4,4658),(3,4661),(10,4663),(2,4664),(17,4665),(2,4666),(9,4668),(8,4670),(10,4671),(9,4673),(0,4676)]
private def c2066g2 := absTableU 2 16831 c2066g2Quotes
private theorem c2066g2OK : p97.wheel.CapTable c2066g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16831 c2066g2Quotes (by decide +kernel)
private def c2066g3Quotes : List (ℕ×ℕ) := [(0,4677),(5,4678),(10,4680),(3,4683),(5,4685),(6,4687),(6,4688),(0,4690),(1,4691),(7,4692),(1,4694),(2,4695),(2,4697),(18,4698),(1,4700),(0,4701)]
private def c2066g3 := absTableU 2 16953 c2066g3Quotes
private theorem c2066g3OK : p97.wheel.CapTable c2066g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16953 c2066g3Quotes (by decide +kernel)
private def c2066g4Quotes : List (ℕ×ℕ) := [(9,4704),(9,4705),(7,4707),(1,4708),(7,4709),(8,4710),(7,4712),(14,4713),(0,4716),(10,4717),(11,4719),(8,4722),(3,4724),(8,4728),(1,4729),(0,4730)]
private def c2066g4 := absTableU 2 17048 c2066g4Quotes
private theorem c2066g4OK : p97.wheel.CapTable c2066g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17048 c2066g4Quotes (by decide +kernel)
private def c2066g5Quotes : List (ℕ×ℕ) := [(17,4732),(11,4734),(7,4739),(26,4743),(0,4745),(1,4746),(2,4747),(2,4748),(11,4750),(2,4753),(2,4754),(0,4755),(1,4757),(3,4758),(10,4760),(0,4762)]
private def c2066g5 := absTableU 2 17170 c2066g5Quotes
private theorem c2066g5OK : p97.wheel.CapTable c2066g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17170 c2066g5Quotes (by decide +kernel)
private def c2066g6Quotes : List (ℕ×ℕ) := [(6,4766),(15,4769),(0,4771),(11,4772),(1,4776),(8,4777),(17,4780),(0,4783),(10,4784),(20,4789),(1,4790),(2,4791),(1,4792),(7,4793),(15,4796),(0,4799)]
private def c2066g6 := absTableU 2 17305 c2066g6Quotes
private theorem c2066g6OK : p97.wheel.CapTable c2066g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17305 c2066g6Quotes (by decide +kernel)
private def c2066g7Quotes : List (ℕ×ℕ) := [(12,4801),(2,4804),(6,4805),(1,4806),(1,4807),(9,4808),(1,4812),(3,4813),(6,4814),(6,4815),(6,4816),(2,4817),(7,4819),(3,4821),(5,4822),(0,4824)]
private def c2066g7 := absTableU 2 17438 c2066g7Quotes
private theorem c2066g7OK : p97.wheel.CapTable c2066g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17438 c2066g7Quotes (by decide +kernel)
private def c2066g8Quotes : List (ℕ×ℕ) := [(5,4831),(7,4834),(8,4835),(0,4836),(1,4837),(6,4838),(4,4839),(6,4840),(1,4842),(5,4843),(5,4847),(12,4851),(1,4855),(2,4856),(5,4857),(0,4858)]
private def c2066g8 := absTableU 2 17560 c2066g8Quotes
private theorem c2066g8OK : p97.wheel.CapTable c2066g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17560 c2066g8Quotes (by decide +kernel)
private def c2066g9Quotes : List (ℕ×ℕ) := [(8,4860),(9,4861),(6,4865),(4,4866),(0,4868),(19,4869),(1,4874),(2,4875),(14,4877),(2,4878),(6,4879),(29,4882),(2,4890),(4,4891),(2,4892),(0,4893)]
private def c2066g9 := absTableU 2 17646 c2066g9Quotes
private theorem c2066g9OK : p97.wheel.CapTable c2066g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17646 c2066g9Quotes (by decide +kernel)
private def c2066g10Quotes : List (ℕ×ℕ) := [(11,4895),(3,4899),(14,4900),(13,4902),(6,4905),(16,4906),(5,4909),(0,4911),(1,4912),(18,4914),(4,4917),(0,4920),(4,4921),(12,4923),(7,4924),(0,4926)]
private def c2066g10 := absTableU 2 17778 c2066g10Quotes
private theorem c2066g10OK : p97.wheel.CapTable c2066g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17778 c2066g10Quotes (by decide +kernel)
private def c2066g11Quotes : List (ℕ×ℕ) := [(17,4928),(17,4934),(16,4936),(1,4940),(11,4941),(11,4945),(4,4946),(30,4948),(1,4953),(0,4954),(34,4955),(0,4961),(11,4962),(29,4967),(1,4971),(0,4972)]
private def c2066g11 := absTableU 2 17910 c2066g11Quotes
private theorem c2066g11OK : p97.wheel.CapTable c2066g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17910 c2066g11Quotes (by decide +kernel)
private def c2066g12Quotes : List (ℕ×ℕ) := [(24,4983),(2,4989),(16,4991),(26,4994),(23,5003),(29,5006),(18,5016),(4,5020),(52,5021),(48,5035),(2,5052),(55,5053),(0,5065)]
private def c2066g12 := absTableU 2 18150 c2066g12Quotes
private theorem c2066g12OK : p97.wheel.CapTable c2066g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18150 c2066g12Quotes (by decide +kernel)
def box2066 := (((c2066g0 ++ (c2066g1 ++ c2066g2)) ++ (c2066g3 ++ (c2066g4 ++ c2066g5))) ++ ((c2066g6 ++ (c2066g7 ++ c2066g8)) ++ ((c2066g9 ++ c2066g10) ++ (c2066g11 ++ c2066g12))))
theorem paid2066 : PrimeHeightJob row job step2066 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2066g0OK (PhysicalCap.append c2066g1OK c2066g2OK)) (PhysicalCap.append c2066g3OK (PhysicalCap.append c2066g4OK c2066g5OK))) (PhysicalCap.append (PhysicalCap.append c2066g6OK (PhysicalCap.append c2066g7OK c2066g8OK)) (PhysicalCap.append (PhysicalCap.append c2066g9OK c2066g10OK) (PhysicalCap.append c2066g11OK c2066g12OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
def step2068 := priorityStep (130610006666666666666666839/149760000000000000000000000) (5809209333333333333333341/6656000000000000000000000) 1205187337203000000 220338000000 743948976000000
private def c2068g0Quotes : List (ℕ×ℕ) := [(30,4242),(2,4253),(42,4254),(11,4261),(47,4264),(6,4274),(14,4276),(20,4279),(11,4286),(7,4289),(2,4291),(9,4292),(4,4297),(0,4298),(22,4299),(0,4304)]
private def c2068g0 := absTableU 2 15259 c2068g0Quotes
private theorem c2068g0OK : p97.wheel.CapTable c2068g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15259 c2068g0Quotes (by decide +kernel)
private def c2068g1Quotes : List (ℕ×ℕ) := [(2,4307),(3,4308),(5,4309),(23,4310),(14,4315),(2,4318),(1,4319),(8,4320),(6,4323),(18,4326),(4,4331),(1,4332),(2,4334),(4,4335),(15,4338),(0,4341)]
private def c2068g1 := absTableU 2 15513 c2068g1Quotes
private theorem c2068g1OK : p97.wheel.CapTable c2068g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15513 c2068g1Quotes (by decide +kernel)
private def c2068g2Quotes : List (ℕ×ℕ) := [(1,4342),(0,4343),(19,4344),(11,4346),(2,4349),(3,4350),(5,4351),(2,4353),(2,4354),(2,4355),(24,4357),(3,4362),(2,4364),(10,4365),(3,4367),(0,4368)]
private def c2068g2 := absTableU 2 15646 c2068g2Quotes
private theorem c2068g2OK : p97.wheel.CapTable c2068g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15646 c2068g2Quotes (by decide +kernel)
private def c2068g3Quotes : List (ℕ×ℕ) := [(9,4369),(3,4373),(0,4375),(19,4376),(4,4379),(6,4380),(6,4381),(1,4383),(6,4384),(1,4385),(1,4386),(3,4387),(14,4388),(3,4392),(6,4393),(0,4395)]
private def c2068g3 := absTableU 2 15751 c2068g3Quotes
private theorem c2068g3OK : p97.wheel.CapTable c2068g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15751 c2068g3Quotes (by decide +kernel)
private def c2068g4Quotes : List (ℕ×ℕ) := [(5,4397),(6,4399),(11,4402),(1,4403),(7,4404),(2,4406),(6,4407),(0,4409),(8,4410),(2,4411),(7,4412),(1,4414),(1,4415),(1,4416),(3,4417),(0,4418)]
private def c2068g4 := absTableU 2 15855 c2068g4Quotes
private theorem c2068g4OK : p97.wheel.CapTable c2068g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15855 c2068g4Quotes (by decide +kernel)
private def c2068g5Quotes : List (ℕ×ℕ) := [(11,4419),(0,4421),(6,4422),(2,4423),(4,4424),(1,4426),(8,4427),(10,4429),(1,4430),(12,4431),(12,4432),(13,4436),(6,4437),(0,4439),(2,4440),(0,4441)]
private def c2068g5 := absTableU 2 15933 c2068g5Quotes
private theorem c2068g5OK : p97.wheel.CapTable c2068g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15933 c2068g5Quotes (by decide +kernel)
private def c2068g6Quotes : List (ℕ×ℕ) := [(1,4445),(4,4446),(0,4447),(8,4448),(10,4449),(11,4450),(2,4452),(5,4453),(6,4455),(10,4456),(10,4458),(1,4460),(14,4461),(2,4466),(7,4467),(0,4469)]
private def c2068g6 := absTableU 2 16043 c2068g6Quotes
private theorem c2068g6OK : p97.wheel.CapTable c2068g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16043 c2068g6Quotes (by decide +kernel)
private def c2068g7Quotes : List (ℕ×ℕ) := [(1,4470),(4,4471),(1,4473),(3,4474),(16,4475),(19,4482),(2,4483),(4,4484),(3,4485),(2,4486),(0,4488),(16,4489),(1,4492),(1,4493),(4,4494),(0,4495)]
private def c2068g7 := absTableU 2 16150 c2068g7Quotes
private theorem c2068g7OK : p97.wheel.CapTable c2068g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16150 c2068g7Quotes (by decide +kernel)
private def c2068g8Quotes : List (ℕ×ℕ) := [(1,4497),(5,4499),(1,4502),(2,4504),(4,4505),(27,4507),(10,4508),(1,4511),(1,4512),(7,4513),(3,4515),(8,4517),(9,4519),(4,4520),(17,4522),(0,4523)]
private def c2068g8 := absTableU 2 16253 c2068g8Quotes
private theorem c2068g8OK : p97.wheel.CapTable c2068g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16253 c2068g8Quotes (by decide +kernel)
private def c2068g9Quotes : List (ℕ×ℕ) := [(5,4525),(1,4526),(4,4527),(11,4528),(1,4533),(11,4535),(20,4538),(22,4542),(20,4549),(5,4551),(9,4553),(7,4556),(2,4559),(1,4560),(13,4561),(0,4564)]
private def c2068g9 := absTableU 2 16375 c2068g9Quotes
private theorem c2068g9OK : p97.wheel.CapTable c2068g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16375 c2068g9Quotes (by decide +kernel)
private def c2068g10Quotes : List (ℕ×ℕ) := [(17,4567),(2,4569),(30,4570),(5,4580),(8,4582),(8,4586),(4,4588),(3,4589),(10,4591),(4,4593),(3,4594),(17,4595),(9,4598),(23,4602),(7,4607),(0,4610)]
private def c2068g10 := absTableU 2 16527 c2068g10Quotes
private theorem c2068g10OK : p97.wheel.CapTable c2068g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16527 c2068g10Quotes (by decide +kernel)
private def c2068g11Quotes : List (ℕ×ℕ) := [(3,4612),(8,4614),(0,4617),(4,4618),(39,4620),(26,4628),(14,4634),(0,4637),(8,4638),(10,4641),(3,4644),(47,4646),(13,4662),(23,4664),(39,4668),(0,4676)]
private def c2068g11 := absTableU 2 16699 c2068g11Quotes
private theorem c2068g11OK : p97.wheel.CapTable c2068g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16699 c2068g11Quotes (by decide +kernel)
private def c2068g12Quotes : List (ℕ×ℕ) := [(27,4677),(6,4687),(21,4688),(41,4696),(65,4705),(33,4716),(0,4726)]
private def c2068g12 := absTableU 2 16953 c2068g12Quotes
private theorem c2068g12OK : p97.wheel.CapTable c2068g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16953 c2068g12Quotes (by decide +kernel)
def box2068 := (((c2068g0 ++ (c2068g1 ++ c2068g2)) ++ (c2068g3 ++ (c2068g4 ++ c2068g5))) ++ ((c2068g6 ++ (c2068g7 ++ c2068g8)) ++ ((c2068g9 ++ c2068g10) ++ (c2068g11 ++ c2068g12))))
theorem paid2068 : PrimeHeightJob row job step2068 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2068g0OK (PhysicalCap.append c2068g1OK c2068g2OK)) (PhysicalCap.append c2068g3OK (PhysicalCap.append c2068g4OK c2068g5OK))) (PhysicalCap.append (PhysicalCap.append c2068g6OK (PhysicalCap.append c2068g7OK c2068g8OK)) (PhysicalCap.append (PhysicalCap.append c2068g9OK c2068g10OK) (PhysicalCap.append c2068g11OK c2068g12OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2068 rfl (by decide +kernel) (by decide +kernel)
def step2070 := priorityStep (5809209333333333333333341/6656000000000000000000000) (65402206666666666666666753/74880000000000000000000000) 1200793268899000000 219847000000 743395927000000
private def c2070g0Quotes : List (ℕ×ℕ) := [(37,3962),(3,3972),(36,3974),(2,3982),(3,3983),(27,3985),(2,3992),(5,3993),(9,3995),(23,3998),(1,4002),(2,4003),(11,4004),(12,4007),(2,4011),(0,4013)]
private def c2070g0 := absTableU 2 14184 c2070g0Quotes
private theorem c2070g0OK : p97.wheel.CapTable c2070g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14184 c2070g0Quotes (by decide +kernel)
private def c2070g1Quotes : List (ℕ×ℕ) := [(8,4014),(14,4017),(4,4021),(2,4023),(4,4024),(13,4026),(0,4028),(11,4029),(4,4031),(2,4033),(1,4034),(9,4035),(2,4036),(1,4038),(9,4039),(0,4041)]
private def c2070g1 := absTableU 2 14376 c2070g1Quotes
private theorem c2070g1OK : p97.wheel.CapTable c2070g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14376 c2070g1Quotes (by decide +kernel)
private def c2070g2Quotes : List (ℕ×ℕ) := [(4,4043),(4,4044),(6,4045),(5,4046),(12,4048),(1,4050),(5,4051),(6,4052),(5,4055),(2,4056),(4,4058),(3,4059),(5,4062),(2,4063),(10,4064),(0,4065)]
private def c2070g2 := absTableU 2 14488 c2070g2Quotes
private theorem c2070g2OK : p97.wheel.CapTable c2070g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14488 c2070g2Quotes (by decide +kernel)
private def c2070g3Quotes : List (ℕ×ℕ) := [(9,4067),(0,4068),(1,4069),(1,4070),(6,4071),(20,4072),(1,4075),(9,4076),(2,4077),(5,4079),(2,4080),(3,4081),(1,4083),(3,4084),(1,4085),(0,4086)]
private def c2070g3 := absTableU 2 14588 c2070g3Quotes
private theorem c2070g3OK : p97.wheel.CapTable c2070g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14588 c2070g3Quotes (by decide +kernel)
private def c2070g4Quotes : List (ℕ×ℕ) := [(13,4087),(0,4091),(23,4092),(2,4094),(1,4095),(2,4096),(6,4097),(1,4100),(7,4101),(4,4104),(4,4105),(0,4106),(1,4108),(6,4109),(14,4112),(0,4114)]
private def c2070g4 := absTableU 2 14671 c2070g4Quotes
private theorem c2070g4OK : p97.wheel.CapTable c2070g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14671 c2070g4Quotes (by decide +kernel)
private def c2070g5Quotes : List (ℕ×ℕ) := [(0,4116),(1,4117),(6,4118),(1,4119),(8,4120),(1,4121),(9,4122),(0,4124),(8,4125),(5,4127),(1,4128),(3,4129),(7,4131),(4,4133),(6,4134),(0,4135)]
private def c2070g5 := absTableU 2 14775 c2070g5Quotes
private theorem c2070g5OK : p97.wheel.CapTable c2070g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14775 c2070g5Quotes (by decide +kernel)
private def c2070g6Quotes : List (ℕ×ℕ) := [(1,4136),(0,4137),(1,4138),(5,4139),(2,4140),(4,4141),(1,4142),(4,4143),(0,4144),(9,4146),(1,4148),(4,4149),(0,4150),(1,4151),(6,4152),(0,4153)]
private def c2070g6 := absTableU 2 14851 c2070g6Quotes
private theorem c2070g6OK : p97.wheel.CapTable c2070g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14851 c2070g6Quotes (by decide +kernel)
private def c2070g7Quotes : List (ℕ×ℕ) := [(1,4154),(1,4155),(4,4156),(2,4158),(2,4160),(20,4161),(0,4163),(3,4164),(3,4166),(8,4167),(2,4168),(5,4169),(2,4170),(0,4171),(14,4172),(0,4173)]
private def c2070g7 := absTableU 2 14916 c2070g7Quotes
private theorem c2070g7OK : p97.wheel.CapTable c2070g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14916 c2070g7Quotes (by decide +kernel)
private def c2070g8Quotes : List (ℕ×ℕ) := [(18,4174),(3,4179),(6,4181),(0,4183),(4,4184),(11,4186),(6,4188),(5,4189),(1,4192),(8,4193),(7,4194),(1,4195),(2,4196),(1,4197),(0,4198),(0,4199)]
private def c2070g8 := absTableU 2 15000 c2070g8Quotes
private theorem c2070g8OK : p97.wheel.CapTable c2070g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15000 c2070g8Quotes (by decide +kernel)
private def c2070g9Quotes : List (ℕ×ℕ) := [(6,4200),(1,4202),(2,4203),(18,4205),(0,4209),(0,4210),(1,4211),(0,4212),(0,4213),(21,4214),(0,4217),(1,4218),(13,4219),(3,4221),(3,4223),(0,4224)]
private def c2070g9 := absTableU 2 15091 c2070g9Quotes
private theorem c2070g9OK : p97.wheel.CapTable c2070g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15091 c2070g9Quotes (by decide +kernel)
private def c2070g10Quotes : List (ℕ×ℕ) := [(17,4226),(3,4230),(3,4232),(1,4233),(4,4234),(16,4236),(2,4237),(1,4238),(18,4239),(1,4242),(5,4243),(0,4244),(11,4245),(4,4249),(2,4251),(0,4252)]
private def c2070g10 := absTableU 2 15185 c2070g10Quotes
private theorem c2070g10OK : p97.wheel.CapTable c2070g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15185 c2070g10Quotes (by decide +kernel)
private def c2070g11Quotes : List (ℕ×ℕ) := [(17,4255),(0,4258),(13,4259),(8,4261),(0,4262),(13,4263),(6,4268),(16,4270),(3,4272),(7,4273),(24,4274),(14,4280),(4,4284),(23,4287),(0,4293),(0,4294)]
private def c2070g11 := absTableU 2 15303 c2070g11Quotes
private theorem c2070g11OK : p97.wheel.CapTable c2070g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15303 c2070g11Quotes (by decide +kernel)
private def c2070g12Quotes : List (ℕ×ℕ) := [(2,4295),(11,4296),(8,4300),(4,4301),(3,4302),(18,4304),(25,4309),(3,4313),(6,4315),(16,4317),(4,4322),(6,4323),(16,4326),(6,4330),(9,4332),(0,4338)]
private def c2070g12 := absTableU 2 15468 c2070g12Quotes
private theorem c2070g12OK : p97.wheel.CapTable c2070g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15468 c2070g12Quotes (by decide +kernel)
private def c2070g13Quotes : List (ℕ×ℕ) := [(11,4341),(35,4343),(3,4350),(14,4351),(8,4357),(17,4358),(21,4363),(28,4370),(9,4377),(6,4380),(29,4381),(57,4389),(2,4405),(45,4406),(0,4420)]
private def c2070g13 := absTableU 2 15636 c2070g13Quotes
private theorem c2070g13OK : p97.wheel.CapTable c2070g13 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15636 c2070g13Quotes (by decide +kernel)
def box2070 := (((c2070g0 ++ (c2070g1 ++ c2070g2)) ++ ((c2070g3 ++ c2070g4) ++ (c2070g5 ++ c2070g6))) ++ ((c2070g7 ++ (c2070g8 ++ c2070g9)) ++ ((c2070g10 ++ c2070g11) ++ (c2070g12 ++ c2070g13))))
theorem paid2070 : PrimeHeightJob row job step2070 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2070g0OK (PhysicalCap.append c2070g1OK c2070g2OK)) (PhysicalCap.append (PhysicalCap.append c2070g3OK c2070g4OK) (PhysicalCap.append c2070g5OK c2070g6OK))) (PhysicalCap.append (PhysicalCap.append c2070g7OK (PhysicalCap.append c2070g8OK c2070g9OK)) (PhysicalCap.append (PhysicalCap.append c2070g10OK c2070g11OK) (PhysicalCap.append c2070g12OK c2070g13OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2070 rfl (by decide +kernel) (by decide +kernel)
def step2072 := priorityStep (65402206666666666666666753/74880000000000000000000000) (261803233333333333333333679/299520000000000000000000000) 1198387972720000000 219357000000 742843700000000
private def c2072g0Quotes : List (ℕ×ℕ) := [(41,3706),(9,3716),(12,3719),(19,3725),(5,3730),(15,3733),(27,3735),(5,3742),(3,3744),(1,3746),(35,3747),(8,3754),(2,3756),(0,3757),(5,3758),(0,3759)]
private def c2072g0 := absTableU 2 13188 c2072g0Quotes
private theorem c2072g0OK : p97.wheel.CapTable c2072g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13188 c2072g0Quotes (by decide +kernel)
private def c2072g1Quotes : List (ℕ×ℕ) := [(9,3763),(1,3765),(15,3766),(3,3771),(0,3772),(1,3773),(16,3774),(6,3776),(3,3778),(5,3780),(0,3783),(10,3784),(5,3786),(1,3788),(10,3789),(0,3792)]
private def c2072g1 := absTableU 2 13408 c2072g1Quotes
private theorem c2072g1OK : p97.wheel.CapTable c2072g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13408 c2072g1Quotes (by decide +kernel)
private def c2072g2Quotes : List (ℕ×ℕ) := [(1,3793),(5,3794),(12,3796),(1,3799),(4,3800),(2,3801),(9,3802),(1,3803),(1,3804),(2,3805),(1,3806),(2,3807),(19,3808),(0,3811),(0,3812),(0,3813)]
private def c2072g2 := absTableU 2 13510 c2072g2Quotes
private theorem c2072g2OK : p97.wheel.CapTable c2072g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13510 c2072g2Quotes (by decide +kernel)
private def c2072g3Quotes : List (ℕ×ℕ) := [(0,3814),(4,3815),(6,3816),(4,3819),(12,3821),(6,3823),(6,3824),(2,3826),(4,3827),(2,3828),(7,3829),(1,3830),(9,3831),(4,3832),(3,3833),(0,3834)]
private def c2072g3 := absTableU 2 13590 c2072g3Quotes
private theorem c2072g3OK : p97.wheel.CapTable c2072g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13590 c2072g3Quotes (by decide +kernel)
private def c2072g4Quotes : List (ℕ×ℕ) := [(8,3836),(3,3837),(4,3838),(2,3839),(0,3841),(13,3842),(1,3845),(12,3846),(4,3847),(1,3849),(1,3850),(5,3851),(4,3853),(7,3854),(1,3856),(0,3857)]
private def c2072g4 := absTableU 2 13677 c2072g4Quotes
private theorem c2072g4OK : p97.wheel.CapTable c2072g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13677 c2072g4Quotes (by decide +kernel)
private def c2072g5Quotes : List (ℕ×ℕ) := [(2,3861),(0,3862),(2,3863),(21,3864),(3,3868),(8,3870),(2,3871),(0,3872),(4,3873),(1,3874),(4,3875),(23,3876),(1,3878),(6,3880),(2,3882),(0,3883)]
private def c2072g5 := absTableU 2 13782 c2072g5Quotes
private theorem c2072g5OK : p97.wheel.CapTable c2072g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13782 c2072g5Quotes (by decide +kernel)
private def c2072g6Quotes : List (ℕ×ℕ) := [(2,3884),(13,3885),(2,3888),(1,3889),(16,3890),(12,3893),(9,3895),(2,3898),(3,3899),(2,3900),(0,3901),(6,3902),(9,3905),(0,3907),(16,3908),(0,3911)]
private def c2072g6 := absTableU 2 13878 c2072g6Quotes
private theorem c2072g6OK : p97.wheel.CapTable c2072g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13878 c2072g6Quotes (by decide +kernel)
private def c2072g7Quotes : List (ℕ×ℕ) := [(6,3912),(1,3914),(15,3915),(22,3918),(7,3923),(2,3925),(1,3926),(5,3927),(6,3930),(9,3932),(9,3934),(1,3937),(5,3938),(9,3941),(13,3943),(0,3945)]
private def c2072g7 := absTableU 2 13989 c2072g7Quotes
private theorem c2072g7OK : p97.wheel.CapTable c2072g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13989 c2072g7Quotes (by decide +kernel)
private def c2072g8Quotes : List (ℕ×ℕ) := [(5,3947),(4,3949),(4,3950),(2,3951),(25,3953),(14,3957),(5,3961),(14,3963),(4,3965),(6,3967),(1,3969),(2,3970),(4,3971),(22,3972),(2,3977),(0,3979)]
private def c2072g8 := absTableU 2 14119 c2072g8Quotes
private theorem c2072g8OK : p97.wheel.CapTable c2072g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14119 c2072g8Quotes (by decide +kernel)
private def c2072g9Quotes : List (ℕ×ℕ) := [(12,3981),(19,3983),(11,3988),(12,3992),(4,3996),(26,3997),(2,4003),(9,4004),(1,4006),(11,4007),(5,4010),(5,4014),(5,4016),(16,4018),(4,4023),(0,4025)]
private def c2072g9 := absTableU 2 14253 c2072g9Quotes
private theorem c2072g9OK : p97.wheel.CapTable c2072g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14253 c2072g9Quotes (by decide +kernel)
private def c2072g10Quotes : List (ℕ×ℕ) := [(3,4030),(24,4031),(5,4039),(16,4040),(17,4043),(4,4047),(9,4048),(10,4049),(6,4052),(5,4055),(17,4056),(39,4063),(32,4071),(21,4077),(8,4082),(0,4086)]
private def c2072g10 := absTableU 2 14436 c2072g10Quotes
private theorem c2072g10OK : p97.wheel.CapTable c2072g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14436 c2072g10Quotes (by decide +kernel)
private def c2072g11Quotes : List (ℕ×ℕ) := [(41,4090),(54,4098),(29,4116),(0,4124)]
private def c2072g11 := absTableU 2 14678 c2072g11Quotes
private theorem c2072g11OK : p97.wheel.CapTable c2072g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14678 c2072g11Quotes (by decide +kernel)
def box2072 := (((c2072g0 ++ (c2072g1 ++ c2072g2)) ++ (c2072g3 ++ (c2072g4 ++ c2072g5))) ++ ((c2072g6 ++ (c2072g7 ++ c2072g8)) ++ (c2072g9 ++ (c2072g10 ++ c2072g11))))
theorem paid2072 : PrimeHeightJob row job step2072 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2072g0OK (PhysicalCap.append c2072g1OK c2072g2OK)) (PhysicalCap.append c2072g3OK (PhysicalCap.append c2072g4OK c2072g5OK))) (PhysicalCap.append (PhysicalCap.append c2072g6OK (PhysicalCap.append c2072g7OK c2072g8OK)) (PhysicalCap.append c2072g9OK (PhysicalCap.append c2072g10OK c2072g11OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2072 rfl (by decide +kernel) (by decide +kernel)
def step2074 := priorityStep (261803233333333333333333679/299520000000000000000000000) (43666273333333333333333391/49920000000000000000000000) 1194595627477000000 218869000000 742292293000000
private def c2074g0Quotes : List (ℕ×ℕ) := [(23,3463),(23,3472),(10,3481),(11,3484),(3,3489),(6,3490),(22,3494),(6,3499),(6,3500),(5,3502),(3,3503),(5,3505),(8,3507),(22,3509),(0,3514),(0,3515)]
private def c2074g0 := absTableU 2 12286 c2074g0Quotes
private theorem c2074g0OK : p97.wheel.CapTable c2074g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12286 c2074g0Quotes (by decide +kernel)
private def c2074g1Quotes : List (ℕ×ℕ) := [(1,3516),(1,3517),(4,3518),(20,3520),(1,3525),(2,3526),(6,3527),(2,3528),(5,3530),(2,3531),(1,3532),(1,3533),(1,3534),(12,3535),(5,3537),(0,3540)]
private def c2074g1 := absTableU 2 12456 c2074g1Quotes
private theorem c2074g1OK : p97.wheel.CapTable c2074g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12456 c2074g1Quotes (by decide +kernel)
private def c2074g2Quotes : List (ℕ×ℕ) := [(4,3541),(5,3543),(15,3544),(4,3546),(1,3547),(2,3548),(7,3549),(1,3550),(4,3551),(1,3552),(5,3553),(1,3555),(2,3556),(6,3557),(2,3559),(0,3560)]
private def c2074g2 := absTableU 2 12541 c2074g2Quotes
private theorem c2074g2OK : p97.wheel.CapTable c2074g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12541 c2074g2Quotes (by decide +kernel)
private def c2074g3Quotes : List (ℕ×ℕ) := [(5,3561),(5,3563),(0,3564),(4,3565),(0,3566),(1,3567),(5,3568),(17,3570),(8,3572),(5,3573),(1,3575),(4,3577),(1,3578),(4,3579),(16,3581),(0,3583)]
private def c2074g3 := absTableU 2 12618 c2074g3Quotes
private theorem c2074g3OK : p97.wheel.CapTable c2074g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12618 c2074g3Quotes (by decide +kernel)
private def c2074g4Quotes : List (ℕ×ℕ) := [(5,3584),(1,3585),(2,3586),(3,3587),(4,3588),(9,3589),(1,3591),(3,3592),(3,3593),(6,3595),(11,3596),(2,3597),(7,3599),(2,3601),(3,3602),(0,3604)]
private def c2074g4 := absTableU 2 12715 c2074g4Quotes
private theorem c2074g4OK : p97.wheel.CapTable c2074g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12715 c2074g4Quotes (by decide +kernel)
private def c2074g5Quotes : List (ℕ×ℕ) := [(0,3605),(4,3606),(11,3607),(0,3610),(1,3611),(9,3612),(5,3613),(10,3615),(1,3617),(3,3618),(5,3619),(1,3620),(3,3621),(15,3623),(9,3626),(0,3628)]
private def c2074g5 := absTableU 2 12795 c2074g5Quotes
private theorem c2074g5OK : p97.wheel.CapTable c2074g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12795 c2074g5Quotes (by decide +kernel)
private def c2074g6Quotes : List (ℕ×ℕ) := [(2,3629),(6,3630),(0,3631),(14,3632),(1,3635),(18,3636),(0,3639),(1,3640),(5,3641),(11,3644),(1,3646),(8,3647),(3,3649),(1,3651),(4,3652),(0,3653)]
private def c2074g6 := absTableU 2 12890 c2074g6Quotes
private theorem c2074g6OK : p97.wheel.CapTable c2074g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12890 c2074g6Quotes (by decide +kernel)
private def c2074g7Quotes : List (ℕ×ℕ) := [(9,3654),(9,3655),(1,3656),(3,3657),(19,3659),(0,3662),(5,3663),(8,3664),(1,3665),(3,3666),(25,3668),(2,3674),(5,3675),(27,3677),(5,3683),(0,3685)]
private def c2074g7 := absTableU 2 12983 c2074g7Quotes
private theorem c2074g7OK : p97.wheel.CapTable c2074g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12983 c2074g7Quotes (by decide +kernel)
private def c2074g8Quotes : List (ℕ×ℕ) := [(2,3686),(0,3688),(1,3689),(9,3690),(4,3694),(9,3695),(17,3698),(2,3702),(4,3703),(2,3704),(3,3705),(1,3707),(14,3708),(9,3711),(6,3712),(0,3714)]
private def c2074g8 := absTableU 2 13125 c2074g8Quotes
private theorem c2074g8OK : p97.wheel.CapTable c2074g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13125 c2074g8Quotes (by decide +kernel)
private def c2074g9Quotes : List (ℕ×ℕ) := [(2,3715),(2,3716),(6,3717),(11,3719),(16,3724),(2,3728),(6,3729),(26,3733),(6,3738),(9,3740),(5,3742),(5,3744),(15,3747),(1,3750),(17,3751),(0,3754)]
private def c2074g9 := absTableU 2 13227 c2074g9Quotes
private theorem c2074g9OK : p97.wheel.CapTable c2074g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13227 c2074g9Quotes (by decide +kernel)
private def c2074g10Quotes : List (ℕ×ℕ) := [(2,3756),(8,3757),(15,3760),(9,3763),(7,3765),(13,3769),(2,3772),(1,3774),(21,3776),(3,3778),(6,3780),(5,3784),(6,3785),(24,3787),(3,3795),(0,3797)]
private def c2074g10 := absTableU 2 13380 c2074g10Quotes
private theorem c2074g10OK : p97.wheel.CapTable c2074g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13380 c2074g10Quotes (by decide +kernel)
private def c2074g11Quotes : List (ℕ×ℕ) := [(10,3798),(7,3800),(21,3802),(12,3808),(26,3810),(17,3819),(16,3823),(36,3827),(1,3834),(37,3836),(39,3846),(0,3856)]
private def c2074g11 := absTableU 2 13522 c2074g11Quotes
private theorem c2074g11OK : p97.wheel.CapTable c2074g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13522 c2074g11Quotes (by decide +kernel)
def box2074 := (((c2074g0 ++ (c2074g1 ++ c2074g2)) ++ (c2074g3 ++ (c2074g4 ++ c2074g5))) ++ ((c2074g6 ++ (c2074g7 ++ c2074g8)) ++ (c2074g9 ++ (c2074g10 ++ c2074g11))))
theorem paid2074 : PrimeHeightJob row job step2074 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2074g0OK (PhysicalCap.append c2074g1OK c2074g2OK)) (PhysicalCap.append c2074g3OK (PhysicalCap.append c2074g4OK c2074g5OK))) (PhysicalCap.append (PhysicalCap.append c2074g6OK (PhysicalCap.append c2074g7OK c2074g8OK)) (PhysicalCap.append c2074g9OK (PhysicalCap.append c2074g10OK c2074g11OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2074 rfl (by decide +kernel) (by decide +kernel)
def step2076 := priorityStep (43666273333333333333333391/49920000000000000000000000) (262192046666666666666667013/299520000000000000000000000) 1190097474007000000 218382000000 741741704000000
private def c2076g0Quotes : List (ℕ×ℕ) := [(29,3235),(20,3243),(14,3250),(13,3251),(8,3256),(2,3259),(11,3260),(5,3262),(5,3265),(46,3267),(6,3271),(0,3272),(1,3273),(2,3274),(21,3276),(0,3284)]
private def c2076g0 := absTableU 2 11380 c2076g0Quotes
private theorem c2076g0OK : p97.wheel.CapTable c2076g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11380 c2076g0Quotes (by decide +kernel)
private def c2076g1Quotes : List (ℕ×ℕ) := [(4,3285),(2,3287),(7,3288),(1,3290),(1,3291),(3,3292),(25,3293),(4,3297),(1,3299),(2,3300),(0,3301),(14,3302),(2,3304),(16,3305),(2,3308),(0,3309)]
private def c2076g1 := absTableU 2 11580 c2076g1Quotes
private theorem c2076g1OK : p97.wheel.CapTable c2076g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11580 c2076g1Quotes (by decide +kernel)
private def c2076g2Quotes : List (ℕ×ℕ) := [(1,3310),(11,3311),(7,3315),(6,3317),(0,3319),(1,3320),(3,3321),(0,3322),(9,3323),(6,3325),(3,3327),(6,3328),(2,3330),(4,3331),(3,3333),(0,3334)]
private def c2076g2 := absTableU 2 11688 c2076g2Quotes
private theorem c2076g2OK : p97.wheel.CapTable c2076g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11688 c2076g2Quotes (by decide +kernel)
private def c2076g3Quotes : List (ℕ×ℕ) := [(2,3336),(2,3338),(8,3340),(2,3341),(5,3342),(1,3344),(2,3345),(3,3346),(1,3347),(3,3348),(4,3349),(0,3350),(4,3351),(2,3352),(6,3353),(0,3354)]
private def c2076g3 := absTableU 2 11770 c2076g3Quotes
private theorem c2076g3OK : p97.wheel.CapTable c2076g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11770 c2076g3Quotes (by decide +kernel)
private def c2076g4Quotes : List (ℕ×ℕ) := [(17,3355),(4,3357),(0,3358),(1,3359),(11,3360),(0,3363),(4,3365),(5,3366),(1,3367),(13,3368),(4,3369),(11,3370),(5,3372),(2,3374),(1,3375),(0,3376)]
private def c2076g4 := absTableU 2 11836 c2076g4Quotes
private theorem c2076g4OK : p97.wheel.CapTable c2076g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11836 c2076g4Quotes (by decide +kernel)
private def c2076g5Quotes : List (ℕ×ℕ) := [(6,3377),(2,3378),(4,3379),(3,3381),(4,3382),(0,3385),(6,3386),(12,3388),(3,3389),(2,3390),(2,3391),(4,3392),(2,3393),(2,3394),(5,3395),(0,3397)]
private def c2076g5 := absTableU 2 11931 c2076g5Quotes
private theorem c2076g5OK : p97.wheel.CapTable c2076g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11931 c2076g5Quotes (by decide +kernel)
private def c2076g6Quotes : List (ℕ×ℕ) := [(5,3401),(5,3403),(1,3405),(0,3406),(13,3407),(8,3410),(3,3411),(4,3412),(2,3413),(2,3414),(30,3415),(1,3417),(0,3418),(2,3419),(4,3420),(0,3422)]
private def c2076g6 := absTableU 2 12019 c2076g6Quotes
private theorem c2076g6OK : p97.wheel.CapTable c2076g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12019 c2076g6Quotes (by decide +kernel)
private def c2076g7Quotes : List (ℕ×ℕ) := [(1,3424),(6,3425),(9,3427),(6,3430),(10,3433),(6,3435),(0,3437),(4,3438),(2,3440),(9,3441),(10,3443),(8,3444),(27,3446),(4,3450),(0,3451),(0,3452)]
private def c2076g7 := absTableU 2 12121 c2076g7Quotes
private theorem c2076g7OK : p97.wheel.CapTable c2076g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12121 c2076g7Quotes (by decide +kernel)
private def c2076g8Quotes : List (ℕ×ℕ) := [(9,3453),(4,3455),(6,3456),(4,3458),(11,3460),(5,3462),(16,3464),(13,3471),(11,3475),(1,3479),(0,3480),(5,3481),(7,3482),(4,3485),(1,3487),(0,3488)]
private def c2076g8 := absTableU 2 12243 c2076g8Quotes
private theorem c2076g8OK : p97.wheel.CapTable c2076g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12243 c2076g8Quotes (by decide +kernel)
private def c2076g9Quotes : List (ℕ×ℕ) := [(2,3491),(5,3493),(32,3496),(9,3502),(5,3505),(2,3507),(5,3508),(4,3509),(20,3511),(24,3516),(4,3523),(1,3525),(2,3526),(7,3527),(1,3529),(0,3530)]
private def c2076g9 := absTableU 2 12363 c2076g9Quotes
private theorem c2076g9OK : p97.wheel.CapTable c2076g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12363 c2076g9Quotes (by decide +kernel)
private def c2076g10Quotes : List (ℕ×ℕ) := [(14,3534),(16,3537),(5,3543),(14,3544),(5,3545),(1,3547),(17,3548),(6,3552),(15,3554),(13,3560),(8,3564),(31,3568),(18,3573),(35,3580),(52,3587),(0,3601)]
private def c2076g10 := absTableU 2 12514 c2076g10Quotes
private theorem c2076g10OK : p97.wheel.CapTable c2076g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12514 c2076g10Quotes (by decide +kernel)
def box2076 := (((c2076g0 ++ c2076g1) ++ (c2076g2 ++ (c2076g3 ++ c2076g4))) ++ ((c2076g5 ++ (c2076g6 ++ c2076g7)) ++ (c2076g8 ++ (c2076g9 ++ c2076g10))))
theorem paid2076 : PrimeHeightJob row job step2076 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2076g0OK c2076g1OK) (PhysicalCap.append c2076g2OK (PhysicalCap.append c2076g3OK c2076g4OK))) (PhysicalCap.append (PhysicalCap.append c2076g5OK (PhysicalCap.append c2076g6OK c2076g7OK)) (PhysicalCap.append c2076g8OK (PhysicalCap.append c2076g9OK c2076g10OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2076 rfl (by decide +kernel) (by decide +kernel)
def step2078 := priorityStep (262192046666666666666667013/299520000000000000000000000) (252294666666666666666667/288000000000000000000000) 1187117904725000000 217896000000 741191931000000
private def c2078g0Quotes : List (ℕ×ℕ) := [(31,3025),(8,3033),(10,3035),(12,3040),(19,3043),(4,3046),(6,3048),(12,3052),(2,3056),(2,3058),(7,3059),(6,3062),(4,3063),(0,3064),(5,3066),(0,3068)]
private def c2078g0 := absTableU 2 10583 c2078g0Quotes
private theorem c2078g0OK : p73.wheel.CapTable c2078g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10583 c2078g0Quotes (by decide +kernel)
private def c2078g1Quotes : List (ℕ×ℕ) := [(16,3069),(1,3071),(1,3072),(5,3073),(1,3075),(8,3076),(0,3077),(0,3078),(1,3079),(5,3080),(3,3081),(1,3082),(0,3083),(11,3084),(5,3085),(0,3086)]
private def c2078g1 := absTableU 2 10728 c2078g1Quotes
private theorem c2078g1OK : p73.wheel.CapTable c2078g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10728 c2078g1Quotes (by decide +kernel)
private def c2078g2Quotes : List (ℕ×ℕ) := [(10,3087),(8,3088),(2,3090),(1,3091),(5,3092),(6,3093),(1,3094),(8,3095),(0,3097),(1,3099),(3,3100),(5,3101),(13,3102),(0,3105),(7,3106),(0,3108)]
private def c2078g2 := absTableU 2 10808 c2078g2Quotes
private theorem c2078g2OK : p73.wheel.CapTable c2078g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10808 c2078g2Quotes (by decide +kernel)
private def c2078g3Quotes : List (ℕ×ℕ) := [(3,3109),(1,3110),(23,3111),(1,3114),(1,3115),(2,3116),(1,3117),(4,3118),(4,3120),(8,3122),(1,3124),(5,3125),(6,3126),(7,3129),(5,3130),(0,3131)]
private def c2078g3 := absTableU 2 10896 c2078g3Quotes
private theorem c2078g3OK : p73.wheel.CapTable c2078g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10896 c2078g3Quotes (by decide +kernel)
private def c2078g4Quotes : List (ℕ×ℕ) := [(9,3132),(7,3133),(3,3135),(2,3136),(2,3137),(5,3139),(9,3140),(3,3143),(9,3144),(0,3145),(1,3146),(8,3147),(0,3148),(4,3149),(5,3150),(0,3151)]
private def c2078g4 := absTableU 2 10985 c2078g4Quotes
private theorem c2078g4OK : p73.wheel.CapTable c2078g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10985 c2078g4Quotes (by decide +kernel)
private def c2078g5Quotes : List (ℕ×ℕ) := [(4,3152),(6,3153),(1,3155),(9,3156),(4,3159),(0,3160),(4,3161),(1,3162),(4,3163),(12,3164),(2,3167),(4,3168),(1,3169),(0,3170),(10,3172),(0,3173)]
private def c2078g5 := absTableU 2 11068 c2078g5Quotes
private theorem c2078g5OK : p73.wheel.CapTable c2078g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11068 c2078g5Quotes (by decide +kernel)
private def c2078g6Quotes : List (ℕ×ℕ) := [(1,3176),(8,3177),(14,3179),(5,3181),(2,3183),(15,3184),(1,3188),(4,3189),(3,3191),(5,3192),(2,3194),(9,3195),(2,3197),(3,3198),(1,3200),(0,3201)]
private def c2078g6 := absTableU 2 11155 c2078g6Quotes
private theorem c2078g6OK : p73.wheel.CapTable c2078g6 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11155 c2078g6Quotes (by decide +kernel)
private def c2078g7Quotes : List (ℕ×ℕ) := [(3,3204),(10,3206),(3,3209),(5,3210),(14,3211),(8,3213),(5,3216),(6,3217),(5,3218),(4,3220),(6,3222),(7,3225),(12,3229),(3,3230),(1,3232),(0,3233)]
private def c2078g7 := absTableU 2 11258 c2078g7Quotes
private theorem c2078g7OK : p73.wheel.CapTable c2078g7 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11258 c2078g7Quotes (by decide +kernel)
private def c2078g8Quotes : List (ℕ×ℕ) := [(18,3234),(1,3239),(6,3240),(9,3243),(4,3244),(1,3245),(3,3246),(10,3248),(3,3251),(14,3252),(1,3253),(4,3254),(2,3256),(1,3257),(2,3258),(0,3260)]
private def c2078g8 := absTableU 2 11367 c2078g8Quotes
private theorem c2078g8OK : p73.wheel.CapTable c2078g8 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11367 c2078g8Quotes (by decide +kernel)
private def c2078g9Quotes : List (ℕ×ℕ) := [(2,3262),(3,3263),(7,3264),(5,3265),(30,3268),(21,3271),(6,3274),(2,3275),(2,3277),(1,3279),(4,3280),(11,3281),(4,3286),(41,3288),(7,3298),(0,3301)]
private def c2078g9 := absTableU 2 11469 c2078g9Quotes
private theorem c2078g9OK : p73.wheel.CapTable c2078g9 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11469 c2078g9Quotes (by decide +kernel)
private def c2078g10Quotes : List (ℕ×ℕ) := [(7,3302),(0,3306),(30,3307),(30,3311),(8,3320),(3,3322),(0,3323),(1,3324),(19,3325),(44,3330),(2,3344),(1,3345),(78,3346),(2,3366),(0,3367)]
private def c2078g10 := absTableU 2 11633 c2078g10Quotes
private theorem c2078g10OK : p73.wheel.CapTable c2078g10 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11633 c2078g10Quotes (by decide +kernel)
def box2078 := (((c2078g0 ++ c2078g1) ++ (c2078g2 ++ (c2078g3 ++ c2078g4))) ++ ((c2078g5 ++ (c2078g6 ++ c2078g7)) ++ (c2078g8 ++ (c2078g9 ++ c2078g10))))
theorem paid2078 : PrimeHeightJob row job step2078 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2078g0OK c2078g1OK) (PhysicalCap.append c2078g2OK (PhysicalCap.append c2078g3OK c2078g4OK))) (PhysicalCap.append (PhysicalCap.append c2078g5OK (PhysicalCap.append c2078g6OK c2078g7OK)) (PhysicalCap.append c2078g8OK (PhysicalCap.append c2078g9OK c2078g10OK)))) row admiss degree 218 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2078 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2078
end ClosedCusp.SmallWheel217
