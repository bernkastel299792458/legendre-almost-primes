import S8.MiddleWheel.R216.Basis
import SmoothPrices.S8CapAppend
namespace ClosedCusp.SmallWheel216
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
open CutRow29At1Over20Curve13Over10Window216To217Span6Stop780
set_option maxRecDepth 260000
set_option maxHeartbeats 0
set_option Elab.async false
def step2064 := priorityStep (10867966666666666666666681/12480000000000000000000000) (261025606666666666666667011/299520000000000000000000000) 1211815036138000000 224413000000 745057546000000
private def c2064g0Quotes : List (ℕ×ℕ) := [(53,4655),(48,4668),(8,4680),(1,4682),(26,4683),(7,4692),(7,4694),(18,4698),(7,4700),(16,4703),(9,4705),(17,4707),(29,4710),(2,4715),(7,4717),(0,4718)]
private def c2064g0 := absTableU 2 16857 c2064g0Quotes
private theorem c2064g0OK : p97.wheel.CapTable c2064g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16857 c2064g0Quotes (by decide +kernel)
private def c2064g1Quotes : List (ℕ×ℕ) := [(12,4724),(1,4729),(21,4730),(4,4734),(4,4736),(6,4738),(0,4741),(28,4742),(2,4745),(12,4747),(4,4752),(5,4753),(0,4755),(29,4757),(13,4765),(0,4767)]
private def c2064g1 := absTableU 2 17151 c2064g1Quotes
private theorem c2064g1OK : p97.wheel.CapTable c2064g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17151 c2064g1Quotes (by decide +kernel)
private def c2064g2Quotes : List (ℕ×ℕ) := [(15,4769),(0,4771),(8,4772),(2,4775),(1,4776),(8,4777),(0,4780),(16,4781),(11,4783),(22,4789),(2,4791),(1,4792),(7,4793),(12,4796),(2,4797),(0,4799)]
private def c2064g2 := absTableU 2 17312 c2064g2Quotes
private theorem c2064g2OK : p97.wheel.CapTable c2064g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17312 c2064g2Quotes (by decide +kernel)
private def c2064g3Quotes : List (ℕ×ℕ) := [(12,4801),(2,4804),(6,4805),(3,4806),(15,4808),(20,4814),(2,4817),(4,4819),(2,4820),(3,4821),(3,4822),(1,4823),(16,4824),(10,4828),(5,4829),(0,4830)]
private def c2064g3 := absTableU 2 17438 c2064g3Quotes
private theorem c2064g3OK : p97.wheel.CapTable c2064g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17438 c2064g3Quotes (by decide +kernel)
private def c2064g4Quotes : List (ℕ×ℕ) := [(16,4834),(0,4836),(8,4837),(4,4839),(1,4840),(4,4841),(1,4842),(2,4843),(2,4845),(2,4847),(15,4848),(1,4855),(2,4856),(5,4857),(2,4858),(0,4860)]
private def c2064g4 := absTableU 2 17566 c2064g4Quotes
private theorem c2064g4OK : p97.wheel.CapTable c2064g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17566 c2064g4Quotes (by decide +kernel)
private def c2064g5Quotes : List (ℕ×ℕ) := [(0,4861),(1,4862),(2,4863),(10,4864),(4,4866),(0,4868),(0,4869),(2,4870),(15,4871),(1,4874),(2,4875),(17,4877),(2,4879),(0,4880),(2,4881),(0,4882)]
private def c2064g5 := absTableU 2 17655 c2064g5Quotes
private theorem c2064g5OK : p97.wheel.CapTable c2064g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17655 c2064g5Quotes (by decide +kernel)
private def c2064g6Quotes : List (ℕ×ℕ) := [(0,4883),(11,4884),(2,4886),(8,4887),(2,4890),(4,4891),(5,4892),(14,4894),(2,4897),(3,4899),(13,4900),(0,4901),(13,4902),(6,4905),(13,4906),(0,4907)]
private def c2064g6 := absTableU 2 17733 c2064g6Quotes
private theorem c2064g6OK : p97.wheel.CapTable c2064g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17733 c2064g6Quotes (by decide +kernel)
private def c2064g7Quotes : List (ℕ×ℕ) := [(0,4911),(0,4912),(2,4913),(8,4915),(13,4916),(2,4921),(1,4922),(12,4923),(7,4924),(2,4926),(11,4928),(2,4932),(33,4933),(2,4938),(0,4939),(0,4940)]
private def c2064g7 := absTableU 2 17853 c2064g7Quotes
private theorem c2064g7OK : p97.wheel.CapTable c2064g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17853 c2064g7Quotes (by decide +kernel)
private def c2064g8Quotes : List (ℕ×ℕ) := [(2,4943),(0,4944),(16,4945),(12,4948),(19,4952),(17,4954),(5,4956),(9,4958),(2,4960),(1,4962),(1,4963),(3,4964),(3,4965),(8,4967),(15,4969),(0,4970)]
private def c2064g8 := absTableU 2 17973 c2064g8Quotes
private theorem c2064g8OK : p97.wheel.CapTable c2064g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17973 c2064g8Quotes (by decide +kernel)
private def c2064g9Quotes : List (ℕ×ℕ) := [(1,4971),(0,4972),(20,4973),(19,4979),(0,4983),(13,4984),(9,4986),(29,4989),(7,4996),(2,5001),(5,5002),(14,5003),(5,5004),(11,5005),(2,5007),(0,5009)]
private def c2064g9 := absTableU 2 18106 c2064g9Quotes
private theorem c2064g9OK : p97.wheel.CapTable c2064g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18106 c2064g9Quotes (by decide +kernel)
private def c2064g10Quotes : List (ℕ×ℕ) := [(2,5015),(16,5016),(1,5019),(10,5020),(11,5023),(21,5026),(2,5030),(13,5031),(12,5035),(5,5039),(4,5040),(6,5044),(2,5047),(13,5051),(0,5053),(0,5054)]
private def c2064g10 := absTableU 2 18273 c2064g10Quotes
private theorem c2064g10OK : p97.wheel.CapTable c2064g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18273 c2064g10Quotes (by decide +kernel)
private def c2064g11Quotes : List (ℕ×ℕ) := [(62,5057),(2,5070),(5,5072),(13,5074),(0,5078),(14,5079),(67,5084),(12,5098),(10,5100),(9,5103),(1,5104),(15,5105),(37,5110),(33,5115),(19,5127),(0,5132)]
private def c2064g11 := absTableU 2 18418 c2064g11Quotes
private theorem c2064g11OK : p97.wheel.CapTable c2064g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18418 c2064g11Quotes (by decide +kernel)
private def c2064g12Quotes : List (ℕ×ℕ) := [(13,5133),(40,5138),(55,5147),(20,5161),(89,5165),(0,5190)]
private def c2064g12 := absTableU 2 18733 c2064g12Quotes
private theorem c2064g12OK : p97.wheel.CapTable c2064g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 18733 c2064g12Quotes (by decide +kernel)
def box2064 := (((c2064g0 ++ (c2064g1 ++ c2064g2)) ++ (c2064g3 ++ (c2064g4 ++ c2064g5))) ++ ((c2064g6 ++ (c2064g7 ++ c2064g8)) ++ ((c2064g9 ++ c2064g10) ++ (c2064g11 ++ c2064g12))))
theorem paid2064 : PrimeHeightJob row job step2064 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2064g0OK (PhysicalCap.append c2064g1OK c2064g2OK)) (PhysicalCap.append c2064g3OK (PhysicalCap.append c2064g4OK c2064g5OK))) (PhysicalCap.append (PhysicalCap.append c2064g6OK (PhysicalCap.append c2064g7OK c2064g8OK)) (PhysicalCap.append (PhysicalCap.append c2064g9OK c2064g10OK) (PhysicalCap.append c2064g11OK c2064g12OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2064 rfl (by decide +kernel) (by decide +kernel)
def step2066 := priorityStep (261025606666666666666667011/299520000000000000000000000) (130610006666666666666666839/149760000000000000000000000) 1207660095579000000 223912000000 744502848000000
private def c2066g0Quotes : List (ℕ×ℕ) := [(43,4349),(6,4361),(25,4364),(6,4372),(18,4375),(20,4378),(1,4383),(8,4384),(24,4386),(6,4393),(2,4395),(11,4396),(22,4400),(6,4405),(6,4407),(0,4409)]
private def c2066g0 := absTableU 2 15681 c2066g0Quotes
private theorem c2066g0OK : p97.wheel.CapTable c2066g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15681 c2066g0Quotes (by decide +kernel)
private def c2066g1Quotes : List (ℕ×ℕ) := [(6,4413),(1,4416),(3,4417),(1,4418),(12,4419),(10,4422),(3,4425),(1,4426),(8,4427),(10,4429),(22,4430),(2,4434),(1,4435),(13,4436),(6,4437),(0,4439)]
private def c2066g1 := absTableU 2 15918 c2066g1Quotes
private theorem c2066g1OK : p97.wheel.CapTable c2066g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15918 c2066g1Quotes (by decide +kernel)
private def c2066g2Quotes : List (ℕ×ℕ) := [(3,4441),(9,4444),(9,4447),(22,4449),(2,4452),(5,4453),(27,4455),(0,4459),(9,4460),(5,4463),(0,4465),(4,4466),(13,4468),(1,4473),(5,4474),(0,4476)]
private def c2066g2 := absTableU 2 16036 c2066g2Quotes
private theorem c2066g2OK : p97.wheel.CapTable c2066g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16036 c2066g2Quotes (by decide +kernel)
private def c2066g3Quotes : List (ℕ×ℕ) := [(0,4478),(3,4479),(21,4481),(2,4483),(11,4484),(0,4488),(3,4489),(9,4490),(2,4491),(1,4492),(1,4493),(4,4494),(10,4495),(1,4497),(1,4499),(0,4500)]
private def c2066g3 := absTableU 2 16173 c2066g3Quotes
private theorem c2066g3OK : p97.wheel.CapTable c2066g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16173 c2066g3Quotes (by decide +kernel)
private def c2066g4Quotes : List (ℕ×ℕ) := [(4,4502),(0,4505),(3,4506),(27,4507),(8,4508),(1,4510),(1,4511),(1,4512),(2,4513),(4,4514),(1,4515),(8,4516),(1,4518),(9,4519),(1,4520),(0,4521)]
private def c2066g4 := absTableU 2 16261 c2066g4Quotes
private theorem c2066g4OK : p97.wheel.CapTable c2066g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16261 c2066g4Quotes (by decide +kernel)
private def c2066g5Quotes : List (ℕ×ℕ) := [(17,4522),(12,4523),(8,4526),(4,4529),(4,4531),(0,4533),(0,4534),(7,4535),(3,4536),(4,4538),(3,4539),(21,4540),(6,4544),(2,4546),(0,4547),(0,4548)]
private def c2066g5 := absTableU 2 16350 c2066g5Quotes
private theorem c2066g5OK : p97.wheel.CapTable c2066g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16350 c2066g5Quotes (by decide +kernel)
private def c2066g6Quotes : List (ℕ×ℕ) := [(20,4549),(8,4551),(5,4554),(6,4555),(1,4558),(2,4559),(8,4560),(0,4562),(5,4563),(4,4564),(6,4567),(16,4568),(6,4571),(11,4573),(2,4578),(0,4579)]
private def c2066g6 := absTableU 2 16458 c2066g6Quotes
private theorem c2066g6OK : p97.wheel.CapTable c2066g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16458 c2066g6Quotes (by decide +kernel)
private def c2066g7Quotes : List (ℕ×ℕ) := [(1,4581),(7,4582),(2,4585),(6,4587),(4,4588),(2,4589),(20,4590),(17,4595),(2,4598),(0,4599),(1,4600),(11,4601),(11,4603),(0,4605),(4,4606),(0,4608)]
private def c2066g7 := absTableU 2 16583 c2066g7Quotes
private theorem c2066g7OK : p97.wheel.CapTable c2066g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16583 c2066g7Quotes (by decide +kernel)
private def c2066g8Quotes : List (ℕ×ℕ) := [(5,4610),(0,4611),(1,4612),(1,4613),(6,4614),(4,4616),(2,4619),(6,4620),(20,4621),(18,4625),(2,4628),(4,4630),(7,4632),(3,4633),(2,4634),(0,4636)]
private def c2066g8 := absTableU 2 16692 c2066g8Quotes
private theorem c2066g8OK : p97.wheel.CapTable c2066g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16692 c2066g8Quotes (by decide +kernel)
private def c2066g9Quotes : List (ℕ×ℕ) := [(7,4640),(5,4642),(2,4643),(3,4644),(5,4646),(10,4649),(2,4650),(12,4652),(8,4656),(4,4658),(0,4661),(13,4662),(2,4664),(17,4665),(4,4666),(0,4669)]
private def c2066g9 := absTableU 2 16804 c2066g9Quotes
private theorem c2066g9OK : p97.wheel.CapTable c2066g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16804 c2066g9Quotes (by decide +kernel)
private def c2066g10Quotes : List (ℕ×ℕ) := [(6,4674),(0,4675),(10,4676),(6,4681),(7,4682),(10,4686),(9,4688),(12,4692),(23,4697),(1,4701),(29,4702),(0,4706),(9,4707),(7,4709),(19,4710),(0,4714)]
private def c2066g10 := absTableU 2 16943 c2066g10Quotes
private theorem c2066g10OK : p97.wheel.CapTable c2066g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16943 c2066g10Quotes (by decide +kernel)
private def c2066g11Quotes : List (ℕ×ℕ) := [(25,4715),(8,4722),(3,4724),(32,4728),(2,4734),(3,4735),(4,4737),(1,4739),(5,4740),(0,4743),(49,4744),(3,4754),(5,4757),(22,4760),(14,4764),(0,4767)]
private def c2066g11 := absTableU 2 17116 c2066g11Quotes
private theorem c2066g11OK : p97.wheel.CapTable c2066g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17116 c2066g11Quotes (by decide +kernel)
private def c2066g12Quotes : List (ℕ×ℕ) := [(66,4769),(30,4787),(7,4793),(15,4796),(28,4799),(67,4807),(3,4826),(29,4827),(51,4833),(0,4850)]
private def c2066g12 := absTableU 2 17312 c2066g12Quotes
private theorem c2066g12OK : p97.wheel.CapTable c2066g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 17312 c2066g12Quotes (by decide +kernel)
def box2066 := (((c2066g0 ++ (c2066g1 ++ c2066g2)) ++ (c2066g3 ++ (c2066g4 ++ c2066g5))) ++ ((c2066g6 ++ (c2066g7 ++ c2066g8)) ++ ((c2066g9 ++ c2066g10) ++ (c2066g11 ++ c2066g12))))
theorem paid2066 : PrimeHeightJob row job step2066 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2066g0OK (PhysicalCap.append c2066g1OK c2066g2OK)) (PhysicalCap.append c2066g3OK (PhysicalCap.append c2066g4OK c2066g5OK))) (PhysicalCap.append (PhysicalCap.append c2066g6OK (PhysicalCap.append c2066g7OK c2066g8OK)) (PhysicalCap.append (PhysicalCap.append c2066g9OK c2066g10OK) (PhysicalCap.append c2066g11OK c2066g12OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2066 rfl (by decide +kernel) (by decide +kernel)
def step2068 := priorityStep (130610006666666666666666839/149760000000000000000000000) (5809209333333333333333341/6656000000000000000000000) 1204707807387000000 223412000000 743948976000000
private def c2068g0Quotes : List (ℕ×ℕ) := [(45,4068),(26,4078),(5,4087),(45,4089),(1,4099),(19,4100),(2,4106),(36,4109),(10,4119),(11,4121),(8,4124),(6,4126),(7,4128),(18,4132),(13,4136),(0,4141)]
private def c2068g0 := absTableU 2 14598 c2068g0Quotes
private theorem c2068g0OK : p97.wheel.CapTable c2068g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14598 c2068g0Quotes (by decide +kernel)
private def c2068g1Quotes : List (ℕ×ℕ) := [(6,4142),(0,4144),(16,4146),(2,4150),(6,4152),(10,4153),(1,4154),(4,4155),(1,4157),(5,4158),(20,4161),(0,4163),(1,4164),(14,4165),(8,4168),(0,4170)]
private def c2068g1 := absTableU 2 14870 c2068g1Quotes
private theorem c2068g1OK : p97.wheel.CapTable c2068g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14870 c2068g1Quotes (by decide +kernel)
private def c2068g2Quotes : List (ℕ×ℕ) := [(0,4171),(14,4172),(4,4173),(0,4175),(14,4176),(3,4179),(6,4181),(0,4183),(4,4184),(3,4186),(7,4187),(8,4188),(2,4190),(11,4191),(9,4194),(0,4196)]
private def c2068g2 := absTableU 2 14982 c2068g2Quotes
private theorem c2068g2OK : p97.wheel.CapTable c2068g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14982 c2068g2Quotes (by decide +kernel)
private def c2068g3Quotes : List (ℕ×ℕ) := [(2,4199),(1,4200),(6,4201),(1,4203),(0,4204),(12,4205),(3,4206),(0,4207),(0,4208),(4,4209),(13,4213),(2,4215),(5,4216),(0,4217),(1,4218),(0,4219)]
private def c2068g3 := absTableU 2 15088 c2068g3Quotes
private theorem c2068g3OK : p97.wheel.CapTable c2068g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15088 c2068g3Quotes (by decide +kernel)
private def c2068g4Quotes : List (ℕ×ℕ) := [(15,4220),(6,4223),(6,4225),(4,4226),(1,4227),(7,4228),(2,4229),(1,4230),(1,4231),(5,4232),(2,4234),(1,4235),(16,4236),(2,4237),(1,4238),(0,4239)]
private def c2068g4 := absTableU 2 15155 c2068g4Quotes
private theorem c2068g4OK : p97.wheel.CapTable c2068g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15155 c2068g4Quotes (by decide +kernel)
private def c2068g5Quotes : List (ℕ×ℕ) := [(17,4240),(1,4242),(5,4243),(2,4244),(0,4246),(1,4247),(6,4248),(7,4249),(1,4252),(2,4253),(12,4254),(9,4256),(4,4257),(0,4258),(13,4259),(0,4261)]
private def c2068g5 := absTableU 2 15241 c2068g5Quotes
private theorem c2068g5OK : p97.wheel.CapTable c2068g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15241 c2068g5Quotes (by decide +kernel)
private def c2068g6Quotes : List (ℕ×ℕ) := [(5,4264),(2,4265),(3,4267),(26,4269),(7,4273),(6,4274),(10,4276),(3,4277),(4,4279),(12,4282),(1,4284),(0,4285),(19,4286),(2,4291),(5,4292),(0,4295)]
private def c2068g6 := absTableU 2 15348 c2068g6Quotes
private theorem c2068g6OK : p97.wheel.CapTable c2068g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15348 c2068g6Quotes (by decide +kernel)
private def c2068g7Quotes : List (ℕ×ℕ) := [(4,4299),(8,4300),(8,4301),(11,4304),(2,4307),(9,4308),(1,4310),(5,4311),(11,4312),(1,4313),(1,4314),(17,4315),(1,4319),(12,4320),(7,4325),(0,4328)]
private def c2068g7 := absTableU 2 15478 c2068g7Quotes
private theorem c2068g7OK : p97.wheel.CapTable c2068g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15478 c2068g7Quotes (by decide +kernel)
private def c2068g8Quotes : List (ℕ×ℕ) := [(8,4330),(2,4334),(30,4335),(2,4342),(16,4344),(17,4345),(8,4350),(0,4352),(2,4353),(2,4354),(11,4355),(10,4358),(1,4360),(9,4361),(22,4365),(0,4372)]
private def c2068g8 := absTableU 2 15603 c2068g8Quotes
private theorem c2068g8OK : p97.wheel.CapTable c2068g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15603 c2068g8Quotes (by decide +kernel)
private def c2068g9Quotes : List (ℕ×ℕ) := [(0,4375),(14,4376),(4,4377),(12,4379),(7,4382),(8,4384),(15,4386),(15,4391),(7,4395),(4,4398),(1,4399),(16,4400),(40,4403),(1,4414),(7,4415),(0,4418)]
private def c2068g9 := absTableU 2 15765 c2068g9Quotes
private theorem c2068g9OK : p97.wheel.CapTable c2068g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15765 c2068g9Quotes (by decide +kernel)
private def c2068g10Quotes : List (ℕ×ℕ) := [(7,4421),(3,4423),(14,4425),(23,4429),(39,4432),(6,4441),(7,4445),(31,4448),(2,4452),(5,4453),(57,4455),(14,4470),(46,4476),(2,4486),(14,4488),(0,4491)]
private def c2068g10 := absTableU 2 15945 c2068g10Quotes
private theorem c2068g10OK : p97.wheel.CapTable c2068g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15945 c2068g10Quotes (by decide +kernel)
private def c2068g11Quotes : List (ℕ×ℕ) := [(9,4502),(53,4507),(46,4517),(0,4524)]
private def c2068g11 := absTableU 2 16261 c2068g11Quotes
private theorem c2068g11OK : p97.wheel.CapTable c2068g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 16261 c2068g11Quotes (by decide +kernel)
def box2068 := (((c2068g0 ++ (c2068g1 ++ c2068g2)) ++ (c2068g3 ++ (c2068g4 ++ c2068g5))) ++ ((c2068g6 ++ (c2068g7 ++ c2068g8)) ++ (c2068g9 ++ (c2068g10 ++ c2068g11))))
theorem paid2068 : PrimeHeightJob row job step2068 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2068g0OK (PhysicalCap.append c2068g1OK c2068g2OK)) (PhysicalCap.append c2068g3OK (PhysicalCap.append c2068g4OK c2068g5OK))) (PhysicalCap.append (PhysicalCap.append c2068g6OK (PhysicalCap.append c2068g7OK c2068g8OK)) (PhysicalCap.append c2068g9OK (PhysicalCap.append c2068g10OK c2068g11OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2068 rfl (by decide +kernel) (by decide +kernel)
def step2070 := priorityStep (5809209333333333333333341/6656000000000000000000000) (65402206666666666666666753/74880000000000000000000000) 1199811510980000000 222914000000 743395927000000
private def c2070g0Quotes : List (ℕ×ℕ) := [(23,3799),(7,3805),(20,3808),(0,3812),(16,3813),(0,3817),(2,3819),(14,3820),(6,3823),(6,3824),(7,3826),(12,3828),(14,3831),(3,3833),(14,3834),(0,3838)]
private def c2070g0 := absTableU 2 13531 c2070g0Quotes
private theorem c2070g0OK : p97.wheel.CapTable c2070g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13531 c2070g0Quotes (by decide +kernel)
private def c2070g1Quotes : List (ℕ×ℕ) := [(2,3839),(8,3841),(5,3843),(1,3845),(14,3846),(2,3848),(1,3849),(5,3850),(8,3852),(7,3855),(2,3857),(3,3858),(5,3859),(10,3860),(2,3861),(0,3862)]
private def c2070g1 := absTableU 2 13695 c2070g1Quotes
private theorem c2070g1OK : p97.wheel.CapTable c2070g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13695 c2070g1Quotes (by decide +kernel)
private def c2070g2Quotes : List (ℕ×ℕ) := [(24,3863),(1,3868),(1,3869),(17,3870),(1,3874),(4,3875),(23,3876),(1,3878),(11,3880),(16,3884),(2,3888),(1,3889),(5,3890),(10,3892),(9,3893),(0,3894)]
private def c2070g2 := absTableU 2 13786 c2070g2Quotes
private theorem c2070g2OK : p97.wheel.CapTable c2070g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13786 c2070g2Quotes (by decide +kernel)
private def c2070g3Quotes : List (ℕ×ℕ) := [(2,3895),(4,3896),(1,3897),(6,3898),(5,3900),(2,3903),(1,3904),(9,3905),(0,3907),(1,3908),(17,3909),(5,3912),(2,3913),(3,3915),(1,3916),(0,3917)]
private def c2070g3 := absTableU 2 13930 c2070g3Quotes
private theorem c2070g3OK : p97.wheel.CapTable c2070g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13930 c2070g3Quotes (by decide +kernel)
private def c2070g4Quotes : List (ℕ×ℕ) := [(1,3918),(3,3919),(16,3921),(2,3923),(4,3924),(2,3925),(1,3926),(1,3927),(2,3928),(6,3929),(8,3931),(1,3933),(1,3934),(7,3935),(1,3937),(0,3938)]
private def c2070g4 := absTableU 2 14014 c2070g4Quotes
private theorem c2070g4OK : p97.wheel.CapTable c2070g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14014 c2070g4Quotes (by decide +kernel)
private def c2070g5Quotes : List (ℕ×ℕ) := [(0,3940),(0,3941),(20,3942),(1,3944),(3,3945),(4,3947),(5,3948),(4,3950),(2,3951),(1,3953),(1,3954),(21,3955),(1,3957),(0,3958),(4,3959),(0,3960)]
private def c2070g5 := absTableU 2 14090 c2070g5Quotes
private theorem c2070g5OK : p97.wheel.CapTable c2070g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14090 c2070g5Quotes (by decide +kernel)
private def c2070g6Quotes : List (ℕ×ℕ) := [(5,3961),(16,3963),(2,3966),(0,3967),(5,3968),(4,3969),(4,3971),(1,3972),(20,3973),(1,3977),(3,3978),(14,3980),(2,3983),(0,3984),(12,3985),(0,3986)]
private def c2070g6 := absTableU 2 14179 c2070g6Quotes
private theorem c2070g6OK : p97.wheel.CapTable c2070g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14179 c2070g6Quotes (by decide +kernel)
private def c2070g7Quotes : List (ℕ×ℕ) := [(6,3988),(1,3989),(0,3990),(1,3991),(5,3992),(6,3994),(5,3996),(11,3998),(4,3999),(6,4000),(4,4002),(11,4004),(2,4007),(8,4009),(0,4010),(0,4011)]
private def c2070g7 := absTableU 2 14286 c2070g7Quotes
private theorem c2070g7OK : p97.wheel.CapTable c2070g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14286 c2070g7Quotes (by decide +kernel)
private def c2070g8Quotes : List (ℕ×ℕ) := [(5,4012),(8,4015),(11,4018),(9,4021),(2,4025),(13,4026),(0,4028),(7,4029),(8,4030),(2,4033),(11,4034),(2,4036),(1,4038),(22,4039),(4,4043),(0,4044)]
private def c2070g8 := absTableU 2 14373 c2070g8Quotes
private theorem c2070g8OK : p97.wheel.CapTable c2070g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14373 c2070g8Quotes (by decide +kernel)
private def c2070g9Quotes : List (ℕ×ℕ) := [(0,4046),(4,4047),(9,4048),(4,4049),(5,4051),(12,4052),(1,4056),(0,4057),(4,4058),(9,4059),(13,4063),(3,4065),(17,4066),(3,4069),(7,4071),(0,4073)]
private def c2070g9 := absTableU 2 14505 c2070g9Quotes
private theorem c2070g9OK : p97.wheel.CapTable c2070g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14505 c2070g9Quotes (by decide +kernel)
private def c2070g10Quotes : List (ℕ×ℕ) := [(12,4075),(14,4078),(18,4083),(6,4090),(24,4091),(2,4094),(7,4095),(9,4098),(3,4103),(9,4104),(24,4106),(2,4114),(4,4115),(22,4118),(6,4123),(0,4124)]
private def c2070g10 := absTableU 2 14631 c2070g10Quotes
private theorem c2070g10OK : p97.wheel.CapTable c2070g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14631 c2070g10Quotes (by decide +kernel)
private def c2070g11Quotes : List (ℕ×ℕ) := [(7,4125),(0,4126),(7,4127),(27,4129),(22,4138),(0,4144),(11,4146),(5,4149),(1,4151),(19,4152),(1,4155),(25,4156),(14,4162),(11,4167),(24,4169),(0,4173)]
private def c2070g11 := absTableU 2 14809 c2070g11Quotes
private theorem c2070g11OK : p97.wheel.CapTable c2070g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 14809 c2070g11Quotes (by decide +kernel)
private def c2070g12Quotes : List (ℕ×ℕ) := [(18,4176),(16,4181),(16,4187),(3,4190),(23,4192),(42,4197),(21,4214),(65,4217),(0,4235)]
private def c2070g12 := absTableU 2 15004 c2070g12Quotes
private theorem c2070g12OK : p97.wheel.CapTable c2070g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 15004 c2070g12Quotes (by decide +kernel)
def box2070 := (((c2070g0 ++ (c2070g1 ++ c2070g2)) ++ (c2070g3 ++ (c2070g4 ++ c2070g5))) ++ ((c2070g6 ++ (c2070g7 ++ c2070g8)) ++ ((c2070g9 ++ c2070g10) ++ (c2070g11 ++ c2070g12))))
theorem paid2070 : PrimeHeightJob row job step2070 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2070g0OK (PhysicalCap.append c2070g1OK c2070g2OK)) (PhysicalCap.append c2070g3OK (PhysicalCap.append c2070g4OK c2070g5OK))) (PhysicalCap.append (PhysicalCap.append c2070g6OK (PhysicalCap.append c2070g7OK c2070g8OK)) (PhysicalCap.append (PhysicalCap.append c2070g9OK c2070g10OK) (PhysicalCap.append c2070g11OK c2070g12OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2070 rfl (by decide +kernel) (by decide +kernel)
def step2072 := priorityStep (65402206666666666666666753/74880000000000000000000000) (261803233333333333333333679/299520000000000000000000000) 1196084328637000000 222418000000 742843700000000
private def c2072g0Quotes : List (ℕ×ℕ) := [(24,3551),(2,3559),(19,3560),(2,3566),(23,3568),(8,3572),(12,3573),(1,3578),(21,3579),(5,3583),(5,3584),(1,3585),(2,3586),(20,3587),(3,3592),(0,3593)]
private def c2072g0 := absTableU 2 12588 c2072g0Quotes
private theorem c2072g0OK : p97.wheel.CapTable c2072g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12588 c2072g0Quotes (by decide +kernel)
private def c2072g1Quotes : List (ℕ×ℕ) := [(1,3594),(6,3595),(22,3596),(2,3601),(1,3602),(1,3603),(2,3604),(0,3605),(4,3606),(12,3607),(1,3611),(15,3612),(10,3615),(1,3617),(9,3618),(0,3620)]
private def c2072g1 := absTableU 2 12753 c2072g1Quotes
private theorem c2072g1OK : p97.wheel.CapTable c2072g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12753 c2072g1Quotes (by decide +kernel)
private def c2072g2Quotes : List (ℕ×ℕ) := [(7,3621),(2,3624),(8,3625),(7,3626),(1,3627),(2,3628),(9,3629),(0,3631),(6,3632),(9,3633),(12,3636),(5,3638),(0,3639),(1,3640),(4,3641),(0,3643)]
private def c2072g2 := absTableU 2 12857 c2072g2Quotes
private theorem c2072g2OK : p97.wheel.CapTable c2072g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12857 c2072g2Quotes (by decide +kernel)
private def c2072g3Quotes : List (ℕ×ℕ) := [(4,3644),(6,3645),(5,3646),(4,3648),(0,3649),(2,3650),(1,3651),(17,3652),(9,3655),(1,3656),(3,3657),(4,3659),(2,3660),(11,3661),(0,3662),(0,3663)]
private def c2072g3 := absTableU 2 12946 c2072g3Quotes
private theorem c2072g3OK : p97.wheel.CapTable c2072g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12946 c2072g3Quotes (by decide +kernel)
private def c2072g4Quotes : List (ℕ×ℕ) := [(2,3666),(0,3667),(17,3668),(1,3671),(8,3672),(5,3675),(5,3677),(0,3678),(2,3679),(4,3680),(3,3681),(8,3682),(11,3683),(1,3687),(0,3688),(0,3689)]
private def c2072g4 := absTableU 2 13047 c2072g4Quotes
private theorem c2072g4OK : p97.wheel.CapTable c2072g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13047 c2072g4Quotes (by decide +kernel)
private def c2072g5Quotes : List (ℕ×ℕ) := [(0,3690),(13,3692),(5,3695),(2,3696),(0,3697),(5,3698),(11,3700),(2,3702),(4,3703),(2,3704),(2,3705),(0,3706),(13,3707),(1,3709),(0,3710),(0,3711)]
private def c2072g5 := absTableU 2 13131 c2072g5Quotes
private theorem c2072g5OK : p97.wheel.CapTable c2072g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13131 c2072g5Quotes (by decide +kernel)
private def c2072g6Quotes : List (ℕ×ℕ) := [(1,3712),(4,3713),(3,3714),(2,3715),(2,3716),(0,3717),(8,3718),(1,3720),(9,3721),(13,3726),(2,3728),(0,3729),(4,3730),(0,3732),(15,3733),(0,3735)]
private def c2072g6 := absTableU 2 13216 c2072g6Quotes
private theorem c2072g6OK : p97.wheel.CapTable c2072g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13216 c2072g6Quotes (by decide +kernel)
private def c2072g7Quotes : List (ℕ×ℕ) := [(2,3736),(0,3737),(1,3738),(4,3739),(7,3740),(4,3741),(2,3743),(3,3744),(1,3746),(0,3747),(8,3748),(5,3749),(1,3750),(2,3751),(14,3752),(0,3754)]
private def c2072g7 := absTableU 2 13302 c2072g7Quotes
private theorem c2072g7OK : p97.wheel.CapTable c2072g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13302 c2072g7Quotes (by decide +kernel)
private def c2072g8Quotes : List (ℕ×ℕ) := [(5,3755),(3,3756),(8,3758),(11,3761),(5,3762),(8,3764),(4,3766),(10,3768),(3,3771),(3,3772),(15,3775),(4,3776),(1,3777),(2,3778),(3,3779),(0,3781)]
private def c2072g8 := absTableU 2 13374 c2072g8Quotes
private theorem c2072g8OK : p97.wheel.CapTable c2072g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13374 c2072g8Quotes (by decide +kernel)
private def c2072g9Quotes : List (ℕ×ℕ) := [(1,3782),(12,3784),(3,3787),(1,3788),(6,3789),(3,3790),(1,3792),(1,3793),(18,3794),(1,3799),(4,3800),(12,3801),(1,3803),(1,3804),(4,3805),(0,3807)]
private def c2072g9 := absTableU 2 13476 c2072g9Quotes
private theorem c2072g9OK : p97.wheel.CapTable c2072g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13476 c2072g9Quotes (by decide +kernel)
private def c2072g10Quotes : List (ℕ×ℕ) := [(8,3810),(4,3813),(11,3814),(0,3817),(2,3819),(1,3820),(6,3821),(9,3822),(9,3824),(20,3826),(9,3831),(4,3832),(3,3833),(1,3834),(8,3836),(0,3837)]
private def c2072g10 := absTableU 2 13576 c2072g10Quotes
private theorem c2072g10OK : p97.wheel.CapTable c2072g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13576 c2072g10Quotes (by decide +kernel)
private def c2072g11Quotes : List (ℕ×ℕ) := [(4,3838),(19,3839),(17,3846),(1,3849),(7,3850),(4,3853),(9,3854),(23,3857),(2,3861),(3,3862),(8,3864),(14,3866),(13,3869),(7,3872),(30,3875),(0,3880)]
private def c2072g11 := absTableU 2 13690 c2072g11Quotes
private theorem c2072g11OK : p97.wheel.CapTable c2072g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13690 c2072g11Quotes (by decide +kernel)
private def c2072g12Quotes : List (ℕ×ℕ) := [(7,3882),(3,3885),(16,3886),(30,3891),(13,3896),(20,3900),(0,3907),(11,3908),(20,3910),(18,3916),(39,3922),(9,3931),(1,3933),(27,3934),(40,3943),(0,3955)]
private def c2072g12 := absTableU 2 13873 c2072g12Quotes
private theorem c2072g12OK : p97.wheel.CapTable c2072g12 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 13873 c2072g12Quotes (by decide +kernel)
def box2072 := (((c2072g0 ++ (c2072g1 ++ c2072g2)) ++ (c2072g3 ++ (c2072g4 ++ c2072g5))) ++ ((c2072g6 ++ (c2072g7 ++ c2072g8)) ++ ((c2072g9 ++ c2072g10) ++ (c2072g11 ++ c2072g12))))
theorem paid2072 : PrimeHeightJob row job step2072 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2072g0OK (PhysicalCap.append c2072g1OK c2072g2OK)) (PhysicalCap.append c2072g3OK (PhysicalCap.append c2072g4OK c2072g5OK))) (PhysicalCap.append (PhysicalCap.append c2072g6OK (PhysicalCap.append c2072g7OK c2072g8OK)) (PhysicalCap.append (PhysicalCap.append c2072g9OK c2072g10OK) (PhysicalCap.append c2072g11OK c2072g12OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2072 rfl (by decide +kernel) (by decide +kernel)
def step2074 := priorityStep (261803233333333333333333679/299520000000000000000000000) (43666273333333333333333391/49920000000000000000000000) 1192258582211000000 221923000000 742292293000000
private def c2074g0Quotes : List (ℕ×ℕ) := [(28,3319),(9,3328),(13,3331),(2,3336),(14,3338),(5,3342),(1,3344),(2,3345),(15,3346),(7,3351),(14,3353),(15,3356),(5,3357),(1,3359),(6,3360),(0,3362)]
private def c2074g0 := absTableU 2 11717 c2074g0Quotes
private theorem c2074g0OK : p97.wheel.CapTable c2074g0 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11717 c2074g0Quotes (by decide +kernel)
private def c2074g1Quotes : List (ℕ×ℕ) := [(5,3363),(7,3366),(13,3368),(4,3369),(8,3370),(2,3371),(3,3372),(1,3373),(12,3374),(2,3378),(14,3379),(1,3386),(4,3387),(12,3388),(3,3389),(0,3390)]
private def c2074g1 := absTableU 2 11874 c2074g1Quotes
private theorem c2074g1OK : p97.wheel.CapTable c2074g1 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11874 c2074g1Quotes (by decide +kernel)
private def c2074g2Quotes : List (ℕ×ℕ) := [(7,3392),(2,3394),(3,3395),(1,3396),(11,3397),(2,3399),(0,3400),(5,3401),(4,3403),(0,3404),(1,3405),(0,3406),(11,3407),(1,3409),(12,3410),(0,3412)]
private def c2074g2 := absTableU 2 11986 c2074g2Quotes
private theorem c2074g2OK : p97.wheel.CapTable c2074g2 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 11986 c2074g2Quotes (by decide +kernel)
private def c2074g3Quotes : List (ℕ×ℕ) := [(5,3413),(27,3415),(2,3416),(2,3417),(2,3419),(4,3420),(6,3422),(18,3424),(2,3430),(1,3431),(1,3432),(3,3433),(9,3434),(3,3436),(0,3437),(0,3438)]
private def c2074g3 := absTableU 2 12066 c2074g3Quotes
private theorem c2074g3OK : p97.wheel.CapTable c2074g3 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12066 c2074g3Quotes (by decide +kernel)
private def c2074g4Quotes : List (ℕ×ℕ) := [(2,3439),(2,3440),(9,3441),(11,3443),(7,3445),(23,3446),(0,3448),(2,3449),(4,3450),(5,3451),(8,3453),(0,3454),(4,3455),(4,3456),(1,3457),(0,3458)]
private def c2074g4 := absTableU 2 12168 c2074g4Quotes
private theorem c2074g4OK : p97.wheel.CapTable c2074g4 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12168 c2074g4Quotes (by decide +kernel)
private def c2074g5Quotes : List (ℕ×ℕ) := [(10,3459),(9,3461),(0,3464),(1,3465),(0,3466),(17,3467),(4,3472),(0,3473),(6,3474),(6,3476),(0,3478),(1,3479),(6,3480),(1,3482),(2,3483),(0,3484)]
private def c2074g5 := absTableU 2 12267 c2074g5Quotes
private theorem c2074g5OK : p97.wheel.CapTable c2074g5 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12267 c2074g5Quotes (by decide +kernel)
private def c2074g6Quotes : List (ℕ×ℕ) := [(6,3485),(9,3488),(0,3492),(1,3493),(3,3494),(3,3496),(1,3497),(12,3498),(8,3499),(4,3501),(5,3502),(1,3503),(1,3504),(1,3505),(3,3506),(0,3507)]
private def c2074g6 := absTableU 2 12348 c2074g6Quotes
private theorem c2074g6OK : p97.wheel.CapTable c2074g6 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12348 c2074g6Quotes (by decide +kernel)
private def c2074g7Quotes : List (ℕ×ℕ) := [(5,3508),(1,3509),(2,3510),(2,3511),(17,3513),(1,3516),(3,3517),(2,3519),(7,3520),(7,3521),(9,3523),(6,3527),(2,3528),(5,3530),(2,3531),(0,3532)]
private def c2074g7 := absTableU 2 12424 c2074g7Quotes
private theorem c2074g7OK : p97.wheel.CapTable c2074g7 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12424 c2074g7Quotes (by decide +kernel)
private def c2074g8Quotes : List (ℕ×ℕ) := [(3,3533),(12,3535),(3,3537),(1,3539),(5,3540),(1,3541),(2,3542),(5,3543),(20,3544),(1,3547),(10,3548),(6,3550),(1,3552),(4,3553),(0,3554),(0,3555)]
private def c2074g8 := absTableU 2 12512 c2074g8Quotes
private theorem c2074g8OK : p97.wheel.CapTable c2074g8 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12512 c2074g8Quotes (by decide +kernel)
private def c2074g9Quotes : List (ℕ×ℕ) := [(4,3558),(2,3559),(1,3560),(5,3561),(5,3563),(5,3564),(2,3566),(5,3568),(14,3570),(17,3571),(6,3575),(1,3578),(2,3579),(18,3580),(5,3583),(0,3584)]
private def c2074g9 := absTableU 2 12608 c2074g9Quotes
private theorem c2074g9OK : p97.wheel.CapTable c2074g9 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12608 c2074g9Quotes (by decide +kernel)
private def c2074g10Quotes : List (ℕ×ℕ) := [(11,3587),(8,3590),(5,3592),(1,3594),(18,3595),(0,3597),(1,3598),(0,3599),(6,3600),(25,3601),(4,3609),(15,3612),(10,3615),(13,3617),(1,3621),(0,3622)]
private def c2074g10 := absTableU 2 12726 c2074g10Quotes
private theorem c2074g10OK : p97.wheel.CapTable c2074g10 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12726 c2074g10Quotes (by decide +kernel)
private def c2074g11Quotes : List (ℕ×ℕ) := [(19,3624),(7,3627),(17,3630),(4,3634),(13,3635),(14,3637),(5,3643),(12,3645),(10,3648),(27,3652),(27,3656),(37,3664),(31,3671),(41,3681),(0,3695)]
private def c2074g11 := absTableU 2 12865 c2074g11Quotes
private theorem c2074g11OK : p97.wheel.CapTable c2074g11 :=
  QuotientTable.SharedBounds.priceTable p97 2 QuotientTable.SharedP97U2.sound 12865 c2074g11Quotes (by decide +kernel)
def box2074 := (((c2074g0 ++ (c2074g1 ++ c2074g2)) ++ (c2074g3 ++ (c2074g4 ++ c2074g5))) ++ ((c2074g6 ++ (c2074g7 ++ c2074g8)) ++ (c2074g9 ++ (c2074g10 ++ c2074g11))))
theorem paid2074 : PrimeHeightJob row job step2074 :=
  RowWheel.cap_paid (domain:=p97.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2074g0OK (PhysicalCap.append c2074g1OK c2074g2OK)) (PhysicalCap.append c2074g3OK (PhysicalCap.append c2074g4OK c2074g5OK))) (PhysicalCap.append (PhysicalCap.append c2074g6OK (PhysicalCap.append c2074g7OK c2074g8OK)) (PhysicalCap.append c2074g9OK (PhysicalCap.append c2074g10OK c2074g11OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2074 rfl (by decide +kernel) (by decide +kernel)
def step2076 := priorityStep (43666273333333333333333391/49920000000000000000000000) (262192046666666666666667013/299520000000000000000000000) 1189407827409000000 221429000000 741741704000000
private def c2076g0Quotes : List (ℕ×ℕ) := [(23,3105),(31,3113),(21,3120),(6,3126),(37,3129),(2,3136),(32,3137),(0,3145),(11,3146),(23,3149),(2,3155),(19,3157),(1,3162),(6,3163),(13,3165),(0,3168)]
private def c2076g0 := absTableU 2 10884 c2076g0Quotes
private theorem c2076g0OK : p73.wheel.CapTable c2076g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10884 c2076g0Quotes (by decide +kernel)
private def c2076g1Quotes : List (ℕ×ℕ) := [(16,3170),(4,3175),(10,3176),(9,3179),(13,3180),(5,3184),(3,3185),(12,3187),(12,3191),(12,3195),(1,3198),(1,3199),(1,3200),(12,3201),(6,3204),(0,3207)]
private def c2076g1 := absTableU 2 11133 c2076g1Quotes
private theorem c2076g1OK : p73.wheel.CapTable c2076g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11133 c2076g1Quotes (by decide +kernel)
private def c2076g2Quotes : List (ℕ×ℕ) := [(9,3209),(14,3211),(4,3213),(9,3215),(11,3217),(0,3219),(4,3220),(1,3222),(4,3223),(5,3225),(14,3228),(5,3230),(1,3233),(10,3234),(1,3236),(0,3237)]
private def c2076g2 := absTableU 2 11273 c2076g2Quotes
private theorem c2076g2OK : p73.wheel.CapTable c2076g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11273 c2076g2Quotes (by decide +kernel)
private def c2076g3Quotes : List (ℕ×ℕ) := [(0,3238),(2,3239),(15,3241),(4,3244),(1,3245),(0,3246),(2,3247),(1,3248),(12,3249),(14,3252),(4,3253),(1,3255),(2,3256),(1,3257),(4,3258),(0,3261)]
private def c2076g3 := absTableU 2 11385 c2076g3Quotes
private theorem c2076g3OK : p73.wheel.CapTable c2076g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11385 c2076g3Quotes (by decide +kernel)
private def c2076g4Quotes : List (ℕ×ℕ) := [(2,3265),(4,3266),(3,3269),(24,3270),(15,3271),(1,3272),(3,3273),(7,3274),(1,3276),(2,3277),(6,3279),(4,3281),(16,3284),(12,3290),(23,3294),(0,3298)]
private def c2076g4 := absTableU 2 11484 c2076g4Quotes
private theorem c2076g4OK : p73.wheel.CapTable c2076g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11484 c2076g4Quotes (by decide +kernel)
private def c2076g5Quotes : List (ℕ×ℕ) := [(3,3302),(2,3304),(15,3305),(19,3308),(13,3312),(1,3315),(20,3316),(4,3322),(1,3324),(6,3325),(12,3328),(10,3330),(1,3333),(6,3334),(14,3336),(0,3342)]
private def c2076g5 := absTableU 2 11633 c2076g5Quotes
private theorem c2076g5OK : p73.wheel.CapTable c2076g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11633 c2076g5Quotes (by decide +kernel)
private def c2076g6Quotes : List (ℕ×ℕ) := [(10,3344),(2,3348),(15,3349),(7,3354),(6,3356),(5,3357),(23,3358),(19,3363),(5,3370),(20,3371),(11,3374),(10,3376),(12,3380),(50,3384),(2,3398),(0,3399)]
private def c2076g6 := absTableU 2 11785 c2076g6Quotes
private theorem c2076g6OK : p73.wheel.CapTable c2076g6 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11785 c2076g6Quotes (by decide +kernel)
private def c2076g7Quotes : List (ℕ×ℕ) := [(11,3400),(86,3402),(2,3421),(80,3422),(30,3448),(0,3454)]
private def c2076g7 := absTableU 2 12001 c2076g7Quotes
private theorem c2076g7OK : p73.wheel.CapTable c2076g7 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 12001 c2076g7Quotes (by decide +kernel)
def box2076 := (((c2076g0 ++ c2076g1) ++ (c2076g2 ++ c2076g3)) ++ ((c2076g4 ++ c2076g5) ++ (c2076g6 ++ c2076g7)))
theorem paid2076 : PrimeHeightJob row job step2076 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2076g0OK c2076g1OK) (PhysicalCap.append c2076g2OK c2076g3OK)) (PhysicalCap.append (PhysicalCap.append c2076g4OK c2076g5OK) (PhysicalCap.append c2076g6OK c2076g7OK))) row admiss degree 217 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job step2076 rfl (by decide +kernel) (by decide +kernel)
def step2078 := priorityStep (262192046666666666666667013/299520000000000000000000000) (252294666666666666666667/288000000000000000000000) 1186136215741000000 220937000000 741191931000000
private def c2078g0Quotes : List (ℕ×ℕ) := [(21,2905),(0,2911),(19,2912),(4,2917),(3,2918),(13,2919),(4,2923),(1,2925),(21,2926),(4,2930),(9,2932),(10,2934),(5,2936),(2,2937),(6,2938),(0,2940)]
private def c2078g0 := absTableU 2 10115 c2078g0Quotes
private theorem c2078g0OK : p73.wheel.CapTable c2078g0 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10115 c2078g0Quotes (by decide +kernel)
private def c2078g1Quotes : List (ℕ×ℕ) := [(14,2941),(4,2944),(2,2946),(19,2947),(6,2948),(8,2951),(2,2954),(11,2955),(16,2956),(15,2959),(0,2963),(2,2964),(1,2966),(11,2967),(0,2970),(0,2971)]
private def c2078g1 := absTableU 2 10255 c2078g1Quotes
private theorem c2078g1OK : p73.wheel.CapTable c2078g1 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10255 c2078g1Quotes (by decide +kernel)
private def c2078g2Quotes : List (ℕ×ℕ) := [(10,2973),(3,2976),(1,2978),(2,2979),(1,2980),(0,2981),(13,2982),(2,2984),(1,2985),(2,2986),(26,2988),(1,2991),(5,2992),(2,2993),(1,2994),(0,2995)]
private def c2078g2 := absTableU 2 10388 c2078g2Quotes
private theorem c2078g2OK : p73.wheel.CapTable c2078g2 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10388 c2078g2Quotes (by decide +kernel)
private def c2078g3Quotes : List (ℕ×ℕ) := [(2,2996),(3,2997),(2,3000),(0,3001),(8,3002),(0,3003),(4,3004),(1,3006),(0,3007),(1,3008),(3,3009),(4,3010),(2,3011),(5,3012),(26,3014),(0,3015)]
private def c2078g3 := absTableU 2 10475 c2078g3Quotes
private theorem c2078g3OK : p73.wheel.CapTable c2078g3 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10475 c2078g3Quotes (by decide +kernel)
private def c2078g4Quotes : List (ℕ×ℕ) := [(2,3016),(2,3017),(1,3018),(2,3019),(17,3020),(5,3024),(3,3026),(1,3028),(4,3029),(7,3030),(3,3031),(4,3032),(8,3033),(2,3035),(2,3036),(0,3037)]
private def c2078g4 := absTableU 2 10552 c2078g4Quotes
private theorem c2078g4OK : p73.wheel.CapTable c2078g4 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10552 c2078g4Quotes (by decide +kernel)
private def c2078g5Quotes : List (ℕ×ℕ) := [(2,3039),(11,3041),(5,3043),(13,3044),(1,3046),(2,3047),(0,3048),(6,3049),(1,3053),(5,3054),(3,3055),(2,3056),(2,3058),(2,3059),(1,3060),(0,3061)]
private def c2078g5 := absTableU 2 10633 c2078g5Quotes
private theorem c2078g5OK : p73.wheel.CapTable c2078g5 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10633 c2078g5Quotes (by decide +kernel)
private def c2078g6Quotes : List (ℕ×ℕ) := [(12,3062),(4,3066),(2,3067),(12,3069),(3,3070),(1,3071),(1,3072),(2,3073),(4,3074),(8,3076),(0,3077),(0,3078),(1,3079),(5,3080),(3,3081),(0,3082)]
private def c2078g6 := absTableU 2 10707 c2078g6Quotes
private theorem c2078g6OK : p73.wheel.CapTable c2078g6 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10707 c2078g6Quotes (by decide +kernel)
private def c2078g7Quotes : List (ℕ×ℕ) := [(12,3083),(5,3085),(6,3086),(10,3087),(1,3088),(9,3089),(1,3091),(5,3092),(6,3093),(1,3094),(3,3095),(4,3096),(12,3097),(13,3102),(6,3105),(0,3107)]
private def c2078g7 := absTableU 2 10782 c2078g7Quotes
private theorem c2078g7OK : p73.wheel.CapTable c2078g7 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10782 c2078g7Quotes (by decide +kernel)
private def c2078g8Quotes : List (ℕ×ℕ) := [(3,3109),(5,3110),(1,3112),(17,3113),(3,3114),(9,3116),(4,3120),(5,3122),(2,3123),(7,3124),(0,3126),(4,3127),(14,3128),(11,3131),(17,3133),(0,3139)]
private def c2078g8 := absTableU 2 10896 c2078g8Quotes
private theorem c2078g8OK : p73.wheel.CapTable c2078g8 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 10896 c2078g8Quotes (by decide +kernel)
private def c2078g9Quotes : List (ℕ×ℕ) := [(2,3142),(3,3143),(5,3144),(16,3145),(11,3149),(28,3152),(7,3160),(4,3163),(12,3164),(21,3167),(0,3173),(10,3174),(18,3177),(19,3180),(1,3185),(0,3186)]
private def c2078g9 := absTableU 2 11026 c2078g9Quotes
private theorem c2078g9OK : p73.wheel.CapTable c2078g9 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11026 c2078g9Quotes (by decide +kernel)
private def c2078g10Quotes : List (ℕ×ℕ) := [(19,3188),(29,3195),(26,3203),(5,3211),(30,3212),(19,3218),(11,3226),(0,3230)]
private def c2078g10 := absTableU 2 11206 c2078g10Quotes
private theorem c2078g10OK : p73.wheel.CapTable c2078g10 :=
  QuotientTable.SharedBounds.priceTable p73 2 QuotientTable.SharedP73U2.sound 11206 c2078g10Quotes (by decide +kernel)
def box2078 := (((c2078g0 ++ c2078g1) ++ (c2078g2 ++ (c2078g3 ++ c2078g4))) ++ ((c2078g5 ++ (c2078g6 ++ c2078g7)) ++ (c2078g8 ++ (c2078g9 ++ c2078g10))))
theorem paid2078 : PrimeHeightJob row job step2078 :=
  RowWheel.cap_paid (domain:=p73.wheel) (PhysicalCap.append (PhysicalCap.append (PhysicalCap.append c2078g0OK c2078g1OK) (PhysicalCap.append c2078g2OK (PhysicalCap.append c2078g3OK c2078g4OK))) (PhysicalCap.append (PhysicalCap.append c2078g5OK (PhysicalCap.append c2078g6OK c2078g7OK)) (PhysicalCap.append c2078g8OK (PhysicalCap.append c2078g9OK c2078g10OK)))) row admiss degree 217 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job step2078 rfl (by decide +kernel) (by decide +kernel)
#print axioms paid2078
end ClosedCusp.SmallWheel216
