import Wheel.ChunkGrid
import Wheel.S8Grid163Data
namespace ClosedCusp.S8Grid163
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option Elab.async false
private def chunk16_0Quotes : List (ℕ×ℕ) := [(8,3588),(10,3610),(13,3628),(12,3656),(0,3686),(7,3689),(4,3710),(3,3721),(13,3731),(0,3750),(11,3753),(5,3786),(0,3800),(4,3803),(2,3815),(6,3821),(0,3840),(4,3843),(4,3856),(7,3868),(1,3880),(2,3883),(1,3892),(4,3900),(3,3906),(3,3917),(0,3924),(5,3927),(4,3937),(1,3951),(3,3958),(2,3963),(0,3973),(3,3977),(4,3988),(0,3992),(5,3995),(4,4001),(2,4011),(4,4021),(1,4032),(12,4038),(5,4061),(5,4073),(3,4080),(15,4089),(3,4117),(5,4128),(4,4144),(6,4157),(0,4177),(15,4178),(1,4212),(6,4217),(1,4233),(10,4240),(7,4264),(4,4284),(9,4292),(8,4309),(12,4323),(3,4353),(11,4365),(8,4383),(0,4406)]
private def chunk16_0Caps := absTableU 16 1521 chunk16_0Quotes
private theorem chunk16_0Sound : primes.wheel.CapTable chunk16_0Caps :=
  ChunkGrid.certified primes 16 1521 383 149 (by decide) _ (by decide +kernel)
private def chunk16_1Quotes : List (ℕ×ℕ) := [(1,4425),(3,4430),(3,4443),(10,4447),(10,4469),(3,4486),(4,4496),(3,4508),(6,4513),(1,4529),(7,4536),(5,4555),(3,4566),(0,4577),(8,4580),(0,4602),(3,4603),(4,4615),(0,4625),(2,4629),(1,4635),(4,4640),(3,4648),(5,4659),(2,4666),(0,4673),(1,4675),(5,4682),(3,4695),(1,4702),(1,4708),(1,4714),(2,4717),(4,4724),(1,4734),(7,4738),(2,4753),(3,4761),(6,4764),(0,4775),(5,4776),(7,4795),(0,4804),(0,4807),(5,4811),(10,4830),(6,4844),(0,4856),(4,4859),(1,4871),(2,4875),(1,4885),(2,4890),(6,4900),(4,4917),(1,4923),(7,4927),(0,4951),(7,4952),(1,4968),(11,4975),(6,5000),(2,5009),(3,5019),(1,5026),(14,5027),(2,5056),(10,5064),(1,5089),(3,5097),(2,5104),(9,5114),(6,5145),(5,5163),(7,5166),(2,5173),(16,5183),(1,5220),(0,5224)]
private def chunk16_1Caps := absTableU 16 1912 chunk16_1Quotes
private theorem chunk16_1Sound : primes.wheel.CapTable chunk16_1Caps :=
  ChunkGrid.certified primes 16 1912 377 178 (by decide) _ (by decide +kernel)
private def chunk16_2Quotes : List (ℕ×ℕ) := [(1,5275),(1,5279),(9,5286),(10,5302),(15,5330),(4,5358),(8,5368),(1,5385),(1,5390),(8,5397),(8,5415),(10,5441),(0,5461),(17,5464),(3,5487),(0,5499),(8,5503),(1,5522),(2,5525),(1,5529),(3,5536),(9,5546),(1,5570),(9,5573),(7,5594),(0,5615),(0,5618),(2,5622),(5,5626),(2,5632),(4,5642),(4,5657),(2,5668),(2,5672),(5,5682),(0,5689),(1,5691),(3,5698),(5,5703),(0,5717),(1,5720),(5,5723),(5,5735),(3,5746),(0,5754),(9,5758),(7,5776),(2,5794),(4,5801),(4,5816),(5,5827),(1,5838),(4,5844),(0,5847),(2,5849),(2,5860),(5,5869),(0,5877),(4,5879),(5,5890),(2,5903),(2,5911),(0,5918),(8,5921),(0,5925),(0,5928),(5,5931),(6,5942),(13,5956),(1,5986),(0,5989),(3,5992),(7,5999),(9,6017),(4,6041),(4,6053),(0,6061)]
private def chunk16_2Caps := absTableU 16 2313 chunk16_2Quotes
private theorem chunk16_2Sound : primes.wheel.CapTable chunk16_2Caps :=
  ChunkGrid.certified primes 16 2313 381 210 (by decide) _ (by decide +kernel)
private def chunk16_3Quotes : List (ℕ×ℕ) := [(8,6074),(1,6087),(14,6093),(1,6130),(6,6134),(6,6153),(0,6165),(19,6169),(0,6206),(16,6209),(4,6251),(6,6260),(8,6272),(23,6293),(7,6340),(6,6362),(8,6377),(8,6396),(17,6414),(6,6449),(0,6467),(8,6470),(8,6490),(30,6509),(0,6566),(6,6569),(29,6589),(7,6642),(4,6663),(20,6680),(5,6719),(13,6726),(2,6756),(17,6763),(10,6795),(0,6815)]
private def chunk16_3Caps := absTableU 16 2698 chunk16_3Quotes
private theorem chunk16_3Sound : primes.wheel.CapTable chunk16_3Caps :=
  ChunkGrid.certified primes 16 2698 359 238 (by decide) _ (by decide +kernel)
private def chunk16_4Quotes : List (ℕ×ℕ) := [(20,6875),(10,6921),(5,6938),(27,6955),(12,7007),(56,7034),(4,7157),(67,7166),(36,7306),(0,7387)]
private def chunk16_4Caps := absTableU 16 3085 chunk16_4Quotes
private theorem chunk16_4Sound : primes.wheel.CapTable chunk16_4Caps :=
  ChunkGrid.certified primes 16 3085 247 259 (by decide) _ (by decide +kernel)
def caps16 := [chunk16_0Caps,chunk16_1Caps,chunk16_2Caps,chunk16_3Caps,chunk16_4Caps].flatten
theorem sound16 : primes.wheel.CapTable caps16 := by
  intro p hp
  obtain ⟨g,hg,hp⟩ := List.mem_flatten.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact chunk16_0Sound p hp
  · exact chunk16_1Sound p hp
  · exact chunk16_2Sound p hp
  · exact chunk16_3Sound p hp
  · exact chunk16_4Sound p hp
#print axioms sound16
end ClosedCusp.S8Grid163
