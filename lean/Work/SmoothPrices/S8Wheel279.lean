import Caps67u1
import Caps67u4
import Caps73u1
import Caps73u4
import CapsGroup109
import CapsGroup113
import CapsGroup127
import CapsGroup97
import RowWheel
import S8.RealRows.ActualS8Row279
namespace ClosedCusp.Direct279.W0
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ118K1 : List (ℕ×ℕ) := [(48090,6695),(48630,6771),(49215,6848),(49350,6856),(49830,6922),(49875,6931),(50460,6998),(50565,7011),(50595,7017),(51180,7083),(51510,7124),(51840,7168),(51930,7178),(51975,7189),(52500,7250),(52560,7256),(52590,7262),(52845,7299),(53130,7331),(53370,7368),(53475,7388),(53655,7408),(53730,7423),(54150,7477),(54210,7482),(54345,7506),(54465,7516),(54675,7547),(54720,7554),(54870,7560),(54915,7570),(55080,7588),(55110,7593),(55395,7626),(55440,7633),(55815,7688),(55935,7702),(55980,7707),(56040,7717),(56280,7740),(56310,7744),(56685,7786),(56895,7814),(56910,7816),(57330,7868),(57435,7879),(57495,7891),(57750,7915),(57870,7933),(58230,7976),(58245,7980),(58425,8006),(58770,8050),(58920,8068),(58965,8078),(59010,8083),(59100,8096),(59310,8114),(59610,8164),(59775,8181),(60090,8216),(60225,8234),(60345,8254),(60735,8295),(60765,8300),(60915,8321),(61200,8362),(61575,8402),(61785,8428),(62325,8484),(62535,8516),(62850,8551),(62910,8564),(63000,8576),(63135,8606),(63300,8620),(63360,8634),(63690,8674),(63870,8696),(63900,8702),(63975,8711),(64020,8716),(64080,8727),(64470,8768),(64560,8778),(64830,8824),(64890,8834),(65070,8856),(65295,8871),(65355,8879),(65640,8916),(65745,8933),(66000,8968),(66210,8991),(66330,9003),(66420,9012),(66525,9028),(66660,9054),(66855,9071),(67035,9094),(67200,9116),(67365,9132),(67380,9135),(67725,9175),(67800,9189),(67890,9192),(68100,9227),(68220,9252),(68550,9285),(68700,9308),(68970,9343),(69135,9358),(69180,9366),(69285,9376),(69690,9426),(69870,9444),(70080,9476),(70110,9478),(70350,9507),(70635,9542),(70650,9545),(70830,9570),(70995,9586),(71490,9641),(71565,9648),(71880,9687),(72030,9708),(72180,9730),(72585,9779),(72960,9827),(73080,9850),(73590,9904),(73860,9946),(74220,9996),(74580,10041),(74625,10052),(74790,10067),(75450,10154),(75900,10196),(76500,10273),(77190,10364),(77655,10415),(78495,10516)]
theorem paidJ118K1 : PrimeHeightJob row job118 (job118.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ118K1 ⊆ Caps127u15.bounds := List.Sublist.subset (by decide +kernel : capsJ118K1.Sublist Caps127u15.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u15.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job118 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ118K1
def capsJ120K0 : List (ℕ×ℕ) := [(33360,4729),(33640,4761),(33950,4798),(34290,4848),(34690,4897),(35110,4949),(35550,5013),(36000,5077),(36510,5141),(36720,5161),(36960,5191),(37100,5212),(37180,5227),(37440,5254),(37760,5294),(38050,5339),(38430,5382),(38480,5389),(38830,5435),(39220,5486),(39300,5496),(39660,5546),(40000,5592),(40150,5608),(40370,5633),(40530,5655),(40710,5678),(40900,5703),(41100,5726),(41280,5754),(41530,5781),(41770,5816),(41970,5836),(42070,5851),(42280,5885),(42600,5923),(42700,5936),(42910,5960),(43240,6009),(43560,6038),(43630,6054),(44090,6110),(44130,6117),(44480,6163),(44500,6167),(44590,6173),(44660,6183),(44740,6195),(44820,6208),(44900,6212),(45000,6228),(45100,6242),(45250,6257),(45310,6268),(45420,6287),(45450,6292),(45610,6305),(45660,6309),(45780,6326),(45920,6345),(46080,6366),(46290,6392),(46570,6422),(46840,6459),(47020,6485),(47060,6491),(47340,6529),(47670,6566),(47860,6587),(48050,6613),(48390,6656),(48600,6689),(48730,6711),(48780,6714),(49230,6765),(49650,6822),(49870,6855),(50260,6904),(50600,6944),(51190,7018),(51750,7088),(52440,7175),(53150,7255),(53770,7342)]
theorem paidJ120K0 : PrimeHeightJob row job120 (job120.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K0 ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : capsJ120K0.Sublist Caps127u10.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K0
def capsJ120K1 : List (ℕ×ℕ) := [(30460,4351),(30720,4382),(30990,4419),(31290,4459),(31590,4502),(31920,4545),(32310,4591),(32710,4647),(33210,4706),(33460,4745),(33700,4766),(33760,4778),(33970,4802),(34230,4836),(34360,4856),(34560,4877),(34900,4923),(35050,4942),(35270,4973),(35580,5020),(35760,5043),(35940,5067),(36330,5118),(36550,5144),(36810,5175),(36860,5182),(37000,5201),(37140,5220),(37290,5239),(37340,5244),(37470,5260),(37680,5288),(37920,5317),(37930,5320),(38130,5350),(38390,5380),(38550,5402),(38710,5418),(39010,5463),(39240,5490),(39350,5503),(39700,5553),(39970,5587),(40070,5598),(40340,5627),(40530,5655),(40600,5664),(40640,5670),(40710,5678),(40760,5689),(40810,5697),(40890,5702),(41020,5715),(41040,5717),(41130,5732),(41250,5748),(41370,5766),(41540,5783),(41580,5789),(41680,5803),(41920,5826),(42120,5860),(42180,5867),(42300,5888),(42510,5913),(42720,5940),(42840,5951),(42960,5967),(43200,6003),(43560,6038),(43590,6045),(43920,6086),(44290,6137),(44370,6148),(44420,6156),(44700,6191),(45000,6228),(45400,6282),(45920,6345),(46530,6418),(47040,6487),(47670,6566),(48410,6661),(49030,6738)]
theorem paidJ120K1 : PrimeHeightJob row job120 (job120.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K1 ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : capsJ120K1.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K1
def capsJ120K2 : List (ℕ×ℕ) := [(30050,4296),(30450,4349),(30870,4402),(31360,4463),(31500,4484),(31770,4525),(31860,4536),(32300,4589),(32730,4651),(33000,4681),(33250,4713),(33330,4725),(33740,4773),(34200,4829),(34650,4889),(34730,4899),(34980,4933),(35070,4945),(35380,4990),(35760,5043),(36160,5099),(36440,5133),(36680,5155),(36750,5166),(37100,5212),(37520,5264),(37980,5324),(38020,5333),(38320,5371),(38490,5390),(38620,5408),(38660,5413),(38970,5456),(39370,5506),(39720,5557),(39910,5579),(40180,5610),(40360,5631),(40560,5660),(40600,5664),(40970,5706),(41290,5756),(41550,5785),(41920,5826),(41970,5836),(42140,5862),(42400,5897),(42520,5915),(42670,5928),(42980,5970),(43260,6012),(43560,6038),(43970,6094),(44390,6151),(44590,6173)]
theorem paidJ120K2 : PrimeHeightJob row job120 (job120.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ120K2 ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : capsJ120K2.Sublist Caps109u10.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job120 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ120K2
def capsJ121K0 : List (ℕ×ℕ) := [(27780,4001),(27990,4025),(28230,4053),(28450,4090),(28680,4122),(28930,4155),(29220,4190),(29530,4232),(29870,4278),(30270,4326),(30560,4363),(30730,4384),(30900,4409),(31130,4433),(31240,4452),(31360,4463),(31560,4497),(31770,4525),(31800,4527),(32080,4563),(32380,4602),(32700,4645),(33070,4690),(33450,4742),(33600,4756),(33720,4770),(33900,4792),(33950,4798),(34080,4816),(34240,4840),(34470,4866),(34530,4871),(34690,4897),(34920,4926),(35110,4949),(35200,4962),(35440,5000),(35680,5035),(35940,5067),(36060,5084),(36180,5102),(36510,5141),(36930,5187),(36970,5195),(37000,5201),(37080,5207),(37120,5215),(37170,5225),(37240,5231),(37290,5239),(37340,5244),(37440,5254),(37530,5266),(37650,5282),(37760,5294),(37850,5306),(37860,5307),(37980,5324),(38090,5342),(38250,5361),(38360,5374),(38440,5384),(38650,5411),(38830,5435),(38940,5449),(39020,5465),(39220,5486),(39480,5521),(39570,5534),(39660,5546),(39730,5560),(39900,5579),(40210,5616),(40530,5655),(40900,5703),(41280,5754),(41720,5808),(42210,5872),(42700,5936),(43240,6009),(43750,6068)]
theorem paidJ121K0 : PrimeHeightJob row job121 (job121.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K0 ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : capsJ121K0.Sublist Caps127u10.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K0
def capsJ121K1 : List (ℕ×ℕ) := [(25410,3685),(25590,3709),(25810,3736),(26050,3768),(26350,3804),(26700,3846),(27060,3898),(27410,3951),(27790,4003),(27860,4012),(28000,4028),(28170,4049),(28250,4057),(28360,4074),(28540,4102),(28710,4126),(28750,4128),(28950,4158),(29190,4184),(29250,4192),(29450,4222),(29770,4258),(29850,4272),(30120,4305),(30420,4346),(30470,4353),(30630,4370),(30750,4387),(30870,4402),(30890,4407),(31000,4421),(31170,4439),(31370,4465),(31400,4468),(31540,4493),(31700,4518),(31880,4540),(31890,4542),(32100,4567),(32350,4598),(32450,4612),(32590,4633),(32910,4668),(33090,4693),(33250,4713),(33520,4750),(33690,4763),(33770,4780),(33900,4792),(34010,4808),(34130,4824),(34260,4842),(34410,4861),(34610,4883),(34650,4889),(34810,4910),(35040,4939),(35210,4964),(35260,4971),(35450,5002),(35630,5030),(35770,5044),(35830,5056),(36060,5084),(36320,5117),(36380,5123),(36640,5154),(36860,5182),(36990,5199),(37360,5249),(37800,5301),(38290,5364),(38810,5430),(39370,5506),(39940,5584),(40570,5662)]
theorem paidJ121K1 : PrimeHeightJob row job121 (job121.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K1 ⊆ Caps113u10.bounds := List.Sublist.subset (by decide +kernel : capsJ121K1.Sublist Caps113u10.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K1
def capsJ121K2 : List (ℕ×ℕ) := [(24660,3578),(24940,3626),(25270,3668),(25630,3715),(25770,3731),(26050,3768),(26070,3771),(26430,3811),(26470,3820),(26820,3867),(27010,3895),(27220,3925),(27270,3933),(27570,3970),(27640,3982),(27750,3996),(27900,4015),(28290,4063),(28530,4099),(28670,4120),(28780,4134),(29040,4170),(29080,4175),(29120,4179),(29340,4208),(29610,4240),(29720,4252),(29840,4270),(30110,4303),(30120,4305),(30390,4343),(30530,4362),(30720,4382),(31050,4425),(31120,4431),(31260,4455),(31500,4484),(31750,4521),(31900,4543),(32010,4549),(32050,4556),(32370,4600),(32520,4619),(32700,4645),(32940,4671),(33090,4693),(33190,4705),(33450,4742),(33520,4750),(33580,4753),(33760,4778),(34110,4820),(34120,4823),(34290,4848),(34540,4874),(34550,4875),(34810,4910),(34990,4934),(35110,4949),(35210,4964),(35390,4992),(35640,5031),(35940,5067),(36240,5110),(36630,5152),(36920,5185)]
theorem paidJ121K2 : PrimeHeightJob row job121 (job121.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ121K2 ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : capsJ121K2.Sublist Caps127u10.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job121 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ121K2
def capsJ122K0 : List (ℕ×ℕ) := [(23310,3397),(23610,3440),(23940,3486),(24330,3535),(24420,3547),(24680,3583),(24730,3591),(24930,3622),(25140,3649),(25200,3657),(25540,3698),(25560,3703),(25780,3733),(25890,3743),(26020,3765),(26340,3803),(26700,3846),(26750,3857),(26760,3859),(27000,3894),(27070,3901),(27240,3929),(27470,3958),(27480,3960),(27770,3999),(27900,4015),(28000,4028),(28090,4038),(28170,4049),(28390,4077),(28440,4087),(28600,4110),(28810,4138),(29040,4170),(29250,4192),(29280,4196),(29320,4204),(29410,4218),(29420,4220),(29610,4240),(29680,4245),(29790,4262),(30000,4292),(30050,4296),(30220,4319),(30450,4349),(30730,4384),(30750,4387),(30840,4397),(30870,4402),(31090,4427),(31120,4431),(31260,4455),(31500,4484),(31700,4518),(31880,4540),(31920,4545),(32160,4573),(32170,4576),(32300,4589),(32340,4594),(32430,4610),(32480,4613),(32560,4628),(32710,4647),(32780,4657),(32910,4668),(33120,4697),(33330,4725),(33510,4748),(33600,4756),(33940,4796),(34270,4844),(34650,4889),(35070,4945),(35460,5004),(35550,5013)]
theorem paidJ122K0 : PrimeHeightJob row job122 (job122.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K0 ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : capsJ122K0.Sublist Caps109u10.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K0
def capsJ122K1 : List (ℕ×ℕ) := [(21320,3128),(21600,3172),(21780,3195),(21870,3206),(22050,3231),(22160,3246),(22270,3261),(22320,3266),(22470,3293),(22650,3308),(22700,3318),(22820,3333),(23030,3359),(23060,3365),(23260,3390),(23340,3403),(23350,3406),(23430,3415),(23580,3431),(23610,3440),(23710,3455),(23850,3474),(23870,3476),(23940,3486),(24090,3503),(24130,3509),(24210,3516),(24330,3535),(24390,3541),(24420,3547),(24620,3573),(24660,3578),(24680,3583),(24730,3591),(24760,3597),(24900,3614),(24930,3622),(25120,3644),(25140,3649),(25200,3657),(25270,3668),(25330,3677),(25390,3684),(25500,3696),(25540,3698),(25560,3703),(25690,3721),(25760,3729),(25890,3743),(25970,3759),(26020,3765),(26100,3776),(26320,3799),(26340,3803),(26370,3807),(26440,3814),(26550,3828),(26560,3830),(26700,3846),(26730,3852),(26760,3859),(26810,3864),(26860,3873),(26950,3886),(27000,3894),(27070,3901),(27110,3908),(27140,3913),(27180,3917),(27310,3940),(27320,3941),(27470,3958),(27480,3960),(27590,3973),(27620,3978),(27650,3984),(27720,3991),(27780,4001),(27840,4008),(27900,4015),(27990,4025),(28020,4032),(28150,4045),(28170,4049),(28270,4061),(28320,4067),(28400,4081),(28440,4087),(28470,4092),(28500,4095),(28560,4103),(28600,4110),(28630,4113),(28640,4115),(28690,4123),(28790,4136),(28810,4138),(28840,4146),(28890,4148),(29010,4164),(29160,4180),(29190,4184),(29250,4192),(29280,4196),(29320,4204),(29340,4208),(29420,4220),(29470,4226),(29480,4228),(29540,4234),(29610,4240),(29700,4247),(29750,4256),(29790,4262),(29860,4275),(29940,4282),(29970,4286),(30000,4292),(30050,4296),(30100,4301),(30180,4315),(30190,4317),(30220,4319),(30320,4337),(30380,4341),(30450,4349),(30530,4362),(30660,4376),(30710,4380),(30780,4389),(30870,4402),(31090,4427),(31110,4429),(31160,4438),(31230,4449),(31330,4462),(31360,4463),(31420,4472),(31520,4491),(31550,4495),(31700,4518),(31800,4527),(31920,4545),(32050,4556),(32080,4563),(32340,4594),(32430,4610),(32680,4641),(32840,4664),(33000,4681),(33330,4725),(33600,4756)]
theorem paidJ122K1 : PrimeHeightJob row job122 (job122.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K1 ⊆ Caps109u10.bounds := List.Sublist.subset (by decide +kernel : capsJ122K1.Sublist Caps109u10.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K1
def capsJ122K2 : List (ℕ×ℕ) := [(20160,2972),(20370,3006),(20610,3037),(20830,3066),(21120,3098),(21180,3105),(21290,3123),(21450,3148),(21660,3177),(21730,3192),(21900,3212),(22040,3230),(22080,3236),(22160,3246),(22210,3255),(22390,3280),(22420,3287),(22590,3306),(22730,3324),(22830,3336),(23070,3367),(23100,3371),(23140,3378),(23270,3391),(23400,3411),(23500,3420),(23700,3452),(23710,3455),(23880,3479),(24080,3502),(24150,3510),(24210,3516),(24270,3529),(24420,3547),(24610,3572),(24720,3589),(24810,3600),(24970,3629),(24990,3631),(25170,3652),(25230,3660),(25300,3673),(25360,3681),(25390,3684),(25460,3692),(25570,3705),(25590,3709),(25690,3721),(25870,3739),(25890,3743),(26020,3765),(26170,3787),(26190,3788),(26430,3811),(26460,3817),(26550,3828),(26580,3833),(26700,3846),(26720,3851),(26840,3871),(26950,3886),(26970,3888),(27100,3906),(27210,3923),(27220,3925),(27330,3942),(27480,3960),(27630,3980),(27650,3984),(27660,3986),(27670,3988),(27690,3990),(27720,3991),(27760,3997),(27770,3999),(27790,4003),(27810,4007),(27850,4010),(27900,4015),(27970,4022),(27990,4025),(28020,4032),(28100,4040),(28180,4051),(28230,4053),(28290,4063),(28390,4077),(28450,4090),(28480,4094),(28580,4106),(28670,4120),(28680,4122),(28780,4134),(28910,4150),(28930,4155),(29030,4169),(29190,4184),(29340,4208),(29520,4231),(29750,4256),(29990,4290),(30240,4322),(30510,4359),(30610,4367)]
theorem paidJ122K2 : PrimeHeightJob row job122 (job122.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ122K2 ⊆ Caps127u10.bounds := List.Sublist.subset (by decide +kernel : capsJ122K2.Sublist Caps127u10.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u10.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job122 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ122K2
def capsJ123K2 : List (ℕ×ℕ) := [(16500,2422),(16708,2453),(16968,2487),(17276,2525),(17620,2571),(18000,2622),(18416,2675),(18864,2741),(19356,2806),(19748,2862),(19880,2876),(20064,2900),(20220,2924),(20376,2948),(20448,2957),(20584,2974),(20820,3002),(21068,3034),(21180,3046),(21388,3076),(21608,3107),(21924,3148),(22292,3196),(22680,3249),(23132,3306),(23628,3371),(24220,3444),(24876,3534),(25344,3600)]
theorem paidJ123K2 : PrimeHeightJob row job123 (job123.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ123K2 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ123K2.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job123 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ123K2
def capsJ124K0 : List (ℕ×ℕ) := [(16252,2391),(16500,2422),(16776,2460),(17072,2500),(17404,2543),(17764,2594),(18188,2649),(18652,2712),(19192,2781),(19404,2811),(19568,2838),(19620,2843),(19748,2862),(19940,2888),(20172,2917),(20400,2951),(20656,2983),(20964,3021),(21328,3067),(21724,3120),(22128,3175),(22556,3237),(23016,3294),(23520,3355)]
theorem paidJ124K0 : PrimeHeightJob row job124 (job124.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K0 ⊆ Caps113u4.bounds := List.Sublist.subset (by decide +kernel : capsJ124K0.Sublist Caps113u4.bounds)
  exact RowWheel.cap_paid (domain:=p113.wheel) (fun c hc=>Caps113u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K0
end ClosedCusp.Direct279.W0

namespace ClosedCusp.Direct279.W12
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ124K1 : List (ℕ×ℕ) := [(14848,2199),(15052,2231),(15292,2261),(15576,2297),(15876,2339),(16200,2382),(16580,2433),(16976,2489),(17444,2549),(17652,2577),(17824,2602),(17984,2620),(18024,2625),(18260,2657),(18516,2690),(18592,2702),(18804,2728),(19052,2766),(19224,2786),(19372,2808),(19700,2855),(20016,2893),(20376,2948),(20820,3002),(21328,3067),(21828,3134),(22400,3209),(23064,3300)]
theorem paidJ124K1 : PrimeHeightJob row job124 (job124.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ124K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K1
def capsJ124K2 : List (ℕ×ℕ) := [(13612,2028),(13844,2060),(14080,2094),(14364,2130),(14672,2174),(14948,2218),(15292,2261),(15680,2310),(16140,2373),(16156,2376),(16320,2399),(16504,2423),(16632,2442),(16684,2450),(16892,2477),(17128,2507),(17212,2516),(17384,2541),(17532,2562),(17684,2581),(18028,2626),(18416,2675),(18820,2731),(19264,2793),(19728,2859),(20220,2925),(20796,2999),(20992,3026)]
theorem paidJ124K2 : PrimeHeightJob row job124 (job124.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ124K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ124K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job124 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ124K2
def capsJ125K0 : List (ℕ×ℕ) := [(13584,2023),(13816,2056),(14044,2089),(14324,2125),(14596,2168),(14896,2209),(15236,2253),(15632,2306),(16012,2357),(16132,2372),(16300,2395),(16472,2419),(16660,2446),(16872,2473),(17080,2502),(17360,2536),(17652,2577),(17940,2617),(18296,2663),(18688,2716),(19128,2773)]
theorem paidJ125K0 : PrimeHeightJob row job125 (job125.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K0
def capsJ125K1 : List (ℕ×ℕ) := [(12364,1859),(12516,1880),(12700,1905),(12924,1933),(13156,1966),(13400,2001),(13684,2038),(13992,2081),(14340,2128),(14672,2174),(14708,2182),(14784,2190),(14884,2207),(14992,2221),(15108,2238),(15236,2253),(15404,2275),(15576,2297),(15584,2300),(15780,2325),(15984,2354),(16204,2384),(16472,2419),(16772,2459),(17080,2502),(17444,2549),(17840,2604),(18296,2663),(18820,2731),(19128,2773)]
theorem paidJ125K1 : PrimeHeightJob row job125 (job125.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K1
def capsJ125K2 : List (ℕ×ℕ) := [(11300,1712),(11456,1734),(11632,1758),(11820,1784),(12064,1814),(12324,1850),(12604,1890),(12936,1934),(13308,1985),(13380,1998),(13508,2015),(13656,2034),(13696,2042),(13816,2056),(13988,2080),(14152,2102),(14184,2106),(14396,2136),(14568,2163),(14596,2168),(14836,2197),(15064,2234),(15336,2267),(15672,2308),(16036,2360),(16440,2414),(16876,2474),(17376,2540)]
theorem paidJ125K2 : PrimeHeightJob row job125 (job125.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K2
def capsJ125K3 : List (ℕ×ℕ) := [(10348,1574),(10516,1599),(10700,1625),(10888,1653),(11088,1682),(11308,1714),(11556,1746),(11824,1786),(12184,1828),(12228,1836),(12340,1854),(12464,1871),(12528,1883),(12604,1890),(12752,1911),(12936,1934),(12944,1936),(13116,1961),(13288,1982),(13324,1988),(13552,2020),(13792,2054),(14044,2089),(14364,2130),(14688,2178),(15020,2227),(15428,2278),(15824,2332)]
theorem paidJ125K3 : PrimeHeightJob row job125 (job125.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K3 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K3.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K3
def capsJ125K4 : List (ℕ×ℕ) := [(9424,1449),(9560,1467),(9736,1489),(9932,1515),(10112,1547),(10348,1574),(10612,1611),(10884,1652),(11112,1686),(11172,1694),(11260,1706),(11360,1719),(11456,1734),(11508,1740),(11580,1750),(11708,1768),(11860,1789),(11908,1792),(12052,1812),(12120,1824),(12264,1841),(12484,1874),(12740,1907),(13012,1946),(13324,1988),(13664,2035),(14028,2087),(14396,2136)]
theorem paidJ125K4 : PrimeHeightJob row job125 (job125.block.steps[4]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K4 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K4.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K4
def capsJ125K5 : List (ℕ×ℕ) := [(9112,1406),(9244,1423),(9384,1444),(9552,1466),(9756,1492),(9968,1524),(10192,1557),(10456,1592),(10748,1633),(10764,1635),(10844,1648),(10932,1660),(11044,1673),(11136,1690),(11260,1706),(11400,1725),(11556,1746),(11724,1771),(11924,1795),(12152,1827),(12396,1862),(12660,1897),(12956,1940),(13092,1958)]
theorem paidJ125K5 : PrimeHeightJob row job125 (job125.block.steps[5]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ125K5 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ125K5.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job125 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ125K5
def capsJ126K0 : List (ℕ×ℕ) := [(8628,1334),(8760,1353),(8908,1375),(9060,1397),(9196,1416),(9368,1442),(9588,1470),(9848,1505),(10100,1544),(10120,1548),(10176,1554),(10284,1567),(10408,1583),(10532,1601),(10680,1621),(10824,1643),(10980,1666),(11136,1690),(11328,1715),(11536,1744),(11740,1775),(12020,1808),(12300,1848),(12616,1893),(12696,1904)]
theorem paidJ126K0 : PrimeHeightJob row job126 (job126.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K0 ⊆ Caps97u4.bounds := List.Sublist.subset (by decide +kernel : capsJ126K0.Sublist Caps97u4.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K0
def capsJ126K1 : List (ℕ×ℕ) := [(7872,1226),(7992,1244),(8116,1263),(8236,1281),(8392,1301),(8564,1326),(8760,1353),(8964,1384),(9196,1416),(9240,1421),(9300,1432),(9364,1441),(9436,1451),(9452,1453),(9528,1463),(9640,1477),(9756,1492),(9768,1494),(9920,1514),(10064,1538),(10228,1560),(10420,1585),(10632,1615),(10844,1648),(11084,1681),(11356,1718),(11640,1759),(11920,1794)]
theorem paidJ126K1 : PrimeHeightJob row job126 (job126.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ126K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K1
def capsJ126K2 : List (ℕ×ℕ) := [(7460,1167),(7576,1182),(7700,1201),(7832,1219),(7984,1242),(8132,1266),(8300,1289),(8496,1316),(8724,1347),(8760,1353),(8828,1363),(8896,1372),(8948,1381),(8964,1384),(9032,1395),(9100,1405),(9196,1416),(9288,1430),(9404,1445),(9528,1463),(9688,1481),(9868,1507),(10052,1535),(10236,1562),(10432,1588),(10672,1619),(10848,1649)]
theorem paidJ126K2 : PrimeHeightJob row job126 (job126.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ126K2 ⊆ Caps109u4.bounds := List.Sublist.subset (by decide +kernel : capsJ126K2.Sublist Caps109u4.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job126 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ126K2
def capsJ127K0 : List (ℕ×ℕ) := [(7156,1128),(7232,1138),(7320,1151),(7416,1165),(7532,1180),(7672,1198),(7840,1221),(8020,1247),(8204,1276),(8408,1305),(8476,1312),(8536,1322),(8620,1332),(8668,1338),(8712,1345),(8820,1360),(8916,1377),(9000,1392),(9100,1405),(9216,1419),(9336,1438),(9484,1457),(9676,1480),(9888,1509),(10092,1543),(10296,1568)]
theorem paidJ127K0 : PrimeHeightJob row job127 (job127.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ127K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K0
end ClosedCusp.Direct279.W12

namespace ClosedCusp.Direct279.W24
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ127K1 : List (ℕ×ℕ) := [(6552,1036),(6624,1048),(6696,1060),(6780,1070),(6876,1084),(6980,1100),(7088,1117),(7200,1133),(7320,1151),(7488,1171),(7668,1197),(7672,1198),(7712,1204),(7776,1211),(7840,1221),(7888,1228),(7908,1231),(7972,1241),(8040,1251),(8104,1262),(8184,1272),(8260,1285),(8344,1297),(8368,1298),(8452,1310),(8564,1326),(8704,1344),(8852,1366),(8988,1390),(9144,1411),(9328,1436),(9532,1464),(9784,1497),(9868,1507)]
theorem paidJ127K1 : PrimeHeightJob row job127 (job127.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K1 ⊆ Caps73u4.bounds := List.Sublist.subset (by decide +kernel : capsJ127K1.Sublist Caps73u4.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K1
def capsJ127K2 : List (ℕ×ℕ) := [(6160,981),(6292,1000),(6440,1021),(6588,1045),(6652,1054),(6772,1069),(6892,1088),(6976,1099),(7028,1108),(7180,1130),(7192,1132),(7268,1145),(7332,1154),(7348,1157),(7480,1170),(7516,1177),(7628,1191),(7788,1214),(7800,1215),(7896,1229),(7964,1240),(7992,1244),(8080,1259),(8144,1268),(8192,1274),(8300,1289),(8324,1292),(8480,1313),(8664,1337),(8852,1366),(8980,1388)]
theorem paidJ127K2 : PrimeHeightJob row job127 (job127.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ127K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ127K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job127 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ127K2
def capsJ128K0 : List (ℕ×ℕ) := [(6000,955),(6096,970),(6192,985),(6300,1001),(6420,1018),(6556,1037),(6692,1059),(6864,1082),(6996,1103),(7044,1110),(7088,1117),(7124,1123),(7132,1124),(7188,1131),(7240,1140),(7300,1148),(7348,1157),(7416,1165),(7512,1176),(7628,1191),(7772,1210),(7920,1232),(8072,1256),(8232,1280),(8372,1298)]
theorem paidJ128K0 : PrimeHeightJob row job128 (job128.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K0 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ128K0.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K0
def capsJ128K1 : List (ℕ×ℕ) := [(5448,880),(5532,889),(5632,902),(5748,918),(5880,938),(6020,959),(6160,981),(6328,1005),(6400,1014),(6468,1024),(6516,1031),(6540,1034),(6612,1047),(6688,1058),(6736,1063),(6780,1070),(6872,1083),(6960,1097),(6980,1100),(7088,1117),(7200,1133),(7320,1151),(7488,1171),(7672,1198),(7888,1228),(8104,1262),(8176,1271)]
theorem paidJ128K1 : PrimeHeightJob row job128 (job128.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K1 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ128K1.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K1
def capsJ128K2 : List (ℕ×ℕ) := [(5008,813),(5060,821),(5136,831),(5200,843),(5280,853),(5368,867),(5448,880),(5588,895),(5748,918),(5860,936),(5920,944),(5996,954),(6048,965),(6100,972),(6112,974),(6192,985),(6280,998),(6300,1001),(6348,1007),(6384,1012),(6500,1029),(6612,1047),(6744,1065),(6880,1086),(7028,1108),(7192,1132),(7360,1159),(7440,1167)]
theorem paidJ128K2 : PrimeHeightJob row job128 (job128.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ128K2 ⊆ Caps67u4.bounds := List.Sublist.subset (by decide +kernel : capsJ128K2.Sublist Caps67u4.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u4.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job128 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ128K2
def capsJ129K0 : List (ℕ×ℕ) := [(5040,810),(5161,828),(5292,847),(5450,869),(5652,895),(5820,923),(5886,931),(6006,948),(6152,968),(6312,991),(6480,1017),(6654,1044),(6846,1072)]
theorem paidJ129K0 : PrimeHeightJob row job129 (job129.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K0
def capsJ129K1 : List (ℕ×ℕ) := [(4620,743),(4716,762),(4806,777),(4921,792),(5042,811),(5186,831),(5328,853),(5352,856),(5370,860),(5450,869),(5558,882),(5686,900),(5775,917),(5806,920),(5944,937),(6092,960),(6278,986),(6470,1013),(6602,1035),(6792,1063)]
theorem paidJ129K1 : PrimeHeightJob row job129 (job129.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K1
def capsJ129K2 : List (ℕ×ℕ) := [(4206,684),(4314,699),(4427,717),(4548,736),(4686,756),(4822,779),(4860,783),(4928,793),(4980,802),(5046,812),(5130,823),(5153,828),(5228,836),(5268,843),(5328,853),(5450,869),(5616,889),(5768,916),(5964,941),(6172,969)]
theorem paidJ129K2 : PrimeHeightJob row job129 (job129.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K2 ⊆ Caps73u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K2
def capsJ129K3 : List (ℕ×ℕ) := [(4156,676),(4246,690),(4356,706),(4451,724),(4580,740),(4714,760),(4790,773),(4806,777),(4838,780),(4899,789),(4960,799),(5032,809),(5124,821),(5228,836),(5328,853),(5450,869),(5612,888)]
theorem paidJ129K3 : PrimeHeightJob row job129 (job129.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ129K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ129K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job129 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ129K3
def capsJ130K0 : List (ℕ×ℕ) := [(3782,619),(3796,623),(3812,625),(3840,628),(3878,632),(3912,638),(3946,644),(3972,649),(3998,654),(4026,658),(4052,663),(4074,667),(4106,671),(4156,676),(4206,684),(4254,692),(4326,700),(4386,712),(4436,720),(4500,730),(4584,741),(4670,755),(4754,769),(4860,783),(4970,800),(5102,818),(5258,840),(5426,866),(5534,878)]
theorem paidJ130K0 : PrimeHeightJob row job130 (job130.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K0
def capsJ130K1 : List (ℕ×ℕ) := [(3512,579),(3578,592),(3668,604),(3782,619),(3912,638),(4036,660),(4040,661),(4086,669),(4156,676),(4176,681),(4230,687),(4326,700),(4344,704),(4380,710),(4412,715),(4500,730),(4626,745),(4740,766),(4860,783),(4996,804),(5102,818)]
theorem paidJ130K1 : PrimeHeightJob row job130 (job130.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K1
def capsJ130K2 : List (ℕ×ℕ) := [(3394,564),(3458,574),(3542,585),(3638,599),(3752,616),(3894,635),(3940,643),(3995,652),(4052,663),(4116,673),(4202,683),(4302,696),(4396,713),(4494,728),(4628,746),(4643,750)]
theorem paidJ130K2 : PrimeHeightJob row job130 (job130.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ130K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ130K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job130 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ130K2
end ClosedCusp.Direct279.W24

namespace ClosedCusp.Direct279.W36
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ131K0 : List (ℕ×ℕ) := [(3186,533),(3260,542),(3336,554),(3422,568),(3520,582),(3638,599),(3700,608),(3780,618),(3782,619),(3872,631),(3962,646),(4044,662),(4142,675),(4254,692),(4380,710),(4500,730)]
theorem paidJ131K0 : PrimeHeightJob row job131 (job131.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K0
def capsJ131K1 : List (ℕ×ℕ) := [(2874,481),(2882,483),(2892,484),(2910,486),(2934,489),(2952,493),(2982,496),(3000,501),(3014,504),(3034,506),(3066,510),(3102,515),(3131,520),(3152,526),(3170,530),(3186,533),(3210,535),(3236,539),(3276,544),(3324,551),(3354,559),(3394,564),(3438,570),(3510,578),(3572,590),(3648,600),(3736,613),(3840,628),(3960,645),(4070,666),(4206,684),(4229,687)]
theorem paidJ131K1 : PrimeHeightJob row job131 (job131.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K1
def capsJ131K2 : List (ℕ×ℕ) := [(2792,469),(2870,480),(2952,493),(3048,507),(3150,524),(3186,533),(3216,537),(3246,541),(3260,542),(3320,550),(3360,560),(3416,567),(3500,576),(3572,590),(3660,602),(3766,617),(3862,630)]
theorem paidJ131K2 : PrimeHeightJob row job131 (job131.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ131K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ131K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job131 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ131K2
def capsJ132K0 : List (ℕ×ℕ) := [(2680,453),(2750,464),(2828,476),(2940,490),(3054,508),(3086,513),(3150,524),(3162,529),(3210,535),(3278,545),(3347,556),(3428,569),(3520,582),(3632,598),(3660,602)]
theorem paidJ132K0 : PrimeHeightJob row job132 (job132.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K0
def capsJ132K1 : List (ℕ×ℕ) := [(2410,408),(2444,412),(2476,418),(2490,423),(2502,426),(2526,428),(2552,432),(2582,436),(2602,441),(2630,445),(2646,449),(2674,452),(2702,457),(2740,462),(2780,468),(2826,475),(2882,483),(2952,493),(3024,505),(3110,517),(3182,532),(3276,544),(3360,560),(3458,574),(3500,576)]
theorem paidJ132K1 : PrimeHeightJob row job132 (job132.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K1
def capsJ132K2 : List (ℕ×ℕ) := [(2256,385),(2284,388),(2312,392),(2336,397),(2360,400),(2390,406),(2440,411),(2480,419),(2502,426),(2532,430),(2568,435),(2602,441),(2640,447),(2686,454),(2740,462),(2802,471),(2880,482),(2972,495),(3072,511),(3158,528),(3186,533)]
theorem paidJ132K2 : PrimeHeightJob row job132 (job132.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ132K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ132K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job132 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ132K2
def capsJ133K0 : List (ℕ×ℕ) := [(2246,383),(2322,394),(2406,407),(2484,422),(2556,433),(2582,436),(2598,440),(2640,447),(2686,454),(2740,462),(2808,472),(2882,483),(2982,496)]
theorem paidJ133K0 : PrimeHeightJob row job133 (job133.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K0
def capsJ133K1 : List (ℕ×ℕ) := [(2016,351),(2036,355),(2072,359),(2120,365),(2172,373),(2246,383),(2330,396),(2376,403),(2436,410),(2440,411),(2484,422),(2526,428),(2528,429),(2586,437),(2640,447),(2694,456),(2772,466),(2846,479),(2906,485)]
theorem paidJ133K1 : PrimeHeightJob row job133 (job133.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K1
def capsJ133K2 : List (ℕ×ℕ) := [(1854,324),(1882,328),(1902,333),(1936,336),(1966,342),(1994,347),(2020,352),(2060,357),(2116,364),(2120,365),(2136,368),(2154,370),(2172,373),(2178,374),(2194,377),(2220,380),(2256,385),(2296,390),(2310,391),(2360,400),(2430,409),(2483,420),(2536,431),(2598,440),(2640,447)]
theorem paidJ133K2 : PrimeHeightJob row job133 (job133.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ133K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ133K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job133 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ133K2
def capsJ134K0 : List (ℕ×ℕ) := [(1830,321),(1850,323),(1876,327),(1896,331),(1932,335),(1962,341),(1994,347),(2020,352),(2060,357),(2100,362),(2116,364),(2132,367),(2154,370),(2172,373),(2194,377),(2220,380),(2256,385),(2310,391),(2360,400),(2421,409)]
theorem paidJ134K0 : PrimeHeightJob row job134 (job134.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K0
def capsJ134K1 : List (ℕ×ℕ) := [(1706,299),(1760,307),(1764,308),(1812,316),(1816,317),(1854,324),(1866,325),(1876,327),(1885,329),(1890,329),(1902,333),(1922,334),(1936,336),(1940,337),(1951,339),(1966,342),(1982,344),(1992,346),(1994,347),(2010,350),(2019,352),(2020,352),(2024,353),(2050,356),(2060,357),(2064,358),(2072,359),(2100,362),(2126,366),(2148,369),(2160,371),(2162,372),(2172,373),(2194,377),(2198,378),(2246,383),(2296,390),(2318,393),(2326,395),(2360,400),(2410,408)]
theorem paidJ134K1 : PrimeHeightJob row job134 (job134.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K1
def capsJ134K2 : List (ℕ×ℕ) := [(1552,275),(1584,281),(1602,283),(1630,287),(1650,289),(1652,290),(1688,295),(1692,296),(1722,300),(1734,303),(1750,305),(1764,308),(1772,310),(1782,312),(1784,313),(1816,317),(1828,320),(1832,322),(1850,323),(1854,324),(1855,325),(1876,327),(1890,329),(1892,330),(1896,331),(1902,333),(1919,334),(1936,336),(1944,338),(1947,339),(1962,341),(1966,342),(1970,343),(1982,344),(1984,345),(1994,347),(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2064,358),(2079,361),(2102,363),(2116,364),(2154,370),(2190,376)]
theorem paidJ134K2 : PrimeHeightJob row job134 (job134.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K2 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K2.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K2
end ClosedCusp.Direct279.W36

namespace ClosedCusp.Direct279.W48
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ134K3 : List (ℕ×ℕ) := [(1535,267),(1568,278),(1606,284),(1629,287),(1636,288),(1680,293),(1726,301),(1742,304),(1756,306),(1782,312),(1816,317),(1850,323),(1854,324),(1866,325),(1872,326),(1890,329),(1902,333),(1932,335),(1958,340),(1988,345)]
theorem paidJ134K3 : PrimeHeightJob row job134 (job134.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ134K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ134K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job134 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ134K3
def capsJ135K0 : List (ℕ×ℕ) := [(1456,253),(1526,265),(1535,267),(1566,277),(1568,278),(1602,283),(1622,286),(1650,289),(1652,290),(1688,295),(1700,298),(1722,300),(1730,302),(1750,305),(1770,309),(1772,310),(1802,314),(1812,316),(1824,319),(1850,323),(1882,328),(1902,333),(1940,337),(1970,343)]
theorem paidJ135K0 : PrimeHeightJob row job135 (job135.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K0
def capsJ135K1 : List (ℕ×ℕ) := [(1332,232),(1364,239),(1398,244),(1410,246),(1430,249),(1436,250),(1456,253),(1470,256),(1482,258),(1488,259),(1500,262),(1535,267),(1552,275),(1562,276),(1566,277),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1636,288),(1650,289),(1652,290),(1680,293),(1682,294),(1700,298),(1722,300),(1726,301),(1750,305),(1772,310),(1802,314),(1812,316)]
theorem paidJ135K1 : PrimeHeightJob row job135 (job135.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K1 ⊆ Caps97u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K1
def capsJ135K2 : List (ℕ×ℕ) := [(1248,219),(1266,222),(1284,225),(1304,228),(1332,232),(1362,237),(1386,242),(1412,247),(1442,251),(1476,257),(1502,263),(1535,267),(1542,273),(1546,274),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1610,285),(1630,287),(1647,289)]
theorem paidJ135K2 : PrimeHeightJob row job135 (job135.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ135K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ135K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job135 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ135K2
def capsJ136K0 : List (ℕ×ℕ) := [(1172,206),(1190,209),(1202,212),(1218,214),(1232,217),(1254,220),(1278,224),(1304,228),(1332,232),(1362,237),(1387,243),(1412,247),(1448,252),(1482,258),(1512,264),(1535,267),(1546,274),(1562,276),(1572,279),(1580,280),(1590,282),(1602,283)]
theorem paidJ136K0 : PrimeHeightJob row job136 (job136.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K0
def capsJ136K1 : List (ℕ×ℕ) := [(1068,189),(1080,191),(1092,193),(1106,195),(1122,198),(1134,201),(1148,203),(1164,205),(1186,208),(1202,212),(1220,215),(1238,218),(1262,221),(1286,226),(1320,230),(1346,235),(1376,241),(1410,246),(1448,252),(1488,259),(1500,262)]
theorem paidJ136K1 : PrimeHeightJob row job136 (job136.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K1
def capsJ136K2 : List (ℕ×ℕ) := [(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1314,229),(1362,237),(1370,240)]
theorem paidJ136K2 : PrimeHeightJob row job136 (job136.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ136K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ136K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job136 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ136K2
def capsJ137K0 : List (ℕ×ℕ) := [(976,174),(990,176),(1008,179),(1020,182),(1026,184),(1036,185),(1050,187),(1070,190),(1092,193),(1116,197),(1136,202),(1164,205),(1194,210),(1230,216),(1266,222),(1302,227)]
theorem paidJ137K0 : PrimeHeightJob row job137 (job137.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K0
def capsJ137K1 : List (ℕ×ℕ) := [(890,161),(900,162),(908,164),(930,166),(952,170),(976,174),(998,178),(1020,182),(1046,186),(1080,191),(1116,197),(1152,204),(1194,210),(1238,218),(1248,219)]
theorem paidJ137K1 : PrimeHeightJob row job137 (job137.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K1
def capsJ137K2 : List (ℕ×ℕ) := [(838,152),(842,153),(848,154),(852,155),(860,156),(866,157),(872,158),(886,160),(900,162),(912,165),(932,167),(960,171),(990,176),(1016,181),(1046,186),(1084,192),(1122,198),(1130,200)]
theorem paidJ137K2 : PrimeHeightJob row job137 (job137.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ137K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ137K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job137 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ137K2
def capsJ138K0 : List (ℕ×ℕ) := [(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(902,163),(930,166),(960,171),(994,177),(1022,183),(1056,188),(1064,189)]
theorem paidJ138K0 : PrimeHeightJob row job138 (job138.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K0
def capsJ138K1 : List (ℕ×ℕ) := [(744,136),(750,137),(756,138),(768,140),(776,142),(788,143),(800,145),(812,148),(818,150),(828,151),(842,153),(852,155),(866,157),(886,160),(908,164),(936,168),(968,173),(1008,179),(1034,185)]
theorem paidJ138K1 : PrimeHeightJob row job138 (job138.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K1
end ClosedCusp.Direct279.W48

namespace ClosedCusp.Direct279.W60
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ138K2 : List (ℕ×ℕ) := [(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(872,158),(900,162),(936,168)]
theorem paidJ138K2 : PrimeHeightJob row job138 (job138.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ138K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ138K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job138 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ138K2
def capsJ139K0 : List (ℕ×ℕ) := [(678,125),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(738,135),(750,137),(768,140),(788,143),(810,147),(828,151),(848,154),(863,157)]
theorem paidJ139K0 : PrimeHeightJob row job139 (job139.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K0
def capsJ139K1 : List (ℕ×ℕ) := [(620,115),(630,116),(642,118),(650,120),(656,121),(662,123),(672,124),(680,126),(686,127),(692,128),(702,129),(714,131),(726,133),(744,136),(762,139),(776,142),(800,145),(818,150),(842,153),(852,155)]
theorem paidJ139K1 : PrimeHeightJob row job139 (job139.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K1
def capsJ139K2 : List (ℕ×ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(720,132),(750,137),(776,142)]
theorem paidJ139K2 : PrimeHeightJob row job139 (job139.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K2
def capsJ139K3 : List (ℕ×ℕ) := [(564,106),(566,107),(576,108),(586,109),(596,111),(608,113),(630,116),(650,120),(672,124),(692,128),(705,130)]
theorem paidJ139K3 : PrimeHeightJob row job139 (job139.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ139K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ139K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job139 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ139K3
def capsJ140K0 : List (ℕ×ℕ) := [(516,97),(518,98),(524,99),(534,100),(546,102),(554,104),(560,105),(566,107),(576,108),(594,110),(608,113),(630,116),(650,120),(672,124),(692,128),(702,129)]
theorem paidJ140K0 : PrimeHeightJob row job140 (job140.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K0
def capsJ140K1 : List (ℕ×ℕ) := [(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(596,111),(612,114),(642,118)]
theorem paidJ140K1 : PrimeHeightJob row job140 (job140.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K1
def capsJ140K2 : List (ℕ×ℕ) := [(462,88),(470,89),(476,90),(480,91),(482,92),(492,93),(504,94),(516,97),(524,99),(540,101),(554,104),(564,106),(576,108),(585,109)]
theorem paidJ140K2 : PrimeHeightJob row job140 (job140.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ140K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ140K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job140 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ140K2
def capsJ141K0 : List (ℕ×ℕ) := [(438,83),(446,85),(450,86),(452,87),(462,88),(470,89),(480,91),(492,93),(506,95),(518,98),(534,100),(552,103),(566,107),(571,108)]
theorem paidJ141K0 : PrimeHeightJob row job141 (job141.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K0
def capsJ141K1 : List (ℕ×ℕ) := [(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(492,93),(510,96),(524,99),(534,100)]
theorem paidJ141K1 : PrimeHeightJob row job141 (job141.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K1
def capsJ141K2 : List (ℕ×ℕ) := [(380,73),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(476,90),(487,93)]
theorem paidJ141K2 : PrimeHeightJob row job141 (job141.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ141K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ141K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job141 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ141K2
def capsJ142K0 : List (ℕ×ℕ) := [(362,69),(366,70),(372,71),(378,72),(390,74),(396,76),(398,77),(410,78),(422,80),(432,82),(440,84),(450,86),(462,88),(470,89)]
theorem paidJ142K0 : PrimeHeightJob row job142 (job142.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K0
end ClosedCusp.Direct279.W60

namespace ClosedCusp.Direct279.W72
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ142K1 : List (ℕ×ℕ) := [(330,64),(336,65),(346,66),(354,68),(362,69),(372,71),(380,73),(390,74),(396,76),(410,78),(422,80),(438,83),(440,84)]
theorem paidJ142K1 : PrimeHeightJob row job142 (job142.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K1
def capsJ142K2 : List (ℕ×ℕ) := [(310,61),(318,62),(324,63),(330,64),(346,66),(362,69),(378,72),(392,75),(408,78)]
theorem paidJ142K2 : PrimeHeightJob row job142 (job142.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ142K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ142K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job142 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ142K2
def capsJ143K0 : List (ℕ×ℕ) := [(300,59),(304,60),(310,61),(318,62),(324,63),(336,65),(350,67),(366,70),(378,72)]
theorem paidJ143K0 : PrimeHeightJob row job143 (job143.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K0
def capsJ143K1 : List (ℕ×ℕ) := [(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(346,66),(366,70)]
theorem paidJ143K1 : PrimeHeightJob row job143 (job143.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K1
def capsJ143K2 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(310,61),(324,63),(332,65)]
theorem paidJ143K2 : PrimeHeightJob row job143 (job143.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ143K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ143K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job143 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ143K2
def capsJ144K0 : List (ℕ×ℕ) := [(252,51),(260,52),(266,53),(270,54),(272,55),(278,56),(288,57),(300,59),(307,61)]
theorem paidJ144K0 : PrimeHeightJob row job144 (job144.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K0
def capsJ144K1 : List (ℕ×ℕ) := [(230,47),(240,48),(246,50),(252,51),(260,52),(270,54),(278,56),(296,58),(303,60)]
theorem paidJ144K1 : PrimeHeightJob row job144 (job144.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K1
def capsJ144K2 : List (ℕ×ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(260,52),(275,56)]
theorem paidJ144K2 : PrimeHeightJob row job144 (job144.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K2
def capsJ144K3 : List (ℕ×ℕ) := [(212,44),(216,45),(218,46),(230,47),(242,49),(252,51)]
theorem paidJ144K3 : PrimeHeightJob row job144 (job144.block.steps[3]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ144K3 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ144K3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job144 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ144K3
def capsJ145K0 : List (ℕ×ℕ) := [(196,41),(200,42),(210,43),(216,45),(218,46),(230,47),(246,50),(252,51)]
theorem paidJ145K0 : PrimeHeightJob row job145 (job145.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K0
def capsJ145K1 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(210,43),(216,45),(230,47)]
theorem paidJ145K1 : PrimeHeightJob row job145 (job145.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K1
def capsJ145K2 : List (ℕ×ℕ) := [(176,37),(182,38),(186,39),(188,40),(196,41),(200,42),(207,43)]
theorem paidJ145K2 : PrimeHeightJob row job145 (job145.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ145K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ145K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job145 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ145K2
end ClosedCusp.Direct279.W72

namespace ClosedCusp.Direct279.W84
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ146K0 : List (ℕ×ℕ) := [(158,34),(162,35),(168,36),(176,37),(186,39),(196,41),(205,43)]
theorem paidJ146K0 : PrimeHeightJob row job146 (job146.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K0
def capsJ146K1 : List (ℕ×ℕ) := [(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(176,37),(186,39),(190,41)]
theorem paidJ146K1 : PrimeHeightJob row job146 (job146.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K1
def capsJ146K2 : List (ℕ×ℕ) := [(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(168,36),(172,37)]
theorem paidJ146K2 : PrimeHeightJob row job146 (job146.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ146K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ146K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job146 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ146K2
def capsJ147K0 : List (ℕ×ℕ) := [(136,29),(140,30),(146,31),(152,32),(156,33),(158,34),(162,35),(166,36)]
theorem paidJ147K0 : PrimeHeightJob row job147 (job147.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K0
def capsJ147K1 : List (ℕ×ℕ) := [(120,26),(126,27),(130,28),(136,29),(140,30),(146,31),(152,32),(158,34)]
theorem paidJ147K1 : PrimeHeightJob row job147 (job147.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K1
def capsJ147K2 : List (ℕ×ℕ) := [(114,25),(120,26),(126,27),(130,28),(136,29),(143,31)]
theorem paidJ147K2 : PrimeHeightJob row job147 (job147.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ147K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ147K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job147 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ147K2
def capsJ148K0 : List (ℕ×ℕ) := [(110,24),(114,25),(120,26),(126,27),(130,28),(135,29)]
theorem paidJ148K0 : PrimeHeightJob row job148 (job148.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K0
def capsJ148K1 : List (ℕ×ℕ) := [(100,23),(110,24),(120,26),(130,28)]
theorem paidJ148K1 : PrimeHeightJob row job148 (job148.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K1
def capsJ148K2 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24),(119,26)]
theorem paidJ148K2 : PrimeHeightJob row job148 (job148.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ148K2 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ148K2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job148 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ148K2
def capsJ149K0 : List (ℕ×ℕ) := [(94,22),(100,23),(110,24)]
theorem paidJ149K0 : PrimeHeightJob row job149 (job149.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ149K0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ149K0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job149 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ149K0
def capsJ149K1 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(110,24)]
theorem paidJ149K1 : PrimeHeightJob row job149 (job149.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ149K1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capsJ149K1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job149 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ149K1
def capsJ159K0 : List (ℕ×ℕ) := [(14,5)]
theorem paidJ159K0 : PrimeHeightJob row job159 (job159.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ159K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ159K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl (.slab .leaf .leaf)
    job159 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ159K0
end ClosedCusp.Direct279.W84

namespace ClosedCusp.Direct279.W96
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 H25.WheelDomain H25.WheelTables
open ActualS8Row279
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def capsJ159K1 : List (ℕ×ℕ) := [(12,4),(14,5)]
theorem paidJ159K1 : PrimeHeightJob row job159 (job159.block.steps[1]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ159K1 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ159K1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job159 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ159K1
def capsJ159K2 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem paidJ159K2 : PrimeHeightJob row job159 (job159.block.steps[2]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ159K2 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ159K2.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job159 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ159K2
def capsJ160K0 : List (ℕ×ℕ) := [(12,4)]
theorem paidJ160K0 : PrimeHeightJob row job160 (job160.block.steps[0]?.getD ⟨0,0,0,0,0⟩) := by
  have sub : capsJ160K0 ⊆ Caps109u1.bounds := List.Sublist.subset (by decide +kernel : capsJ160K0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 290 rfl .leaf
    job160 _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paidJ160K0
end ClosedCusp.Direct279.W96

